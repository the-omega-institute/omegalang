//! Composition is specified independently of the generated arithmetic.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[path = "generated.rs"]
mod generated;
#[path = "generated_emit.rs"]
pub mod generated_emit;
#[path = "generated_word.rs"]
pub mod generated_word;
#[path = "generated_program.rs"]
mod generated_program;
#[path = "generated_rust.rs"]
pub mod generated_rust;
#[path = "generated_decl.rs"]
mod generated_decl;
#[path = "generated_validation.rs"]
mod generated_validation;
#[path = "generated_body.rs"]
pub mod generated_body;
#[path = "generated_operand.rs"]
pub mod generated_operand;
#[path = "generated_wiring.rs"]
mod generated_wiring;
#[path = "generated_ssa.rs"]
mod generated_ssa;
#[path = "generated_lrat.rs"]
mod generated_lrat;
#[path = "generated_rewrite.rs"]
mod generated_rewrite;
#[path = "generated_scout.rs"]
pub mod generated_scout;
#[path = "generated_scanner.rs"]
mod generated_scanner;
pub(crate) use generated_scanner::omega_terminal;
#[path = "generated_terminal.rs"]
mod generated_terminal;
#[path = "generated_expr.rs"]
mod generated_expr;
#[path = "generated_text.rs"]
pub mod generated_text;
#[path = "generated_tokens.rs"]
mod generated_tokens;
pub use self::generated_tokens::{omega_ascii_run, omega_kind};
#[cfg(test)]
pub use self::generated_tokens::{omega_action, omega_advance, omega_compound, omega_scan};
use self::generated::omega_reduce;
#[cfg(test)]
pub use self::generated_scanner::{omega_span, omega_block, omega_deliver};

// Exact keys index both local bounds and the graph of parameter premises.
#[cfg_attr(not(verus_keep_ghost), derive(PartialOrd, Ord))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Param(usize),
    Const(u64),
    Temp(usize),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Add,
    Sub,
}

/// Concrete conversions, in their serialization order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cell {
    pub op: Op,
    pub x: u64,
    pub y: u64,
}

// The same row is used for the witness and every replay. Only source
// identities and the operation are fixed here, never concrete input values.
pub struct TraceStep {
    pub(crate) args: [Atom; 4],
    pub(crate) record: u64,
    pub(crate) count: u64,
    pub(crate) output: u64,
    pub(crate) sub: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if count > 4072 || count < 2 || i >= count { None }
        else if i == 0 { Some(0u64) }
        else if i + 1 == count { Some(2u64) }
        else { Some(1u64) }),
))]
pub fn proof_slot(i: usize, count: usize) -> Option<u64> {
    let (_, [slot]) = generated_emit::omega_proof_slot([i as u64, count as u64]);
    if slot == 3 { None } else { Some(slot) }
}

// Intervals are half open. Only phases 1 and 5 visit SSA nodes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 7, prefix <= nodes,
    ensures (r.0 == 0) == (state == 0 && width != inputs),
        r.0 != 0 ==> state < r.0 <= 8,
        r.0 == match state {
            0 => if width == inputs { 1int } else { 0 },
            1 => 2,
            2 => if loops { 3 } else { 4 },
            3 => 4,
            4 => if active { 5 } else { 8 },
            5 => 6,
            6 => if active && !loops && nodes == 0 && cells == 1 { 7 } else { 8 },
            _ => 8,
        },
        r.1 == (if r.0 == 5 { prefix as int } else { 0 }),
        r.2 == (if r.0 == 5 { nodes as int } else if r.0 == 1 { prefix as int } else { 0 }),
))]
fn row_phase(state: u64, inputs: usize, width: usize, loops: bool, active: bool,
             cells: usize, nodes: usize, prefix: usize) -> (u64, usize, usize) {
    let (_, [next, first, end]) = generated_emit::omega_row([
        state, inputs as u64, width as u64, loops as u64, active as u64, cells as u64,
        nodes as u64, prefix as u64,
    ]);
    (next, first as usize, end as usize)
}

pub struct TraceProgram<'a> {
    pub inputs: usize,
    pub prefix: usize,
    pub nodes: Vec<TraceStep>,
    pub countdown: Option<Countdown>,
    pub premises: &'a [(Atom, Atom)],
    pub guards: &'a [(Atom, Atom)],
    pub checks: &'a [Check],
    pub post: &'a [(Atom, Atom)],
}

#[derive(Debug, PartialEq, Eq)]
pub enum RowError {
    Shape,
    Arity,
    Node(TraceError),
    Bound(BoundError),
    Loop(CountdownError),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl TraceProgram<'_> {
        pub open spec fn ready(&self) -> bool {
            forall|j:int| 0 <= j < self.nodes.len() ==> (#[trigger] self.nodes@[j]).ready()
        }
    }
}

// A sliced Rust body and a full trace table share the absolute SSA cursor.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= pos <= end,
    ensures r.is_none() == (pos == end),
        r.is_some() ==> {
            let (index,id,predicate,next) = r.unwrap();
            &&& index == pos - first
            &&& id == pos
            &&& predicate == (pos < split)
            &&& next == pos + 1
        },
))]
pub(crate) fn node_step(first: usize, pos: usize, end: usize, split: usize)
    -> Option<(usize,usize,bool,usize)>
{
    let [read,index,id,predicate,next] = generated_ssa::omega_node_step([
        first as u64, pos as u64, end as u64, split as u64,
    ]).1;
    if read == 0 { None } else { Some((index as usize,id as usize,predicate == 1,next as usize)) }
}

impl TraceProgram<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(), first <= end <= self.nodes.len(), old(temps).len() == first,
        ensures r != Err(RowError::Arity),
            r.is_ok() ==> final(temps).len() == end,
            first <= final(temps).len() <= end,
            forall|j:int| 0 <= j < first ==> #[trigger] final(temps)@[j] == old(temps)@[j],
            old(cells).len() <= final(cells).len(),
            forall|j:int| 0 <= j < old(cells).len() ==> #[trigger] final(cells)@[j] == old(cells)@[j],
    ))]
    fn visit(&self, first: usize, end: usize, witness: &[u64],
             temps: &mut Vec<u64>, cells: &mut Vec<Cell>) -> Result<(), RowError> {
        let mut i = first;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                first <= i, i <= end, end <= self.nodes.len(), temps.len() == i,
                verus_proof_expr!(forall|j:int| 0 <= j < first ==> #[trigger] temps@[j] == old(temps)@[j]),
                verus_proof_expr!(old(cells).len() <= cells.len()),
                verus_proof_expr!(forall|j:int| 0 <= j < old(cells).len() ==> #[trigger] cells@[j] == old(cells)@[j]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((end - i,));
            let Some((index,_,_,next)) = node_step(0,i,end,self.prefix) else { return Ok(()); };
            let plan = &self.nodes[index];
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Cell>> = verus_exec_expr!(Ghost(cells@));
            if let Err(e) = plan.trace(witness, temps, cells) {
                return Err(RowError::Node(e));
            }
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(proof {
                assert forall|j:int| 0 <= j < prior@.len() implies #[trigger] cells@[j] == prior@[j] by {
                    assert(cells@.take(prior@.len() as int)[j] == cells@[j]);
                }
            });
            i = next;
        }
    }

    // No previous row supplies a temporary or a comparison.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(), old(temps).len() == 0, old(cells).len() == 0,
        ensures r.is_ok() ==> witness.len() == self.inputs,
            self.prefix <= self.nodes.len() ==> (r == Err(RowError::Arity)) == (witness.len() != self.inputs),
            r == Ok(true) ==> final(temps).len() == self.nodes.len(),
            r == Ok(false) ==> {
                &&& final(temps).len() == self.prefix
                &&& final(cells).len() > 0
                &&& exists|k:int| 0 <= k < self.guards.len() &&
                    recorded_comparison(4, #[trigger] self.guards@[k], witness,
                        final(temps)@, final(cells)@.last(), false)
            },
    ))]
    pub fn collect(&self, witness: &[u64], temps: &mut Vec<u64>, cells: &mut Vec<Cell>)
        -> Result<bool, RowError>
    {
        let n = self.nodes.len();
        if self.prefix > n { return Err(RowError::Shape); }
        let mut state = 0u64;
        let mut active = true;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                n == self.nodes.len(), self.prefix <= n, state <= 7,
                state == 0 || witness.len() == self.inputs,
                state != 3 || self.countdown.is_some(),
                verus_proof_expr!(temps.len() == if state == 0 { 0int }
                    else if state <= 4 { self.prefix as int } else { n as int }),
                verus_proof_expr!(!active ==> state == 4 && cells.len() > 0 &&
                    exists|k:int| 0 <= k < self.guards.len() &&
                    recorded_comparison(4, #[trigger] self.guards@[k], witness,
                        temps@, cells@.last(), false)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((8 - state,));
            let (next, first, end) = row_phase(state, self.inputs, witness.len(),
                self.countdown.is_some(), active, cells.len(), n, self.prefix);
            match next {
                0 => return Err(RowError::Arity),
                1 | 5 => self.visit(first, end, witness, temps, cells)?,
                2 | 4 | 6 | 7 => {
                    let bounds = match next {
                        2 => Bounds::Plain(self.premises),
                        4 => Bounds::Plain(self.guards),
                        6 => Bounds::Local(self.checks),
                        _ => Bounds::Plain(self.post),
                    };
                    match record_bounds(next, bounds, witness, temps, cells) {
                        Ok(pass) => active = pass,
                        Err(e) => return Err(RowError::Bound(e)),
                    }
                }
                3 => {
                    let c = self.countdown.unwrap();
                    if c.guard == 0 || witness.is_empty() { return Err(RowError::Shape); }
                    if let Err(e) = record_countdown(c, witness[0], cells) {
                        return Err(RowError::Loop(e));
                    }
                }
                _ => return Ok(active),
            }
            state = next;
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum BoundError {
    Operand,
    Premise(u64, u64),
    Local,
}

#[cfg(verus_keep_ghost)]
verus! {
    // A failed guard is itself the last recorded comparison.
    pub open spec fn recorded_comparison(phase: u64, b: (Atom, Atom), inputs: &[u64], temps: Seq<u64>,
                               cell: Cell, pass: bool) -> bool {
        let l = source_value(b.0, inputs, temps);
        let r = source_value(b.1, inputs, temps);
        let (x, y) = (l.unwrap(), r.unwrap());
        &&& l.is_some() && r.is_some()
        &&& pass == (phase == 7 || x <= y)
        &&& cell == if phase == 7 { Cell { op: Op::Sub, x, y } }
                    else { Cell { op: Op::Sub, x: y, y: x } }
    }

    pub open spec fn tested(phase: u64, bs: Seq<(Atom,Atom)>, inputs: &[u64], temps: &[u64],
                            before: Seq<Cell>, after: Seq<Cell>, n: int) -> bool {
        &&& 0 <= n <= bs.len()
        &&& before.len() + n <= after.len()
        &&& forall|j: int| 0 <= j < before.len() ==> #[trigger] after[j] == before[j]
        &&& forall|j: int| 0 <= j < n ==>
            recorded_comparison(phase, bs[j], inputs, temps@, #[trigger] after[before.len()+j], true)
    }
}

pub enum Bounds<'a> {
    Plain(&'a [Edge]),
    Local(&'a [Check]),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Bounds<'_> {
        pub open spec fn edges(&self) -> Seq<Edge> {
            match self {
                Bounds::Plain(rows) => rows@,
                Bounds::Local(rows) => Seq::new(rows.len() as nat, |i:int| rows@[i].0),
            }
        }
    }
}

// Phase numbers come directly from row_phase. Only the first failing guard
// contributes a deficit. Invalid inputs and local violations stop before it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase == 2 || phase == 4 || phase == 6 || phase == 7,
    ensures ({
        let n = final(cells)@.len() - old(cells)@.len();
        let k = if r == Ok(false) { n - 1 } else { n };
        &&& tested(phase, bounds.edges(), inputs, temps, old(cells)@, final(cells)@, k)
        &&& if r == Ok(true) { k == bounds.edges().len() } else {
            let b = bounds.edges()[k];
            let l = source_value(b.0, inputs, temps@);
            let h = source_value(b.1, inputs, temps@);
            &&& k < bounds.edges().len()
            &&& match r {
                Ok(_) => phase == 4 && recorded_comparison(phase,b,inputs,temps@,final(cells)@.last(),false),
                Err(BoundError::Operand) => l.is_none() || h.is_none(),
                Err(e) => l.is_some() && h.is_some() && l.unwrap() > h.unwrap() &&
                    ((phase == 2 && e == BoundError::Premise(l.unwrap(), h.unwrap()))
                     || (phase == 6 && e == BoundError::Local)),
            }
        }
    }),
))]
pub fn record_bounds(phase: u64, bounds: Bounds<'_>, inputs: &[u64], temps: &[u64],
                     cells: &mut Vec<Cell>) -> Result<bool, BoundError> {
    let mut i = 0;
    let count = match bounds {
        Bounds::Plain(rows) => rows.len(),
        Bounds::Local(rows) => rows.len(),
    };
    while i < count {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase == 2 || phase == 4 || phase == 6 || phase == 7,
            i <= count,
            verus_proof_expr!(count == bounds.edges().len()),
            verus_proof_expr!(cells@.len() == old(cells)@.len() + i),
            verus_proof_expr!(tested(phase,bounds.edges(),inputs,temps,old(cells)@,cells@,i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((count-i,));
        let (a,b) = match bounds {
            Bounds::Plain(rows) => rows[i],
            Bounds::Local(rows) => rows[i].0,
        };
        let Some(left) = concrete(a, inputs, temps) else { return Err(BoundError::Operand) };
        let Some(right) = concrete(b, inputs, temps) else { return Err(BoundError::Operand) };
        let (_, [action,x,y]) = generated_emit::omega_row_test([phase,left,right]);
        if action == 0 { return Err(BoundError::Premise(left, right)); }
        if action == 3 { return Err(BoundError::Local); }
        cells.push(Cell { op: Op::Sub, x, y });
        if action == 2 { return Ok(false); }
        i += 1;
    }
    Ok(true)
}

/// Each accepted iteration preserves the invariant and decreases the measure.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (x <= invariant && 0 < step <= guard <= x),
        r.is_some() ==> r.unwrap() < x && r.unwrap() <= invariant,
        r.is_some() ==> r.unwrap() + step == x,
))]
fn countdown_step(x: u64, invariant: u64, guard: u64, step: u64) -> Option<u64> {
    if x <= invariant && step > 0 && step <= guard && guard <= x {
        Some(x - step)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (x <= invariant && x < guard && x < exit),
))]
fn countdown_exit(x: u64, invariant: u64, guard: u64, exit: u64) -> bool {
    x <= invariant && x < guard && x < exit
}

#[derive(Debug, PartialEq, Eq)]
pub enum CountdownError {
    Step,
    Exit,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn loop_prefix(c: Countdown, start: u64, before: Seq<Cell>,
                                 after: Seq<Cell>, n: int) -> bool {
        &&& n >= 0
        &&& before.len() + 2*n <= after.len()
        &&& forall|i: int| 0 <= i < before.len() ==> #[trigger] after[i] == before[i]
        &&& forall|i: int| 0 <= i < n ==> {
            let x = start - i * c.step;
            let a = #[trigger] after[before.len()+2*i];
            let b = after[before.len()+2*i+1];
            &&& c.guard <= x <= c.invariant
            &&& a.op == Op::Sub && a.x == x && a.y == c.guard
            &&& b.op == Op::Sub && b.x == x && b.y == c.step
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires c.guard > 0,
    ensures
        start <= c.invariant && 0 < c.step <= c.guard <= c.exit ==> r.is_ok(),
        r.is_ok() ==> {
            let cs = final(cells)@;
            let n = (cs.len() - old(cells)@.len() - 1) / 2;
            let x = start - n * c.step;
            &&& cs.len() == old(cells)@.len() + 2*n + 1
            &&& loop_prefix(c,start,old(cells)@,cs,n)
            &&& n > 0 ==> 0 < c.step <= c.guard
            &&& x <= c.invariant && x < c.guard && x < c.exit
            &&& cs.last().op == Op::Sub && cs.last().x == x && cs.last().y == c.guard
        },
))]
pub fn record_countdown(c: Countdown, start: u64, cells: &mut Vec<Cell>) -> Result<(), CountdownError> {
    let mut x = start;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            c.guard > 0,
            x <= start,
            verus_proof_expr!({
                let n = (cells@.len() - old(cells)@.len()) / 2;
                &&& cells@.len() == old(cells)@.len() + 2*n
                &&& x == start - n*c.step
                &&& n > 0 ==> 0 < c.step <= c.guard
                &&& loop_prefix(c,start,old(cells)@,cells@,n)
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((x,));
        let (_, [count, value, guard, step]) = generated_emit::omega_row_loop([c.guard, x, c.step]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Cell>> = verus_exec_expr!(Ghost(cells@));
        cells.push(Cell { op: Op::Sub, x: value, y: guard });
        if count == 1 {
            return if countdown_exit(x, c.invariant, c.guard, c.exit) { Ok(()) }
                else { Err(CountdownError::Exit) };
        }
        let Some(next) = countdown_step(x, c.invariant, c.guard, c.step)
            else { return Err(CountdownError::Step) };
        cells.push(Cell { op: Op::Sub, x: value, y: step });
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = (prior@.len() - old(cells)@.len()) / 2;
            assert((n + 1) * c.step == n * c.step + c.step) by(nonlinear_arith);
        }
        x = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 3,
    ensures r.0 == match kind {
        0 => if count < 2 { 0int } else if used + count <= 4072 { 1 } else { 2 },
        1 => if used + count <= 8388608 { 1 } else { 3 },
        2 => if used + count + 3 <= 8388608 { 1 } else { 4 },
        _ => if count < 2 { 0int } else if count > 4072 { 2 }
             else if used + count <= 4072 { 1 } else { 5 },
    },
        r.1 == (if (kind == 0 || kind == 3) && r.0 == 1 { used + count } else { 0int }),
        r.0 == 5 ==> kind == 3 && used > 0 && 2 <= count <= 4072 && used + count > 4072,
))]
pub fn row_space(kind: u64, used: usize, count: usize) -> (u64, usize) {
    // Even a saturated total exceeds every output budget.
    let total = used.saturating_add(count);
    let (_, [action, next]) = generated_emit::omega_row_space([kind, total as u64, count as u64]);
    (action, next as usize)
}

struct ProofOutput {
    value: i128,
    index_count: usize,
    mm0: (usize, u64),
    mm1: (usize, u64),
    wrapper: u64,
    rows: [(u64, usize, [usize; 5]); 2],
}

#[cfg(verus_keep_ghost)]
verus! {
    impl ProofOutput {
        spec fn ordered(self) -> bool {
            self.wrapper <= 1 && self.mm0 == (5usize,1u64) && self.mm1 == (6usize,2u64) &&
            ext_equal(self.rows[0], (0u64, 3usize, [0usize, 1, 2, 0, 0])) &&
            ext_equal(self.rows[1], (1u64, 5usize, [0usize, 3, 4, 5,
                if self.wrapper == 1 { 7usize } else { 6usize }]))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 2,
    ensures r.ordered(), r.index_count == (if slot == 1 { 1int } else { 0 }),
        r.value == conversion(c.op,c.x as int,c.y as int,0),
        (r.wrapper == 1) == (r.value < 0),
))]
fn row_output(slot: u64, c: Cell) -> ProofOutput {
    let [low,high] = trace_word(matches!(c.op, Op::Sub),c.x,c.y);
    let value = (high as i128 - 1) * 18446744073709551616i128 + low as i128;
    let (_, [index, wrapper, t, n, a, b, c, p, m, d, e, f, g, h, r0, b0, r1, b1]) =
        generated_emit::omega_row_output([slot,high]);
    ProofOutput {
        value,
        index_count: index as usize,
        mm0: (r0 as usize,b0),
        mm1: (r1 as usize,b1),
        wrapper,
        rows: [
            (t, n as usize, [a as usize, b as usize, c as usize, 0, 0]),
            (p, m as usize, [d as usize, e as usize, f as usize, g as usize, h as usize]),
        ],
    }
}

impl ProofOutput {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ordered(),
        ensures r[0].0 == 0 && r[0].1 == 3 && r[1].0 == 1 && r[1].1 == 5,
            r[0].2[0] == name && r[1].2[0] == name,
            r[0].2[1] == expected && r[0].2[2] == actual,
            r[1].2[1] == tag && r[1].2[2] == left && r[1].2[3] == right,
            r[1].2[4] == (if self.wrapper == 1 { wrapped } else { magnitude }),
    ))]
    fn bind<'a>(&self, name: &'a [u8], expected: &'a [u8], actual: &'a [u8], tag: &'a [u8],
        left: &'a [u8], right: &'a [u8], magnitude: &'a [u8], wrapped: &'a [u8],
    ) -> [(u64, usize, [&'a [u8]; 5]); 2] {
        let fields = [name, expected, actual, tag, left, right, magnitude, wrapped];
        let (t, n, [a, b, c, _, _]) = self.rows[0];
        let (p, m, [d, e, f, g, h]) = self.rows[1];
        [
            (t, n, [fields[a], fields[b], fields[c], &[], &[]]),
            (p, m, [fields[d], fields[e], fields[f], fields[g], fields[h]]),
        ]
    }
}

pub type ProofTemplates = [[u64; 129]; 10];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn proof_at(t: Templates, i: int) -> [u64; 10] {
        [t[0][i], t[1][i], t[2][i], t[3][i], t[4][i], t[5][i], t[6][i], t[7][i], t[8][i], t[9][i]]
    }

    #[verifier::prophetic]
    pub open spec fn proof_column(t: Templates, i: int) -> bool {
        generated_emit::omega_proof_rows.ensures(([i as u64],), (true, proof_at(t,i)))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    ensures forall|i:int| 0 <= i < 129 ==> #[trigger] proof_column(t@,i),
))]
pub fn proof_templates() -> ProofTemplates {
    let mut t = [[0; 129]; 10];
    let mut i = 0;
    while i < 129 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 129,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] proof_column(t@,j)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((129-i,));
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Templates> = verus_exec_expr!(Ghost(t@));
        let col = generated_emit::omega_proof_rows([i as u64]).1;
        t[0][i] = col[0];
        t[1][i] = col[1];
        t[2][i] = col[2];
        t[3][i] = col[3];
        t[4][i] = col[4];
        t[5][i] = col[5];
        t[6][i] = col[6];
        t[7][i] = col[7];
        t[8][i] = col[8];
        t[9][i] = col[9];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(proof_at(t@, i as int),col));
            assert(proof_column(t@,i as int));
            assert forall|j:int| 0 <= j < i implies #[trigger] proof_column(t@,j) by {
                assert(proof_column(prev@,j));
                assert(ext_equal(proof_at(prev@,j),proof_at(t@,j)));
            }
        }
        i += 1;
    }
    t
}

#[derive(Debug)]
pub enum PairError {
    Slot,
    Term(TermError),
    Layout(usize, usize, bool),
    Capacity(u64, Vec<u8>),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn preserves(a: Seq<u8>, b: Seq<u8>) -> bool {
        a.len() <= b.len() && ext_equal(b.take(a.len() as int),a)
    }

    proof fn still_present(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
        requires preserves(a,b), preserves(b,c),
        ensures preserves(a,c),
    { assert(ext_equal(c.take(a.len() as int),a)); }

    pub open spec fn digits(s: Seq<u8>, n: int) -> bool {
        s.len() > 0 && (s.len() > 1 ==> s[0] != b'0') && decimal_read(s, 0, n)
    }

    pub open spec fn named_suffix(t: Templates, label: Seq<u8>, suffix: Seq<u8>, name: Seq<u8>) -> bool {
        row_text(t, 4, seq![label, suffix], seq![], name)
    }

    #[verifier::opaque]
    pub open spec fn theorem_name(t: Templates, slot: int, i: int,
                                 label: Seq<u8>, name: Seq<u8>) -> bool {
        exists|index: Seq<u8>, suffix: Seq<u8>| {
            &&& #[trigger] digits(index, i)
            &&& row_text(t, slot, if slot == 1 { seq![index] } else { seq![] }, seq![], suffix)
            &&& #[trigger] named_suffix(t,label,suffix,name)
        }
    }

    #[verifier::opaque]
    pub open spec fn result_text(t: Templates, n: int, text: Seq<u8>) -> bool {
        if n >= 0 { digits(text, n) }
        else {
            exists|m: Seq<u8>| #[trigger] digits(m, -n)
                && row_text(t, 3, seq![m], seq![], text)
        }
    }
}

const THEOREM_NAME: u64 = 0;
const NEGATIVE: u64 = 1;
const PROLOGUE: u64 = 2;
const EPILOGUE: u64 = 3;
const REPLAY_LABEL: u64 = 4;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires form <= 4,
    ensures preserves(old(out)@,final(out)@),
        r.is_ok() ==> match form {
            0 => row_text(t@,4,seq![x@,y@],old(out)@,final(out)@),
            1 => row_text(t@,3,seq![x@],old(out)@,final(out)@),
            2 => row_text(t@,7,seq![x@,y@],old(out)@,final(out)@),
            3 => row_text(t@,8,seq![],old(out)@,final(out)@),
            _ => row_text(t@,9,seq![x@],old(out)@,final(out)@),
        },
))]
fn proof_frame(out: &mut Vec<u8>, t: &ProofTemplates, form: u64, x: &[u8], y: &[u8])
    -> Result<(), PairError>
{
    let [row,n,a,b] = generated_emit::omega_proof_frame([form]).1;
    let sources = [x,y];
    let ordered = [sources[a as usize], sources[b as usize]];
    let fields = &ordered[..n as usize];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(Fields::Parts(fields).values(), match form {
            0 | 2 => seq![x@,y@], 3 => seq![], _ => seq![x@],
        }));
    }
    proof_line(out, t, row as usize, fields)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot <= 2, plan.index_count == (if slot == 1 { 1int } else { 0 }),
    ensures r.is_ok() ==> theorem_name(t@,slot as int,i as int,label@,r.unwrap()@),
))]
fn trace_name(t: &ProofTemplates, plan: &ProofOutput, slot: u64, i: usize, label: &[u8])
    -> Result<Vec<u8>, PairError>
{
    let (index, at) = decimal(i as u128, false);
    let inputs = [&index[at..]];
    let mut suffix = Vec::new();
    let args = Fields::Parts(&inputs[..plan.index_count]);
    if let Err((p,s,b)) = render_row(&mut suffix, &t[slot as usize], args) {
        return Err(PairError::Layout(p,s,b));
    }
    let mut name = Vec::new();
    proof_frame(&mut name, t, THEOREM_NAME, label, &suffix)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(row_text);
        reveal(theorem_name);
        let ds = inputs[0]@;
        assert(digits(ds, i as int));
        assert(ext_equal(args.values(), if slot == 1 { seq![ds] } else { seq![] }));
        assert(row_text(t@,slot as int,args.values(),seq![],suffix@));
        assert(row_text(t@,4,seq![label@,suffix@],seq![],name@));
        assert(named_suffix(t@,label@,suffix@,name@));
        assert(theorem_name(t@,slot as int,i as int,label@,name@));
    }
    Ok(name)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 10,
    ensures preserves(old(out)@,final(out)@),
        r.is_ok() ==> row_text(t@, row as int, Fields::Parts(fields).values(),
                                    old(out)@, final(out)@),
))]
fn proof_line(out: &mut Vec<u8>, t: &ProofTemplates, row: usize, fields: &[&[u8]])
    -> Result<(), PairError>
{
    #[cfg(verus_keep_ghost)]
    proof! { reveal(row_text); }
    match render_row(out, &t[row], Fields::Parts(fields)) {
        Ok(()) => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(out@.take(old(out)@.len() as int),old(out)@)); }
            Ok(())
        }
        Err((p,s,b)) => Err(PairError::Layout(p,s,b)),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn mm0_line(t: Templates, c: Cell, name: Seq<u8>, a: Seq<u8>, b: Seq<u8>) -> bool {
        let x = c.x as int;
        let y = c.y as int;
        row_text(t, 5, seq![name, mm0_term(c.op,x,y,0,true), mm0_term(c.op,x,y,0,false)], a,b)
    }

    #[verifier::opaque]
    pub open spec fn mm1_line(t: Templates, c: Cell, name: Seq<u8>, a: Seq<u8>, b: Seq<u8>) -> bool {
        let op = if c.op == Op::Sub { b's' } else { b'a' };
        exists|x: Seq<u8>, y: Seq<u8>, z: Seq<u8>| {
            &&& #[trigger] digits(x,c.x as int)
            &&& #[trigger] digits(y,c.y as int)
            &&& #[trigger] result_text(t, conversion(c.op,c.x as int,c.y as int,0),z)
            &&& row_text(t,6,seq![name, seq![op], x,y,z], a,b)
        }
    }

    #[verifier::opaque]
    pub open spec fn paired(t: Templates, c: Cell, label: Seq<u8>, i: int, len: int,
                            a: Seq<u8>, b: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool {
        let slot = if i == 0 { 0int } else if i + 1 == len { 2 } else { 1 };
        &&& b.len() <= 8388608 && q.len() + 3 <= 8388608
        &&& exists|name: Seq<u8>| {
            &&& theorem_name(t,slot,i,label,name)
            &&& #[trigger] mm0_line(t,c,name,a,b)
            &&& mm1_line(t,c,name,p,q)
        }
    }

    #[verifier::opaque]
    pub open spec fn pairs(t: Templates, cs: Seq<Cell>, label: Seq<u8>, n: int,
                           a: Seq<u8>, b: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool
        decreases n,
    {
        if n <= 0 { a == b && p == q }
        else {
            exists|m: Seq<u8>, s: Seq<u8>| {
                &&& #[trigger] paired(t,cs[n-1],label,n-1,cs.len() as int,m,b,s,q)
                &&& pairs(t,cs,label,n-1,a,m,p,s)
            }
        }
    }

    proof fn more_pairs(t: Templates, cs: Seq<Cell>, label: Seq<u8>, i: int,
                        a: Seq<u8>, m: Seq<u8>, b: Seq<u8>, p: Seq<u8>, s: Seq<u8>, q: Seq<u8>)
        requires 0 <= i < cs.len(), pairs(t,cs,label,i,a,m,p,s),
            paired(t,cs[i],label,i,cs.len() as int,m,b,s,q),
        ensures pairs(t,cs,label,i+1,a,b,p,q),
    {
        reveal_with_fuel(pairs,2);
        assert(paired(t,cs[(i+1)-1],label,(i+1)-1,cs.len() as int,m,b,s,q));
        assert(pairs(t,cs,label,(i+1)-1,a,m,p,s));
        assert(exists|x: Seq<u8>, y: Seq<u8>| {
            &&& #[trigger] paired(t,cs[i],label,i,cs.len() as int,x,b,y,q)
            &&& pairs(t,cs,label,i,a,x,p,y)
        });
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < len, 2 <= len <= 4072,
    ensures preserves(old(target)@,final(target)@), preserves(old(proof)@,final(proof)@),
        r.is_ok() ==> paired(t@,c,label@,i as int,len as int,
            old(target)@,final(target)@,old(proof)@,final(proof)@),
))]
fn write_pair(t: &ProofTemplates, label: &[u8], c: Cell, i: usize, len: usize,
              target: &mut Vec<u8>, proof: &mut Vec<u8>,
              expected: &mut Vec<u8>, actual: &mut Vec<u8>) -> Result<(), PairError> {
    let Some(slot) = proof_slot(i,len) else { return Err(PairError::Slot) };
    let plan = row_output(slot,c);
    let name = trace_name(t,&plan,slot,i,label)?;
    let n = plan.value;
    expected.clear();
    actual.clear();
    let tag = [match write_terms(c.op,c.x,c.y,0,n,expected,actual) {
        Ok(tag) => tag,
        Err(e) => return Err(PairError::Term(e)),
    }];
    let (x,left) = decimal(c.x as u128,false);
    let (y,right) = decimal(c.y as u128,false);
    let (z,at) = decimal(if plan.wrapper == 1 { (-n) as u128 } else { n as u128 },false);
    let mag = &z[at..];
    let mut wrapped = Vec::new();
    if plan.wrapper == 1 {
        proof_frame(&mut wrapped, t, NEGATIVE, mag, &[])?;
    }
    let [(a,l,fields),(b,r,args)] = plan.bind(
        &name,expected,actual,&tag,&x[left..],&y[right..],mag,&wrapped,
    );
    let before = target.len();
    let mm0 = &fields[..l];
    proof_line(target,t,plan.mm0.0,mm0)?;
    if row_space(plan.mm0.1,before,target.len()-before).0 != 1 {
        return Err(PairError::Capacity(a,name));
    }
    let start = proof.len();
    let mm1 = &args[..r];
    proof_line(proof,t,plan.mm1.0,mm1)?;
    if row_space(plan.mm1.1,start,proof.len()-start).0 != 1 {
        return Err(PairError::Capacity(b,name));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let k = conversion(c.op,c.x as int,c.y as int,0);
        let sign = if c.op == Op::Sub { b's' } else { b'a' };
        let (u,v,w) = (args[2]@,args[3]@,args[4]@);
        assert(k == n);
        assert(ext_equal(tag@,seq![sign]));
        assert(ext_equal(args[1]@,tag@));
        assert(digits(u,c.x as int));
        assert(digits(v,c.y as int));
        assert(digits(mag@,if k < 0 { -k } else { k }));
        reveal(result_text);
        if k < 0 {
            assert(plan.wrapper == 1);
            assert(w == wrapped@);
            assert(row_text(t@,3,seq![mag@],seq![],w));
        }
        assert(result_text(t@,k,w));
        assert(ext_equal(Fields::Parts(mm0).values(), seq![name@,expected@,actual@]));
        assert(ext_equal(Fields::Parts(mm1).values(), seq![name@,seq![sign],u,v,w]));
        assert(mm0_line(t@,c,name@,old(target)@,target@));
        reveal(mm1_line);
        assert(mm1_line(t@,c,name@,old(proof)@,proof@));
        assert(theorem_name(t@,slot as int,i as int,label@,name@));
        assert(target.len() <= 8388608 && proof.len()+3 <= 8388608);
        assert(slot == if i == 0 { 0int } else if i+1 == len { 2 } else { 1 });
        reveal(paired);
        assert(paired(t@,c,label@,i as int,len as int,old(target)@,target@,old(proof)@,proof@));
    }
    Ok(())
}

// Both files commit the entire conversion sequence, or neither does.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> 2 <= cells.len() <= 4072 && pairs(t@,cells@,label@,cells.len() as int,
            old(target)@,final(target)@,old(proof)@,final(proof)@),
        r.is_err() ==> final(target)@ == old(target)@ && final(proof)@ == old(proof)@,
))]
pub fn write_trace(t: &ProofTemplates, label: &[u8], cells: &[Cell],
                   target: &mut Vec<u8>, proof: &mut Vec<u8>) -> Result<(), PairError> {
    if cells.len() < 2 || cells.len() > 4072 { return Err(PairError::Slot); }
    let (a,p) = (target.len(),proof.len());
    // At most 64 binary frames plus a nine-byte terminal per conversion.
    let mut expected = Vec::with_capacity(64 * 7 + 9);
    let mut actual = Vec::with_capacity(64 * 14 + 9);
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(pairs); }
    while i < cells.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            2 <= cells.len(), cells.len() <= 4072, i <= cells.len(),
            verus_proof_expr!(a == old(target)@.len() && p == old(proof)@.len()),
            verus_proof_expr!(preserves(old(target)@,target@) && preserves(old(proof)@,proof@)),
            verus_proof_expr!(pairs(t@,cells@,label@,i as int,old(target)@,target@,old(proof)@,proof@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((cells.len()-i,));
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(Seq<u8>,Seq<u8>)> = verus_exec_expr!(Ghost((target@,proof@)));
        let r = write_pair(t,label,cells[i],i,cells.len(),target,proof,&mut expected,&mut actual);
        #[cfg(verus_keep_ghost)]
        proof! {
            still_present(old(target)@,prev@.0,target@);
            still_present(old(proof)@,prev@.1,proof@);
        }
        if let Err(e) = r {
            target.truncate(a);
            proof.truncate(p);
            return Err(e);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            more_pairs(t@,cells@,label@,i as int,old(target)@,prev@.0,target@,old(proof)@,prev@.1,proof@);
        }
        i += 1;
    }
    Ok(())
}

pub struct ProofBlock {
    pub target: Vec<u8>,
    pub script: Vec<u8>,
    pub used: usize,
}

#[derive(Debug)]
pub enum BlockError {
    Missing,
    Capacity(usize),
    Pair(PairError),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap().used == 0 && r.unwrap().target@ == genesis@
        && row_text(t@, 7, seq![genesis@, tactic@], seq![], r.unwrap().script@),
))]
pub fn proof_block(t: &ProofTemplates, genesis: &[u8], tactic: &[u8]) -> Result<ProofBlock, PairError> {
    let mut target = Vec::new();
    target.extend_from_slice(genesis);
    let mut script = Vec::new();
    proof_frame(&mut script, t, PROLOGUE, genesis, tactic)?;
    Ok(ProofBlock { target, script, used: 0 })
}

impl ProofBlock {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap().0@ == self.target@
            && row_text(t@, 8, seq![], self.script@, r.unwrap().1@),
    ))]
    pub fn finish(self, t: &ProofTemplates) -> Result<(Vec<u8>, Vec<u8>), PairError> {
        let mut script = self.script;
        proof_frame(&mut script, t, EPILOGUE, &[], &[])?;
        Ok((self.target, script))
    }

    // False leaves the entire row for the next block. No ordinary
    // witness can roll over into another proof.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).used <= 4072,
        ensures final(self).used <= 4072,
            (r == Ok(false)) == (replay && 2 <= cells.len() <= 4072
                                  && old(self).used + cells.len() > 4072),
            r == Ok(false) ==> old(self).used > 0,
            r == Ok(true) ==> {
                &&& 2 <= cells.len()
                &&& final(self).used == old(self).used + cells.len()
                &&& pairs(t@, cells@, label@, cells.len() as int,
                    old(self).target@, final(self).target@, old(self).script@, final(self).script@)
            },
            r != Ok(true) ==> final(self).target@ == old(self).target@
                && final(self).script@ == old(self).script@ && final(self).used == old(self).used,
            (r == Err(BlockError::Missing)) == (cells.len() < 2),
            (r == Err(BlockError::Capacity((4072 - old(self).used) as usize))) ==
                (cells.len() >= 2 && old(self).used + cells.len() > 4072
                                  && (!replay || cells.len() > 4072)),
    ))]
    fn append(&mut self, t: &ProofTemplates, label: &[u8], cells: &[Cell], replay: bool)
        -> Result<bool, BlockError>
    {
        let (action, next) = row_space(if replay { 3 } else { 0 }, self.used, cells.len());
        match action {
            0 => Err(BlockError::Missing),
            1 => match write_trace(t, label, cells, &mut self.target, &mut self.script) {
                Ok(()) => { self.used = next; Ok(true) }
                Err(e) => Err(BlockError::Pair(e)),
            },
            5 => Ok(false),
            _ => Err(BlockError::Capacity(4072 - self.used)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).used <= 4072,
        ensures final(self).used <= 4072,
            r.is_ok() ==> 2 <= cells.len() && final(self).used == old(self).used + cells.len()
                && pairs(t@, cells@, label@, cells.len() as int,
                    old(self).target@, final(self).target@, old(self).script@, final(self).script@),
    ))]
    pub fn witness(&mut self, t: &ProofTemplates, label: &[u8], cells: &[Cell]) -> Result<(), BlockError> {
        self.append(t, label, cells, false)?;
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn replay_label(t: Templates, index: int, name: Seq<u8>) -> bool {
        exists|ds: Seq<u8>| #[trigger] digits(ds,index) && row_text(t,9,seq![ds],seq![],name)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> replay_label(t@, index as int, final(name)@),
))]
fn replay_name(t: &ProofTemplates, index: usize, name: &mut Vec<u8>) -> Result<(), PairError> {
    name.clear();
    let (decimal, at) = decimal(index as u128, false);
    let suffix = &decimal[at..];
    proof_frame(name, t, REPLAY_LABEL, suffix, &[])?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(digits(suffix@,index as int));
        assert(row_text(t@,9,seq![suffix@],seq![],name@));
    }
    Ok(())
}

#[derive(Debug)]
pub(crate) enum UnitError {
    Pair(PairError),
    Invalid(usize, ValidationError),
    Row(usize, RowError),
    Block(usize, BlockError),
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::opaque]
    pub open spec fn definitions(t: Templates, fs: &[BackendFunction], end: int,
        used: int, genesis: Seq<u8>, tactic: Seq<u8>, target: Seq<u8>, script: Seq<u8>) -> bool
        decreases end
    {
        if end <= 0 {
            end == 0 && used == 0 && target == genesis &&
                row_text(t,7,seq![genesis,tactic],seq![],script)
        } else {
            exists|cs: Seq<Cell>, a: Seq<u8>, b: Seq<u8>| {
                &&& 2 <= cs.len() <= used
                &&& #[trigger] pairs(t,cs,vstd::utf8::encode_utf8(fs[end-1].source.name@),cs.len() as int,a,target,b,script)
                &&& definitions(t,fs,end-1,used-cs.len(),genesis,tactic,a,b)
            }
        }
    }

    #[verifier::opaque]
    pub open spec fn complete_proofs(t: Templates, fs: &[BackendFunction], genesis: Seq<u8>,
        tactic: Seq<u8>, target: Seq<u8>, script: Seq<u8>) -> bool {
        exists|body: Seq<u8>, used:int| {
            &&& 0 <= used <= 4072
            &&& #[trigger] definitions(t,fs,fs.len() as int,used,genesis,tactic,target,body)
            &&& row_text(t,8,seq![],body,script)
        }
    }
}

// Action 4 visits each definition in the same order as the Rust writer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Ok(pair) => complete_proofs(t@,fs,genesis@,tactic@,pair.0@,pair.1@),
        Err(UnitError::Pair(_)) => true,
        Err(UnitError::Invalid(j,_)) => j < fs.len(),
        Err(UnitError::Row(j,_)) => j < fs.len(),
        Err(UnitError::Block(j,_)) => j < fs.len(),
    },
))]
pub(crate) fn write_proofs(t: &ProofTemplates, genesis: &[u8], tactic: &[u8],
    fs: &[BackendFunction<'_>]) -> Result<(Vec<u8>,Vec<u8>),UnitError>
{
    let mut block = match proof_block(t, genesis, tactic) {
        Ok(b) => b,
        Err(e) => return Err(UnitError::Pair(e)),
    };
    let mut cells = Vec::new();
    let mut temps = Vec::new();
    let plan = generated_program::omega_definitions([3]).1;
    let mut rows = visits(&plan, true, fs.len());
    #[cfg(verus_keep_ghost)]
    proof! { reveal(definitions); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(rows.valid() && rows.file && rows.count == fs.len()
                && rows.plan@ == seq![4u64]),
            block.used <= 4072,
            verus_proof_expr!(definitions(t@,fs,if rows.pos == 0 { rows.item as int }
                else { fs.len() as int },block.used as int,genesis@,tactic@,block.target@,block.script@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((plan.len() - rows.pos, rows.count - rows.item,));
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Visits> = verus_exec_expr!(Ghost(rows));
        let Some((_, i)) = rows.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if prior@.pos == 0 { assert(prior@.width(0) == 0); }
                assert(definitions(t@,fs,fs.len() as int,block.used as int,
                    genesis@,tactic@,block.target@,block.script@));
            }
            #[cfg(verus_keep_ghost)]
            let before: Ghost<ProofBlock> = verus_exec_expr!(Ghost(block));
            return match block.finish(t) {
                Ok(pair) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(definitions(t@,fs,fs.len() as int,before@.used as int,
                            genesis@,tactic@,pair.0@,before@.script@));
                        assert(row_text(t@,8,seq![],before@.script@,pair.1@));
                        reveal(complete_proofs);
                        assert(complete_proofs(t@,fs,genesis@,tactic@,pair.0@,pair.1@));
                    }
                    Ok(pair)
                }
                Err(e) => Err(UnitError::Pair(e)),
            };
        };
        let f = &fs[i];
        let program = match f.trace() {
            Ok(p) => p,
            Err(e) => return Err(UnitError::Invalid(i,e)),
        };
        cells.clear();
        temps.clear();
        if let Err(e) = program.collect(f.witness, &mut temps, &mut cells) {
            return Err(UnitError::Row(i,e));
        }
        #[cfg(verus_keep_ghost)]
        let old_block: Ghost<ProofBlock> = verus_exec_expr!(Ghost(block));
        if let Err(e) = block.witness(t, f.source.name.as_str().as_bytes(), &cells) {
            return Err(UnitError::Block(i,e));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(definitions(t@,fs,i as int,old_block@.used as int,genesis@,tactic@,
                old_block@.target@,old_block@.script@));
            reveal(definitions);
            assert(pairs(t@,cells@,vstd::utf8::encode_utf8(fs[i as int].source.name@),cells.len() as int,
                old_block@.target@,block.target@,old_block@.script@,block.script@));
            assert(definitions(t@,fs,i+1,block.used as int,genesis@,tactic@,
                block.target@,block.script@));
        }
    }
}

#[derive(Debug)]
pub enum ReplayError {
    Pair(PairError),
    Row(Vec<u8>, RowError),
    Block(Vec<u8>, BlockError),
}

#[cfg(verus_keep_ghost)]
verus! {
    // Fold the paired row proofs into one consecutive interval. If a
    // split carried a row over, the first pair must use those very cells.
    #[verifier::opaque]
    pub open spec fn packed(t: Templates, first: int, end: int, pending: Seq<Cell>,
                            used: int, a: Seq<u8>, b: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool
        decreases end - first
    {
        if end <= first {
            first == end && used == 0 && a == b && p == q
        } else {
            exists|cs: Seq<Cell>, name: Seq<u8>, m: Seq<u8>, s: Seq<u8>| {
                &&& 2 <= cs.len() <= used
                &&& end == first + 1 && pending.len() > 0 ==> cs == pending
                &&& replay_label(t,end - 1,name)
                &&& #[trigger] pairs(t,cs,name,cs.len() as int,m,b,s,q)
                &&& packed(t,first,end - 1,pending,used - cs.len(),a,m,p,s)
            }
        }
    }

    #[verifier::opaque]
    pub open spec fn closed_part(t: Templates, genesis: Seq<u8>, tactic: Seq<u8>,
                                 first: int, end: int, prior: Seq<Cell>, waiting: int,
                                 target: Seq<u8>, script: Seq<u8>) -> bool {
        exists|open: Seq<u8>, body: Seq<u8>, used: int| {
            &&& 2 <= used <= 4072
            &&& waiting > 0 ==> used + waiting > 4072
            &&& row_text(t,7,seq![genesis,tactic],seq![],open)
            &&& #[trigger] packed(t,first,end,prior,used,genesis,target,open,body)
            &&& row_text(t,8,seq![],body,script)
        }
    }

    proof fn pack_one(t: Templates, first: int, i: int, pending: Seq<Cell>, used: int,
                      a: Seq<u8>, m: Seq<u8>, b: Seq<u8>, p: Seq<u8>, s: Seq<u8>, q: Seq<u8>,
                      cs: Seq<Cell>, name: Seq<u8>)
        requires first <= i, used >= 0, cs.len() >= 2,
            i == first && pending.len() > 0 ==> cs == pending,
            packed(t,first,i,pending,used,a,m,p,s), replay_label(t,i,name),
            pairs(t,cs,name,cs.len() as int,m,b,s,q),
        ensures packed(t,first,i+1,pending,used+cs.len(),a,b,p,q),
    {
        reveal_with_fuel(packed,2);
        assert(exists|x: Seq<Cell>, y: Seq<u8>, u: Seq<u8>, v: Seq<u8>| {
            &&& 2 <= x.len() <= used + cs.len()
            &&& i == first && pending.len() > 0 ==> x == pending
            &&& replay_label(t,i,y)
            &&& #[trigger] pairs(t,x,y,x.len() as int,u,b,v,q)
            &&& packed(t,first,i,pending,used+cs.len()-x.len(),a,u,p,v)
        });
    }
}

// The caller validates and consumes one completed part before requesting
// another. A pending row has already passed all its comparisons.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires program.ready(), *old(next) < rows.len(), start + rows.len() <= usize::MAX,
        old(pending).len() == 0 || 2 <= old(pending).len() <= 4072,
    ensures r.is_ok() ==> *old(next) < *final(next) <= rows.len(),
        r.is_ok() ==> (*final(next) == rows.len()) == (final(pending).len() == 0),
        r.is_ok() && *final(next) < rows.len() ==> 2 <= final(pending).len() <= 4072,
        r.is_ok() ==> closed_part(t@,genesis@,tactic@,start + *old(next),start + *final(next),
                         old(pending)@,final(pending).len() as int,r.unwrap().0@,r.unwrap().1@),
))]
pub fn replay_part(t: &ProofTemplates, genesis: &[u8], tactic: &[u8], program: &TraceProgram<'_>,
                   start: usize, rows: &[Vec<u64>], next: &mut usize, pending: &mut Vec<Cell>)
    -> Result<(Vec<u8>,Vec<u8>), ReplayError>
{
    let mut block = match proof_block(t, genesis, tactic) {
        Ok(b) => b,
        Err(e) => return Err(ReplayError::Pair(e)),
    };
    let mut temps = Vec::new();
    let mut name = Vec::new();
    #[cfg(verus_keep_ghost)]
    let opening: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(block.script@));
    #[cfg(verus_keep_ghost)]
    proof! { reveal(packed); }
    let mut full = false;
    while *next < rows.len() && !full {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(program.ready()),
            verus_proof_expr!(*old(next) <= *next <= rows.len() && *old(next) < rows.len()),
            verus_proof_expr!(start + rows.len() <= usize::MAX),
            verus_proof_expr!(if *next == *old(next) {
                block.used == 0 && pending@ == old(pending)@
                    && (pending.len() == 0 || 2 <= pending.len() <= 4072)
            } else { 2 <= block.used <= 4072 && (full || pending.len() == 0) }),
            verus_proof_expr!(full ==> *old(next) < *next < rows.len()
                && 2 <= pending.len() <= 4072 && block.used + pending.len() > 4072),
            verus_proof_expr!(row_text(t@,7,seq![genesis@,tactic@],seq![],opening@)),
            verus_proof_expr!(packed(t@,start + *old(next),start + *next,old(pending)@,
                block.used as int,genesis@,block.target@,opening@,block.script@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((rows.len() - *next, !full as u64));
        if let Err(e) = replay_name(t, start + *next, &mut name) {
            return Err(ReplayError::Pair(e));
        }
        if pending.is_empty() {
            temps.clear();
            if let Err(e) = program.collect(&rows[*next], &mut temps, pending) {
                return Err(ReplayError::Row(name, e));
            }
        }
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(usize, Seq<u8>, Seq<u8>)> =
            verus_exec_expr!(Ghost((block.used, block.target@, block.script@)));
        match block.append(t, &name, pending, true) {
            Err(e) => return Err(ReplayError::Block(name, e)),
            Ok(false) => { full = true; continue; },
            Ok(true) => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            pack_one(t@,start + *old(next),start + *next,old(pending)@,prev@.0 as int,
                genesis@,prev@.1,block.target@,opening@,prev@.2,block.script@,pending@,name@);
        }
        pending.clear();
        *next += 1;
    }
    #[cfg(verus_keep_ghost)]
    let body: Ghost<(usize, Seq<u8>)> = verus_exec_expr!(Ghost((block.used, block.script@)));
    match block.finish(t) {
        Err(e) => Err(ReplayError::Pair(e)),
        Ok(files) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(closed_part);
                assert(packed(t@,start + *old(next),start + *next,old(pending)@,
                    body@.0 as int,genesis@,files.0@,opening@,body@.1));
                assert(closed_part(t@,genesis@,tactic@,start + *old(next),start + *next,
                    old(pending)@,pending.len() as int,files.0@,files.1@));
            }
            Ok(files)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Binary(Op, Atom, Atom),
    // low word and outgoing carry/borrow of the same exact operation
    Limb {
        op: Op,
        x: Atom,
        y: Atom,
        carry: Atom,
        high: bool,
    },
    Select {
        left: Atom,
        right: Atom,
        yes: Atom,
        no: Atom,
    },
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match a {
        Atom::Param(i) => r.0 == 0 && r.1 == i,
        Atom::Const(n) => r.0 == 1 && r.1 == n,
        Atom::Temp(i) => r.0 == 2 && r.1 == i,
    },
))]
pub fn key(a: Atom) -> (u64, u64) {
    match a {
        Atom::Param(i) => (0, i as u64),
        Atom::Const(n) => (1, n),
        Atom::Temp(i) => (2, i as u64),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_atom(a: Atom, size: usize) -> bool {
        match a { Atom::Param(i) => i < size, _ => false }
    }
}

#[derive(Clone, Copy)]
pub enum OrderSource {
    Node(usize, Node),
    Check((Atom, Atom), bool),
    Premise((Atom, Atom)),
    Guard((Atom, Atom)),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn order_goal(source: OrderSource, size: usize, prefix: usize,
                                paired: bool, looped: bool) -> Option<Edge> {
        if looped { None } else {
            let pair = match source {
                OrderSource::Node(i, Node::Binary(Op::Sub, x, y)) if i >= prefix => Some((y,x)),
                OrderSource::Check(bound, true) | OrderSource::Premise(bound) => Some(bound),
                OrderSource::Guard(bound) if paired => Some(bound),
                _ => None,
            };
            match pair {
                Some((x,y)) if input_atom(x,size) && input_atom(y,size) => Some((x,y)),
                _ => None,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == order_goal(source,size,prefix,paired,looped),
))]
pub fn order_pair(source: OrderSource, size: usize, prefix: usize, paired: bool, looped: bool)
    -> Option<(Atom, Atom)>
{
    let (tag, at, a, b) = match source {
        OrderSource::Node(i, n) => {
            let (tag, a, b, _, _) = n.ordered();
            (tag, i, a, b)
        }
        OrderSource::Check((a,b), call) => (if call { 7 } else { 8 }, 0, a, b),
        OrderSource::Premise((a,b)) => (9, 0, a, b),
        OrderSource::Guard((a,b)) => (10, 0, a, b),
    };
    let (x, y) = (key(a), key(b));
    match generated_word::omega_order_pair([
        tag, at as u64, prefix as u64, paired as u64, looped as u64,
        x.0, x.1, y.0, y.1, size as u64,
    ]).1[0] {
        1 => Some((a,b)),
        2 => Some((b,a)),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (size >= 3 && !looped && low != high
        && input_atom(low,size) && input_atom(high,size)),
        r.is_some() ==> low == Atom::Param(r.unwrap().0) && high == Atom::Param(r.unwrap().1),
))]
fn path_start(low: Atom, high: Atom, size: usize, looped: bool) -> Option<(usize,usize)> {
    let (x,y) = (key(low), key(high));
    if generated_validation::omega_path_start([x.0,x.1,y.0,y.1,size as u64,looped as u64]).1[0] == 0 {
        None
    } else {
        Some((x.1 as usize,y.1 as usize))
    }
}

// A certificate for a direct comparison always takes precedence over a chain.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (edge == (Atom::Param(lo),Atom::Param(hi))),
        r.1 == match edge {
            (Atom::Param(i),Atom::Const(n)) if i == lo && n < top => n,
            _ => top,
        },
        r.2 == match edge {
            (Atom::Const(n),Atom::Param(i)) if i == hi && n > bottom => n,
            _ => bottom,
        },
))]
fn path_edge(lo: usize, hi: usize, edge: (Atom,Atom), top: u64, bottom: u64) -> (bool,u64,u64) {
    let (a,b) = (key(edge.0),key(edge.1));
    let [direct,upper,lower] = generated_validation::omega_path_edge([
        lo as u64,hi as u64,a.0,a.1,b.0,b.1,top,bottom,
    ]).1;
    (direct == 1,upper,lower)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> size >= 3 && !looped && low != high && input_atom(low,size) && input_atom(high,size)
        && !premises@.contains((low,high)) && !active@.contains((low,high)),
))]
pub(crate) fn needs_path(low: Atom, high: Atom, size: usize, looped: bool,
    premises: &[(Atom,Atom)], active: &[(Atom,Atom)]) -> bool
{
    let Some((lo,hi)) = path_start(low,high,size,looped) else { return false; };
    let (mut top,mut bottom) = (u64::MAX,0u64);
    let mut part = 0usize;
    while part < 2 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            part <= 2, size >= 3, !looped,
            verus_proof_expr!(low == Atom::Param(lo) && high == Atom::Param(hi) && low != high),
            verus_proof_expr!(lo < size && hi < size),
            verus_proof_expr!(part >= 1 ==> !premises@.contains((low,high))),
            verus_proof_expr!(part >= 2 ==> !active@.contains((low,high))),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-part);
        let list = if part == 0 { premises } else { active };
        let mut i = 0usize;
        while i < list.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= list.len(),
                verus_proof_expr!(low == Atom::Param(lo) && high == Atom::Param(hi)),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] list[k] != (low,high)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(list.len()-i);
            let (direct,upper,lower) = path_edge(lo,hi,list[i],top,bottom);
            if direct || upper <= lower { return false; }
            top = upper;
            bottom = lower;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(!list@.contains((low,high))); }
        part += 1;
    }
    true
}

type Edge = (Atom,Atom);

pub struct OrderRow {
    out: Vec<usize>,
    seen: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn supplied(p: Seq<Edge>, g: Seq<Edge>, x: usize, y: usize) -> bool {
        let edge = (Atom::Param(x),Atom::Param(y));
        p.contains(edge) || g.contains(edge)
    }

    pub closed spec fn order_indexed(rows: Seq<OrderRow>, p: Seq<Edge>, g: Seq<Edge>) -> bool {
        forall|i:int,j:int| #![trigger rows[i].out@[j]] 0 <= i < rows.len() && 0 <= j < rows[i].out.len() ==> {
            let y = rows[i].out@[j];
            &&& y < rows.len()
            &&& supplied(p,g,i as usize,y)
        }
    }

    pub closed spec fn order_rooted(q: Seq<(usize,usize)>, n: usize, start: usize, p: Seq<Edge>, g: Seq<Edge>) -> bool {
        &&& q.len() > 0 && q[0] == (start,0usize)
        &&& forall|i:int| #![trigger q[i]] 0 <= i < q.len() ==> {
            let t = q[i];
            &&& t.0 < n
            &&& i > 0 ==> t.1 < i && supplied(p,g,q[t.1 as int].0,t.0)
        }
    }

    pub open spec fn path_steps(path: Seq<Atom>, p: Seq<Edge>, g: Seq<Edge>) -> bool {
        forall|i:int| 0 <= i && i+1 < path.len() ==>
            p.contains((#[trigger] path[i],path[i+1])) || g.contains((path[i],path[i+1]))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos < end,
    ensures r.0 == (if back { parent < pos } else { pos+1 < end }),
        r.1 == if back { parent as int } else { pos+1 },
))]
fn path_cursor(back: bool, pos: usize, end: usize, parent: usize) -> (bool,usize) {
    let [more,next] = generated_validation::omega_path_cursor([
        back as u64,pos as u64,end as u64,parent as u64,
    ]).1;
    (more == 1,next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == n && order_indexed(r@,p@,g@),
))]
fn order_index(n: usize, p: &[Edge], g: &[Edge]) -> Vec<OrderRow> {
    let mut rows: Vec<OrderRow> = Vec::with_capacity(n);
    while rows.len() < n {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            rows.len() <= n,
            verus_proof_expr!(forall|i:int| 0 <= i < rows.len() ==> #[trigger] rows@[i].out.len() == 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(n-rows.len());
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<OrderRow>> = verus_exec_expr!(Ghost(rows@));
        rows.push(OrderRow { out: Vec::new(), seen: false });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < rows.len() implies #[trigger] rows@[i].out.len() == 0 by {
                if i < prior@.len() {
                    assert(rows@[i] == prior@[i]);
                    assert(prior@[i].out.len() == 0);
                } else {
                    assert(i == rows.len()-1);
                }
            }
        }
    }
    let mut part = 0usize;
    while part < 2 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            part <= 2, rows.len() == n, verus_proof_expr!(order_indexed(rows@,p@,g@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-part);
        let list = if part == 0 { p } else { g };
        let mut k = 0usize;
        while k < list.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                k <= list.len(), rows.len() == n,
                verus_proof_expr!(list@ == p@ || list@ == g@),
                verus_proof_expr!(order_indexed(rows@,p@,g@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(list.len()-k);
            let pair = list[k];
            let source = if part == 0 { OrderSource::Premise(pair) } else { OrderSource::Guard(pair) };
            if let Some((Atom::Param(x),Atom::Param(y))) = order_pair(source,n,0,true,false) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(list@.contains(pair)); assert(supplied(p@,g@,x,y)); }
                rows[x].out.push(y);
            }
            k += 1;
        }
        part += 1;
    }
    rows
}

#[cfg(verus_keep_ghost)]
verus! {
    // Reveal the parent invariant only for the one edge being followed.
    #[verifier::opaque]
    pub closed spec fn retrace_queue(q: Seq<(usize,usize)>, n: usize, start: usize, p: Seq<Edge>, g: Seq<Edge>) -> bool {
        order_rooted(q,n,start,p,g)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires order_rooted(q@,size,start,premises@,guards@), at < q.len(), supplied(premises@,guards@,q[at as int].0,goal),
    ensures r.len() >= 2, r[0] == Atom::Param(start), r@.last() == Atom::Param(goal),
        path_steps(r@,premises@,guards@),
))]
fn order_retrace(q: &[(usize,usize)], at: usize, goal: usize,
    size: usize, start: usize, premises: &[Edge], guards: &[Edge]) -> Vec<Atom>
{
    let _ = (size,start,premises,guards);
    #[cfg(verus_keep_ghost)]
    proof! { reveal(retrace_queue); }
    let mut rev = Vec::new();
    rev.push(Atom::Param(goal));
    let mut pos = at;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(retrace_queue(q@,size,start,premises@,guards@)), pos < q.len(), rev.len() > 0,
            verus_proof_expr!(rev@[0] == Atom::Param(goal)),
            verus_proof_expr!(premises@.contains((Atom::Param(q[pos as int].0),rev@.last()))
                || guards@.contains((Atom::Param(q[pos as int].0),rev@.last()))),
            verus_proof_expr!(forall|i:int| 0 <= i && i+1 < rev.len() ==>
                premises@.contains((rev@[i+1],#[trigger] rev@[i])) || guards@.contains((rev@[i+1],rev@[i]))),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(pos);
        let (x,parent) = q[pos];
        rev.push(Atom::Param(x));
        let (more,next) = path_cursor(true,pos,q.len(),parent);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(q@[pos as int] == (x,parent));
            if pos > 0 {
                assert(parent < pos && supplied(premises@,guards@,q@[parent as int].0,x))
                    by { reveal(retrace_queue); }
            } else {
                assert(x == start) by { reveal(retrace_queue); }
            }
        }
        if !more { return order_forward(&rev,premises,guards); }
        pos = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires rev.len() >= 2, forall|i:int| 0 <= i && i+1 < rev.len() ==>
        premises@.contains((rev@[i+1],#[trigger] rev@[i])) || guards@.contains((rev@[i+1],rev@[i])),
    ensures r.len() == rev.len(), r[0] == rev@.last(), r@.last() == rev[0],
        path_steps(r@,premises@,guards@),
))]
fn order_forward(rev: &[Atom], premises: &[Edge], guards: &[Edge]) -> Vec<Atom> {
    let _ = (premises,guards);
    let mut result = Vec::with_capacity(rev.len());
    let mut i = rev.len();
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= rev.len(), verus_proof_expr!(result.len() + i == rev.len()),
            verus_proof_expr!(forall|k:int| 0 <= k < result.len() ==>
                #[trigger] result@[k] == rev@[rev.len()-1-k]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(i);
        i -= 1;
        result.push(rev[i]);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k:int| 0 <= k && k+1 < result.len() implies
            premises@.contains((#[trigger] result@[k],result@[k+1]))
            || guards@.contains((result@[k],result@[k+1])) by {
            assert(result@[k+1] == rev@[rev.len()-2-k]);
        }
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> {
        let path = r.unwrap()@;
        &&& path.len() >= 2 && path[0] == low && path.last() == high
        &&& path_steps(path,premises@,guards@)
    },
))]
pub(crate) fn order_path(low: Atom, high: Atom, size: usize, looped: bool, premises: &[Edge], guards: &[Edge])
    -> Option<Vec<Atom>>
{
    if !needs_path(low,high,size,looped,premises,guards) { return None; }
    let (Atom::Param(start), Atom::Param(goal)) = (low,high) else { return None; };
    let mut rows = order_index(size,premises,guards);
    let mut q = Vec::new();
    q.push((start,0usize));
    rows[start].seen = true;
    let mut at = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at < q.len(), at < size, rows.len() == size,
            verus_proof_expr!(low == Atom::Param(start) && high == Atom::Param(goal)),
            verus_proof_expr!(order_indexed(rows@,premises@,guards@) && order_rooted(q@,size,start,premises@,guards@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(size-at);
        let here = q[at].0;
        let mut k = 0usize;
        while k < rows[here].out.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                at < q.len(), here < size, rows.len() == size, verus_proof_expr!(k <= rows@[here as int].out.len()),
                verus_proof_expr!(q@[at as int].0 == here),
                verus_proof_expr!(low == Atom::Param(start) && high == Atom::Param(goal)),
                verus_proof_expr!(order_indexed(rows@,premises@,guards@) && order_rooted(q@,size,start,premises@,guards@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(verus_proof_expr!(rows@[here as int].out.len()-k));
            let y = rows[here].out[k];
            let from = Atom::Param(here);
            match order_link(from,high,(from,Atom::Param(y)),rows[y].seen) {
                1 => {
                    #[cfg(verus_keep_ghost)]
                    let before: Ghost<Seq<OrderRow>> = verus_exec_expr!(Ghost(rows@));
                    #[cfg(verus_keep_ghost)]
                    let pending: Ghost<Seq<(usize,usize)>> = verus_exec_expr!(Ghost(q@));
                    rows[y].seen = true;
                    q.push((y,at));
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|i:int,j:int| #![trigger rows@[i].out@[j]]
                            0 <= i < rows.len() && 0 <= j < rows@[i].out.len() implies
                            rows@[i].out@[j] < rows.len() &&
                            supplied(premises@,guards@,i as usize,rows@[i].out@[j]) by {
                            assert(rows@[i].out@ == before@[i].out@);
                            assert(rows@[i].out@[j] == before@[i].out@[j]);
                        }
                        assert(order_indexed(rows@,premises@,guards@));
                        assert(supplied(premises@,guards@,here,y));
                        assert forall|i:int| 0 < i < q.len() implies
                            #[trigger] q@[i].0 < size && q@[i].1 < i &&
                            supplied(premises@,guards@,q@[q@[i].1 as int].0,q@[i].0) by {
                            if i < pending@.len() {
                                assert(q@[i] == pending@[i]);
                                assert(q@[q@[i].1 as int] == pending@[pending@[i].1 as int]);
                            } else {
                                assert(q@[i] == (y,at));
                            }
                        }
                        assert(order_rooted(q@,size,start,premises@,guards@));
                    }
                }
                2 => return Some(order_retrace(&q,at,goal,size,start,premises,guards)),
                _ => {}
            }
            k += 1;
        }
        let (more,next) = path_cursor(false,at,q.len(),0);
        if !more || next >= size { return None; }
        at = next;
    }
}

// A successful step extends any established lower bound on the cursor.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= 2,
        (r != 0) == (!seen && here == edge.0),
        r != 0 ==> (r == 2) == (edge.1 == goal),
        r != 0 ==> forall|read: spec_fn(Atom) -> u64, first: Atom|
            #[trigger] read(first) <= read(here) && read(edge.0) <= read(edge.1) ==>
            read(first) <= read(edge.1),
))]
pub fn order_link(here: Atom, goal: Atom, edge: (Atom, Atom), seen: bool) -> u64 {
    let (x, y, a, b) = (key(here), key(goal), key(edge.0), key(edge.1));
    generated_word::omega_order_link([
        x.0, x.1, y.0, y.1, a.0, a.1, b.0, b.1, seen as u64,
    ]).1[0]
}

// A borrowed unit requires strict separation. Equal atom payloads
// count as a direct comparison only when their kinds also match.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (carry <= 1 && (small.1 + carry <= large.1 ||
            (carry == 0 && (small.0 == large.0 || premise || guard)))),
        r ==> forall|read: spec_fn(Atom) -> u64|
            #[trigger] read(small.0) <= small.1 && read(large.0) >= large.1 &&
            ((premise || guard) ==> read(small.0) <= read(large.0)) ==>
            read(small.0) + carry <= read(large.0),
))]
pub fn covered(
    small: (Atom, u64), large: (Atom, u64), premise: bool, guard: bool, carry: u64,
) -> bool {
    let (a, b) = (key(small.0), key(large.0));
    generated_word::omega_covered([
        a.0, a.1, b.0, b.1, premise as u64, guard as u64, small.1, large.1, carry,
    ]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn word_output(op: Op, limb: Option<bool>, x: u64, y: u64, c: u64) -> int {
        let raw = if op == Op::Add { x + y + c } else { x - y - c };
        if limb == Some(true) { (raw < 0 || raw > u64::MAX) as int }
        else if raw < 0 { raw + 18446744073709551616int }
        else if raw > u64::MAX { raw - 18446744073709551616int }
        else { raw }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: u64,
    pub hi: u64,
}

// None denotes an exact single word. A limb returns either its low
// word or its outgoing bit, even when the full result does not fit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires limb.is_none() ==> carry == 0,
    ensures
        (r.0 == 3) == (carry > 1),
        (r.0 == 1) == (limb.is_none() && op == Op::Add && a.hi + b.hi > u64::MAX),
        (r.0 == 2) == (limb.is_none() && op == Op::Sub && !ordered),
        r.0 <= 3,
        r.0 == 0 && limb.is_some() ==> {
            let flag = if op == Op::Add { a.hi + b.hi + carry > u64::MAX } else { !ordered };
            r.1.lo == 0 &&
            r.1.hi == if limb == Some(true) { flag as int } else if flag { u64::MAX as int }
                else if op == Op::Add { a.hi + b.hi + carry } else { a.hi as int }
        },
        r.0 == 0 && limb.is_none() && a.lo <= a.hi && b.lo <= b.hi ==> {
            if op == Op::Add {
                r.1.lo == a.lo + b.lo && r.1.hi == a.hi + b.hi
            } else {
                r.1.lo == if a.lo >= b.hi { a.lo - b.hi } else { 0int } &&
                r.1.hi == if a.hi >= b.lo { a.hi - b.lo } else { 0int }
            }
        },
        r.0 == 0 ==> forall|x:u64,y:u64,c:u64|
            a.lo <= x <= a.hi && b.lo <= y <= b.hi && c <= carry &&
            (op == Op::Sub && ordered ==> x >= y + c) ==>
            r.1.lo <= #[trigger] word_output(op, limb, x, y, c) <= r.1.hi,
))]
pub fn arithmetic_bound(
    op: Op, limb: Option<bool>, a: Interval, b: Interval, carry: u64, ordered: bool,
) -> (u64, Interval) {
    let sub = match op { Op::Add => 0, Op::Sub => 1 };
    let form = match limb { None => 0, Some(false) => 1, Some(true) => 2 };
    let sum = a.hi as u128 + b.hi as u128 + carry as u128;
    let (_, [error, lo, hi]) = generated_word::omega_arithmetic_bound([
        sub, form, a.hi, carry, ordered as u64, sum as u64, (sum / 18446744073709551616u128) as u64,
        a.lo.saturating_add(b.lo), a.lo.saturating_sub(b.hi), a.hi.saturating_sub(b.lo),
    ]);
    (error, Interval { lo, hi })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if size > 4096 { Err(ValidationError::Size) }
        else if got != inputs { Err(ValidationError::Witness) } else { Ok(()) },
))]
fn admission(size: usize, got: usize, inputs: usize) -> Result<(), ValidationError> {
    match generated_validation::omega_admission([size as u64, got as u64, inputs as u64]).1[0] {
        0 => Ok(()),
        1 => Err(ValidationError::Size),
        _ => Err(ValidationError::Witness),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match countdown {
        Some(c) => high <= c.invariant && high <= 1024 && 0 < c.step
            && c.step <= c.guard && c.guard <= c.exit,
        None => true,
    },
))]
fn loop_check(countdown: Option<Countdown>, high: u64) -> bool {
    let params = match countdown {
        None => [0,0,0,0],
        Some(c) => [c.invariant,c.guard,c.step,c.exit],
    };
    generated_validation::omega_loop_check([countdown.is_some() as u64,
        high, params[0], params[1], params[2], params[3]]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if a == b { Ok(None) } else if failed { Err(()) }
        else if a == Atom::Const(0) { Ok(Some(b)) }
        else if b == Atom::Const(0) { Ok(Some(a)) } else { Err(()) },
))]
pub(crate) fn equality(a: Atom, b: Atom, failed: bool) -> Result<Option<Atom>,()> {
    let (x,y) = (key(a),key(b));
    match generated_validation::omega_equality([failed as u64,x.0,x.1,y.0,y.1]).1[0] {
        1 => Ok(None),
        2 => Ok(Some(a)),
        3 => Ok(Some(b)),
        _ => Err(()),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // The ordinary body model excludes limbs. For zero reasoning the
    // only additional fact needed is the matching-subtraction case.
    pub open spec fn zero_row(ns: Seq<Node>, i: usize, read: spec_fn(Atom) -> u64) -> bool {
        match ns[i as int] {
            Node::Binary(Op::Sub,x,y) => read(x) == read(y) ==> read(Atom::Temp(i)) == 0,
            Node::Limb { op: Op::Sub,x,y,carry,.. } => read(x) == read(y) && read(carry) == 0 ==>
                read(Atom::Temp(i)) == 0,
            _ => true,
        }
    }

    pub open spec fn zero_model(ns: Seq<Node>, roots: Seq<Atom>, read: spec_fn(Atom) -> u64) -> bool {
        &&& read(Atom::Const(0)) == 0
        &&& represents(roots,read)
        &&& forall|i:usize| i < ns.len() ==> #[trigger] zero_row(ns,i,read)
    }
}

// None requests the lazy representative table. Every successful link
// decreases the exclusive upper bound, including across multiword borrows.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures roots.len() != 0 ==> r.is_some(),
        r == Some(true) ==> forall|read:spec_fn(Atom) -> u64|
            #[trigger] zero_model(nodes@,roots@,read) ==> read(start) == 0,
))]
pub(crate) fn zero_chain(nodes: &[Node], start: Atom, roots: &[Atom]) -> Option<bool> {
    let mut a = start;
    let mut end = nodes.len();
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            end <= nodes.len(),
            verus_proof_expr!(forall|read:spec_fn(Atom) -> u64|
                read(a) == 0 && read(start) != 0 ==> !#[trigger] zero_model(nodes@,roots@,read)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(end);
        let (tag,p) = key(a);
        match generated_validation::omega_zero_link([tag,p,end as u64]).1[0] {
            0 => return Some(false),
            1 => return Some(true),
            _ => {}
        }
        let i = p as usize;
        let n = nodes[i];
        if let Some(source) = n.zero_source() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| #[trigger] zero_model(nodes@,roots@,read)
                    && read(source) == 0 implies read(a) == 0 by {
                    assert(zero_row(nodes@,i,read));
                    match n { Node::Binary(..) => {}, Node::Limb { .. } => {}, _ => {} }
                }
            }
            a = source;
        } else {
            if roots.is_empty() { return None; }
            let source = word_root(a,roots);
            if source == a {
                let Node::Binary(Op::Sub,x,y) = n else { return Some(false) };
                let difference = Node::Binary(Op::Sub,word_root(x,roots),word_root(y,roots));
                if difference.zero_source().is_none() { return Some(false); }
                #[cfg(verus_keep_ghost)]
                proof! { assert(root_of(x,roots@) == root_of(y,roots@)); }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read:spec_fn(Atom) -> u64| #[trigger] zero_model(nodes@,roots@,read)
                        implies read(start) == 0 by {
                        root_value(x,roots@,read);
                        root_value(y,roots@,read);
                        assert(read(x) == read(y));
                        assert(zero_row(nodes@,i,read));
                        assert(read(Atom::Temp(i)) == 0);
                    }
                }
                return Some(true);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| #[trigger] zero_model(nodes@,roots@,read)
                    implies read(source) == read(a) by { root_value(a,roots@,read); }
            }
            a = source;
        }
        end = i;
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Inspection {
    pub words: [Atom;4],
    pub used: usize,
    pub op: Option<Op>,
    pub limb: Option<bool>,
    pub query: u64,
    pub probe: u64,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.used <= 4, r.query <= 3,
        r.op.is_some() && r.limb.is_none() ==> r.used == 2,
        r == match n {
            Node::Binary(op,x,y) => Inspection {
                words: [x,y,Atom::Param(0),Atom::Param(0)], used: 2, op: Some(op), limb: None,
                query: if op == Op::Sub { 1u64 } else { 0u64 },
                probe: if op == Op::Sub { 2u64 } else { 0u64 },
            },
            Node::Limb {op,x,y,carry,high} => Inspection {
                words: [x,y,carry,Atom::Param(0)], used: 3, op: Some(op), limb: Some(high),
                query: if op == Op::Add { 0u64 } else if high { 3u64 } else { 2u64 },
                probe: if op == Op::Sub { 1u64 } else { 0u64 },
            },
            Node::Select {left,right,yes,no} => Inspection {
                words: [left,right,yes,no], used: 4, op: None, limb: None, query: 0, probe: 0,
            },
        },
))]
pub(crate) fn inspect(n: Node) -> Inspection {
    let (tag,x,y,c,d) = n.ordered();
    let [family,sub,high,_,count] = generated_ssa::omega_parts([tag]).1;
    let [query,probe] = generated_validation::omega_inspection([tag]).1;
    let op = if family == 2 { None } else if sub == 1 { Some(Op::Sub) } else { Some(Op::Add) };
    let limb = if family == 1 { Some(high == 1) } else { None };
    Inspection { words: [x,y,c,d], used: count as usize, op, limb, query, probe }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if call { 4u64 } else { 3u64 },
))]
pub(crate) fn local_query(call: bool) -> u64 {
    generated_validation::omega_local_query([call as u64]).1[0]
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Evidence { Absent, Direct, Path, Borrow }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires query <= 4,
    ensures (r == Evidence::Direct) == (query != 0 && direct),
        (r == Evidence::Path) == (!direct && (query == 1 || query == 4)),
        (r == Evidence::Borrow) == (!direct && query == 2),
        (r == Evidence::Absent) == (query == 0 || query == 3 && !direct),
))]
pub(crate) fn evidence(query: u64, direct: bool) -> Evidence {
    match generated_validation::omega_evidence([query,direct as u64]).1[0] {
        1 => Evidence::Direct,
        2 => Evidence::Path,
        3 => Evidence::Borrow,
        _ => Evidence::Absent,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ValidationPass {
    Skip, Equalities(bool), Nodes(bool), Guard, Checks,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match code {
        1 => ValidationPass::Equalities(false),
        2 => ValidationPass::Equalities(true),
        3 => ValidationPass::Nodes(false),
        4 => ValidationPass::Guard,
        5 => ValidationPass::Nodes(true),
        6 => ValidationPass::Checks,
        _ => ValidationPass::Skip,
    },
))]
fn validation_pass(code: u64) -> ValidationPass {
    use ValidationPass::*;
    match code {
        1 => Equalities(false),
        2 => Equalities(true),
        3 => Nodes(false),
        4 => Guard,
        5 => Nodes(true),
        6 => Checks,
        _ => Skip,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires prefix <= size,
    ensures
        r[0] == if post > 0 { ValidationPass::Equalities(false) } else { ValidationPass::Skip },
        r[1] == if failed > 0 { ValidationPass::Equalities(true) } else { ValidationPass::Skip },
        r[2] == if prefix > 0 { ValidationPass::Nodes(false) } else { ValidationPass::Skip },
        r[3] == if guards > 0 { ValidationPass::Guard } else { ValidationPass::Skip },
        r[4] == if size > prefix { ValidationPass::Nodes(true) } else { ValidationPass::Skip },
        r[5] == if checks > 0 { ValidationPass::Checks } else { ValidationPass::Skip },
))]
pub(crate) fn validation_plan(post: usize, failed: usize, prefix: usize, size: usize,
    guards: usize, checks: usize) -> [ValidationPass;6]
{
    let [a,b,c,d,e,f] = generated_validation::omega_schedule([
        post as u64, failed as u64, prefix as u64, size as u64, guards as u64, checks as u64,
    ]).1;
    [validation_pass(a),validation_pass(b),validation_pass(c),
        validation_pass(d),validation_pass(e),validation_pass(f)]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos < usize::MAX,
    ensures r.0 == if state.is_none() { 2int } else if state == Some(true) { 1 } else { 0 },
        r.1 == if state == Some(true) { pos+1 } else { pos as int },
))]
fn validation_verdict(pos: usize, state: Option<bool>) -> (u64,usize) {
    let [action,next] = generated_validation::omega_verdict([
        pos as u64,state.unwrap_or(false) as u64,state.is_none() as u64,
    ]).1;
    (action,next as usize)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn limit_at(a: Atom, inputs: Seq<Interval>, limits: Seq<Interval>) -> Option<Interval> {
        match a {
            Atom::Temp(i) => if i < limits.len() { Some(limits[i as int]) } else { None },
            Atom::Param(i) if i >= inputs.len() => None,
            _ => Some(if endpoint(a,inputs).lo <= endpoint(a,inputs).hi { endpoint(a,inputs) }
                else { Interval { lo: 0, hi: u64::MAX } }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == limit_at(a,inputs@,limits@),
))]
pub(crate) fn validation_limit(a: Atom, inputs: &[Interval], limits: &[Interval]) -> Option<Interval> {
    let (source,n) = operand_source(a,inputs.len(),limits.len());
    let interval = read_source(source,n,Interval { lo: n, hi: n },inputs,limits)?;
    Some(if source == 1 { input_limit(interval) } else { interval })
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires nodes.len() <= 4096,
    ensures old(roots).len() > 0 ==> final(roots)@ == old(roots)@,
        final(roots).len() > 0 || nodes.len() == 0,
))]
fn validation_roots(nodes: &[Node], roots: &mut Vec<Atom>) {
    if roots.is_empty() { *roots = words(nodes).roots; }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nodes.len() <= 4096,
    ensures r.is_some() ==> r.unwrap() < rows.len(),
        failed ==> forall|j:int| 0 <= j < (if r.is_some() { r.unwrap() as int } else { rows.len() as int })
            ==> #[trigger] rows[j].0 == rows[j].1,
        failed && r.is_some() ==> rows[r.unwrap() as int].0 != rows[r.unwrap() as int].1,
        old(roots).len() > 0 ==> final(roots)@ == old(roots)@,
        failed ==> final(roots)@ == old(roots)@,
))]
pub(crate) fn validation_equalities(rows: &[Edge], failed: bool, nodes: &[Node],
    roots: &mut Vec<Atom>) -> Option<usize>
{
    let mut i = 0usize;
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= rows.len(), nodes.len() <= 4096,
            verus_proof_expr!(failed ==> forall|j:int| 0 <= j < i ==> #[trigger] rows[j].0 == rows[j].1),
            verus_proof_expr!(failed || old(roots).len() > 0 ==> roots@ == old(roots)@),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(rows.len()-i);
        let (a,b) = rows[i];
        let state = match equality(a,b,failed) {
            Ok(None) => Some(true),
            Err(()) => Some(false),
            Ok(Some(source)) => {
                let state = zero_chain(nodes,source,roots);
                if validation_verdict(i,state).0 == 2 {
                    validation_roots(nodes,roots);
                    zero_chain(nodes,source,roots)
                } else { state }
            }
        };
        let (action,next) = validation_verdict(i,state);
        if action != 1 { return Some(i); }
        i = next;
    }
    None
}

pub(crate) struct ValidationScope<'a> {
    pub(crate) pre: &'a [Edge],
    pub(crate) active: &'a [Edge],
    pub(crate) prefix: usize,
    pub(crate) paired: bool,
    pub(crate) looped: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires split <= size,
    ensures r == if success { (split,size,count) } else { (0usize,split,0usize) },
))]
fn validation_span(success: bool, split: usize, size: usize, count: usize) -> (usize,usize,usize) {
    let [a,b,c] = generated_validation::omega_span([
        success as u64,split as u64,size as u64,count as u64,
    ]).1;
    (a as usize,b as usize,c as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires query <= 3,
    ensures r.0 == (query == 1 && (x is Temp || y is Temp)),
        r.1 == if query != 1 { 0int } else if same { 1 } else if found { 2 } else { 0 },
))]
fn validation_difference(query: u64, x: Atom, y: Atom, same: bool, found: bool) -> (bool,u64) {
    let [lookup,route] = generated_validation::omega_difference([
        query,key(x).0,key(y).0,same as u64,found as u64,
    ]).1;
    (lookup == 1,route)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn term_origin(atom: Atom, source: Option<Node>) -> (Atom,u64) {
        match source {
            Some(Node::Binary(Op::Add, a, Atom::Const(c))) => (a, c),
            Some(Node::Binary(Op::Add, Atom::Const(c), b)) => (b, c),
            _ => (atom, 0u64),
        }
    }

    pub open spec fn binds_arg(t: Term, a: Atom, choice: bool, prior: Seq<Node>,
        inputs: Seq<Interval>, limits: Seq<Interval>) -> bool
    {
        let source = match a {
            Atom::Temp(j) if choice && j < prior.len() => Some(prior[j as int]),
            _ => None,
        };
        Some(t.range) == limit_at(a,inputs,limits) && (t.base,t.add) == term_origin(a,source)
    }
}

// Read only the requested prefix. Padding has no source, even for a
// zero-input function. A missing carry is distinct from an unused slot.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires prior.len() == limits.len(), plan.used <= 4,
    ensures r.is_some() <==> (forall|j:int| 0 <= j < plan.used ==>
            limit_at(#[trigger] plan.words[j],inputs@,limits@).is_some()),
        r.is_some() ==> forall|j:int| 0 <= j < plan.used ==>
            binds_arg(#[trigger] r.unwrap()[j],plan.words[j],plan.op.is_none(),prior@,inputs@,limits@),
        r.is_some() && plan.used == 2 ==> r.unwrap()[2].range.hi == 0,
))]
fn validation_args(plan: &Inspection, inputs: &[Interval], limits: &[Interval], prior: &[Node])
    -> Option<[Term;4]>
{
    let mut args = [Term { base: Atom::Const(0), add: 0, range: Interval { lo: 0, hi: 0 } }; 4];
    let mut i = 0usize;
    while i < plan.used {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            prior.len() == limits.len(), i <= plan.used, plan.used <= 4,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                binds_arg(#[trigger] args[j],plan.words[j],plan.op.is_none(),prior@,inputs@,limits@)),
            verus_proof_expr!(i <= 2 ==> args[2].range.hi == 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(plan.used-i);
        let atom = plan.words[i];
        let Some(range) = validation_limit(atom,inputs,limits) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(limit_at(plan.words[i as int],inputs@,limits@).is_none()); }
            return None;
        };
        let source = match atom {
            Atom::Temp(j) if plan.op.is_none() => Some(prior[j]),
            _ => None,
        };
        args[i] = term(atom,range,source);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int| 0 <= j < plan.used implies
            limit_at(#[trigger] plan.words[j],inputs@,limits@).is_some() by {
            assert(Some(args[j].range) == limit_at(plan.words[j],inputs@,limits@));
        }
    }
    Some(args)
}

impl ValidationScope<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires limits.len() < nodes.len() <= 4096, split <= nodes.len(),
        ensures r.is_err() ==> 1 <= r.unwrap_err() <= 4,
            old(roots).len() > 0 ==> final(roots)@ == old(roots)@,
    ))]
    fn validation_node(&self, nodes: &[Node], split: usize, inputs: &[Interval],
        limits: &[Interval], roots: &mut Vec<Atom>) -> Result<Interval,u64>
    {
        let i = limits.len();
        let node = nodes[i];
        let (prior,_) = nodes.split_at(i);
        let plan = inspect(node);
        let Some(args) = validation_args(&plan,inputs,limits,prior) else { return Err(4); };
        let Some(op) = plan.op else {
            return Ok(select_interval(args[0],args[1],args[2],args[3]));
        };
        let (limb,query) = (plan.limb,plan.query);
        let (x,y) = (plan.words[0],plan.words[1]);
        let (a,b) = (args[0].range,args[1].range);
        if plan.probe == 2 {
            if roots.is_empty() && validation_difference(query,x,y,false,false).0 {
                validation_roots(nodes,roots);
            }
            let diff = Node::Binary(Op::Sub,word_root(x,roots),word_root(y,roots));
            let source = remainder(prior,node);
            match validation_difference(query,x,y,diff.zero_source().is_some(),source.is_some()).1 {
                1 => return Ok(Interval { lo: 0, hi: 0 }),
                2 => return match validation_limit(source.unwrap(),inputs,limits) {
                    Some(bound) => Ok(bound), None => Err(4),
                },
                _ => {}
            }
        }
        let c = args[2].range.hi;
        let direct = plan.probe != 0 && self.validation_direct((y,b.hi),(x,a.lo),c);
        let ordered = match evidence(query,direct) {
            Evidence::Absent => false,
            Evidence::Direct => true,
            Evidence::Path => self.validation_chain(inputs.len(),OrderSource::Node(i,node)),
            Evidence::Borrow => {
                let bit = plan.words[2];
                let (prefix,_) = nodes.split_at(split);
                cleared_borrow(prefix,self.pre,x,y,bit) || cleared_borrow(prefix,self.active,x,y,bit)
            }
        };
        let (code,bound) = arithmetic_bound(op,limb,a,b,c,ordered);
        if code == 0 { Ok(bound) } else { Err(code) }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires split <= nodes.len() <= 4096,
            old(limits).len() == if success { split } else { 0usize },
        ensures r.is_none() ==> final(limits).len() == if success { nodes.len() } else { split },
            r.is_some() ==> r.unwrap().0 == final(limits).len()
                && old(limits).len() <= r.unwrap().0 < (if success { nodes.len() } else { split })
                && 1 <= r.unwrap().1 <= 4,
            final(limits)@.take(old(limits).len() as int) == old(limits)@,
    ))]
    fn validation_nodes(&self, nodes: &[Node], split: usize, success: bool, inputs: &[Interval],
        limits: &mut Vec<Interval>, roots: &mut Vec<Atom>) -> Option<(usize,u64)>
    {
        let (mut i,end,count) = validation_span(success,split,nodes.len(),self.active.len());
        let (active,_) = self.active.split_at(count);
        let scope = ValidationScope { active, ..*self };
        while i < end {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                limits.len() == i, i <= end, end <= nodes.len(), nodes.len() <= 4096,
                split <= nodes.len(), scope.active.len() == count,
                verus_proof_expr!(end == if success { nodes.len() } else { split }),
                verus_proof_expr!(scope.active@ == if success { self.active@ } else { Seq::empty() }),
                verus_proof_expr!(old(limits).len() <= i),
                verus_proof_expr!(limits@.take(old(limits).len() as int) == old(limits)@),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(end-i);
            let result = scope.validation_node(nodes,split,inputs,limits,roots);
            let (_,next) = validation_verdict(i,Some(result.is_ok()));
            match result {
                Ok(bound) => limits.push(bound),
                Err(code) => return Some((i,code)),
            }
            i = next;
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> !self.looped && match source {
            OrderSource::Node(i,Node::Binary(Op::Sub,x,y)) => i >= self.prefix
                && input_atom(x,size) && input_atom(y,size),
            OrderSource::Check((a,b),call) => call && input_atom(a,size) && input_atom(b,size),
            _ => true,
        },
    ))]
    fn validation_chain(&self, size: usize, source: OrderSource) -> bool {
        let Some((low,high)) = order_pair(source,size,self.prefix,self.paired,self.looped)
            else { return false; };
        order_path(low,high,size,self.looped,self.pre,self.active).is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (carry <= 1 && (x.1 + carry <= y.1 || (carry == 0 &&
            (x.0 == y.0 || self.pre@.contains((x.0,y.0)) || self.active@.contains((x.0,y.0)))))),
    ))]
    fn validation_direct(&self, x: (Atom,u64), y: (Atom,u64), carry: u64) -> bool {
        let pair = (x.0,y.0);
        covered(x,y,has_bound(self.pre,pair),has_bound(self.active,pair),carry)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> r.unwrap() < checks.len(),
    ))]
    pub(crate) fn validation_checks(&self, checks: &[Check], inputs: &[Interval],
        limits: &[Interval]) -> Option<usize>
    {
        let mut i = 0usize;
        while i < checks.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([i <= checks.len()]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(checks.len()-i);
            let ((a,b),origin) = checks[i];
            let call = matches!(origin,Origin::Call);
            let Some(x) = validation_limit(a,inputs,limits) else { return Some(i); };
            let Some(y) = validation_limit(b,inputs,limits) else { return Some(i); };
            let direct = self.validation_direct((a,x.hi),(b,y.lo),0);
            let ok = match evidence(local_query(call),direct) {
                Evidence::Direct => true,
                Evidence::Path => self.validation_chain(inputs.len(),OrderSource::Check((a,b),call)),
                _ => false,
            };
            let (action,next) = validation_verdict(i,Some(ok));
            if action != 1 { return Some(i); }
            i = next;
        }
        None
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ValidationError {
    Size, Witness, Countdown, Post, Node(usize,u64), Check(usize),
}

impl<'a> BackendFunction<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> self.nodes.len() <= 4096 && self.witness.len() == self.inputs,
            r == Err(ValidationError::Size) <==> self.nodes.len() > 4096,
            r == Err(ValidationError::Witness) <==> self.nodes.len() <= 4096 && self.witness.len() != self.inputs,
            forall|i:usize| r == Err(ValidationError::Check(i)) ==> i < self.checks.len(),
    ))]
    pub(crate) fn validate(&self) -> Result<(), ValidationError> {
        admission(self.nodes.len(), self.witness.len(), self.inputs)?;
        let mut ranges = premise_ranges(self.inputs, self.pre);
        validation_run(self.nodes, self.pre, self.guard, !self.fallback.is_empty(),
            self.predicate_len, self.post, self.otherwise, self.checks,
            self.countdown, &mut ranges)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> {
            let p = r.unwrap();
            &&& p.inputs == self.inputs == self.witness.len()
            &&& p.prefix == self.predicate_len
            &&& p.countdown == self.countdown
            &&& p.premises == self.pre && p.guards == self.guard && p.post == self.post
            &&& p.checks == self.checks
            &&& p.ready() && p.nodes.len() == self.nodes.len()
            &&& forall|i:int| 0 <= i < self.nodes.len() ==> {
                let row = #[trigger] p.nodes@[i];
                row.plans(self.nodes[i], i < self.predicate_len, repeated_word(self.nodes@, self.predicate_len, i))
            }
        },
    ))]
    pub(crate) fn trace(&self) -> Result<TraceProgram<'a>, ValidationError> {
        self.validate()?;
        let nodes = trace_nodes(self.nodes, self.predicate_len).ok_or(ValidationError::Size)?;
        Ok(TraceProgram {
            inputs: self.inputs, prefix: self.predicate_len, nodes, countdown: self.countdown,
            premises: self.pre, guards: self.guard, checks: self.checks, post: self.post,
        })
    }
}

// Inputs hold the bounds from the premises alone. Guard refinement happens
// after the predicate prefix, even when no ordinary arithmetic follows it.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nodes.len() <= 4096,
    ensures r != Err(ValidationError::Size), r != Err(ValidationError::Witness),
        match r {
        Err(ValidationError::Check(i)) => i < checks.len(),
        Err(ValidationError::Node(i,code)) => i < nodes.len() && 1 <= code <= 4,
        _ => true,
    },
))]
pub(crate) fn validation_run(nodes: &[Node], pre: &[Edge], guard: &[Edge], paired: bool,
    prefix: usize, post: &[Edge], failed: &[Edge], checks: &[Check],
    countdown: Option<Countdown>, ranges: &mut [Interval]) -> Result<(),ValidationError>
{
    use ValidationPass::*;
    let high = input_limit(input_range(Atom::Param(0),ranges)).hi;
    if !loop_check(countdown, high) { return Err(ValidationError::Countdown); }
    let looped = countdown.is_some();
    let (split,count) = input_scope(nodes.len(),prefix,paired,looped,guard.len());
    let (active,_) = guard.split_at(count);
    let scope = ValidationScope { pre,active,prefix,paired,looped };
    let plan = validation_plan(post.len(),failed.len(),split,nodes.len(),count,checks.len());
    let mut roots = Vec::new();
    let mut limits = Vec::with_capacity(nodes.len());
    let mut p = 0usize;
    while p < 6 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            p <= 6, split <= nodes.len(), nodes.len() <= 4096,
            verus_proof_expr!(old(ranges).len() == ranges.len()),
            verus_proof_expr!(limits.len() == if p <= 2 { 0usize } else if p <= 4 { split } else { nodes.len() }),
            verus_proof_expr!(plan[0] == if post.len() > 0 { Equalities(false) } else { Skip }),
            verus_proof_expr!(plan[1] == if failed.len() > 0 { Equalities(true) } else { Skip }),
            verus_proof_expr!(plan[2] == if split > 0 { Nodes(false) } else { Skip }),
            verus_proof_expr!(plan[3] == if count > 0 { Guard } else { Skip }),
            verus_proof_expr!(plan[4] == if split < nodes.len() { Nodes(true) } else { Skip }),
            verus_proof_expr!(plan[5] == if checks.len() > 0 { Checks } else { Skip }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(6-p);
        match plan[p] {
            Skip => {}
            Equalities(other) => {
                let rows = if other { failed } else { post };
                if validation_equalities(rows,other,nodes,&mut roots).is_some() {
                    return Err(ValidationError::Post);
                }
            }
            Nodes(success) => {
                if let Some((i,code)) = scope.validation_nodes(nodes,split,success,ranges,
                    &mut limits,&mut roots) {
                    return Err(ValidationError::Node(i,code));
                }
            }
            Guard => propagate(pre,active,ranges),
            Checks => {
                if let Some(i) = scope.validation_checks(checks,ranges,&limits) {
                    return Err(ValidationError::Check(i));
                }
            }
        }
        p += 1;
    }
    Ok(())
}

pub type NodeKey = [u64; 9];

// Rows follow insertion order. Only the small directory moves on insert.
// A representative can point to an earlier SSA slot, so keep its value
// separate from the row number.
pub struct NodeIndex {
    rows: Vec<(NodeKey, usize)>,
    order: Vec<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn less_at(a: NodeKey, b: NodeKey, i: int) -> bool {
        0 <= i < 9 && a[i] < b[i] && forall|j: int| 0 <= j < i ==> a[j] == b[j]
    }

    pub open spec fn key_lt(a: NodeKey, b: NodeKey) -> bool {
        exists|i: int| #[trigger] less_at(a,b,i)
    }

    proof fn key_transitive(a: NodeKey, b: NodeKey, c: NodeKey)
        requires key_lt(a,b), key_lt(b,c),
        ensures key_lt(a,c),
    {
        let i = choose|i: int| less_at(a,b,i);
        let j = choose|j: int| less_at(b,c,j);
        if i <= j {
            assert(less_at(a,c,i));
        } else {
            assert(less_at(a,c,j));
        }
    }

    impl NodeIndex {
        pub closed spec fn entries(&self) -> Seq<(NodeKey,usize)> { self.rows@ }
        pub closed spec fn at(&self, i: int) -> NodeKey { self.rows@[self.order@[i] as int].0 }
        closed spec fn listed(&self, i: int) -> bool {
            exists|j: int| 0 <= j < self.order.len() && #[trigger] self.order@[j] == i
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.rows.len() == self.order.len() <= 4096
            &&& forall|i: int| 0 <= i < self.order.len() ==>
                self.order@[i] < self.rows.len()
            &&& forall|i: int| 0 <= i < self.rows.len() ==> self.listed(i)
            &&& forall|i: int, j: int| 0 <= i < j < self.order.len() ==>
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j))
        }

        closed spec fn gap(&self, key: NodeKey, p: int) -> bool {
            &&& 0 <= p <= self.order.len()
            &&& forall|i:int| 0 <= i < p ==> key_lt(self.at(i), key)
            &&& forall|i:int| p <= i < self.order.len() ==> key_lt(key, self.at(i))
        }

        proof fn locate(&self, n: int) -> (p: int)
            requires self.valid(), 0 <= n < self.rows.len(),
            ensures 0 <= p < self.order.len(), self.order@[p] == n,
        {
            assert(self.listed(n));
            choose|p:int| 0 <= p < self.order.len() && self.order@[p] == n
        }

        proof fn unique(&self, p: int, i: int)
            requires self.valid(), 0 <= p < self.order.len(), 0 <= i < self.order.len(),
                self.at(i) == self.at(p),
            ensures i == p,
        {
            if i != p {
                assert(key_lt(self.at(i), self.at(i)));
                let k = choose|k:int| less_at(self.at(i),self.at(i),k);
            }
        }

        proof fn absent(&self, key: NodeKey, p: int)
            requires self.valid(), self.gap(key,p),
            ensures forall|i:int| 0 <= i < self.rows.len() ==> self.rows@[i].0 != key,
        {
            assert forall|i:int| 0 <= i < self.rows.len() implies self.rows@[i].0 != key by {
                let j = self.locate(i);
                if self.at(j) == key {
                    assert(key_lt(key,key));
                    let k = choose|k:int| less_at(key,key,k);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (*a == *b), (r == 1) == key_lt(*a,*b),
        (r == 2) == key_lt(*b,*a),
))]
fn key_order(a: &NodeKey, b: &NodeKey) -> u64 {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i < 9, verus_proof_expr!(forall|j:int| 0 <= j < i ==> a[j] == b[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((9usize-i,));
        let cmp = generated_terminal::omega_key_order([i as u64, a[i], b[i]]).1[0];
        if cmp != 3 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if cmp == 0 { assert(ext_equal(*a,*b)); }
                if cmp == 1 { assert(less_at(*a,*b,i as int)); }
                if cmp == 2 { assert(less_at(*b,*a,i as int)); }
                assert forall|j:int| less_at(*a,*b,j) implies cmp == 1 by {
                    if i < j { assert(a[i as int] == b[i as int]); }
                }
                assert forall|j:int| less_at(*b,*a,j) implies cmp == 2 by {
                    if i < j { assert(a[i as int] == b[i as int]); }
                }
            }
            return cmp;
        }
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.entries().len() == 0,
))]
pub fn node_index() -> NodeIndex {
    NodeIndex { rows: Vec::new(), order: Vec::new() }
}

impl NodeIndex {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(i) => i < self.order.len() && self.at(i as int) == *key,
            Err(p) => self.gap(*key, p as int),
        },
    ))]
    fn find(&self, key: &NodeKey) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.order.len());
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                lo <= hi, hi <= self.order.len(),
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> key_lt(self.at(i), *key)),
                verus_proof_expr!(forall|i:int| hi <= i < self.order.len() ==> key_lt(*key, self.at(i))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = (lo+hi)/2;
            let row = self.order[mid] as usize;
            let cmp = key_order(key, &self.rows[row].0);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 { return Ok(mid); }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies key_lt(self.at(i), *key) by {
                    if cmp == 2 && i < mid { key_transitive(self.at(i), self.at(mid as int), *key); }
                }
                assert forall|i:int| b <= i < self.order.len() implies key_lt(*key, self.at(i)) by {
                    if cmp == 1 && mid < i { key_transitive(*key, self.at(mid as int), self.at(i)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        Err(lo)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).rows.len() < 4096, old(self).gap(key, p as int),
        ensures final(self).valid(), final(self).entries() == old(self).entries().push((key,slot)),
    ))]
    fn insert(&mut self, p: usize, key: NodeKey, slot: usize) {
        let n = self.rows.len();
        self.rows.push((key, slot));
        self.order.insert(p, n as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() && self.at(i) == (
                    if i == p { key } else { old(self).at(if i < p { i } else { i-1 }) }
                ) by {
                if i != p {
                    let j = if i < p { i } else { i-1 };
                    assert(self.order@[i] == old(self).order@[j]);
                }
            }
            assert forall|i:int| 0 <= i < self.rows.len() implies self.listed(i) by {
                if i == n {
                    assert(self.order@[p as int] == i);
                } else {
                    let j = old(self).locate(i);
                    assert(self.order@[if j < p {j} else {j+1}] == i);
                }
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                if i != p && j != p {
                    assert(key_lt(old(self).at(if i < p { i } else { i-1 }),
                        old(self).at(if j < p { j } else { j-1 })));
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).rows.len() > 0,
        ensures final(self).valid(), final(self).entries() == old(self).entries().drop_last(),
    ))]
    fn pop(&mut self) {
        let n = self.rows.len()-1;
        let key = self.rows[n].0;
        let p = match self.find(&key) {
            Ok(p) => p,
            Err(_gap) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(key, _gap as int); }
                unreachable!()
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let j = self.locate(n as int);
            self.unique(p as int, j);
            assert(self.order@[p as int] == n);
        }
        self.order.remove(p);
        self.rows.pop();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() && self.at(i) ==
                    old(self).at(if i < p { i } else { i+1 }) by {
                let j = if i < p { i } else { i+1 };
                assert(self.order@[i] == old(self).order@[j]);
                if self.order@[i] == n { old(self).unique(p as int,j); }
            }
            assert(self.order.len() == self.rows.len() <= 4096);
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.rows.len() by {
                let j = if i < p { i } else { i+1 };
                assert(self.at(i) == old(self).at(j));
            }
            assert forall|i:int| 0 <= i < self.rows.len() implies self.listed(i) by {
                let j = old(self).locate(i);
                assert(j != p);
                assert(self.order@[if j < p {j} else {j-1}] == i);
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                key_lt(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                assert(key_lt(old(self).at(if i < p { i } else { i+1 }),
                    old(self).at(if j < p { j } else { j+1 })));
            }
            assert(self.valid());
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(slot) => exists|i:int| 0 <= i < self.rows.len() && #[trigger] self.rows@[i] == (*key,slot),
            Err(p) => self.gap(*key,p as int)
                && forall|i:int| 0 <= i < self.rows.len() ==> self.rows@[i].0 != *key,
        },
    ))]
    fn lookup(&self, key: &NodeKey) -> Result<usize,usize> {
        match self.find(key) {
            Ok(p) => {
                let i = self.order[p] as usize;
                let slot = self.rows[i].1;
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.rows@[i as int] == (*key,slot)); }
                Ok(slot)
            }
            Err(p) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(*key,p as int); }
                Err(p)
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Some(slot) => exists|i:int| 0 <= i < self.entries().len() && #[trigger] self.entries()[i] == (*key,slot),
            None => forall|i:int| 0 <= i < self.entries().len() ==> self.entries()[i].0 != *key,
        },
    ))]
    pub fn get(&self, key: &NodeKey) -> Option<usize> {
        match self.lookup(key) {
            Ok(slot) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let i = choose|i:int| 0 <= i < self.rows.len() && self.rows@[i] == (*key,slot);
                    assert(self.entries()[i] == (*key,slot));
                }
                Some(slot)
            }
            Err(_) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i:int| 0 <= i < self.entries().len() implies
                        self.entries()[i].0 != *key by { assert(self.rows@[i].0 != *key); }
                }
                None
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() < 4096,
        ensures final(self).valid(),
            if exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i].0 == key {
                final(self).entries() == old(self).entries()
                && exists|i:int| 0 <= i < old(self).entries().len() && old(self).entries()[i] == (key,r)
            } else {
                r == slot && final(self).entries() == old(self).entries().push((key,slot))
            },
    ))]
    pub fn first(&mut self, key: NodeKey, slot: usize) -> usize {
        match self.lookup(&key) {
            Ok(first) => first,
            Err(p) => {
                self.insert(p, key, slot);
                slot
            }
        }
    }

    // The ordinary table records the local SSA position. An equivalent
    // representative is only considered when the exact key is absent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            forall|i:int| 0 <= i < old(nodes).len() ==>
                old(self).entries()[i].1 == i && old(nodes)@[i].has_key(old(self).entries()[i].0),
            base + old(nodes).len() <= 4096, body <= old(nodes).len(),
            old(cache).aligned(old(nodes)@.take(body as int)),
        ensures final(self).valid(), final(self).entries().len() == final(nodes).len(),
            forall|i:int| 0 <= i < final(nodes).len() ==>
                final(self).entries()[i].1 == i && final(nodes)@[i].has_key(final(self).entries()[i].0),
            base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            (*old(cache) is Off || old(nodes).len() != body) ==> *final(cache) == *old(cache),
            match r {
                Intern::Source(_) => *final(cache) is Ready && old(nodes).len() == body && alternate(r,node,old(nodes)@),
                Intern::Reuse(i) => old(nodes)@[i as int] == node || old(nodes)@[i as int] == node.exchanged()
                    || alternate(r,node,old(nodes)@),
                Intern::Full => base + old(nodes).len() == 4096,
                _ => true,
            },
            match r {
                Intern::Append(i) => i == old(nodes).len() && final(nodes)@ == old(nodes)@.push(node),
                Intern::Reuse(i) => i < old(nodes).len() && final(nodes)@ == old(nodes)@,
                _ => final(nodes)@ == old(nodes)@,
            },
            forall|i:int| 0 <= i < old(nodes).len()
                && (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged())
                ==> r == Intern::Reuse(i as usize),
    ))]
    pub fn record(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize, body: usize,
                  cache: &mut WordCache) -> Intern {
        let key = node.lookup_key();
        let found = self.lookup(&key);
        let earlier = match found { Ok(slot) => slot, Err(_) => nodes.len() };
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Ok(slot) = found {
                let j = choose|j:int| 0 <= j < self.rows.len() && self.rows@[j] == (key,slot);
                assert(j == slot);
                node_key_iff(node,nodes@[j],key,self.rows@[j].0);
            }
            assert forall|i:int| 0 <= i < nodes.len()
                && (nodes@[i] == node || nodes@[i] == node.exchanged()) implies earlier == i by {
                node_key_iff(node,nodes@[i],key,self.rows@[i].0);
                if let Ok(slot) = found {
                    let x = self.locate(i);
                    let y = self.locate(slot as int);
                    self.unique(x, y);
                }
            }
        }
        let action = intern(nodes, node, base, body, earlier, cache);
        if let (Intern::Append(i), Err(p)) = (&action, found) {
            self.insert(p, key, *i);
        }
        action
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), count <= old(self).entries().len(),
        ensures final(self).valid(), final(self).entries() == old(self).entries().take(count as int),
    ))]
    pub fn rewind(&mut self, count: usize) {
        while self.rows.len() > count {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                count <= self.rows.len(),
                verus_proof_expr!(self.rows.len() <= old(self).entries().len()),
                verus_proof_expr!(self.entries() == old(self).entries().take(self.rows.len() as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len(),));
            self.pop();
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Lookup {
    Direct,
    Contract,
    Source(Atom),
    Equivalent(usize),
}

#[derive(Debug, PartialEq)]
pub enum Intern {
    Full,
    Source(Atom),
    Reuse(usize),
    Append(usize),
}

impl Intern {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match width { Some(bits) => bits <= 4096, None => true },
        ensures match self {
            Self::Full => r == None,
            Self::Source(a) => r == Some((a,None)),
            Self::Reuse(i) | Self::Append(i) => {
                let a = Atom::Temp(i);
                r == Some((a, match width {
                    Some(bits) if bits < 64 => Some((a,Atom::Const(word_cap(bits)))),
                    _ => None,
                }))
            },
        },
    ))]
    pub fn binding(self, width: Option<u16>) -> Option<(Atom, Option<(Atom, Atom)>)> {
        let (action, slot, src) = match self {
            Self::Full => (0u64, 0usize, (0u64, 0u64)),
            Self::Source(a) => (2, 0, key(a)),
            Self::Reuse(i) => (3, i, (0, 0)),
            Self::Append(i) => (4, i, (0, 0)),
        };
        let (given, bits) = match width { Some(w) => (1u64, w as u64), None => (0, 0) };
        let (_, [kind, value, check]) = generated_ssa::omega_bind_value([
            action, slot as u64, src.0, src.1, given, bits,
        ]);
        let atom = match kind {
            0 => Atom::Param(value as usize),
            1 => Atom::Const(value),
            2 => Atom::Temp(value as usize),
            _ => return None,
        };
        Some((atom, local_bound(atom, check as u16)))
    }
}

pub enum WordCache {
    Off,
    Pending,
    Ready(Words),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl WordCache {
        pub open spec fn aligned(&self, body: Seq<Node>) -> bool {
            match self {
                Self::Ready(w) => w.valid() && w.representatives().len() == body.len()
                    && forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(body,body.len() as int,read)
                        ==> w.reflects(read),
                _ => true,
            }
        }
    }

    pub open spec fn alternate(r: Intern, n: Node, body: Seq<Node>) -> bool {
        !matches!(n, Node::Limb { .. }) && match r {
            Intern::Source(a) => forall|read: spec_fn(Atom) -> u64|
                #[trigger] reads_body(body,body.len() as int,read) ==> read(a) == word_value(n,read),
            Intern::Reuse(i) => i < body.len() && forall|read: spec_fn(Atom) -> u64|
                #[trigger] reads_body(body,body.len() as int,read) ==> read(Atom::Temp(i)) == word_value(n,read),
            _ => false,
        }
    }
}

impl WordCache {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires body.len() <= 4096, old(self).aligned(body@),
        ensures final(self).aligned(body@),
            if *old(self) is Pending { *final(self) is Ready } else { *final(self) == *old(self) },
    ))]
    pub fn prepare(&mut self, body: &[Node]) {
        if matches!(self, Self::Pending) {
            *self = Self::Ready(words(body));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + used <= 4096, earlier <= used, body <= used,
        match lookup { Lookup::Equivalent(i) => i < body, _ => true },
    ensures ({
        let fresh = (if base + used < 4096 { 4u64 } else { 0u64 }, used);
        r == if earlier < used { (3u64,earlier) } else if used != body { fresh }
            else { match lookup {
                Lookup::Direct => fresh,
                Lookup::Contract => (1u64,used),
                Lookup::Source(_) => (2u64,used),
                Lookup::Equivalent(i) => (3u64,i),
            } }
    }),
))]
fn position(base: usize, used: usize, earlier: usize, body: usize, lookup: Lookup) -> (u64,usize) {
    let (mode, other) = match lookup {
        Lookup::Direct => (0u64, 0usize),
        Lookup::Contract => (1, 0),
        Lookup::Source(_) => (2, 0),
        Lookup::Equivalent(i) => (3, i),
    };
    let (_, [action,slot]) = generated_ssa::omega_intern([
        base as u64, used as u64, earlier as u64, body as u64, mode, other as u64,
    ]);
    (action,slot as usize)
}

// Retain the exact search result across the one optional read of the
// frozen body's representatives. The directory is unchanged until append.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + old(nodes).len() <= 4096, body <= old(nodes).len(), earlier <= old(nodes).len(),
        old(cache).aligned(old(nodes)@.take(body as int)),
    ensures final(cache).aligned(final(nodes)@.take(body as int)),
        final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
        ({
            let n = old(nodes).len();
            let fresh = if base + n < 4096 { Intern::Append(n as usize) } else { Intern::Full };
            if earlier < n { r == Intern::Reuse(earlier) && *final(cache) == *old(cache) }
            else if n != body || *old(cache) is Off { r == fresh && *final(cache) == *old(cache) }
            else { *final(cache) is Ready && (r == fresh || alternate(r,node,old(nodes)@)) }
        }),
        match r {
            Intern::Append(i) => i == old(nodes).len() && final(nodes)@ == old(nodes)@.push(node),
            Intern::Reuse(i) => i < old(nodes).len() && final(nodes)@ == old(nodes)@,
            _ => final(nodes)@ == old(nodes)@,
        },
        base + final(nodes).len() <= 4096,
))]
pub fn intern(nodes: &mut Vec<Node>, node: Node, base: usize, body: usize,
    earlier: usize, cache: &mut WordCache) -> Intern
{
    let used = nodes.len();
    let mut view = if matches!(cache, WordCache::Off) { Lookup::Direct } else { Lookup::Contract };
    let mut step = position(base, used, earlier, body, view);
    if step.0 == 1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(nodes@.take(body as int), nodes@)); }
        cache.prepare(nodes);
        let WordCache::Ready(w) = cache else { unreachable!() };
        view = w.lookup(node);
        step = position(base, used, earlier, body, view);
    }
    let (action,slot) = step;
    if action == 0 { return Intern::Full; }
    if action == 2 {
        let Lookup::Source(a) = view else { unreachable!() };
        return Intern::Source(a);
    }
    if action == 3 { return Intern::Reuse(slot); }
    nodes.push(node);
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(nodes@.take(body as int), old(nodes)@.take(body as int))); }
    Intern::Append(slot)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decode_atom(tag: u64, value: u64) -> Atom {
        if tag == 0 { Atom::Param(value as usize) }
        else if tag == 1 { Atom::Const(value) }
        else { Atom::Temp(value as usize) }
    }

    pub open spec fn decode(k: NodeKey) -> Node {
        let a = decode_atom(k[1], k[2]);
        let b = decode_atom(k[3], k[4]);
        let c = decode_atom(k[5], k[6]);
        let d = decode_atom(k[7], k[8]);
        let op = if k[0] < 3 { Op::Add } else { Op::Sub };
        if k[0] == 6 { Node::Select { left: a, right: b, yes: c, no: d } }
        else if k[0] == 0 || k[0] == 3 { Node::Binary(op, a, b) }
        else { Node::Limb { op, x: a, y: b, carry: c, high: k[0] == 2 || k[0] == 5 } }
    }

    pub open spec fn valid_atom(tag: u64, value: u64) -> bool {
        tag <= 2 && (tag == 1 || value <= usize::MAX)
    }

    // Unique padding and source tags make the decoded fields lossless.
    pub open spec fn canonical(k: NodeKey) -> bool {
        &&& k[0] <= 6
        &&& valid_atom(k[1], k[2]) && valid_atom(k[3], k[4])
        &&& valid_atom(k[5], k[6]) && valid_atom(k[7], k[8])
        &&& (k[0] == 0 || k[0] == 3) ==> (k[5] == 0 && k[6] == 0)
        &&& k[0] != 6 ==> (k[7] == 0 && k[8] == 0)
        &&& k[0] <= 2 ==> (k[1] < k[3] || (k[1] == k[3] && k[2] <= k[4]))
    }

    impl Node {
        // The exact sum determines both the output word and its overflow.
        pub open spec fn sum(self, value: spec_fn(Atom) -> int) -> Option<int> {
            match self {
                Node::Binary(Op::Add, a, b) => Some(value(a) + value(b)),
                Node::Limb { op: Op::Add, x, y, carry, .. } =>
                    Some(value(x) + value(y) + value(carry)),
                _ => None,
            }
        }

        pub open spec fn exchanged(self) -> Self {
            match self {
                Node::Binary(Op::Add, a, b) => Node::Binary(Op::Add, b, a),
                Node::Limb { op: Op::Add, x, y, carry, high } =>
                    Node::Limb { op: Op::Add, x: y, y: x, carry, high },
                _ => self,
            }
        }

        pub open spec fn has_key(self, k: NodeKey) -> bool {
            canonical(k) && (decode(k) == self || decode(k) == self.exchanged())
        }
    }

    pub proof fn node_key_iff(a: Node, b: Node, p: NodeKey, q: NodeKey)
        requires a.has_key(p), b.has_key(q),
        ensures
            (p == q) == (a == b || a.exchanged() == b),
            p == q ==> forall |value: spec_fn(Atom) -> int|
                #[trigger] a.sum(value) == b.sum(value),
    {
        if a == b || a.exchanged() == b {
            assert(decode(p) == decode(q) || decode(p).exchanged() == decode(q));
            assert(p[0] == q[0]);
            assert(p[1] == q[1] && p[2] == q[2] && p[3] == q[3] && p[4] == q[4]);
            assert(p[5] == q[5] && p[6] == q[6] && p[7] == q[7] && p[8] == q[8]);
            assert(ext_equal(p, q));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn predicate_node(n: Node) -> bool {
        match n {
            Node::Limb { op, high, .. } => op == Op::Sub && high,
            _ => false,
        }
    }
}

// A guard extends the accepted precondition prefix. The caller keeps the
// earlier nodes intact and passes the first position that still needs a check.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= nodes.len(), nodes.len() <= 4096,
        forall|j:int| 0 <= j < start ==> predicate_node(#[trigger] nodes@[j]),
    ensures
        r.is_ok() == (forall|j:int| 0 <= j < nodes.len() ==> predicate_node(#[trigger] nodes@[j])),
        r.is_ok() ==> r.unwrap() == nodes.len(),
        r.is_err() ==> r == Err(if guard { 3u64 } else { 2u64 }),
))]
pub(crate) fn predicate_end(nodes: &[Node], start: usize, guard: bool) -> Result<usize,u64> {
    let mut pos = start;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= nodes.len(), nodes.len() <= 4096,
            verus_proof_expr!(forall|j:int| 0 <= j < pos ==> predicate_node(#[trigger] nodes@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(nodes.len() - pos);
        let valid = pos < nodes.len() && nodes[pos].input_borrow();
        let [action,next] = generated_decl::omega_predicate_step([
            guard as u64, pos as u64, nodes.len() as u64, valid as u64,
        ]).1;
        match action {
            0 => return Ok(next as usize),
            1 => pos = next as usize,
            _ => return Err(action),
        }
    }
}

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == predicate_node(*self),
    ))]
    pub fn input_borrow(&self) -> bool {
        generated_ssa::omega_parts([self.ordered().0]).1[3] == 1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.0 <= 6, match self {
            Node::Binary(op, a, b) => r.0 == (if op == Op::Add { 0int } else { 3int })
                && r.1 == a && r.2 == b && r.3 == Atom::Param(0) && r.4 == Atom::Param(0),
            Node::Limb { op, x, y, carry, high } =>
                r.0 == (if op == Op::Add { 1int } else { 4int }) + high as int
                && r.1 == x && r.2 == y && r.3 == carry && r.4 == Atom::Param(0),
            Node::Select { left, right, yes, no } =>
                r.0 == 6 && r.1 == left && r.2 == right && r.3 == yes && r.4 == no,
        },
    ))]
    fn ordered(self) -> (u64, Atom, Atom, Atom, Atom) {
        let pad = Atom::Param(0);
        let (kind, sub, high, a, b, c, d) = match self {
            Node::Binary(op, a, b) => (0, matches!(op, Op::Sub), false, a, b, pad, pad),
            Node::Limb { op, x, y, carry, high } => (1, matches!(op, Op::Sub), high, x, y, carry, pad),
            Node::Select { left, right, yes, no } => (2, false, false, left, right, yes, no),
        };
        let tag = generated_ssa::omega_opcode([kind, sub as u64, high as u64]).1[0];
        (tag, a, b, c, d)
    }

    // The caller must discharge the returned zero obligation before
    // concluding that either output of a subtraction vanishes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == match self {
                Node::Binary(Op::Sub, a, b) if a == b => Some(Atom::Const(0)),
                Node::Limb { op: Op::Sub, x, y, carry, .. } if x == y => Some(carry),
                _ => None,
            },
            r.is_some() ==> forall|v: spec_fn(Atom) -> int|
                #[trigger] v(r.unwrap()) == 0 ==> match self {
                    Node::Binary(Op::Sub, x, y) => v(x) - v(y) == 0,
                    Node::Limb { op: Op::Sub, x, y, carry, .. } =>
                        v(x) - v(y) - v(carry) == 0,
                    _ => false,
                },
    ))]
    pub fn zero_source(self) -> Option<Atom> {
        let (tag, a, b, c, _) = self.ordered();
        let ((ta, a), (tb, b)) = (key(a), key(b));
        match generated_expr::omega_sub_zero([tag, ta, a, tb, b]).1[0] {
            1 => Some(Atom::Const(0)),
            2 => Some(c),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures self.has_key(r)))]
    pub fn lookup_key(self) -> NodeKey {
        let (tag, a, b, c, d) = self.ordered();
        let ((ta, a), (tb, b), (tc, c), (td, d)) = (key(a), key(b), key(c), key(d));
        generated_expr::omega_node_key([tag, ta, a, tb, b, tc, c, td, d]).1
    }
}

enum SumNode {
    Reject,
    Keep,
    Split(Atom, Atom),
}

#[cfg(verus_keep_ghost)]
verus! {
    // read interprets the contract over naturals before any word bound is assumed.
    pub open spec fn weight(term: (Atom, u64), read: spec_fn(Atom) -> nat) -> nat {
        read(term.0) * term.1 as nat
    }

    proof fn initial_weight(a: Atom, read: spec_fn(Atom) -> nat)
        ensures weight((a,0),read) == 0, weight((a,1),read) == read(a),
    {
        let n = read(a);
        assert(n * 0 == 0 && n * 1 == n) by(nonlinear_arith);
    }

    proof fn split_weight(n: u64, x: nat, y: nat)
        ensures (x + y) * n == x * n + y * n, n > 0 ==> x + y <= (x + y) * n,
    {
        assert((x + y) * n == x * n + y * n) by(nonlinear_arith);
        if n > 0 {
            assert(x + y <= (x + y) * n) by(nonlinear_arith)
                requires n > 0;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match node {
        Node::Binary(Op::Add, a, b) if (at < body && (left > 0 || right > 0))
            || (at >= body && left == 0 && right > 0) => SumNode::Split(a, b),
        _ if at < body => SumNode::Keep,
        _ => SumNode::Reject,
    }),
))]
fn sum_node(node: Node, at: usize, body: usize, left: u64, right: u64) -> SumNode {
    let (tag, a, b, _, _) = node.ordered();
    match generated_word::omega_sum_node([tag, at as u64, body as u64, left, right]).1[0] {
        2 => SumNode::Split(a, b),
        1 => SumNode::Keep,
        _ => SumNode::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match atom {
        Atom::Const(0) => Some(old),
        Atom::Temp(i) if i >= limit => None,
        _ if old + count <= u64::MAX => Some((old + count) as u64),
        _ => None,
    }),
        r.is_some() ==> forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 ==>
            #[trigger] weight((atom, r.unwrap()), read) ==
                weight((atom, old), read) + weight((atom, count), read),
))]
pub fn sum_source(atom: Atom, limit: usize, old: u64, count: u64) -> Option<u64> {
    let (tag, value) = key(atom);
    match generated_word::omega_sum_source([tag, value, limit as u64, old, count]).1[0] {
        1 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(atom == Atom::Const(0));
                assert forall|read: spec_fn(Atom) -> nat| read(Atom::Const(0)) == 0 implies
                    #[trigger] weight((atom, count), read) == 0 by {
                    assert(read(atom) == 0);
                    assert(read(atom) * count == 0) by(nonlinear_arith)
                        requires read(atom) == 0;
                }
            }
            Some(old)
        }
        2 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read: spec_fn(Atom) -> nat|
                    #[trigger] weight((atom, (old + count) as u64), read) ==
                        weight((atom, old), read) + weight((atom, count), read) by {
                    let x = read(atom);
                    assert(x * (old + count) == x * old + x * count) by(nonlinear_arith);
                }
            }
            Some(old + count)
        }
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (left == right)))]
fn sum_term(left: u64, right: u64) -> bool {
    generated_word::omega_sum_term([left, right]).1[0] == 1
}

// The directory only proposes a position. Before changing a row,
// check its source against the actual SSA operand, including its tag.
type SumRow = (Atom, u64, u64);
struct SumTable {
    slots: std::collections::BTreeMap<u128, usize>,
    rows: Vec<SumRow>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn contribution(row: SumRow, right: bool, read: spec_fn(Atom) -> nat) -> nat {
        weight((row.0, if right { row.2 } else { row.1 }), read)
    }

    spec fn total_weight(rows: Seq<SumRow>, right: bool, read: spec_fn(Atom) -> nat) -> nat
        decreases rows.len(),
    {
        if rows.len() == 0 { 0 }
        else { contribution(rows.last(), right, read) + total_weight(rows.drop_last(), right, read) }
    }

    proof fn change_weight(rows: Seq<SumRow>, i: int, row: SumRow,
                           right: bool, read: spec_fn(Atom) -> nat)
        requires 0 <= i < rows.len(),
        ensures total_weight(rows.update(i,row), right, read) + contribution(rows[i],right,read)
            == total_weight(rows,right,read) + contribution(row,right,read),
        decreases rows.len(),
    {
        let next = rows.update(i,row);
        if i + 1 == rows.len() {
            assert(ext_equal(next.drop_last(), rows.drop_last()));
        } else {
            assert(ext_equal(next.drop_last(), rows.drop_last().update(i,row)));
            change_weight(rows.drop_last(), i, row, right, read);
            assert(next.last() == rows.last());
        }
    }

    proof fn add_weight(rows: Seq<SumRow>, next: Seq<SumRow>, i: int, prior: SumRow,
                        row: SumRow, right: bool, read: spec_fn(Atom) -> nat)
        requires
            0 <= i <= rows.len(),
            if i < rows.len() {
                rows[i] == prior && next == rows.update(i,row)
            } else {
                prior.1 == 0 && prior.2 == 0 && (next == rows.push(row)
                    || (next == rows && row.1 == 0 && row.2 == 0))
            },
        ensures total_weight(next,right,read) + contribution(prior,right,read)
            == total_weight(rows,right,read) + contribution(row,right,read),
    {
        if i < rows.len() { change_weight(rows, i, row, right, read); }
        else {
            initial_weight(prior.0, read);
            assert(contribution(prior,right,read) == 0);
            if next == rows.push(row) {
                assert(ext_equal(next.drop_last(),rows));
                assert(next.last() == row);
                assert(total_weight(next,right,read)
                    == contribution(row,right,read) + total_weight(rows,right,read));
            } else {
                initial_weight(row.0, read);
                assert(contribution(row,right,read) == 0);
            }
        }
    }

    pub open spec fn zero_read(read: spec_fn(Atom) -> nat) -> bool { read(Atom::Const(0)) == 0 }

    pub open spec fn sum_interpretation(nodes: Seq<Node>, read: spec_fn(Atom) -> nat) -> bool {
        zero_read(read) && forall|j:int| 0 <= j < nodes.len() ==>
            match #[trigger] nodes[j] {
                Node::Binary(Op::Add, x, y) => read(Atom::Temp(j as usize)) == read(x) + read(y),
                _ => true,
            }
    }

    pub open spec fn sum_bounded(nodes: Seq<Node>, from: int, body: usize,
                                  written: Atom, read: spec_fn(Atom) -> nat) -> bool {
        forall|j:int| from <= j < nodes.len() && body <= j ==>
            (match #[trigger] nodes[j] { Node::Binary(Op::Add, _, _) => true, _ => false })
            && read(Atom::Temp(j as usize)) <= read(written)
    }

    proof fn equal_sums(rows: Seq<SumRow>, read: spec_fn(Atom) -> nat)
        requires forall|j:int| 0 <= j < rows.len() ==> (#[trigger] rows[j]).1 == rows[j].2,
        ensures total_weight(rows,false,read) == total_weight(rows,true,read),
        decreases rows.len(),
    {
        if rows.len() > 0 {
            equal_sums(rows.drop_last(),read);
            assert(rows.last().1 == rows.last().2);
        }
    }

    pub closed spec fn sum_state(rows: Seq<SumRow>, ns: Seq<Node>, i: int, body: usize,
                                x: Atom, y: Atom) -> bool {
        forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(ns,read) ==>
            total_weight(rows,false,read) == read(x) && total_weight(rows,true,read) == read(y)
            && sum_bounded(ns,i,body,y,read)
    }
}

impl SumTable {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> {
            let (i,l,b) = r.unwrap();
            (i == self.rows.len() && l == 0 && b == 0) ||
                (i < self.rows.len() && self.rows@[i as int] == (a,l,b))
        },
    ))]
    fn find(&self, a: Atom) -> Option<(usize, u64, u64)> {
        let (tag, id) = key(a);
        let k = ((tag as u128) << 64) | id as u128;
        let Some(&i) = self.slots.get(&k) else { return Some((self.rows.len(), 0, 0)); };
        if i >= self.rows.len() { return None; }
        let (stored, l, r) = self.rows[i];
        let (t, v) = key(stored);
        if generated_word::omega_same_key([tag, id, t, v]).1[0] != 1 { return None; }
        Some((i, l, r))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures ret.is_some() ==> forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) ==> {
            &&& total_weight(final(self).rows@, false, read)
                == total_weight(old(self).rows@, false, read) + weight((a,l), read)
            &&& total_weight(final(self).rows@, true, read)
                == total_weight(old(self).rows@, true, read) + weight((a,r), read)
        },
    ))]
    fn add(&mut self, a: Atom, limit: usize, l: u64, r: u64) -> Option<()> {
        let (i, left, right) = self.find(a)?;
        let row = (a, sum_source(a, limit, left, l)?, sum_source(a, limit, right, r)?);
        if i < self.rows.len() {
            self.rows[i] = row;
        } else if row.1 != 0 || row.2 != 0 {
            let (tag, id) = key(a);
            self.slots.insert(((tag as u128) << 64) | id as u128, i);
            self.rows.push(row);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) implies {
                &&& total_weight(self.rows@,false,read)
                    == total_weight(old(self).rows@,false,read) + weight((a,l),read)
                &&& total_weight(self.rows@,true,read)
                    == total_weight(old(self).rows@,true,read) + weight((a,r),read)
            } by {
                add_weight(old(self).rows@, self.rows@, i as int, (a,left,right), row, false, read);
                add_weight(old(self).rows@, self.rows@, i as int, (a,left,right), row, true, read);
            }
        }
        Some(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ret =>
        ensures ret.is_some() ==> {
            &&& i >= body ==> (match node { Node::Binary(Op::Add, _, _) => true, _ => false })
            &&& forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) &&
                (match node {
                    Node::Binary(Op::Add, a, b) => read(Atom::Temp(i)) == read(a) + read(b),
                    _ => true,
                }) ==> {
                &&& total_weight(final(self).rows@,false,read)
                    == total_weight(old(self).rows@,false,read)
                &&& total_weight(final(self).rows@,true,read)
                    == total_weight(old(self).rows@,true,read)
                &&& i >= body ==> read(Atom::Temp(i)) <= total_weight(old(self).rows@,true,read)
            }
        },
    ))]
    fn expand(&mut self, node: Node, i: usize, body: usize) -> Option<()> {
        let here = Atom::Temp(i);
        let (at, l, r) = self.find(here)?;
        match sum_node(node, i, body, l, r) {
            SumNode::Reject => None,
            SumNode::Keep => Some(()),
            SumNode::Split(a, b) => {
                self.rows[at] = (here, 0, 0);
                #[cfg(verus_keep_ghost)]
                let cleared: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(self.rows@));
                self.add(a, i, l, r)?;
                self.add(b, i, l, r)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read:spec_fn(Atom) -> nat| #[trigger] zero_read(read) &&
                        read(here) == read(a) + read(b) implies {
                        &&& total_weight(self.rows@,false,read)
                            == total_weight(old(self).rows@,false,read)
                        &&& total_weight(self.rows@,true,read)
                            == total_weight(old(self).rows@,true,read)
                        &&& i >= body ==> read(here) <= total_weight(old(self).rows@,true,read)
                    } by {
                        change_weight(old(self).rows@,at as int,(here,0,0),false,read);
                        change_weight(old(self).rows@,at as int,(here,0,0),true,read);
                        assert(total_weight(cleared@,true,read) + weight((here,r),read)
                            == total_weight(old(self).rows@,true,read));
                        assert(total_weight(self.rows@,false,read) == total_weight(cleared@,false,read)
                            + weight((a,l),read) + weight((b,l),read));
                        assert(total_weight(self.rows@,true,read) == total_weight(cleared@,true,read)
                            + weight((a,r),read) + weight((b,r),read));
                        split_weight(l,read(a),read(b));
                        split_weight(r,read(a),read(b));
                        assert(read(here) == read(a) + read(b));
                        assert(weight((here,l),read) == weight((a,l),read) + weight((b,l),read));
                        assert(weight((here,r),read) == weight((a,r),read) + weight((b,r),read));
                    }
                }
                Some(())
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> forall|read:spec_fn(Atom) -> nat|
            #[trigger] total_weight(self.rows@,false,read) == total_weight(self.rows@,true,read),
    ))]
    fn equal(&self) -> bool {
        let mut i = 0usize;
        while i < self.rows.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= self.rows.len(),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    (#[trigger] self.rows@[j]).1 == self.rows@[j].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.rows.len() - i,));
            let (_, l, r) = self.rows[i];
            if !sum_term(l, r) { return false; }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] total_weight(self.rows@,false,read)
                == total_weight(self.rows@,true,read) by { equal_sums(self.rows@,read); }
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> body <= nodes.len(),
        r ==> forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@, read) ==>
            read(checked) == read(written) && sum_bounded(nodes@,0,body,written,read),
))]
pub fn same_sum(nodes: &[Node], body: usize, checked: Atom, written: Atom) -> bool {
    let mut i = nodes.len();
    if body > i { return false; }
    let mut table = SumTable { slots: std::collections::BTreeMap::new(), rows: Vec::new() };
    #[cfg(verus_keep_ghost)]
    let empty: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(table.rows@));
    if table.add(checked, body, 1, 0).is_none() { return false; }
    #[cfg(verus_keep_ghost)]
    let left: Ghost<Seq<SumRow>> = verus_exec_expr!(Ghost(table.rows@));
    if table.add(written, i, 0, 1).is_none() { return false; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@,read) implies
            total_weight(table.rows@,false,read) == read(checked)
            && total_weight(table.rows@,true,read) == read(written)
            && sum_bounded(nodes@,i as int,body,written,read) by {
            assert(zero_read(read));
            initial_weight(checked,read);
            initial_weight(written,read);
            assert(total_weight(empty@,false,read) == 0 && total_weight(empty@,true,read) == 0);
            assert(total_weight(left@,false,read) == read(checked));
            assert(total_weight(left@,true,read) == 0);
            assert(total_weight(table.rows@,false,read)
                == total_weight(left@,false,read) + weight((written,0),read));
            assert(total_weight(table.rows@,true,read)
                == total_weight(left@,true,read) + weight((written,1),read));
            assert(weight((written,1),read) == read(written));
        }
    }
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= nodes.len(),
            verus_proof_expr!(sum_state(table.rows@, nodes@, i as int, body, checked, written)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        i -= 1;
        if table.expand(nodes[i], i, body).is_none() { return false; }
    }
    table.equal()
}

pub enum WordView {
    Exact,
    Source(Atom),
    Operation(NodeKey),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn root_of(a: Atom, roots: Seq<Atom>) -> Atom {
        match a {
            Atom::Temp(i) if i < roots.len() => roots[i as int],
            _ => a,
        }
    }

    pub open spec fn rooted(n: Node, roots: Seq<Atom>) -> Node {
        match n {
            Node::Binary(op, x, y) => Node::Binary(op, root_of(x, roots), root_of(y, roots)),
            Node::Select { left, right, yes, no } => Node::Select {
                left: root_of(left, roots), right: root_of(right, roots),
                yes: root_of(yes, roots), no: root_of(no, roots),
            },
            _ => n,
        }
    }

    pub open spec fn word_value(n: Node, read: spec_fn(Atom) -> u64) -> int {
        match n {
            Node::Binary(Op::Add, x, y) => read(x) + read(y),
            Node::Binary(Op::Sub, x, y) => read(x) - read(y),
            Node::Select { left, right, yes, no } =>
                if read(left) <= read(right) { read(yes) as int } else { read(no) as int },
            Node::Limb { .. } => 0, // Excluded from alternate lookups.
        }
    }

    // An appended representative may point anywhere in the earlier prefix.
    pub open spec fn represents(roots: Seq<Atom>, read: spec_fn(Atom) -> u64) -> bool {
        forall|i: usize| i < roots.len() ==> read(Atom::Temp(i)) == read(#[trigger] roots[i as int])
    }

    pub proof fn root_value(a: Atom, roots: Seq<Atom>, read: spec_fn(Atom) -> u64)
        requires represents(roots, read),
        ensures read(root_of(a, roots)) == read(a),
    {
        if let Atom::Temp(i) = a {
            if i < roots.len() { assert(read(Atom::Temp(i)) == read(roots[i as int])); }
        }
    }

    // Two complete keys from different prefixes have the same decoding.
    // Only addition can have exchanged arguments.
    pub proof fn keyed_word(n: Node, roots: Seq<Atom>, k: NodeKey, read: spec_fn(Atom) -> u64)
        requires represents(roots, read), rooted(n, roots).has_key(k),
        ensures word_value(n, read) == word_value(decode(k), read),
    {
        match n {
            Node::Binary(_, x, y) => { root_value(x, roots, read); root_value(y, roots, read); },
            Node::Select { left, right, yes, no } => {
                root_value(left, roots, read); root_value(right, roots, read);
                root_value(yes, roots, read); root_value(no, roots, read);
            },
            _ => {},
        }
    }

    pub open spec fn reads_literals(read: spec_fn(Atom) -> u64) -> bool {
        forall|v:u64| #[trigger] read(Atom::Const(v)) == v
    }

    // The same interpretation is used for every prefix. Arithmetic obligations
    // are discharged by validate, including computations with a zero result.
    pub open spec fn reads_body(body: Seq<Node>, count: int, read: spec_fn(Atom) -> u64) -> bool {
        0 <= count <= body.len() && reads_literals(read) &&
        forall|i:usize| i < count && !(body[i as int] is Limb) ==>
            read(Atom::Temp(i)) == word_value(#[trigger] body[i as int],read)
    }

    pub open spec fn indexed(rows: Seq<(NodeKey,usize)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|j:int| 0 <= j < rows.len() ==>
            read(Atom::Temp(#[trigger] rows[j].1)) == word_value(decode(rows[j].0),read)
    }

    impl Words {
        pub closed spec fn representatives(&self) -> Seq<Atom> { self.roots@ }
        pub closed spec fn faithful(&self, body: Seq<Node>) -> bool {
            forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body,p,read) ==>
                if p < self.roots.len() { represents(self.roots@.take(p),read) }
                else { self.reflects(read) }
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.index.valid()
            &&& self.index.entries().len() <= self.roots.len()
            &&& forall|j:int| 0 <= j < self.index.entries().len() ==>
                self.index.entries()[j].1 < self.roots.len()
        }
        pub closed spec fn reflects(&self, read: spec_fn(Atom) -> u64) -> bool {
            represents(self.roots@,read) && indexed(self.index.entries(),read)
        }
    }

    proof fn extend_index(
        old_rows: Seq<(NodeKey,usize)>, rows: Seq<(NodeKey,usize)>, k: NodeKey,
        i: usize, slot: usize, read: spec_fn(Atom) -> u64,
    )
        requires indexed(old_rows,read), read(Atom::Temp(i)) == word_value(decode(k),read),
            (rows == old_rows && exists|j:int| 0 <= j < old_rows.len() && old_rows[j] == (k,slot))
                || (rows == old_rows.push((k,i)) && slot == i),
        ensures indexed(rows,read), read(Atom::Temp(slot)) == read(Atom::Temp(i)),
    {
        if rows == old_rows {
            let j = choose|j:int| 0 <= j < old_rows.len() && old_rows[j] == (k,slot);
            assert(read(Atom::Temp(old_rows[j].1)) == word_value(decode(old_rows[j].0),read));
        } else {
            assert forall|j:int| 0 <= j < rows.len() implies
                read(Atom::Temp(#[trigger] rows[j].1)) == word_value(decode(rows[j].0),read) by {
                if j < old_rows.len() { assert(old_rows[j] == rows[j]); }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == root_of(a, roots@),
))]
pub fn word_root(a: Atom, roots: &[Atom]) -> Atom {
    match a {
        Atom::Temp(i) if i < roots.len() => roots[i],
        _ => a,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if root_of(x, roots@) == root_of(y, roots@) {
        (root_of(x, roots@), root_of(y, roots@))
    } else { (x, y) }),
        forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@, read) ==>
            read(r.0) == read(x) && read(r.1) == read(y),
))]
pub fn word_equation(x: Atom, y: Atom, roots: &[Atom]) -> (Atom, Atom) {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@, read) implies
            read(root_of(x, roots@)) == read(x) && read(root_of(y, roots@)) == read(y) by {
            root_value(x, roots@, read);
            root_value(y, roots@, read);
        }
    }
    let (a, b) = (word_root(x, roots), word_root(y, roots));
    if same_bound((a, b), (b, a)) { (a, b) } else { (x, y) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        WordView::Source(a) => !matches!(n, Node::Limb { .. }) &&
            forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@,read)
                && reads_literals(read) ==> read(a) == word_value(n,read),
        WordView::Exact => matches!(n, Node::Limb { .. }),
        WordView::Operation(k) => !matches!(n, Node::Limb { .. }) && rooted(n,roots@).has_key(k),
    },
))]
fn word_view(n: Node, roots: &[Atom]) -> WordView {
    let (tag, x, y, c, d) = n.ordered();
    let (left, right) = (word_root(x, roots), word_root(y, roots));
    let (a, b) = (key(left), key(right));
    let action = generated_wiring::omega_neutral([tag, a.0, a.1, b.0, b.1]).1[0];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|read: spec_fn(Atom) -> u64| #[trigger] represents(roots@,read)
            implies read(left) == read(x) && read(right) == read(y)
                && read(root_of(c,roots@)) == read(c) && read(root_of(d,roots@)) == read(d) by {
            root_value(x,roots@,read);
            root_value(y,roots@,read);
            root_value(c,roots@,read);
            root_value(d,roots@,read);
        }
    }
    match action {
        1 => WordView::Source(left),
        2 => WordView::Source(right),
        3 => WordView::Operation(decode_node(tag, left, right,
            word_root(c, roots), word_root(d, roots)).lookup_key()),
        4 => WordView::Source(Atom::Const(0)),
        5 => WordView::Source(word_root(c, roots)),
        6 => WordView::Source(word_root(d, roots)),
        _ => WordView::Exact,
    }
}

pub struct Words {
    pub(crate) roots: Vec<Atom>,
    index: NodeIndex,
}

impl Words {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).roots.len() < 4096,
        ensures final(self).valid(), final(self).roots.len() == old(self).roots.len()+1,
            final(self).roots@.drop_last() == old(self).roots@,
            forall|read: spec_fn(Atom) -> u64| #[trigger] old(self).reflects(read)
                && reads_literals(read) && (!matches!(n, Node::Limb { .. }) ==>
                    read(Atom::Temp(old(self).roots.len())) == word_value(n,read))
                ==> final(self).reflects(read),
    ))]
    fn push(&mut self, n: Node) {
        let i = self.roots.len();
        let view = word_view(n, &self.roots);
        let next = match view {
            WordView::Exact => Atom::Temp(i),
            WordView::Source(a) => a,
            WordView::Operation(k) => Atom::Temp(self.index.first(k,i)),
        };
        self.roots.push(next);
        #[cfg(verus_keep_ghost)]
        proof! {
            let rows = self.index.entries();
            let before = old(self).index.entries();
            assert forall|j:int| 0 <= j < rows.len() implies rows[j].1 < self.roots.len() by {
                if j < before.len() { assert(rows[j] == before[j]); }
            }
            assert forall|read: spec_fn(Atom) -> u64| #[trigger] old(self).reflects(read)
                && reads_literals(read) && (!matches!(n, Node::Limb { .. }) ==>
                    read(Atom::Temp(i)) == word_value(n,read)) implies self.reflects(read) by {
                if let WordView::Operation(k) = view {
                    keyed_word(n,old(self).roots@,k,read);
                    let slot = match next { Atom::Temp(j) => j, _ => i };
                    extend_index(before,rows,k,i,slot,read);
                }
                assert forall|j:usize| j < self.roots.len() implies
                    read(Atom::Temp(j)) == read(#[trigger] self.roots@[j as int]) by {
                    if j < i { assert(self.roots@[j as int] == old(self).roots@[j as int]); }
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body.len() <= 4096,
    ensures r.valid(), r.representatives().len() == body.len(),
        forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body@,p,read) ==>
            represents(r.representatives().take(p),read) && (p == body.len() ==> r.reflects(read)),
))]
pub fn words(body: &[Node]) -> Words {
    let mut words = Words { roots: Vec::with_capacity(body.len()), index: node_index() };
    while words.roots.len() < body.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            words.roots.len() <= body.len(), body.len() <= 4096,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(words.faithful(body@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.len()-words.roots.len(),));
        let i = words.roots.len();
        let node = body[i];
        words.push(node);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p:int,read: spec_fn(Atom) -> u64| #[trigger] reads_body(body@,p,read)
                implies if p < words.roots.len() { represents(words.roots@.take(p),read) }
                else { words.reflects(read) } by {
                if p <= i {
                    let before = words.roots@.drop_last();
                    assert(ext_equal(words.roots@.take(p), before.take(p)));
                    if p == i { assert(ext_equal(before.take(p), before)); }
                } else if !matches!(node, Node::Limb { .. }) {
                    assert(read(Atom::Temp(i)) == word_value(body@[i as int],read));
                }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(words.roots@.take(body.len() as int), words.roots@)); }
    words
}

impl Words {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Lookup::Direct => true,
            Lookup::Source(a) => !matches!(n, Node::Limb { .. }) &&
                forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                && reads_literals(read) ==> read(a) == word_value(n,read),
            Lookup::Equivalent(i) => !matches!(n, Node::Limb { .. }) && i < self.representatives().len() &&
                forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                    ==> read(Atom::Temp(i)) == word_value(n,read),
            _ => false,
        },
    ))]
    fn lookup(&self, n: Node) -> Lookup {
        match word_view(n,&self.roots) {
            WordView::Exact => Lookup::Direct,
            WordView::Source(a) => Lookup::Source(a),
            WordView::Operation(k) => match self.index.get(&k) {
                None => Lookup::Direct,
                Some(i) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let rows = self.index.entries();
                        let j = choose|j:int| 0 <= j < rows.len() && rows[j] == (k,i);
                        assert forall|read: spec_fn(Atom) -> u64| #[trigger] self.reflects(read)
                            implies read(Atom::Temp(i)) == word_value(n,read) by {
                            keyed_word(n,self.roots@,k,read);
                            assert(read(Atom::Temp(rows[j].1)) == word_value(decode(rows[j].0),read));
                        }
                    }
                    Lookup::Equivalent(i)
                }
            },
        }
    }
}

/// Convert the generated one-based decision to a zero-based storage index.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (slot <= 4096 && first <= 4096 && limit <= 4096 &&
            if bind { slot == 0 && limit < 4096 } else { first < slot <= limit }),
        r.is_some() && bind ==> r.unwrap() == limit,
        r.is_some() && !bind ==> first <= r.unwrap() < limit && r.unwrap() + 1 == slot,
))]
pub fn symbol_slot(slot: usize, first: usize, limit: usize, bind: bool) -> Option<usize> {
    if slot > 4096 || first > 4096 || limit > 4096 { return None; }
    let (_, [id]) = generated_expr::omega_symbol([
        slot as u64, first as u64, limit as u64, if bind {1} else {0},
    ]);
    if id == 0 { None } else { Some((id - 1) as usize) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeForm {
    Invalid,
    Alias,
    U64,
    Natural,
    Register,
    SizedRegister,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if i < word.len() { word@[i as int] as int } else { 0int }),
))]
fn decl_byte(word: &[u8], i: usize) -> u64 {
    if i < word.len() { word[i] as u64 } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        1 <= raw.len() <= 9 ==> 7 <= r <= 1083 &&
            r == raw@[0] + 3 * raw@[raw.len() - 1] + 7 * raw.len(),
        raw.len() == 0 || raw.len() > 9 ==> r == 0,
))]
pub fn word_slot(raw: &[u8]) -> usize {
    generated_terminal::omega_word_slot([
        raw.len() as u64, decl_byte(raw, 0), decl_byte(raw, raw.len().saturating_sub(1)),
    ]).1[0] as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (1 <= raw.len() <= 9 && raw@ == word@),
))]
pub fn word_match(raw: &[u8], word: &[u8]) -> bool {
    let (_, [exact]) = generated_terminal::omega_word_match([
        raw.len() as u64, decl_byte(raw, 0), decl_byte(raw, 1), decl_byte(raw, 2),
        decl_byte(raw, 3), decl_byte(raw, 4), decl_byte(raw, 5),
        decl_byte(raw, 6), decl_byte(raw, 7), decl_byte(raw, 8),
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
        decl_byte(word, 3), decl_byte(word, 4), decl_byte(word, 5),
        decl_byte(word, 6), decl_byte(word, 7), decl_byte(word, 8),
    ]);
    #[cfg(verus_keep_ghost)]
    proof! {
        if exact == 1 {
            assert forall|i: int| 0 <= i < raw.len() implies
                #[trigger] raw@[i] == word@[i] by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 ||
                    i == 5 || i == 6 || i == 7 || i == 8);
            }
            vstd::assert_seqs_equal!(raw@, word@);
        }
    }
    exact == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn precedes_at(a: Seq<u8>, b: Seq<u8>, i: int) -> bool {
        0 <= i <= a.len() && i < b.len()
            && (forall|j: int| 0 <= j < i ==> a[j] == b[j])
            && (i == a.len() || a[i] < b[i])
    }

    pub open spec fn precedes(a: Seq<u8>, b: Seq<u8>) -> bool {
        exists|i: int| #[trigger] precedes_at(a, b, i)
    }

    proof fn name_decided(a: Seq<u8>, b: Seq<u8>, i: int, order: u64)
        requires 0 <= i <= a.len(), i <= b.len(),
            forall|j: int| 0 <= j < i ==> a[j] == b[j],
            order <= 2,
            order == 0 ==> i == a.len() && i == b.len(),
            order == 1 ==> precedes_at(a, b, i),
            order == 2 ==> precedes_at(b, a, i),
        ensures (order == 0) == (a == b),
            (order == 1) == precedes(a, b), (order == 2) == precedes(b, a),
    {
        if order == 0 { vstd::assert_seqs_equal!(a, b); }
        assert forall|j: int| #[trigger] precedes_at(a, b, j) implies order == 1 by {
            if i < j { assert(a[i] == b[i]); }
        }
        assert forall|j: int| #[trigger] precedes_at(b, a, j) implies order == 2 by {
            if i < j { assert(a[i] == b[i]); }
        }
    }
}

/// Values keep declaration order. Only the compact row numbers move on insertion.
#[cfg_attr(not(verus_keep_ghost), derive(Clone))]
pub struct Symbols<T> {
    keys: Vec<Vec<u8>>,
    order: Vec<u16>,
    pub values: Vec<T>,
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn name_transitive(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
        requires precedes(a,b), precedes(b,c),
        ensures precedes(a,c),
    {
        let i = choose|i: int| precedes_at(a,b,i);
        let j = choose|j: int| precedes_at(b,c,j);
        if i < j {
            assert(b[i] == c[i]);
            assert(precedes_at(a,c,i));
        } else if i == j {
            assert(precedes_at(a,c,i));
        } else {
            assert(a[j] == b[j]);
            assert(precedes_at(a,c,j));
        }
    }

    impl<T> Symbols<T> {
        pub closed spec fn at(&self, i: int) -> Seq<u8> { self.keys@[self.order@[i] as int]@ }
        closed spec fn listed(&self, i: int) -> bool {
            exists|j: int| 0 <= j < self.order.len() && #[trigger] self.order@[j] == i
        }
        pub closed spec fn valid(&self) -> bool {
            &&& self.values.len() == self.keys.len() == self.order.len() <= 4096
            &&& forall|i: int| 0 <= i < self.order.len() ==>
                self.order@[i] < self.keys.len()
            &&& forall|i: int| 0 <= i < self.keys.len() ==> self.listed(i)
            &&& forall|i: int, j: int| 0 <= i < j < self.order.len() ==>
                precedes(#[trigger] self.at(i), #[trigger] self.at(j))
        }

        closed spec fn gap(&self, key: Seq<u8>, p: int) -> bool {
            &&& 0 <= p <= self.order.len()
            &&& forall|i:int| 0 <= i < p ==> precedes(self.at(i), key)
            &&& forall|i:int| p <= i < self.order.len() ==> precedes(key, self.at(i))
        }

        proof fn locate(&self, n: int) -> (p: int)
            requires self.valid(), 0 <= n < self.keys.len(),
            ensures 0 <= p < self.order.len(), self.order@[p] == n,
        {
            assert(self.listed(n));
            choose|p:int| 0 <= p < self.order.len() && self.order@[p] == n
        }

        proof fn unique(&self, p: int, i: int)
            requires self.valid(), 0 <= p < self.order.len(), 0 <= i < self.order.len(),
                self.at(i) == self.at(p),
            ensures i == p,
        {
            if i != p {
                assert(precedes(self.at(i), self.at(i)));
                let k = choose|k:int| precedes_at(self.at(i),self.at(i),k);
            }
        }

        proof fn absent(&self, key: Seq<u8>, p: int)
            requires self.valid(), self.gap(key,p),
            ensures forall|i:int| 0 <= i < self.keys.len() ==> self.keys@[i]@ != key,
        {
            assert forall|i:int| 0 <= i < self.keys.len() implies self.keys@[i]@ != key by {
                let j = self.locate(i);
                if self.at(j) == key {
                    assert(precedes(key,key));
                    let k = choose|k:int| precedes_at(key,key,k);
                }
            }
        }
        pub closed spec fn contains(&self, key: Seq<u8>) -> bool {
            exists|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == key
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.values.len() == 0,
))]
pub(crate) fn symbols<T>() -> Symbols<T> {
    Symbols { keys: Vec::new(), order: Vec::new(), values: Vec::new() }
}

impl<T> Symbols<T> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures match r {
            Ok(i) => i < self.order.len() && self.at(i as int) == key@,
            Err(p) => self.gap(key@, p as int),
        },
    ))]
    fn find(&self, key: &[u8]) -> Result<usize, usize> {
        let (mut lo, mut hi) = (0usize, self.order.len());
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                lo <= hi, hi <= self.order.len(),
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> precedes(self.at(i), key@)),
                verus_proof_expr!(forall|i:int| hi <= i < self.order.len() ==> precedes(key@, self.at(i))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = (lo+hi)/2;
            let row = self.order[mid] as usize;
            let cmp = name_order(key, &self.keys[row]);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 { return Ok(mid); }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies precedes(self.at(i), key@) by {
                    if cmp == 2 && i < mid { name_transitive(self.at(i), self.at(mid as int), key@); }
                }
                assert forall|i:int| b <= i < self.order.len() implies precedes(key@, self.at(i)) by {
                    if cmp == 1 && mid < i { name_transitive(key@, self.at(mid as int), self.at(i)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        Err(lo)
    }


    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            r.is_some() ==> 1 <= r.unwrap() <= self.values.len()
                && self.keys@[r.unwrap()-1]@ == name.spec_bytes(),
            forall|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name.spec_bytes()
                ==> r == Some((i+1) as usize),
    ))]
    pub(crate) fn slot(&self, name: &str) -> Option<usize> {
        match self.find(name.as_bytes()) {
            Ok(p) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|i:int| 0 <= i < self.keys.len()
                        && #[trigger] self.keys@[i]@ == name.spec_bytes()
                        implies self.order@[p as int] == i by {
                        let j = self.locate(i);
                        self.unique(j, p as int);
                    }
                }
                Some(self.order[p] as usize + 1)
            }
            Err(_p) => {
                #[cfg(verus_keep_ghost)]
                proof! { self.absent(name.spec_bytes(),_p as int); }
                None
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            forall|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name.spec_bytes()
                ==> *r.unwrap() == self.values@[i],
    ))]
    pub(crate) fn get(&self, name: &str) -> Option<&T> {
        let slot = self.slot(name)?;
        let index = symbol_slot(slot, 0, self.values.len(), false)?;
        Some(&self.values[index])
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).keys.len() < 4096, old(self).gap(key@, p as int),
        ensures final(self).valid(), final(self).keys@ == old(self).keys@.push(key),
            final(self).values@ == old(self).values@.push(value),
    ))]
    fn insert(&mut self, p: usize, key: Vec<u8>, value: T) {
        let n = self.keys.len();
        self.keys.push(key);
        self.values.push(value);
        self.order.insert(p, n as u16);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < self.order.len() implies
                self.order@[i] < self.keys.len() && self.at(i) == (
                    if i == p { key@ } else { old(self).at(if i < p { i } else { i-1 }) }
                ) by {
                if i != p {
                    let j = if i < p { i } else { i-1 };
                    assert(self.order@[i] == old(self).order@[j]);
                }
            }
            assert forall|i:int| 0 <= i < self.keys.len() implies self.listed(i) by {
                if i == n {
                    assert(self.order@[p as int] == i);
                } else {
                    let j = old(self).locate(i);
                    assert(self.order@[if j < p {j} else {j+1}] == i);
                }
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                precedes(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                if i != p && j != p {
                    assert(precedes(old(self).at(if i < p { i } else { i-1 }),
                        old(self).at(if j < p { j } else { j-1 })));
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(),
            r.is_some() == (!old(self).contains(name@) && old(self).values.len() < 4096),
            r.is_none() ==> *old(self) == *final(self),
            r.is_some() ==> r.unwrap() == old(self).values.len()
                && final(self).keys@ == old(self).keys@.push(name)
                && final(self).values@ == old(self).values@.push(value),
    ))]
    pub(crate) fn bind(&mut self, name: Vec<u8>, value: T) -> Option<usize> {
        self.try_bind(name,value).ok()
    }

    // Report the rejected key without copying every successful insertion.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(),
            r.is_ok() == (!old(self).contains(name@) && old(self).values.len() < 4096),
            r.is_err() ==> *old(self) == *final(self) && r.unwrap_err() == name,
            r.is_ok() ==> r.unwrap() == old(self).values.len()
                && final(self).keys@ == old(self).keys@.push(name)
                && final(self).values@ == old(self).values@.push(value),
    ))]
    fn try_bind(&mut self, name: Vec<u8>, value: T) -> Result<usize,Vec<u8>> {
        let p = match self.find(&name) {
            Ok(_) => return Err(name),
            Err(p) => p,
        };
        #[cfg(verus_keep_ghost)]
        proof! { self.absent(name@,p as int); }
        let Some(i) = symbol_slot(0, 0, self.values.len(), true) else { return Err(name) };
        self.insert(p, name, value);
        Ok(i)
    }
}

/// Scan only the shared prefix. A zero byte is part of the name.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (a@ == b@),
        (r == 1) == precedes(a@, b@), (r == 2) == precedes(b@, a@),
))]
pub fn name_order(a: &[u8], b: &[u8]) -> u64 {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= a.len(), i <= b.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> a@[j] == b@[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((a.len() - i,));
        if i == a.len() || i == b.len() {
            let order = generated_terminal::omega_name_order([a.len() as u64, b.len() as u64]).1[0];
            #[cfg(verus_keep_ghost)]
            proof! { name_decided(a@, b@, i as int, order); }
            return order;
        }
        let order = generated_terminal::omega_name_order([a[i] as u64, b[i] as u64]).1[0];
        if order != 0 {
            #[cfg(verus_keep_ghost)]
            proof! { name_decided(a@, b@, i as int, order); }
            return order;
        }
        i += 1;
    }
}

/// The generated stream selects the fragment, ordinal and word boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires g <= 3, i <= 128, 1 <= n <= 33,
    ensures g <= r[0] <= g + 1, r[1] <= 128, 1 <= r[2] <= 34,
        r[0] == g ==> r[1] == i + 1,
        r[0] != g ==> r[1] == 0 && r[5] == 0,
        r[3] == (if g == 0 { 0int } else if g == 3 { 2 } else { 1 }),
        r[4] == n, r[5] <= 255,
        r[2] == (if r[0] > g && g != 1 { 1int } else if r[5] == 0 { n+1 } else { n as int }),
))]
fn dictionary_step(g: u64, i: u64, n: u64) -> [u64; 6] {
    let (_, [c]) = generated_scanner::omega_spelling([g, i]);
    generated_scanner::omega_dictionary([g, i, n, c]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> r.unwrap().valid(),
))]
pub fn grammar() -> Option<Vocabulary> {
    let mut words = vocabulary(57);
    let mut buf = Vec::new();
    let (mut g, mut i, mut n) = (0, 0, 1);
    while g < 4 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            g <= 4, i <= 128, 1 <= n, n <= 34, buf.len() <= 9,
            verus_proof_expr!(words.valid()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4 - g, 128 - i));
        if n > 33 { return None; }
        let [group, at, next, table, pos, byte] = dictionary_step(g, i, n);
        if byte == 0 {
            if !words.register(&buf, table as usize, pos as usize) { return None; }
            buf.clear();
        } else {
            if buf.len() == 9 { return None; }
            buf.push(byte as u8);
        }
        g = group;
        i = at;
        n = next;
    }
    Some(words)
}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub struct Look {
    pub sep: u8,
    pub arrow: bool,
    pub open: bool,
    pub flag: bool,
    pub witness: bool,
    pub comma: bool,
}

const WORD_SLOTS: usize = 1084;

pub struct Vocabulary {
    slots: [u8; WORD_SLOTS],
    entries: Vec<(Vec<u8>, [u8; 3])>,
    reverse: [u8; 102],
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Vocabulary {
        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.entries.len() <= 256
            &&& self.slots[0] == 0
            &&& self.entries@[0].0.len() == 0
            &&& forall|j: int| 0 <= j < 102 ==> (#[trigger] self.reverse[j]) < self.entries.len()
            &&& forall|t: int, p: int| 0 <= t < 3 && 0 <= p < 34 &&
                (#[trigger] self.reverse[34*t+p]) != 0 ==>
                p > 0 && 1 <= self.spelling(34*t+p).len() <= 9 && self.marks(self.spelling(34*t+p))[t] == p
            &&& forall|i: int| 0 <= i < 1084 ==> (#[trigger] self.slots[i]) < self.entries.len()
            &&& forall|i: int| 0 <= i < self.entries.len() ==> {
                let m = (#[trigger] self.entries@[i]).1;
                m[0] <= 20 && m[1] <= 33 && m[2] <= 3
            }
        }

        pub closed spec fn spelling(&self, k: int) -> Seq<u8> {
            self.entries@[self.reverse[k] as int].0@
        }

        pub closed spec fn marks(&self, raw: Seq<u8>) -> [u64; 3] {
            let slot = if 1 <= raw.len() <= 9 {
                raw[0] + 3 * raw[raw.len()-1] + 7 * raw.len()
            } else { 0int };
            let id = self.slots[slot];
            let (word, m) = self.entries@[id as int];
            if id != 0 && 1 <= raw.len() <= 9 && raw == word@ {
                [m[0] as u64, m[1] as u64, m[2] as u64]
            } else { [0u64,0,0] }
        }
    }

    pub open spec fn looks_like(t: Look, mark: u64, extra: u64) -> bool {
        &&& t.sep == (if mark == 5 { b')' } else if mark == 8 { b',' }
            else if mark == 9 { b'[' } else if mark == 10 { b']' } else { 0u8 })
        &&& t.arrow == (extra == 1)
        &&& t.open == (mark == 1)
        &&& t.flag == (extra == 2)
        &&& t.witness == (extra == 3)
        &&& t.comma == (mark == 8)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), forall|raw: Seq<u8>| #[trigger] r.marks(raw) == [0u64,0,0],
))]
pub fn vocabulary(capacity: usize) -> Vocabulary {
    let mut entries = Vec::with_capacity(capacity);
    entries.push((Vec::new(), [0u8; 3]));
    Vocabulary { slots: [0; WORD_SLOTS], entries, reverse: [0; 102] }
}

impl Vocabulary {

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires old(self).valid(),
        ensures
            final(self).valid(),
            !ok ==> *final(self) == *old(self),
            ok ==> table < 3 && 0 < pos <= 33 &&
                final(self).marks(raw@)[table as int] == pos &&
                final(self).spelling(table*34 + pos) == raw@,
            ok ==> forall|j:int| 0 <= j < 102 && j != table*34 + pos ==>
                #[trigger] final(self).spelling(j) == old(self).spelling(j),
            ok ==> forall|k: int| 0 <= k < 3 && k != table ==>
                #[trigger] final(self).marks(raw@)[k] == old(self).marks(raw@)[k],
    ))]
    pub fn register(&mut self, raw: &[u8], table: usize, pos: usize) -> bool {
        let slot = word_slot(raw);
        if slot == 0 { return false; }
        let id = self.slots[slot] as usize;
        let current = if id == 0 {
            if self.entries.len() >= 256 { return false; }
            [0u8; 3]
        } else {
            if !word_match(raw, &self.entries[id].0) { return false; }
            self.entries[id].1
        };
        let (_, [ok, a, b, c]) = generated_terminal::omega_register([
            table as u64, pos as u64, current[0] as u64, current[1] as u64, current[2] as u64,
        ]);
        if ok == 0 { return false; }
        let index = table * 34 + pos;
        if self.reverse[index] != 0 { return false; }
        let marks = [a as u8, b as u8, c as u8];
        let key = if id == 0 {
            let next = self.entries.len();
            let mut word = Vec::new();
            word.extend_from_slice(raw);
            self.entries.push((word, marks));
            self.slots[slot] = next as u8;
            next
        } else {
            self.entries[id].1 = marks;
            id
        };
        self.reverse[index] = key as u8;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(old(self).marks(raw@)[table as int] == 0);
            assert(self.slots[slot as int] == key);
            assert(self.entries@[key as int].0@ == raw@);
            assert(self.entries@[key as int].1[table as int] == pos);
            assert(self.spelling(index as int) == raw@);
            assert(self.marks(raw@)[table as int] == pos);
            assert forall|t: int, p: int| 0 <= t < 3 && 0 <= p < 34 &&
                (#[trigger] self.reverse[34*t+p]) != 0 implies
                p > 0 && 1 <= self.spelling(34*t+p).len() <= 9 && self.marks(self.spelling(34*t+p))[t] == p by {
                let k = 34*t+p;
                if k != index {
                    let prev = old(self).spelling(k);
                    assert(old(self).reverse[k] != 0);
                    assert(old(self).marks(prev)[t] == p);
                    assert(self.spelling(k) == prev);
                    if prev == raw@ {
                        assert(t != table);
                    } else {
                        assert(self.marks(prev) == old(self).marks(prev));
                    }
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), table < 3, pos <= 33,
        ensures r@ == self.spelling(table*34 + pos),
            r.len() > 0 ==> self.marks(r@)[table as int] == pos,
    ))]
    pub fn word(&self, table: usize, pos: usize) -> &[u8] {
        let id = self.reverse[table * 34 + pos];
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = 34 * (table as int) + pos;
            assert(self.reverse[k] == id);
            if id != 0 {
                assert(self.marks(self.spelling(k))[table as int] == pos);
            }
        }
        &self.entries[id as usize].0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.0 == self.marks(raw@), r.0[0] <= 20, r.0[1] <= 33, r.0[2] <= 3,
            looks_like(r.1, r.0[0], r.0[2]),
    ))]
    pub fn recognize(&self, raw: &[u8]) -> ([u64; 3], Look) {
        let id = self.slots[word_slot(raw)];
        let m = self.entries[id as usize].1;
        let hit = id != 0 && word_match(raw, &self.entries[id as usize].0);
        let (_, [operand, body, extra, sep, arrow, open, flag, witness, comma]) =
            generated_terminal::omega_recognize([hit as u64, m[0] as u64, m[1] as u64, m[2] as u64]);
        ([operand, body, extra], Look { sep: sep as u8, arrow: arrow == 1, open: open == 1,
            flag: flag == 1, witness: witness == 1, comma: comma == 1 })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20,
    ensures r == (if shadow { 2int } else if kind == 1 && mark != 14 { 1 } else { 0 }),
))]
pub fn identifier(kind: u64, mark: u64, shadow: bool) -> u64 {
    generated_terminal::omega_identifier([kind, mark, shadow as u64]).1[0]
}

/// Padded slots succeed even at EOF. A failed match never moves the cursor.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos + left <= 4096, span <= 4096,
    ensures r.0 == (if want == 0 { 1int } else if left < span { 2 }
        else if seen != want { 0 } else { 1 }),
        r.1 == (if want != 0 && r.0 == 1 { span as int } else { 0 }),
        r.1 <= left, r.2 == pos + r.1, r.2 <= 4096,
))]
fn consume(pos: usize, left: usize, span: usize, want: u64, seen: u64) -> (u64, usize, usize) {
    let (_, [event, step, next]) = generated_terminal::omega_consume([
        pos as u64, left as u64, span as u64, want, seen,
    ]);
    (event, step as usize, next as usize)
}

#[derive(Clone, Copy)]
pub struct Cursor<'a> {
    pub tokens: &'a [Token<'a>],
    pub position: usize,
}

#[derive(Clone, Copy)]
pub enum Slot<'a> {
    Span,
    Body(u64),
    Operand(u64),
    Name(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn padding(s: Slot<'_>) -> bool {
        match s { Slot::Body(n) | Slot::Operand(n) => n == 0, _ => false }
    }

    pub open spec fn slot_matches(s: Slot<'_>, t: Seq<Token<'_>>) -> bool {
        match s {
            Slot::Span => true,
            Slot::Body(n) => t.len() > 0 && t[0].body == n,
            Slot::Operand(n) => t.len() > 0 && t[0].operand == n,
            Slot::Name(name) => t.len() > 0 && t[0].raw.spec_bytes() == name.spec_bytes(),
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            1 <= span <= 4096,
        ensures
            r.is_ok() == (padding(slot) || (span <= old(self).tokens.len()
                && slot_matches(slot, old(self).tokens@))),
            r.is_err() ==> *final(self) == *old(self)
                && r == Err(if span > old(self).tokens.len() { 2u64 } else { 0 }),
            r.is_ok() ==> {
                let n = if padding(slot) { 0int } else { span as int };
                &&& r.unwrap()@ == old(self).tokens@.take(n)
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
                &&& final(self).position == old(self).position + n
            },
            final(self).position + final(self).tokens.len() == old(self).position + old(self).tokens.len(),
    ))]
    pub fn take(&mut self, span: usize, slot: Slot<'_>) -> Result<&'a [Token<'a>], u64> {
        let ts = self.tokens;
        let (want, seen) = match slot {
            Slot::Span => (1, 1),
            Slot::Body(n) => (n, if ts.is_empty() { 0 } else { ts[0].body }),
            Slot::Operand(n) => (n, if ts.is_empty() { 0 } else { ts[0].operand }),
            Slot::Name(name) => (1, (!ts.is_empty() &&
                name_order(ts[0].raw.as_bytes(), name.as_bytes()) == 0) as u64),
        };
        let (event, step, next) = consume(self.position, ts.len(), span, want, seen);
        if event != 1 { return Err(event); }
        self.tokens = &ts[step..];
        self.position = next;
        Ok(&ts[..step])
    }

    // The delayed contract excludes the first opening brace. The main
    // cursor starts just past it and keeps the original absolute offset.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, open > 0,
        ensures match r {
            None => *final(self) == *old(self) && (forall|i: int| 0 <= i < old(self).tokens.len()
                ==> #[trigger] old(self).tokens[i].body != open),
            Some(post) => {
                let i = post.tokens.len() as int;
                &&& i < old(self).tokens.len()
                &&& post.position == old(self).position
                &&& post.tokens@ == old(self).tokens@.take(i)
                &&& old(self).tokens[i].body == open
                &&& (forall|k: int| 0 <= k < i ==> #[trigger] post.tokens[k].body != open)
                &&& final(self).tokens@ == old(self).tokens@.skip(i + 1)
                &&& final(self).position == post.position + i + 1
            },
        },
    ))]
    pub fn defer(&mut self, open: u64) -> Option<Self> {
        let ts = self.tokens;
        let mut i = 0;
        while i < ts.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                open > 0, i <= ts.len(),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==> #[trigger] ts[k].body != open),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ts.len() - i);
            let (event, step, next) = consume(self.position, ts.len(), i + 1, open, ts[i].body);
            if event == 1 {
                let post = Self { tokens: &ts[..i], position: self.position };
                self.tokens = &ts[step..];
                self.position = next;
                return Some(post);
            }
            i += 1;
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.position + self.tokens.len() <= 4096,
        ensures ({
            let start = if declaration { 1int } else { 0 };
            let n = end - self.position;
            &&& r.is_some() == (2 * start < n <= self.tokens.len())
            &&& r.is_some() ==> r.unwrap()@ == self.tokens@.subrange(start, n - start)
        }),
    ))]
    pub fn path(&self, end: usize, declaration: bool) -> Option<&'a [Token<'a>]> {
        if end <= self.position { return None; }
        let count = end - self.position;
        if count > self.tokens.len() { return None; }
        let (_, [ok, lo, hi]) = generated_terminal::omega_capture([count as u64, declaration as u64]);
        if ok == 0 { None } else { Some(&self.tokens[lo as usize..hi as usize]) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.len() == b.len() && forall|k: int| 0 <= k < a.len()
        ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
))]
pub fn same_path(a: &[Token<'_>], b: &[Token<'_>]) -> bool {
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            a.len() == b.len(), i <= a.len(),
            verus_proof_expr!(forall|k: int| 0 <= k < i
                ==> #[trigger] a[k].raw.spec_bytes() == b[k].raw.spec_bytes()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(a.len() - i);
        if name_order(a[i].raw.as_bytes(), b[i].raw.as_bytes()) != 0 { return false; }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r, [1u64,18,19,14,10,if delimiter == b'[' { 9u64 }
        else if delimiter == b']' { 10 } else if delimiter == b',' { 8 } else { 0 }]),
))]
pub fn layout(delimiter: u8) -> [u64; 6] {
    generated_terminal::omega_layout([delimiter as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 29,
    ensures r == (if state == 1 || state == 3 || state == 5 || state == 10 || state == 17 { 1int }
        else if state == 2 { 2 } else if state == 6 { 3 } else if state == 8 { 4 }
        else if state == 13 { 5 } else if state == 16 { 6 } else if state == 23 { 7 }
        else if state == 28 { 8 } else if state == 29 { 9 } else { 0 }),
        r == 0 ==> state <= 27,
))]
fn declaration_action(state: u64) -> u64 {
    generated_terminal::omega_declaration([state]).1[0]
}

/// Only exact heads start a declaration. Independently check the two
/// backward edges: path components and list elements.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 25, exports <= 4096,
    ensures
        1 <= r <= 29,
        r == (if state == 0 {
            if word.len() == 0 { if exports == 0 { 29int } else { 28 } }
            else if word.len() == 6 && word@[0] == b'm' && word@[1] == b'o'
                && word@[2] == b'd' && word@[3] == b'u' && word@[4] == b'l' && word@[5] == b'e' { 1 }
            else if word.len() == 4 && word@[0] == b't' && word@[1] == b'y'
                && word@[2] == b'p' && word@[3] == b'e' { 5 }
            else if word.len() == 1 && word@[0] == b'@' { 10 }
            else { 27 }
        } else if state == 2 {
            if word.len() == 2 && word@[0] == b':' && word@[1] == b':' { 3 } else { 4 }
        } else if state == 3 { 2 }
        else if state == 16 { if word.len() == 1 && word@[0] == b',' { 17 } else { 18 } }
        else if state == 17 { 16 }
        else { state + 1 }),
))]
pub fn declaration(state: u64, word: &[u8], exports: usize) -> u64 {
    let (_, [look]) = generated_scanner::omega_lead([
        word.len() as u64, decl_byte(word, 0), decl_byte(word, 1), decl_byte(word, 2),
        decl_byte(word, 3), decl_byte(word, 4), decl_byte(word, 5),
    ]);
    generated_decl::omega_step([state, look, exports as u64]).1[0]
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn declaration_text(state: u64) -> Seq<u8> {
        if state == 4 || state == 9 { seq![b';'] }
        else if state == 7 || state == 14 { seq![b'='] }
        else if state == 11 { seq![b'i',b'n',b's',b't',b'a',b'n',b't',b'i',b'a',b't',b'e'] }
        else if state == 12 { seq![b'('] }
        else if state == 15 { seq![b'['] }
        else if state == 18 { seq![b']'] }
        else if state == 19 { seq![b')'] }
        else if state == 21 { seq![b'<'] }
        else if state == 22 { seq![b'c',b'o',b'n',b's',b't'] }
        else if state == 24 { seq![b':'] }
        else if state == 25 { seq![b'u',b's',b'i',b'z',b'e'] }
        else if state == 26 { seq![b'>'] }
        else { seq![b'f',b'n'] }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 27, i <= 11,
    ensures r <= 255, (r == 0) == (i >= declaration_text(state).len()),
        i < declaration_text(state).len() ==> r == declaration_text(state)[i as int],
))]
fn declaration_byte(state: u64, i: usize) -> u64 {
    generated_scanner::omega_terminal([state, i as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 27,
    ensures r == (word@ == declaration_text(state)),
))]
fn declaration_matches(state: u64, word: &[u8]) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            state <= 27, i <= word.len(),
            verus_proof_expr!(i <= declaration_text(state).len() <= 11),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> word@[j] == declaration_text(state)[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((word.len() - i,));
        let want = declaration_byte(state, i);
        let (_, [event]) = generated_scanner::omega_probe([
            want, decl_byte(word, i), i as u64, word.len() as u64,
        ]);
        if event != 2 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if event == 1 { vstd::assert_seqs_equal!(word@, declaration_text(state)); }
            }
            return event == 1;
        }
        i += 1;
    }
}

/// A scope operation includes its last terminal. Only a complete
/// terminal match may request a module, alias or function group.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 29, first <= exports <= 4096,
    ensures
        r.0 == (if state == 1 || state == 3 || state == 5 || state == 10 || state == 17 { 1int }
            else if state == 2 { 2 } else if state == 6 { 3 } else if state == 8 { 4 }
            else if state == 13 { 5 } else if state == 16 { 6 }
            else if state == 28 { 8 } else if state == 29 { 9 }
            else if state == 23 { if binder.len() > 0 && word@ == binder@ { 1 } else { 7 } }
            else if word@ != declaration_text(state) { 0 }
            else if state == 4 { 10 } else if state == 9 { 11 }
            else if state == 26 || state == 27 { 12 } else { 1 }),
        r.0 == 0 ==> state <= 27,
        r.0 >= 10 ==> word.len() > 0,
        r.1 == (if r.0 == 10 { exports } else { first }), r.2 == exports,
))]
pub fn declaration_read(state: u64, word: &[u8], binder: &[u8], first: usize, exports: usize)
    -> (u64, usize, usize)
{
    let action = declaration_action(state);
    let same = match action {
        0 => declaration_matches(state, word),
        7 => !binder.is_empty() && name_order(word, binder) == 0,
        _ => true,
    };
    let (_, [read, begin, limit]) = generated_decl::omega_scope([
        state, first as u64, exports as u64, action, same as u64,
    ]);
    (read, begin as usize, limit as usize)
}

// Request only the facts needed by this declaration slot. The generated
// transition owns error precedence and how far the cursor advances.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires read <= 12, mark <= 20,
    ensures
        r.0 == (if read == 0 || read == 4 || read == 7 || read == 8 || read == 9 { read as int }
            else if word.len() == 0 { if read == 5 { 13 } else { 14 } }
            else if read == 3 && parsed_form(word@, true, 0, 0, 0) == TypeForm::Invalid { 15 }
            else if read == 2 || read == 3 || read == 5 {
                if kind != 1 || mark == 14 { 16 } else if read == 5 { 5 } else { 1 }
            } else if read == 6 {
                if !(exists|w: u64| #[trigger] decimal_read(word@, 0, w as int)) { 17 }
                else if r.2 == 0 || r.2 > 4096 { 18 }
                else if seen[(r.2 - 1) as int] { 19 } else { 6 }
            } else { read as int }),
        r.0 == 6 || r.0 == 18 || r.0 == 19 ==> decimal_read(word@, 0, r.2 as int),
        10 <= r.0 <= 12 ==> read == r.0 && r.1 == 1,
        r.0 == 6 ==> read == 6 && 1 <= r.2 <= 4096 && !seen[(r.2 - 1) as int],
        r.1 == (if r.0 == 1 || r.0 == 5 || r.0 == 6 || 10 <= r.0 <= 12 { 1int } else { 0 }),
        r.1 > 0 ==> word.len() > 0,
))]
fn declaration_advance(read: u64, word: &[u8], kind: u64, mark: u64, seen: &[bool; 4096])
    -> (u64, usize, u64)
{
    let valid = matches!(read, 2 | 3 | 5) && identifier(kind, mark, false) == 1;
    let builtin = read == 3 && matches!(type_form(word, true, 0, 0, 0), TypeForm::Invalid);
    let number = if read == 6 { read_decimal(word) } else { None };
    let w = match number { Some(w) => w, None => 0 };
    #[cfg(verus_keep_ghost)]
    proof! {
        if read == 6 && word.len() > 0 {
            if number.is_some() {
                assert(decimal_read(word@, 0, w as int));
            } else {
                assert forall|v: u64| !#[trigger] decimal_read(word@, 0, v as int) by {};
            }
        }
    }
    let duplicate = w > 0 && w <= 4096 && seen[w as usize - 1];
    let [op, step] = generated_decl::omega_advance([
        read, word.is_empty() as u64, valid as u64, builtin as u64,
        number.is_some() as u64, w, duplicate as u64,
    ]).1;
    (op, step as usize, w)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires role <= 2,
    ensures r.0 == (if !same { 0int } else if role == 0 { 1 } else { 2 }),
        r.1 == (used || (same && role == 2)),
))]
pub fn parameter(same: bool, role: u64, used: bool) -> (u64, bool) {
    let (_, [action, seen]) = generated_decl::omega_parameter([same as u64, role, used as u64]);
    (action, seen == 1)
}

pub enum Heading<'a> {
    End,
    Module(&'a [Token<'a>], usize),
    Alias(&'a str, Type),
    Group(&'a str, Vec<u64>, usize, usize),
}

#[derive(Debug)]
pub enum DeclError<'a> {
    Terminal(u64, &'a str),
    Binder(&'a str, &'a str),
    Builtin(&'a str),
    Identifier(&'a str),
    MissingBinder,
    Number,
    Duplicate(u64),
    Range(u64),
    Eof,
    Empty,
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn extended_widths(list: Seq<u64>, w: u64)
        ensures forall|x: u64| #[trigger] list.push(w).contains(x) == (x == w || list.contains(x)),
    {
        let entries = list.push(w);
        assert forall|x: u64| #[trigger] entries.contains(x) == (x == w || list.contains(x)) by {
            if x == w {
                assert(entries[list.len() as int] == x);
            } else if list.contains(x) {
                let k = choose|k: int| 0 <= k < list.len() && list[k] == x;
                assert(entries[k] == x);
            } else if entries.contains(x) {
                let k = choose|k: int| 0 <= k < entries.len() && entries[k] == x;
                assert(k < list.len() && list[k] == x);
            }
        }
    }

    pub open spec fn pending_alias<'a>(head: Cursor<'a>, types: &Symbols<Type>, ty: Type, i: usize) -> bool {
        exists|a: Cursor<'a>, b: Cursor<'a>| {
            &&& suffix_of(head,a) && a.position == head.position + 3
            &&& #[trigger] reads(a,b,None,*types,false,ty,false)
            &&& suffix_of(head,b) && b.position == head.position + i
        }
    }

    pub open spec fn declared_widths(ts: Seq<Token<'_>>, ws: Seq<u64>) -> bool {
        &&& ws.no_duplicates()
        &&& forall|j: int| 0 <= j < ws.len() ==> {
            &&& 6 + 2*j < ts.len()
            &&& 1 <= #[trigger] ws[j] <= 4096
            &&& decimal_read(ts[6 + 2*j].raw.spec_bytes(), 0, ws[j] as int)
        }
    }
}

impl<'a> Cursor<'a> {
    // Resolve the type on a private cursor. Only the closing operation
    // can commit the whole alias to the declaration stream.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires first <= exports <= 4096, types.checked_types(),
            old(self).position + old(self).tokens.len() <= 4096,
            forall|k: int| 0 <= k < old(self).tokens.len() ==>
                #[trigger] old(self).tokens[k].operand <= 20
                && old(self).tokens[k].raw.spec_bytes().len() > 0,
        ensures
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let n = final(self).position - old(self).position;
                let ts = old(self).tokens@;
                &&& 0 <= n <= ts.len()
                &&& final(self).tokens@ == ts.skip(n)
                &&& match r.unwrap() {
                    Heading::End => n == 0 && ts.len() == 0 && exports > 0,
                    Heading::Module(path, begin) => n >= 3 && begin == exports
                        && path@ == ts.subrange(1, n - 1)
                        && ts[n - 1].raw.spec_bytes() == seq![b';'],
                    Heading::Alias(name,ty) => n >= 5 && name == ts[1].raw
                        && ts[2].raw.spec_bytes() == seq![b'='] && input_type(ty)
                        && ts[n-1].raw.spec_bytes() == seq![b';']
                        && pending_alias(*old(self),types,ty,(n-1) as usize),
                    Heading::Group(key, widths, start, limit) => start == first && limit == exports
                        && if widths.len() == 0 { n == 1 && ts[0].raw.spec_bytes() == seq![b'f',b'n'] }
                        else {
                            &&& n == 14 + 2 * widths.len()
                            &&& key == ts[3].raw
                            &&& ts[n-4].raw.spec_bytes() == key.spec_bytes()
                            &&& ts[n-1].raw.spec_bytes() == seq![b'>']
                            &&& declared_widths(ts, widths@)
                        },
                }
            },
    ))]
    pub(crate) fn heading(&mut self, first: usize, exports: usize, types: &Symbols<Type>)
        -> Result<Heading<'a>, StreamError<'a>>
    {
        use StreamError::{Grammar, Signature};
        let mut alias = None;
        let ts = self.tokens;
        let mut state = 0u64;
        let mut i = 0usize;
        let mut key = "";
        let mut widths = Vec::new();
        let mut seen = [false; 4096];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                first <= exports, exports <= 4096, i <= ts.len(),
                verus_proof_expr!(types.checked_types() && alias.is_some() == (state == 8)),
                verus_proof_expr!(state == 8 ==> i >= 4 && ts[2].raw.spec_bytes() == seq![b'=']
                    && input_type(alias.unwrap()) && pending_alias(*self,types,alias.unwrap(),i)),
                verus_proof_expr!(*self == *old(self) && ts == self.tokens),
                verus_proof_expr!(self.position + ts.len() <= 4096),
                verus_proof_expr!(forall|k: int| 0 <= k < ts.len() ==>
                    #[trigger] ts[k].operand <= 20 && ts[k].raw.spec_bytes().len() > 0),
                verus_proof_expr!(state == 0 && i == 0 || 1 <= state <= 3 && i >= state
                    || 5 <= state <= 7 && i == state - 4 || state == 8 && i >= 4
                    || 10 <= state <= 15 && i == state - 9
                    || 16 <= state <= 17 && i == state - 11 + 2 * widths.len()
                    || 18 <= state <= 25 && i == state - 12 + 2 * widths.len()),
                verus_proof_expr!(state == 7 ==> ts[2].raw.spec_bytes() == seq![b'=']),
                verus_proof_expr!(state >= 13 ==> key == ts[3].raw),
                verus_proof_expr!(state >= 23 ==> ts[10 + 2*widths.len()].raw.spec_bytes() == key.spec_bytes()),
                verus_proof_expr!((state >= 16) == (widths.len() > 0)),
                verus_proof_expr!(declared_widths(ts@, widths@)),
                verus_proof_expr!(forall|j: int| 0 <= j < 4096 ==>
                    #[trigger] seen[j] == widths@.contains((j + 1) as u64)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ts.len() - i);
            let (word, kind, mark) = if i == ts.len() { ("", 0, 0) }
                else { (ts[i].raw, ts[i].kind, ts[i].operand) };
            state = declaration(state, word.as_bytes(), exports);
            let (read, begin, limit) = declaration_read(state, word.as_bytes(), key.as_bytes(), first, exports);
            let (op, step, w) = declaration_advance(read, word.as_bytes(), kind, mark, &seen);
            let next = i + step;
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal_strlit("");
                if i == ts.len() { assert(word.spec_bytes().len() == 0 && step == 0); }
                assert(next <= ts.len());
                assert(next <= 4096);
            }
            match op {
                0 => return Err(Grammar(DeclError::Terminal(state, word))),
                1 => {}
                4 => {
                    let mut at = *self;
                    at.take(next, Slot::Span).unwrap();
                    #[cfg(verus_keep_ghost)]
                    let start = at;
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*self,*self,at); }
                    let (ty,_) = at.resolved_type(types,None,false).map_err(|e| Signature(e,word))?;
                    alias = Some(ty);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        type_suffix(*self,start,at);
                        assert(reads(start,at,None,*types,false,ty,false));
                    }
                    i = at.position - self.position;
                    continue;
                }
                5 => key = word,
                6 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!widths@.contains(w));
                        extended_widths(widths@, w);
                    }
                    seen[w as usize - 1] = true;
                    widths.push(w);
                }
                7 => return Err(Grammar(DeclError::Binder(key, word))),
                8 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(i == 0 && exports > 0);
                        if i < ts.len() { assert(ts[i as int].operand <= 20); }
                        assert(ext_equal(ts@.skip(0), ts@));
                    }
                    return Ok(Heading::End);
                }
                9 => return Err(Grammar(DeclError::Empty)),
                10 => {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(state == 4 && i >= 2 && next == i + 1); }
                    let path = self.path(self.position + next, true).unwrap();
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Module(path, begin));
                }
                11 => {
                    let ty = alias.unwrap();
                    self.take(next, Slot::Span).unwrap();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(pending_alias(*old(self),types,ty,i));
                        assert(self.position == old(self).position + i + 1);
                        assert(ts[i as int].raw.spec_bytes() == seq![b';']);
                    }
                    return Ok(Heading::Alias(ts[1].raw,ty));
                }
                12 => {
                    self.take(next, Slot::Span).unwrap();
                    return Ok(Heading::Group(key, widths, begin, limit));
                }
                13 => return Err(Grammar(DeclError::MissingBinder)),
                14 => return Err(Grammar(DeclError::Eof)),
                15 => return Err(Grammar(DeclError::Builtin(word))),
                16 => return Err(Grammar(DeclError::Identifier(word))),
                17 => return Err(Grammar(DeclError::Number)),
                18 => return Err(Grammar(DeclError::Range(w))),
                19 => return Err(Grammar(DeclError::Duplicate(w))),
                _ => unreachable!(),
            }
            i = next;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait GroupTrace {
        spec fn spelling(&self) -> Seq<u8>;
    }
    pub open spec fn group_width(ws: Seq<u64>, i: int) -> Option<u64> {
        if ws.len() == 0 { None } else { Some(ws[i]) }
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait GroupTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> GroupTrace for T {}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ExportError { Unused, Capacity, Duplicate }

#[cfg(verus_keep_ghost)]
verus! {
    spec fn named_export(name: Seq<u8>, width: Option<u64>, key: Seq<u8>) -> bool {
        match width {
            None => key == name,
            Some(w) => {
                let prefix = name + seq![95u8,98u8];
                let digits = key.skip(prefix.len() as int);
                &&& key.len() > prefix.len()
                &&& key.take(prefix.len() as int) == prefix
                &&& decimal_read(digits,0,w as int)
                &&& digits.len() == 1 || digits[0] != 48
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires action <= 3, action == 2 ==> width.is_none(), action == 3 ==> width.is_some(),
    ensures
        (r == Err(ExportError::Unused)) == (action == 0),
        (r == Err(ExportError::Capacity)) == (action == 1),
        r.is_ok() == (action >= 2),
        r.is_ok() ==> named_export(name.spec_bytes(),width,r.unwrap()@),
))]
pub(crate) fn export_key(name: &str, width: Option<u64>, action: u64) -> Result<Vec<u8>,ExportError> {
    if action == 0 { return Err(ExportError::Unused); }
    if action == 1 { return Err(ExportError::Capacity); }
    let (digits,first) = match width {
        Some(w) => decimal(w as u128,false),
        None => ([0u8;40],40usize),
    };
    let [sep,letter,offset] = generated_decl::omega_export_name([action,first as u64]).1;
    let mut key = Vec::new();
    key.extend_from_slice(name.as_bytes());
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(key@,name.spec_bytes())); }
    if offset < 40 {
        key.push(sep as u8);
        key.push(letter as u8);
        key.extend_from_slice(&digits[offset as usize..]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = name.spec_bytes().len() + 2;
            assert(ext_equal(key@.take(n as int), name.spec_bytes() + seq![95u8,98u8]));
            let suffix = key@.skip(n as int);
            assert(ext_equal(suffix, digits@.subrange(first as int,40)));
            assert(width.is_some());
            assert(suffix[0] == digits[first as int]);
            assert(decimal_read(suffix,0,width.unwrap() as int));
            assert(suffix.len() == 1 || suffix[0] != 48);
            assert(named_export(name.spec_bytes(),width,key@));
        }
    }
    Ok(key)
}

pub(crate) struct Exports<'a,T> {
    funcs: Symbols<T>,
    paths: Vec<&'a [Token<'a>]>,
    #[cfg(verus_keep_ghost)]
    history: Ghost<Seq<Option<u64>>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a,T:GroupTrace> Exports<'a,T> {
        pub closed spec fn widths(&self) -> Seq<Option<u64>> { self.history@ }

        pub closed spec fn aligned(&self) -> bool {
            &&& self.funcs.valid()
            &&& self.funcs.values.len() == self.paths.len() == self.widths().len()
            &&& forall|i:int| 0 <= i < self.paths.len() ==>
                #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling()
        }
    }
}

pub(crate) trait GroupHost<'a>: GroupTrace + Sized {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires prior.aligned(), base <= 4096, first <= limit <= 4096,
            old(at).position + old(at).tokens.len() <= 4096,
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at))
            && final(at).position > old(at).position && r.unwrap().2 + base <= 4096,
    ))]
    fn read_body(prior: &Exports<'a,Self>, at: &mut Cursor<'a>, types: &Symbols<Type>,
        binding: Option<(&'a str,u64)>, first: usize, limit: usize, base: usize)
        -> Result<(Self,bool,usize),String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.spec_bytes() == self.spelling(),))]
    fn name(&self) -> &str;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).spelling() == bytes@,))]
    fn rename(&mut self, bytes: &[u8]);

    fn export_error(reason: ExportError, key: &str, name: &[u8]) -> String;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.aligned(), r.widths().len() == 0,
))]
pub(crate) fn exports<'a,T:GroupHost<'a>>() -> Exports<'a,T> {
    Exports {
        funcs: symbols(), paths: Vec::new(),
        #[cfg(verus_keep_ghost)]
        history: verus_exec_expr!(Ghost(Seq::empty())),
    }
}

impl<'a,T:GroupHost<'a>> Exports<'a,T> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.funcs.values@,
    ))]
    pub(crate) fn finish(self) -> Vec<T> { self.funcs.values }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).aligned(), action <= 3,
            action == 2 ==> width.is_none(), action == 3 ==> width.is_some(),
        ensures final(self).aligned(),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let i = old(self).paths.len() as int;
                &&& action >= 2
                &&& final(self).widths() == old(self).widths().push(width)
                &&& final(self).paths@ == old(self).paths@.push(module)
                &&& final(self).funcs.values@.take(i) == old(self).funcs.values@
                &&& final(self).funcs.keys@.take(i) == old(self).funcs.keys@
                &&& named_export(item.spelling(),width,final(self).funcs.keys@[i]@)
                &&& width.is_none() ==> final(self).funcs.values@[i] == item
            },
    ))]
    pub(crate) fn export(&mut self, item: T, module: &'a [Token<'a>], key: &str,
        width: Option<u64>, action: u64) -> Result<(),String>
    {
        let bytes = match export_key(item.name(),width,action) {
            Ok(bytes) => bytes,
            Err(e) => return Err(T::export_error(e,key,item.name().as_bytes())),
        };
        let mut unit = item;
        if width.is_some() { unit.rename(&bytes); }
        if let Err(taken) = self.funcs.try_bind(bytes,unit) {
            return Err(T::export_error(ExportError::Duplicate,key,&taken));
        }
        self.paths.push(module);
        #[cfg(verus_keep_ghost)]
        proof! {
            self.history = Ghost(old(self).widths().push(width));
            let n = old(self).paths.len() as int;
            assert(ext_equal(self.funcs.values@.take(n),old(self).funcs.values@));
            assert(ext_equal(self.funcs.keys@.take(n),old(self).funcs.keys@));
            assert forall|i:int| 0 <= i < self.paths.len() implies
                #[trigger] self.funcs.keys@[i]@ == self.funcs.values@[i].spelling() by {
                if i < n { assert(old(self).funcs.keys@[i]@ == old(self).funcs.values@[i].spelling()); }
            }
        }
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ws.len() <= 4096, i < ws.len() || (i == 0 && ws.len() == 0),
    ensures r.0 == group_width(ws@,i as int),
        r.1 == if i == 0 && ws.len() > 0 { ws.len()-1 } else { 0int },
        r.2 == if i+1 < ws.len() { i+1 } else { 0int },
))]
fn instance(ws: &[u64], i: usize) -> (Option<u64>,usize,usize) {
    let [slot,copies,next] = generated_decl::omega_instance([ws.len() as u64,i as u64]).1;
    let width = if slot == 0 { None } else { Some(ws[slot as usize - 1]) };
    (width,copies as usize,next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires size <= 4096, body <= 4096, copies <= 4096, base + added <= 4096,
        !named ==> copies == 0,
    ensures r.0 == (if !named { 2int } else if !used { 0 }
            else if size + copies * body > 4096 { 1 } else { 3 }),
        r.1 == size + copies * body, r.2 == base + added,
        r.0 >= 2 ==> r.1 <= 4096,
))]
fn publish(named: bool, used: bool, size: usize, copies: usize, body: usize,
    base: usize, added: usize) -> (u64,usize,usize)
{
    #[cfg(verus_keep_ghost)]
    proof! { assert(copies * body <= 16777216) by(nonlinear_arith)
        requires copies <= 4096, body <= 4096; }
    let [action,total,nodes] = generated_decl::omega_publish([
        named as u64, used as u64, size as u64, (copies * body) as u64, base as u64, added as u64,
    ]).1;
    (action,total as usize,nodes as usize)
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            old(host).aligned(), first <= limit <= 4096, ws.len() <= 4096, size <= 4096, base <= 4096,
        ensures r.is_ok() ==> {
            let n = if ws.len() == 0 { 1int } else { ws.len() as int };
            let start = old(host).widths().len();
            &&& suffix_of(*old(self),*final(self))
            &&& final(self).position > old(self).position
            &&& size <= r.unwrap().0 <= 4096 && base <= r.unwrap().1 <= 4096
            &&& final(host).aligned()
            &&& final(host).widths().len() == start + n
            &&& final(host).widths().take(start as int) == old(host).widths()
            &&& forall|j:int| 0 <= j < n ==> #[trigger] final(host).widths()[start+j] == group_width(ws@,j)
        },
    ))]
    pub(crate) fn expand_group<T: GroupHost<'a>>(&mut self, host: &mut Exports<'a,T>,
        types: &Symbols<Type>, module: &'a [Token<'a>], key: &'a str,
        ws: &[u64], first: usize, limit: usize, size: usize, base: usize) -> Result<(usize,usize),String>
    {
        let (mut i, mut total, mut nodes) = (0usize, size, base);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(host.aligned()),
                first <= limit, limit <= 4096, ws.len() <= 4096,
                i < ws.len() || (i == 0 && ws.len() == 0),
                size <= total, total <= 4096, base <= nodes, nodes <= 4096,
                verus_proof_expr!(*self == *old(self) && self.position + self.tokens.len() <= 4096),
                verus_proof_expr!(host.widths().len() == old(host).widths().len() + i),
                verus_proof_expr!(host.widths().take(old(host).widths().len() as int) == old(host).widths()),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    #[trigger] host.widths()[old(host).widths().len()+j] == group_width(ws@,j)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ws.len() - i);
            let (width, copies, next) = instance(ws,i);
            let mut end = *self;
            let binding = match width { Some(w) => Some((key,w)), None => None };
            let (item, used, added) = T::read_body(host,&mut end,types,binding,first,limit,nodes)?;
            let (action, charged, after) = publish(width.is_some(),used,total,copies,
                end.position - self.position,nodes,added);
            host.export(item,module,key,width,action)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(host.widths().take(old(host).widths().len() as int),old(host).widths()));
                assert(host.widths()[old(host).widths().len()+i] == group_width(ws@,i as int));
            }
            if next == 0 {
                *self = end;
                return Ok((charged,after));
            }
            i = next;
            total = charged;
            nodes = after;
        }
    }
}

#[derive(Debug)]
pub(crate) enum StreamError<'a> {
    Grammar(DeclError<'a>),
    Signature(SignatureError<'a>, &'a str),
    Duplicate,
    Body(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn marked_stream(c: Cursor<'_>) -> bool {
        &&& marked_types(c)
        &&& forall|i:int| 0 <= i < c.tokens.len() ==> #[trigger] c.tokens[i].raw.spec_bytes().len() > 0
    }

    proof fn stream_suffix(a: Cursor<'_>, b: Cursor<'_>)
        requires marked_stream(a), suffix_of(a,b),
        ensures marked_stream(b),
    {
        type_suffix(a,a,b);
        assert forall|i:int| 0 <= i < b.tokens.len() implies
            #[trigger] b.tokens[i].raw.spec_bytes().len() > 0 by {
            assert(b.tokens[i] == a.tokens[i + b.position - a.position]);
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_stream(*old(self)), old(self).position == 0, old(host).widths().len() == 0, old(host).aligned(),
        ensures r.is_ok() ==> final(self).tokens.len() == 0
            && final(self).position == old(self).tokens.len()
            && final(host).aligned() && 0 < final(host).widths().len() <= final(self).position,
    ))]
    pub(crate) fn declarations<T: GroupHost<'a>>(&mut self, host: &mut Exports<'a,T>)
        -> Result<(),StreamError<'a>>
    {
        use StreamError::*;
        let mut types: Symbols<Type> = symbols();
        let mut module: &'a [Token<'a>] = &[];
        let (mut first, mut nodes) = (0usize,0usize);
        let mut size = self.tokens.len();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(marked_stream(*self) && types.checked_types()),
                verus_proof_expr!(self.position + self.tokens.len() == old(self).tokens.len()),
                verus_proof_expr!(host.aligned() && first <= host.widths().len() <= self.position),
                size <= 4096, nodes <= 4096,
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let head = self.heading(first,host.paths.len(),&types)?;
            #[cfg(verus_keep_ghost)]
            proof! { stream_suffix(before,*self); }
            #[cfg(verus_keep_ghost)]
            let rest = *self;
            match head {
                Heading::End => return Ok(()),
                Heading::Module(path,begin) => {
                    types = symbols();
                    module = path;
                    first = begin;
                }
                Heading::Alias(name,ty) => {
                    let mut key = Vec::new();
                    key.extend_from_slice(name.as_bytes());
                    if types.bind(key,ty).is_none() { return Err(Duplicate); }
                }
                Heading::Group(key,widths,start,limit) => {
                    let totals = self.expand_group(host,&types,module,key,&widths,start,limit,size,nodes)
                        .map_err(|e| Body(e))?;
                    #[cfg(verus_keep_ghost)]
                    proof! { stream_suffix(rest,*self); }
                    size = totals.0;
                    nodes = totals.1;
                }
            }
        }
    }
}

// Whole productions specify the order independently of the per-slot
// selects in the generated code. Zero is an empty instruction.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2,
    ensures
        kind == 0 ==> ext_equal(r, [33u64,12,0,0]),
        kind == 1 ==> ext_equal(r, [31u64,25,32,28]),
        kind == 2 ==> ext_equal(r, [31u64,25,32,0]),
))]
pub fn body_frame(kind: u64) -> [u64; 4] {
    generated_body::omega_frame([kind]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if 1 <= n <= 64 { n as int } else { 0int }),
))]
fn range_extent(n: u64) -> usize {
    generated_body::omega_extent([n]).1[0] as usize
}

#[derive(Debug)]
pub(crate) enum HeaderError<'a> {
    Signature(SignatureError<'a>),
    Body(u64),
    Index(&'a str),
    State,
    Extent,
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)),
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            &&& ts.len() > 0 && well_named(ts[0],binding) && ts[0].raw == r.unwrap()
            &&& final(self).position == old(self).position + 1
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
        },
    ))]
    fn binder(&mut self, binding: Option<(&[u8],u64)>) -> Result<&'a str,SignatureError<'a>> {
        let t = match self.take(1, Slot::Span) {
            Ok(ts) => &ts[0],
            Err(_) => return Err(SignatureError::Type(TypeError::Eof)),
        };
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        match identifier(t.kind,t.operand,bound_spelling(t.raw,binding)) {
            1 => Ok(t.raw),
            2 => Err(SignatureError::Shadow(t.raw)),
            _ => Err(SignatureError::Identifier(t.raw)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            marks[0] == 31 && marks[1] == 25 && marks[2] == 32 && (marks[3] == 28 || marks[3] == 0),
        ensures r.is_ok() ==> {
            let (name,n) = r.unwrap();
            let ts = old(self).tokens@;
            &&& ts.len() >= (if marks[3] == 28 { 6int } else { 5 })
            &&& well_named(ts[0],binding) && ts[0].raw == name && !names.contains(name.spec_bytes())
            &&& ts[1].body == 31 && ts[2].body == 25 && ts[3].body == 32
            &&& argument_value(ts[4].raw.spec_bytes(),binding) == Some(n as u64) && 1 <= n <= 64
            &&& marks[3] == 28 ==> ts[5].body == 28
            &&& final(self).position == old(self).position + (if marks[3] == 28 { 6int } else { 5 })
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
        },
    ))]
    fn read_range(&mut self, names: &Symbols<Value>, binding: Option<(&[u8],u64)>,
        marks: [u64;4]) -> Result<(&'a str,usize),HeaderError<'a>>
    {
        use HeaderError::*;
        let index = match self.binder(binding) {
            Ok(name) => name,
            Err(e) => return Err(Signature(e)),
        };
        if names.get(index).is_some() { return Err(Index(index)); }
        let [start,zero,dots,arrow] = marks;
        if self.take(1,Slot::Body(start)).is_err() { return Err(Body(start)); }
        if self.take(1,Slot::Body(zero)).is_err() { return Err(Body(zero)); }
        if self.take(1,Slot::Body(dots)).is_err() { return Err(Body(dots)); }
        let raw = match self.take(1,Slot::Span) {
            Ok(ts) => ts[0].raw,
            Err(_) => return Err(Signature(SignatureError::Type(TypeError::Eof))),
        };
        let Some(value) = number_argument(raw.as_bytes(),binding,false,false).0 else {
            return Err(Signature(SignatureError::Type(TypeError::Literal)));
        };
        let n = range_extent(value);
        if n == 0 { return Err(Extent); }
        if self.take(1,Slot::Body(arrow)).is_err() { return Err(Body(arrow)); }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
            type_suffix(*old(self),*old(self),*self);
        }
        Ok((index,n))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), 1 <= mark <= 20,
        ensures r.is_ok() ==> suffix_of(*old(self),*final(self))
            && final(self).position == old(self).position + 1 && marked_types(*final(self))
            && old(self).tokens.len() > 0 && old(self).tokens[0].operand == mark,
    ))]
    fn fold_mark(&mut self, mark: u64) -> Result<(),HeaderError<'a>> {
        if self.take(1,Slot::Operand(mark)).is_err() {
            let got = if self.tokens.is_empty() { "" } else { self.tokens[0].raw };
            return Err(HeaderError::Signature(SignatureError::Mark(mark,got)));
        }
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self),*old(self),*self); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), src.names.valid(), src.types.checked_types(),
        ensures r.is_ok() ==> {
            let (index,n,state,ty,seen) = r.unwrap();
            let ts = old(self).tokens@;
            let last = final(self).position - old(self).position - 1;
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& 10 <= last < ts.len()
            &&& ts[0].operand == 1 && ts[6].operand == 8 && ts[8].operand == 18 && ts[last].operand == 19
            &&& well_named(ts[1],src.binding) && ts[1].raw == index
            &&& well_named(ts[7],src.binding) && ts[7].raw == state
            &&& !src.names.contains(index.spec_bytes()) && !src.names.contains(state.spec_bytes())
            &&& state.spec_bytes() != index.spec_bytes()
            &&& ts[2].body == 31 && ts[3].body == 25 && ts[4].body == 32
            &&& argument_value(ts[5].raw.spec_bytes(),src.binding) == Some(n as u64) && 1 <= n <= 64
            &&& input_type(ty)
            &&& type_read(ts.skip(9),src.binding,src.used_width,last-9,Ok((TypeUse::Builtin(ty),seen)))
                || (src.types.defines(ts[9].raw.spec_bytes(),ty)
                    && type_read(ts.skip(9),src.binding,src.used_width,last-9,Ok((TypeUse::Alias(ts[9].raw),seen))))
        },
    ))]
    fn fold_header(&mut self, src: &OperandScope<'_>)
        -> Result<(&'a str,usize,&'a str,Type,bool),HeaderError<'a>>
    {
        let [open,comma,colon,equal] = operand_form(true);
        self.fold_mark(open)?;
        let (index,n) = self.read_range(src.names,src.binding,body_frame(2))?;
        self.fold_mark(comma)?;
        let state = match self.binder(src.binding) {
            Ok(name) => name,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        let alias = name_order(state.as_bytes(),index.as_bytes()) == 0;
        if !fresh_state(alias,src.names.get(state).is_some()) { return Err(HeaderError::State); }
        self.fold_mark(colon)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.tokens@,old(self).tokens@.skip(9))); }
        let (ty,seen) = match self.resolved_type(src.types,src.binding,src.used_width) {
            Ok(pair) => pair,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        self.fold_mark(equal)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
        }
        Ok((index,n,state,ty,seen))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, look <= 33,
    ensures
        mode == 0 && look == 15 ==> ext_equal(r, [15u64,2]),
        mode == 0 && look != 15 ==> ext_equal(r, [16u64,1]),
        mode == 1 ==> ext_equal(r, [17u64,3]),
        2 <= mode <= 3 ==> r[0] == (if empty { 34int } else { 0 }) && r[1] == (if look == 17 { 3int }
            else if mode == 3 && look == 16 { 1 } else if mode == 3 && look == 15 { 2 } else { 0 }),
        mode == 4 ==> ext_equal(r, [18u64,2]),
))]
fn comparison(mode: u64, look: u64, empty: bool) -> [u64; 2] {
    generated_body::omega_comparison([mode, look, empty as u64]).1
}

// Parser cursors share the original source slices collected by lex.
pub struct Token<'a> {
    pub raw: &'a str,
    pub decoded: Option<Vec<u8>>,
    pub operand: u64,
    pub body: u64,
    pub kind: u64,
    pub look: Look,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, look <= 33, prefix <= 64,
    ensures
        r[0] == (if mode == 4 { 27int } else if look == 30 { 30 } else { 0 }),
        r[1] == (if r[0] == 0 { 0int } else { prefix as int }),
        r[2] == (if r[0] == 0 { prefix as int } else { 0int }),
        r[3] == (if r[0] == 0 { 0int } else { 1 }),
))]
fn condition(mode: u64, look: u64, prefix: u64) -> [u64; 4] {
    generated_body::omega_condition([mode, look, prefix]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    // Compare at the shallowest depth seen since leaving the initial
    // run. Re-entering that depth from outside cannot reopen a group.
    pub open spec fn groups(ts: Seq<Token<'_>>, i: int, leading: bool, live: int, depth: int)
        -> Option<int>
        decreases ts.len() - i,
    {
        if i >= ts.len() { Some(0) }
        else {
            let mark = ts[i].body;
            let c = ts[i].raw.spec_bytes()[0];
            if leading && mark == 5 {
                if depth >= 64 { None }
                else { groups(ts, i + 1, true, live + 1, depth + 1) }
            } else if depth == 0 { Some(0) }
            else if depth <= live && (15 <= mark <= 18 || mark == 28) { Some(depth) }
            else {
                let nested = if c == 40 || c == 91 { depth + 1 }
                    else if c == 41 || c == 93 { depth - 1 } else { depth };
                if nested > 64 { None } else {
                    groups(ts, i + 1, false, if depth < live { depth } else { live }, nested)
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|k: int| 0 <= k < ts.len() ==>
        #[trigger] ts[k].body <= 33 && ts[k].raw.spec_bytes().len() > 0,
    ensures
        r.is_none() == groups(ts@, 0, true, 0, 0).is_none(),
        r.is_some() ==> r.unwrap() == groups(ts@, 0, true, 0, 0).unwrap()
            && r.unwrap() <= 64 && r.unwrap() <= ts.len()
            && (forall|k: int| 0 <= k < r.unwrap() ==> #[trigger] ts[k].body == 5),
))]
pub(crate) fn condition_groups(ts: &[Token<'_>]) -> Option<u64> {
    let (mut live, mut depth) = (0u64, 0u64);
    let mut leading = true;
    let mut i = 0;
    while i < ts.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= ts.len(), live <= 64, depth <= 64, live <= i as u64,
            !leading || (live == depth && live == i as u64),
            verus_proof_expr!(forall|k: int| 0 <= k < ts.len() ==>
                #[trigger] ts[k].body <= 33 && ts[k].raw.spec_bytes().len() > 0),
            verus_proof_expr!(forall|k: int| 0 <= k < live ==> #[trigger] ts[k].body == 5),
            verus_proof_expr!(groups(ts@, 0, true, 0, 0)
                == groups(ts@, i as int, leading, live as int, depth as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(ts.len() - i);
        let t = &ts[i];
        let (_, [left, action]) = generated_body::omega_group_scan([
            leading as u64, live, depth, t.body,
        ]);
        match action {
            1 => return Some(left),
            2 => return Some(0),
            3 => {
                if left > 64 { return None; }
                depth = left;
            }
            _ => {
                leading = false;
                depth = nesting(depth, t.raw.as_bytes()[0])?;
            }
        }
        live = left;
        i += 1;
    }
    Some(0)
}

#[derive(Debug, PartialEq, Eq)]
enum Clause {
    Finish(u64),
    Coverage,
    Close(u64),
    More,
    Read { index: Option<usize>, next: usize, strict: Option<usize> },
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, n <= 64, done <= 64, depth <= 64, look <= 33, outer <= 64,
    ensures
        (r == Clause::More) == (done > 0 && mode != 4 && look == 29),
        match r {
            Clause::Close(d) => done > 0 && d + 1 == depth && (mode == 4 || look != 29),
            Clause::More => true,
            _ => (done == 0 || depth == 0) && (done == 0 || mode == 4 || look != 29)
        },
        match r {
            Clause::Read { index, next, strict } => next == done + 1 && next <= 64
                && strict == (if mode == 4 { Some(done) } else { None })
                && (strict.is_some() ==> n == guards && done < guards)
                && if n == 0 { strict.is_none() && done == 0 && index.is_none() }
                    else { done < n && index == Some(done) },
            Clause::Finish(count) => count == outer && (done == 0 || depth == 0) && done >= n && (if mode == 4 { n == guards } else { done > 0 }),
            Clause::Coverage => mode == 4 && n != guards,
            _ => true
        },
))]
fn next_clause(mode: u64, n: usize, done: usize, guards: usize, depth: u64, look: u64, outer: u64) -> Clause {
    let (_, [action, strict, next, closes]) = generated_body::omega_advance([
        mode, n as u64, done as u64, guards as u64, depth, look, outer,
    ]);
    match action {
        0 => Clause::Finish(closes),
        3 => Clause::Coverage,
        9 => Clause::Close(depth - 1),
        29 => Clause::More,
        _ => Clause::Read {
            index: if action == 1 { None } else { Some(done) },
            next: next as usize,
            strict: if strict == 1 { Some(done) } else { None },
        },
    }
}

type Conditions = Vec<(Atom, Atom)>;

#[derive(Debug)]
pub(crate) enum ClauseError<'a> {
    Header(HeaderError<'a>),
    Eof,
    Unsupported,
    Shape(u64),
    Relation(RelationError),
    Coverage,
    Mismatch,
    Close,
    Depth,
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait ClauseTrace {
        spec fn terms(&self) -> Seq<(usize,usize,Value,usize,Option<usize>,Seq<u8>)>;
        // One entry per first comparison, before clearing the strict comparison buffer.
        spec fn heads(&self) -> Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>;
    }

    pub open spec fn well_marked(c: Cursor<'_>) -> bool {
        &&& c.position + c.tokens.len() <= 4096
        &&& forall|i:int| 0 <= i < c.tokens.len() ==>
            #[trigger] c.tokens[i].body <= 33 && c.tokens[i].raw.spec_bytes().len() > 0
    }

    pub open spec fn suffix_of(a: Cursor<'_>, b: Cursor<'_>) -> bool {
        &&& a.position <= b.position
        &&& b.position + b.tokens.len() == a.position + a.tokens.len()
        &&& ext_equal(b.tokens@, a.tokens@.skip(b.position - a.position))
    }

    pub open spec fn order_ok(h: Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>,
        start: usize, name: Seq<u8>, n: usize, strict: bool, guard: Seq<(Atom, Atom)>) -> bool {
        forall|i:int| 0 <= i < h.len() ==> {
            &&& #[trigger] h[i].0 == (if n == 0 { None } else { Some(i as usize) })
            &&& h[i].1 == start && h[i].3 == name
            &&& strict ==> i < guard.len() && h[i].2.len() == 1 && h[i].2[0] == guard[i]
        }
    }

    proof fn suffix_step(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>)
        requires suffix_of(a,b), suffix_of(b,c), well_marked(a),
        ensures suffix_of(a,c), well_marked(c),
    {
        assert(ext_equal(c.tokens@, a.tokens@.skip(c.position - a.position)));
        assert forall|i:int| 0 <= i < c.tokens.len() implies
            #[trigger] c.tokens[i].body <= 33 && c.tokens[i].raw.spec_bytes().len() > 0 by {
            assert(c.tokens[i] == a.tokens[i + c.position - a.position]);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait ClauseTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> ClauseTrace for T {}

pub(crate) trait ClauseHost<'a>: ClauseTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)),
        ensures r.is_ok() ==> {
            let (v,n) = r.unwrap();
            &&& suffix_of(*old(at),*final(at)) && old(at).position < final(at).position
            &&& v.bits <= 4096 && v.lanes.len() <= 64
            &&& final(self).heads() == old(self).heads()
            &&& final(self).terms() == old(self).terms().push(
                (old(at).position,final(at).position,v,n,index,name.spec_bytes()))
        },
    ))]
    fn term(&mut self, at: &mut Cursor<'a>, width: &mut bool, name: &'a str, index: Option<usize>)
        -> Result<(Value,usize),String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires p.valid(), 1 <= op <= 3, {
            let t = old(self).terms();
            let l = t[t.len()-2];
            let u = t.last();
            &&& t.len() >= 2 && l.0 == start && l.1 + 1 == u.0 && u.1 == end
            &&& l.2 == *p.left && u.2 == *p.right && l.3 == before
            &&& l.4 == index && u.4 == index && l.5 == name.spec_bytes() && l.5 == u.5
        },
        ensures r.is_ok() ==> final(self).heads() == if first {
            old(self).heads().push((index, start, final(ordered)@,name.spec_bytes()))
        } else { old(self).heads() },
    ))]
    fn submit(&mut self, p: &Pair, op: u64, before: usize, start: usize, end: usize,
        name: &'a str, index: Option<usize>, first: bool,
        equal: &mut Conditions, ordered: &mut Conditions) -> Result<(),RelationError>;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), mode <= 4,
        ensures r.is_ok() ==> {
            let mark = old(self).tokens[0].body;
            &&& old(self).tokens.len() > 0 && suffix_of(*old(self),*final(self))
            &&& final(self).position == old(self).position + 1
            &&& r.unwrap() <= 3 && (r.unwrap() == 0 ==> mode == 2 || mode == 3)
            &&& mode == 0 ==> (mark == 15 && r.unwrap() == 2 || mark == 16 && r.unwrap() == 1)
            &&& mode == 1 ==> mark == 17 && r.unwrap() == 3
            &&& mode == 4 ==> mark == 18 && r.unwrap() == 2
            &&& 2 <= mode <= 3 ==> r.unwrap() == (if mark == 17 { 3int }
                else if mode == 3 && mark == 16 { 1 } else if mode == 3 && mark == 15 { 2 } else { 0 })
        },
        r.is_err() ==> *final(self) == *old(self),
    ))]
    fn read_operator(&mut self, mode: u64) -> Result<u64,ClauseError<'a>> {
        let empty = self.tokens.is_empty();
        let look = if empty { 0 } else { self.tokens[0].body };
        let [token,op] = comparison(mode,look,empty);
        if token == 34 { return Err(ClauseError::Eof); }
        let slot = if token == 0 { Slot::Span } else { Slot::Body(token) };
        if self.take(1,slot).is_err() {
            return Err(ClauseError::Header(HeaderError::Body(token)));
        }
        Ok(op)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), mode <= 4,
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && old(self).position < final(self).position
            && final(host).heads() == if first {
                old(host).heads().push((index, old(self).position, final(ordered)@,name.spec_bytes()))
            } else { old(host).heads() },
    ))]
    fn read_comparison<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        name: &'a str, index: Option<usize>, mode: u64, first: bool,
        equal: &mut Conditions, ordered: &mut Conditions) -> Result<(),ClauseError<'a>>
    {
        let start = self.position;
        let (a,before) = match host.term(self,width,name,index) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self),*old(self),*self); }
        #[cfg(verus_keep_ghost)]
        let mark = *self;
        let op = self.read_operator(mode)?;
        #[cfg(verus_keep_ghost)]
        proof! { suffix_step(*old(self),mark,*self); }
        #[cfg(verus_keep_ghost)]
        let rhs = *self;
        let (b,_) = match host.term(self,width,name,index) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),rhs,*self);
            assert(host.terms()[host.terms().len()-2].2 == a);
            assert(host.terms().last().2 == b);
        }
        if op == 0 { return Err(ClauseError::Unsupported); }
        let p = match pair(&a,&b,64) {
            Ok(v) => v,
            Err(e) => return Err(ClauseError::Shape(e)),
        };
        match host.submit(&p,op,before,start,self.position,name,index,first,equal,ordered) {
            Ok(()) => Ok(()),
            Err(e) => Err(ClauseError::Relation(e)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)),
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && final(self).position == old(self).position + r.unwrap() && r.unwrap() <= 64
            && groups(old(self).tokens@,0,true,0,0) == Some(r.unwrap() as int),
    ))]
    fn open_groups(&mut self) -> Result<u64, ClauseError<'a>> {
        let count = condition_groups(self.tokens).ok_or(ClauseError::Depth)?;
        if count > 0 {
            self.take(count as usize, Slot::Body(5)).map_err(|_| ClauseError::Depth)?;
        }
        Ok(count)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), count <= 64,
        ensures r.is_ok() ==> suffix_of(*old(self), *final(self))
            && final(self).position == old(self).position + count
            && (forall|i:int| 0 <= i < count ==> #[trigger] old(self).tokens[i].body == 9),
    ))]
    fn close_groups(&mut self, count: u64) -> Result<(), ClauseError<'a>> {
        let mut i = 0;
        while i < count {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= count, count <= 64, verus_proof_expr!(self.position == old(self).position + i),
                verus_proof_expr!(suffix_of(*old(self), *self) && well_marked(*old(self)) && well_marked(*self)),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] old(self).tokens[k].body == 9),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(count - i);
            #[cfg(verus_keep_ghost)]
            let before = *self;
            if self.take(1, Slot::Body(9)).is_err() { return Err(ClauseError::Close); }
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self), before, *self);
                assert(old(self).tokens[i as int] == before.tokens[0]);
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), names.valid(),
            mode <= 4,
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let p = groups(ts,0,true,0,0).unwrap();
            let (name,n,depth,outer) = r.unwrap();
            &&& suffix_of(*old(self),*final(self)) && well_marked(*final(self))
            &&& groups(ts,0,true,0,0).is_some() && 0 <= p <= ts.len()
            &&& depth <= 64 && outer <= 64 && n <= 64
            &&& if mode == 4 || (p < ts.len() && ts[p].body == 30) {
                let rest = ts.skip(p+7);
                let inner = groups(rest,0,true,0,0);
                &&& n > 0 && outer == p && p+7 <= ts.len() && ts[p].body == if mode == 4 { 27int } else { 30 }
                &&& well_named(ts[p+1],binding) && !names.contains(ts[p+1].raw.spec_bytes())
                &&& ts[p+2].body == 31 && ts[p+3].body == 25 && ts[p+4].body == 32 && ts[p+6].body == 28
                &&& argument_value(ts[p+5].raw.spec_bytes(),binding) == Some(n as u64)
                &&& inner.is_some() && final(self).position == old(self).position+p+7+inner.unwrap()
                &&& name.spec_bytes() == ts[p+1].raw.spec_bytes()
            } else {
                &&& n == 0 && final(self).position == old(self).position+p
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn clause_prefix(&mut self, names: &Symbols<Value>, binding: Option<(&[u8],u64)>, mode: u64)
        -> Result<(&'a str,usize,u64,u64), ClauseError<'a>>
    {
        let prefix = self.open_groups()?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),*old(self),*self);
            type_suffix(*old(self),*old(self),*self);
        }
        #[cfg(verus_keep_ghost)]
        let mark = *self;
        let look = if self.tokens.is_empty() { 0 } else { self.tokens[0].body };
        let [q,outer,initial,frame] = condition(mode,look,prefix);
        if self.take(1,Slot::Body(q)).is_err() { return Err(ClauseError::Header(HeaderError::Body(q))); }
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),mark,*self);
            type_suffix(*old(self),mark,*self);
        }
        #[cfg(verus_keep_ghost)]
        let index = *self;
        let (name,n,depth) = if frame == 0 { ("",0,initial) } else {
            let (key,count) = match self.read_range(names,binding,body_frame(frame)) {
                Ok(range) => range,
                Err(err) => return Err(ClauseError::Header(err)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self),index,*self);
                assert(ext_equal(self.tokens@,old(self).tokens@.skip(prefix+7)));
            }
            #[cfg(verus_keep_ghost)]
            let inner = *self;
            let depth = self.open_groups()?;
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(*old(self),inner,*self); }
            (key,count,depth)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let ts = old(self).tokens;
            if !mark.tokens.is_empty() { assert(ts[prefix as int] == mark.tokens[0]); }
            assert(groups(ts@,0,true,0,0) == Some(prefix as int));
            assert((q != 0) == (mode == 4 || (prefix < ts.len() && ts[prefix as int].body == 30)));
            if q != 0 {
                assert(index.position == old(self).position + prefix + 1);
                assert(index.tokens[0] == ts[prefix+1]);
                assert(index.tokens[1] == ts[prefix+2]);
                assert(index.tokens[2] == ts[prefix+3]);
                assert(index.tokens[3] == ts[prefix+4]);
                assert(index.tokens[4] == ts[prefix+5]);
                assert(index.tokens[5] == ts[prefix+6]);
                assert(ts[prefix+1].raw.spec_bytes() == name.spec_bytes());
                assert(argument_value(ts[prefix+5].raw.spec_bytes(),binding) == Some(n as u64));
                let inner = groups(ts@.skip(prefix+7),0,true,0,0);
                assert(inner.is_some() && self.position == old(self).position+prefix+7+inner.unwrap());
            }
        }
        Ok((name,n,depth,outer))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), names.valid(),
            old(host).heads().len() == 0, mode <= 4,
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let p = groups(ts,0,true,0,0).unwrap();
            let h = final(host).heads();
            &&& suffix_of(*old(self),*final(self)) && final(self).position > old(self).position
            &&& groups(ts,0,true,0,0).is_some() && 0 <= p < ts.len()
            &&& 1 <= h.len() <= 64
            &&& if mode == 4 || ts[p].body == 30 {
                let rest = ts.skip(p+7);
                let inner = groups(rest,0,true,0,0);
                &&& p+7 <= ts.len() && ts[p].body == if mode == 4 { 27int } else { 30 }
                &&& well_named(ts[p+1],binding) && !names.contains(ts[p+1].raw.spec_bytes())
                &&& ts[p+2].body == 31 && ts[p+3].body == 25 && ts[p+4].body == 32 && ts[p+6].body == 28
                &&& argument_value(ts[p+5].raw.spec_bytes(),binding) == Some(h.len() as u64)
                &&& inner.is_some() && h[0].1 == old(self).position+p+7+inner.unwrap()
                &&& order_ok(h,h[0].1,ts[p+1].raw.spec_bytes(),h.len() as usize,mode==4,guard@)
                &&& mode == 4 ==> h.len() == guard.len() && r.unwrap().1.len() == 0
                &&& forall|i:int| 0 <= i < p ==> #[trigger] ts[
                    final(self).position - old(self).position - p + i].body == 9
            } else {
                &&& h.len() == 1 && h[0].0.is_none() && h[0].1 == old(self).position+p
            }
        },
    ))]
    pub(crate) fn clauses<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        names: &Symbols<Value>, binding: Option<(&[u8],u64)>, mode: u64, guard: &[(Atom,Atom)])
        -> Result<(Conditions,Conditions), ClauseError<'a>>
    {
        let (name,n,depth,outer) = self.clause_prefix(names,binding,mode)?;
        #[cfg(verus_keep_ghost)]
        let start = *self;
        let out = self.replay_clauses(host,width,mode,name,n,guard,depth,outer)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),start,*self);
            let ts = old(self).tokens;
            let h = host.heads();
            let prefix = outer as int;
            assert(h[0].1 == start.position);
            if n != 0 {
                assert(n == h.len());
                assert forall|i:int| 0 <= i < prefix implies #[trigger] ts[
                    self.position - old(self).position - prefix + i].body == 9 by {
                    assert(start.tokens[self.position-start.position-prefix+i] ==
                        ts[self.position-old(self).position-prefix+i]);
                }
            }
        }
        Ok(out)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), old(host).heads().len() == 0,
            mode <= 4, n <= 64, mode == 4 ==> n > 0, initial <= 64, outer <= 64,
        ensures r.is_ok() ==> {
            &&& suffix_of(*old(self), *final(self))
            &&& final(self).position > old(self).position + outer
            &&& forall|k:int| 0 <= k < outer ==> #[trigger] old(self).tokens[
                final(self).position - old(self).position - outer + k].body == 9
            &&& final(host).heads().len() == (if n == 0 { 1int } else { n as int })
            &&& order_ok(final(host).heads(), old(self).position, name.spec_bytes(), n, mode == 4, guard@)
            &&& mode == 4 ==> n == guard.len() && r.unwrap().1.len() == 0
        },
    ))]
    fn replay_clauses<H: ClauseHost<'a>>(&mut self, host: &mut H, width: &mut bool,
        mode: u64, name: &'a str, n: usize, guard: &[(Atom, Atom)], initial: u64, outer: u64)
        -> Result<(Conditions, Conditions), ClauseError<'a>>
    {
        let start = *self;
        let used = *width;
        let (mut equal, mut ordered) = (Vec::new(), Vec::new());
        let (mut done, mut depth, mut lane) = (0usize, 0u64, None);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                mode <= 4, n <= 64, initial <= 64, outer <= 64, depth <= 64,
                verus_proof_expr!(mode == 4 ==> n > 0 && ordered.len() == 0),
                verus_proof_expr!(start == *old(self) && well_marked(start)
                    && suffix_of(start, *self) && well_marked(*self)),
                verus_proof_expr!(done <= if n == 0 { 1usize } else { n }),
                verus_proof_expr!(done > 0 ==> self.position > start.position
                    && host.heads().last().0 == lane && host.heads().last().3 == name.spec_bytes()),
                verus_proof_expr!(host.heads().len() == done
                    && order_ok(host.heads(), start.position, name.spec_bytes(), n, mode == 4, guard@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((64 - done, self.tokens.len()));
            let look = if self.tokens.is_empty() { 0 } else { self.tokens[0].body };
            #[cfg(verus_keep_ghost)]
            let prior = *self;
            let (first, strict) = match next_clause(mode, n, done, guard.len(), depth, look, outer) {
                Clause::Finish(count) => {
                    self.close_groups(count)?;
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        suffix_step(start, prior, *self);
                        assert forall|k:int| 0 <= k < count implies #[trigger] start.tokens[
                            self.position - start.position - count + k].body == 9 by {
                            assert(prior.tokens[k] == start.tokens[prior.position - start.position + k]);
                        }
                    }
                    return Ok((equal, ordered));
                }
                Clause::Coverage => return Err(ClauseError::Coverage),
                Clause::Close(next) => {
                    if self.take(1, Slot::Body(9)).is_err() { return Err(ClauseError::Close); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, prior, *self); }
                    depth = next;
                    continue;
                }
                Clause::More => {
                    if self.take(1, Slot::Body(29)).is_err() { return Err(ClauseError::Depth); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, prior, *self); }
                    #[cfg(verus_keep_ghost)]
                    let after = *self;
                    depth += self.open_groups()?;
                    if depth > 64 { return Err(ClauseError::Depth); }
                    #[cfg(verus_keep_ghost)]
                    proof! { suffix_step(start, after, *self); }
                    (false, None)
                }
                Clause::Read { index, next, strict } => {
                    *self = start;
                    *width = used;
                    lane = index;
                    depth = initial;
                    done = next;
                    (true, strict)
                }
            };
            #[cfg(verus_keep_ghost)]
            let at = *self;
            #[cfg(verus_keep_ghost)]
            let prior_heads: Ghost<Seq<(Option<usize>, usize, Seq<(Atom, Atom)>, Seq<u8>)>> =
                verus_exec_expr!(Ghost(host.heads()));
            self.read_comparison(host,width,name,lane,mode,first,&mut equal,&mut ordered)?;
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(start, at, *self); }
            if let Some(slot) = strict {
                if !failure_guard(guard, &ordered, slot) { return Err(ClauseError::Mismatch); }
                ordered.clear();
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                if first {
                    assert(ext_equal(host.heads().drop_last(), prior_heads@));
                    assert(host.heads().last().0 == lane);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r == 1) == (i < guards && actual == (if fail { 1usize } else { guards })),
        (r == 2) == (!fail && i == guards && actual == guards),
        r <= 2,
))]
fn guard_slot(fail: bool, guards: usize, actual: usize, i: usize) -> u64 {
    generated_body::omega_slot([fail as u64, guards as u64, actual as u64, i as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a.0 == b.0 && a.1 == b.1),
))]
fn same_bound(a: (Atom, Atom), b: (Atom, Atom)) -> bool {
    let (x, y) = (key(a.0), key(a.1));
    let (u, v) = (key(b.0), key(b.1));
    generated_body::omega_matches([x.0, x.1, y.0, y.1, u.0, u.1, v.0, v.1]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (guard@.len() == actual@.len() &&
        forall|j: int| 0 <= j < guard@.len() ==> guard@[j] == actual@[j]),
))]
pub fn success_guard(guard: &[(Atom, Atom)], actual: &[(Atom, Atom)]) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= guard.len(), i <= actual.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> guard@[j] == actual@[j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((guard.len() - i,));
        match guard_slot(false, guard.len(), actual.len(), i) {
            1 => {
                if !same_bound(guard[i], actual[i]) { return false; }
                i += 1;
            }
            action => return action == 2,
        }
    }
}

// Mode 4 normalizes a < b to the bound (b,a). Its violation is strict,
// including when the normalized pair is a final borrow and zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (i < guard@.len() && actual@.len() == 1 && guard@[i as int] == actual@[0]),
        r ==> forall|read: spec_fn(Atom) -> u64|
            (#[trigger] read(actual@[0].1) < read(actual@[0].0)) ==
                !(read(guard@[i as int].0) <= read(guard@[i as int].1)),
))]
pub fn failure_guard(guard: &[(Atom, Atom)], actual: &[(Atom, Atom)], i: usize) -> bool {
    guard_slot(true, guard.len(), actual.len(), i) == 1 && same_bound(guard[i], actual[0])
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn statement_plan(look: u64, branch: u64, r: [u64;10]) -> bool {
        &&& r[0] <= 2
        &&& look == 14 ==> r[0] == 0
        &&& look == 1 ==> ext_equal(r, [1u64,3,1,1,40,2,8,3,if branch == 0 {10} else {3},10])
        &&& look != 1 && look != 14 ==> match branch {
            0 => ext_equal(r, [2u64,1,2,4,5,7,8,3,10,10]),
            1 => ext_equal(r, [2u64,4,3,4,5,6,8,9,3,10]),
            _ => ext_equal(r, [2u64,4,3,4,5,7,8,9,3,10]),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires look <= 33, branch <= 2,
    ensures statement_plan(look,branch,r),
))]
fn statement(look: u64, branch: u64) -> [u64; 10] {
    generated_body::omega_statement([look, branch]).1
}

#[derive(Debug)]
pub(crate) enum StatementError<'a> {
    Mark(u64, &'a str),
    Eof,
    Invalid(&'a str),
    Shadow(&'a str),
    Reassignment,
    Loop,
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn statement_match(t: Token<'_>, code: u64, binding: Option<(&[u8],u64)>) -> bool {
        if code == 40 { well_named(t,binding) } else { t.body == code }
    }

    // Each entry records the exact expression span, scope and returned value.
    pub(crate) trait LocalTrace {
        spec fn evaluations(&self) -> Seq<(usize,usize,Symbols<Value>,Value)>;
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait LocalTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> LocalTrace for T {}

pub(crate) trait LocalHost<'a>: LocalTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), marked_types(*old(at)), names.valid(),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at)) && final(at).position > old(at).position
            && final(self).evaluations() == old(self).evaluations().push(
                (old(at).position,final(at).position,*names,r.unwrap())),
    ))]
    fn expression(&mut self, at: &mut Cursor<'a>, names: &Symbols<Value>)
        -> Result<Value,String>;
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)),
            1 <= len <= 4, start + len <= 10,
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() == (len <= old(self).tokens.len() && forall|i:int| 0 <= i < len ==>
                statement_match(#[trigger] old(self).tokens[i],code[start + i],binding)),
            r.is_ok() ==> suffix_of(*old(self),*final(self)) && well_marked(*final(self))
                && marked_types(*final(self)) && final(self).position == old(self).position + len,
    ))]
    fn statement_marks(&mut self, code: &[u64;10], start: usize, len: usize,
        binding: Option<(&[u8],u64)>) -> Result<(),StatementError<'a>>
    {
        use StatementError::*;
        let ts = self.tokens;
        let mut i = 0;
        while i < len {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self) && ts == self.tokens),
                verus_proof_expr!(well_marked(*self) && marked_types(*self)),
                verus_proof_expr!(start + len <= 10), i <= ts.len(), i <= len, len <= 4,
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    statement_match(#[trigger] ts[j],code[start + j],binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(len - i);
            let want = code[start + i];
            if i == ts.len() {
                return Err(if want == 40 { Eof } else { Mark(want, "") });
            }
            let t = &ts[i];
            if want == 40 {
                match identifier(t.kind, t.operand, bound_spelling(t.raw,binding)) {
                    1 => {}
                    2 => return Err(Shadow(t.raw)),
                    _ => return Err(Invalid(t.raw)),
                }
            } else if t.body != want {
                return Err(Mark(want, t.raw));
            }
            i += 1;
        }
        self.take(len, Slot::Span).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self), *old(self), *self);
            type_suffix(*old(self), *old(self), *self);
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Value> {
        pub closed spec fn snapshot(&self) -> Self { *self }

        proof fn same_index(&self, prior: Symbols<Value>)
            requires prior.valid(), self.keys@ == prior.keys@, self.order@ == prior.order@,
                self.values.len() == prior.values.len(),
            ensures self.valid(),
        {
            assert forall|i:int| 0 <= i < self.keys.len() implies self.listed(i) by {
                assert(prior.listed(i));
            }
            assert forall|i:int,j:int| 0 <= i < j < self.order.len() implies
                precedes(#[trigger] self.at(i), #[trigger] self.at(j)) by {
                assert(precedes(prior.at(i),prior.at(j)));
            }
        }
    }

    #[verifier::opaque]
    pub closed spec fn local_rows(ts: Seq<Token<'_>>, origin: int, initial: Symbols<Value>,
        rows: Seq<(usize,usize,Symbols<Value>,Value)>, names: Symbols<Value>, pos: int,
        binding: Option<(&[u8],u64)>) -> bool
        decreases rows.len()
    {
        if rows.len() == 0 { pos == origin && names == initial }
        else {
            let (start,end,before,value) = rows.last();
            let i = start - origin;
            &&& 3 <= i && start < end && end < origin + ts.len()
            &&& ts[i-3].body == 1 && well_named(ts[i-2],binding) && ts[i-1].body == 2
            &&& ts[end-origin].body == 3 && pos == end + 1
            &&& !before.contains(ts[i-2].raw.spec_bytes())
            &&& names.keys@.drop_last() == before.keys@
            &&& names.keys@.len() == before.keys.len()+1
            &&& names.keys@.last()@ == ts[i-2].raw.spec_bytes()
            &&& names.values@ == before.values@.push(value)
            &&& local_rows(ts,origin,initial,rows.drop_last(),before,start-3,binding)
        }
    }

    pub open spec fn block_return(ts: Seq<Token<'_>>, branch: u64, start: int, end: int,
        finish: int) -> bool
    {
        &&& start < end && 0 <= start && finish <= ts.len()
        &&& if branch == 0 {
            &&& 1 <= start && ts[start-1].body == 4
            &&& finish == end + 2 && ts[end].body == 3 && ts[end+1].body == 10
        } else {
            &&& 4 <= start && ts[start-4].body == 4 && ts[start-3].body == 5
            &&& ts[start-2].body == if branch == 1 { 6int } else { 7 }
            &&& ts[start-1].body == 8
            &&& finish == end + 3 && ts[end].body == 9 && ts[end+1].body == 3 && ts[end+2].body == 10
        }
    }

    // Shift a return from the current statement to offsets in its block.
    proof fn lift_return(block: Cursor<'_>, at: Cursor<'_>, branch: u64, start: int, end: int, finish: int)
        requires suffix_of(block,at),
            start == at.position + if branch == 0 { 1int } else { 4 },
            block_return(at.tokens@,branch,start-at.position,end-at.position,finish-at.position),
        ensures block_return(block.tokens@,branch,start-block.position,end-block.position,finish-block.position),
    {
        let i = at.position - block.position;
        let j = end - at.position;
        let ts = at.tokens;
        let all = block.tokens;
        assert(ts[0] == all[i]);
        assert(ts[j] == all[i+j]);
        assert(ts[j+1] == all[i+j+1]);
        if branch != 0 {
            assert(ts[1] == all[i+1]);
            assert(ts[2] == all[i+2]);
            assert(ts[3] == all[i+3]);
            assert(ts[j+2] == all[i+j+2]);
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), branch <= 2, old(names).valid(),
            statement_plan(if old(self).tokens.len() == 0 { 0 } else { old(self).tokens[0].body },branch,code),
        ensures r.is_ok() ==> {
            let rows = final(host).evaluations();
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            let ts = old(self).tokens@;
            &&& r.unwrap().is_none() == (code[0] == 1)
            &&& rows.len() > 0 && rows.drop_last() == old(host).evaluations()
            &&& suffix_of(*old(self),*final(self)) && base < final(self).position
            &&& final(names).valid() && scope == *old(names) && start < end
            &&& if r.unwrap().is_none() {
                &&& start == base+3 && final(self).position == end+1
                &&& ts.len() >= 3 && ts[0].body == 1 && well_named(ts[1],binding)
                &&& ts[2].body == 2 && ts[end-base].body == 3
                &&& !scope.contains(ts[1].raw.spec_bytes())
                &&& final(names).keys@.drop_last() == scope.keys@
                &&& final(names).keys.len() == scope.keys.len()+1
                &&& final(names).keys@.last()@ == ts[1].raw.spec_bytes()
                &&& final(names).values@ == scope.values@.push(value)
            } else {
                &&& start == base + if branch == 0 { 1int } else { 4 }
                &&& *final(names) == scope && value == r.unwrap().unwrap()
                &&& block_return(ts,branch,start-base,end-base,final(self).position-base)
            }
        },
    ))]
    fn read_statement<H: LocalHost<'a>>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, code: [u64;10], branch: u64, binding: Option<(&[u8],u64)>) -> Result<Option<Value>,StatementError<'a>>
    {
        let ts = self.tokens;
        if code[0] == 0 { return Err(StatementError::Loop); }
        self.statement_marks(&code,3,code[1] as usize,binding)?;
        #[cfg(verus_keep_ghost)]
        let head: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        let value = match host.expression(self,names) {
            Ok(value) => value,
            Err(e) => return Err(StatementError::Host(e)),
        };
        #[cfg(verus_keep_ghost)]
        let tail: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),head@,*self);
            type_suffix(*old(self),head@,*self);
            assert(ext_equal(host.evaluations().drop_last(),old(host).evaluations()));
            assert(host.evaluations().last() == (head@.position,tail@.position,*names,value));
        }
        let result = if code[0] == 1 {
            let mut key = Vec::new();
            key.extend_from_slice(ts[1].raw.as_bytes());
            if names.bind(key,value).is_none() { return Err(StatementError::Reassignment); }
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(names.keys@.drop_last(),old(names).keys@)); }
            None
        } else { Some(value) };
        self.statement_marks(&code,7,code[2] as usize,binding)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            suffix_step(*old(self),tail@,*self);
            let j = tail@.position - old(self).position;
            assert(tail@.tokens[0] == ts[j]);
            assert(host.evaluations().last().2 == *old(names));
            if code[0] == 1 {
                assert(ts[0].body == 1 && well_named(ts[1],binding) && ts[2].body == 2);
                assert(ts[j].body == 3);
                assert(names.keys@.last()@ == ts[1].raw.spec_bytes());
                assert(!old(names).contains(ts[1].raw.spec_bytes()));
                assert(names.values@ == old(names).values@.push(value));
            } else {
                assert(tail@.tokens[1] == ts[j+1]);
                if branch != 0 { assert(tail@.tokens[2] == ts[j+2]); }
                assert(block_return(ts@,branch,head@.position-old(self).position,j,
                    self.position-old(self).position));
            }
        }
        Ok(result)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), branch <= 2,
            old(names).valid(), old(host).evaluations().len() == 0,
        ensures r.is_ok() ==> {
            let rows = final(host).evaluations();
            let (start,end,scope,value) = rows.last();
            let base = old(self).position;
            &&& rows.len() > 0 && suffix_of(*old(self),*final(self))
            &&& final(names).valid() && final(names).keys@ == old(names).keys@
            &&& final(names).values@ == old(names).values@ && final(names).order@ == old(names).order@
            &&& value == r.unwrap()
            &&& local_rows(old(self).tokens@,base as int,*old(names),rows.drop_last(),
                scope,start - if branch == 0 { 1int } else { 4 },binding)
            &&& block_return(old(self).tokens@,branch,start-base,end-base,final(self).position-base)
        },
    ))]
    pub(crate) fn read_block<H: LocalHost<'a>>(&mut self, names: &mut Symbols<Value>,
        host: &mut H, branch: u64, binding: Option<(&[u8],u64)>) -> Result<Value,StatementError<'a>>
    {
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(local_rows);
            assert(local_rows(self.tokens@,self.position as int,*names,
                host.evaluations(),*names,self.position as int,binding));
        }
        let count = names.values.len();
        let mut saved = Vec::new();
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self))),
                verus_proof_expr!(well_marked(*self) && marked_types(*self)),
                verus_proof_expr!(suffix_of(*old(self),*self)), branch <= 2,
                verus_proof_expr!(names.valid() && old(names).valid()),
                verus_proof_expr!(count == old(names).values.len() && count <= names.values.len()),
                verus_proof_expr!(names.keys@.take(count as int) == old(names).keys@),
                verus_proof_expr!(names.values@.take(count as int) == old(names).values@),
                verus_proof_expr!(if names.values.len() == count {
                    names.order@ == old(names).order@ && saved.len() == 0
                } else { saved@ == old(names).order@ }),
                verus_proof_expr!(local_rows(old(self).tokens@,old(self).position as int,old(names).snapshot(),
                    host.evaluations(),names.snapshot(),self.position as int,binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let entry: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*self));
            let ts = self.tokens;
            let code = statement(if ts.is_empty() { 0 } else { ts[0].body },branch);
            let action = generated_validation::omega_block_names([
                code[0],count as u64,names.values.len() as u64,
            ]).1[0];
            if action == 1 { saved.extend_from_slice(&names.order); }
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(*names));
            let result = self.read_statement(names, host, code, branch, binding)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(*old(self), entry@, *self);
                type_suffix(*old(self), entry@, *self);
                let i = entry@.position - old(self).position;
                let ts = entry@.tokens;
                let all = old(self).tokens;
                let j = host.evaluations().last().1 - entry@.position;
                assert(ts[0] == all[i]);
                assert(ts[j] == all[i+j]);
                if result.is_none() {
                    assert(ts[1] == all[i+1]);
                    assert(ts[2] == all[i+2]);
                    assert(names.values.len() == prior@.values.len() + 1);
                    assert(saved@ == old(names).order@);
                    assert(host.evaluations().last().2 == prior@);
                    assert(ext_equal(names.keys@.take(count as int),prior@.keys@.take(count as int)));
                    assert(ext_equal(names.values@.take(count as int),prior@.values@.take(count as int)));
                    assert(local_rows(all@,old(self).position as int,*old(names),host.evaluations(),
                        *names,self.position as int,binding)) by {
                        reveal(local_rows);
                    }
                } else {
                    let (start,end,_,_) = host.evaluations().last();
                    lift_return(*old(self),entry@,branch,start as int,end as int,self.position as int);
                }
            }
            if let Some(v) = result {
                if action == 2 {
                    names.keys.truncate(count);
                    names.values.truncate(count);
                    names.order = saved;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(names.keys@ == old(names).keys@);
                    assert(names.values@ == old(names).values@);
                    assert(names.order@ == old(names).order@);
                    names.same_index(*old(names));
                }
                return Ok(v);
            }
        }
    }
}

pub(crate) struct Procedure {
    code: [u64; 33],
    at: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Phase {
    Matched,
    Guard,
    Block(bool, u64, bool),
    Bind,
    Countdown,
    BadCountdown,
    Clause(ContractRead),
    Finish,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ContractRead {
    pub calls: bool,
    pub mode: u64,
    pub detached: bool,
    pub views: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) closed spec fn equality_clause(single: bool) -> ContractRead {
        ContractRead { calls: single, mode: if single { 2 } else { 3 }, detached: false, views: true }
    }
    pub(crate) closed spec fn complement_clause() -> ContractRead {
        ContractRead { calls: false, mode: 4, detached: false, views: false }
    }
    pub(crate) closed spec fn fallback_clause() -> ContractRead {
        ContractRead { calls: false, mode: 1, detached: true, views: false }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Procedure {
        pub closed spec fn valid(&self) -> bool {
            &&& 2 <= self.at <= self.code[0] <= 32
            &&& 2 <= self.code[1] <= self.code[0]
            &&& forall|i:int| 2 <= i < self.code[0] ==> {
                let op = #[trigger] self.code[i];
                ||| 1 <= op <= 33
                ||| 40 <= op <= if i < self.code[1] { 46int } else { 44 }
            }
        }
    }

    spec fn operation(post: bool, op: u64) -> Phase {
        if op < 40 { Phase::Matched }
        else if post {
            match op {
                40 => Phase::Clause(equality_clause(true)),
                41 => Phase::Clause(equality_clause(false)),
                42 => Phase::Clause(complement_clause()),
                43 => Phase::Clause(fallback_clause()),
                _ => Phase::Finish,
            }
        } else {
            match op {
                40 => Phase::Guard,
                41 => Phase::Block(true, 1, false),
                42 => Phase::Block(false, 2, true),
                43 => Phase::Block(true, 0, false),
                44 => Phase::Countdown,
                45 => Phase::BadCountdown,
                _ => Phase::Bind,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires look <= 33,
    ensures r.valid(), r.body_shape(), r.at == 2, r.code[32] == (if look == 14 { 0int } else { 1 }),
        look == 14 ==> r.code[0] == 3 && r.code[1] == 3 &&
            r.code[2] == (if !pair && !reg && same && inputs == 1 { 44int } else { 45 }),
        look != 14 && pair ==> ext_equal(r.code, [32u64,11,11,40,12,41,13,12,42,10,46,
            22,23,24,25,17,6,26,41,22,23,24,25,17,7,26,5,42,9,29,43,44,1]),
        look != 14 && !pair ==> r.code@.take(7) == seq![7u64,4,43,46,22,40,44],
))]
pub(crate) fn procedure(look: u64, pair: bool, inputs: usize, reg: bool, same: bool) -> Procedure {
    let (_, code) = generated_body::omega_procedure(
        [look, pair as u64, inputs as u64, reg as u64, same as u64]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int| 2 <= i < code[0] implies {
            let op = #[trigger] code[i];
            ||| 1 <= op <= 33
            ||| 40 <= op <= if i < code[1] { 46int } else { 44 }
        } by {
            assert(2 <= i < 32);
        }
        if look != 14 && !pair {
            assert(ext_equal(code@.take(7), seq![7u64,4,43,46,22,40,44]));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if look != 14 && !pair { assert(ext_equal(code@.take(4),seq![7u64,4,43,46])); }
        if look != 14 && pair { assert(ext_equal(code@.take(11),seq![32u64,11,11,40,12,41,13,12,42,10,46])); }
    }
    Procedure { code, at: 2 }
}

impl Procedure {
    // A failed fixed token leaves the schedule and both cursors on the mismatch.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), well_marked(*old(body)), well_marked(*old(post)),
        ensures final(self).valid(), final(self).code == old(self).code,
            final(body).position + final(body).tokens.len() <= 4096,
            final(post).position + final(post).tokens.len() <= 4096,
            r == Ok(None) <==> old(self).at == old(self).code[0],
            final(self).at == old(self).at + if r.is_ok() && r.unwrap().is_some() { 1int } else { 0 },
            old(self).at == old(self).code[0] ==>
                *final(body) == *old(body) && *final(post) == *old(post),
            old(self).at < old(self).code[0] ==> {
                let saved = old(self).at >= old(self).code[1];
                let op = old(self).code[old(self).at as int];
                let before = if saved { *old(post) } else { *old(body) };
                let after = if saved { *final(post) } else { *final(body) };
                let ok = op >= 40 || (before.tokens.len() > 0 && before.tokens[0].body == op);
                &&& if saved { *final(body) == *old(body) } else { *final(post) == *old(post) }
                &&& r.is_ok() == ok
                &&& ok ==> r == Ok(Some(operation(saved, op)))
                &&& !ok ==> r == Err((op, if before.tokens.len() > 0 { before.tokens[0].raw } else { "" }))
                &&& if ok && op < 40 {
                    after.position == before.position + 1 && after.tokens@ == before.tokens@.skip(1)
                } else { after == before }
            },
    ))]
    pub(crate) fn next<'a>(&mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>)
        -> Result<Option<Phase>, (u64, &'a str)>
    {
        let op = self.code[self.at];
        let (_, [event, saved, next]) = generated_tokens::omega_procedure_step([
            self.at as u64, self.code[0], self.code[1], op,
            if body.tokens.is_empty() { 0 } else { body.tokens[0].body },
            if post.tokens.is_empty() { 0 } else { post.tokens[0].body },
        ]);
        self.at = next as usize;
        let c = if saved == 1 { post } else { body };
        match event {
            0 => Ok(None),
            1 => Err((op, if c.tokens.is_empty() { "" } else { c.tokens[0].raw })),
            2 => {
                c.take(1, Slot::Span).unwrap();
                Ok(Some(Phase::Matched))
            }
            _ => Ok(Some(branch(saved == 1, op))),
        }
    }
}

// Only accepted requests enter the trace. The body reader supplies the
// actual width and number of nodes in the selected environment.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait BodyTrace {
        spec fn explicit_rows(&self) -> Seq<(Atom,Atom)>;
        spec fn initial_nodes(&self) -> Seq<Node>;
        spec fn clause_end(&self) -> usize;
        spec fn steps(&self) -> Seq<(Phase, Option<Conditions>, Option<Value>, usize)>;
        spec fn formals(&self) -> Symbols<Value>;
        spec fn reads(&self) -> Seq<(ContractRead,Symbols<Value>,Conditions,Conditions,usize)>;
    }

    impl Procedure {
        pub closed spec fn body_prefix(&self, h: Seq<(Phase,Option<Conditions>,Option<Value>,usize)>,
            prefix: usize, ret: Type, guard: &Conditions, end: usize,
            main: &Option<Value>, other: &Option<Value>) -> bool {
            let guard = *guard;
            let main = *main;
            let other = *other;
            let pair = self.code[1] == 11;
            let guarded = pair && self.at > 3;
            let read = if pair { self.at > 5 } else { self.at > 2 };
            let detached = pair && self.at > 8;
            let j = if pair { 1int } else { 0 };
            &&& h.len() == (if detached { 3int } else if read { j+1 } else if guarded { 1 } else { 0 })
            &&& if guarded { h[0].0 == Phase::Guard && h[0].1 == Some(guard) && h[0].3 == end && end >= prefix }
                else { guard.len() == 0 && end == prefix }
            &&& main.is_some() == read
            &&& read ==> h[j].0 == Phase::Block(true,j as u64,false) && h[j].2 == main && main.unwrap().bits <= 4096
            &&& other.is_some() == detached
            &&& detached ==> h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0 && h[2].2.is_some()
                && output_words(h[2].2.unwrap(),ret,other.unwrap()) && all_available(other.unwrap().lanes@)
        }

        pub closed spec fn body_shape(&self) -> bool {
            ||| self.code[1] == 3 && self.code[0] == 3 && 44 <= self.code[2] <= 45
            ||| self.code@.take(4) == seq![7u64,4,43,46]
            ||| self.code@.take(11) == seq![32u64,11,11,40,12,41,13,12,42,10,46]
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait BodyTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> BodyTrace for T {}

pub(crate) trait BodyHost<'a>: ContractHost<'a> + Sized {
    type Storage;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires names.valid(), well_marked(at),
        ensures r.formals() == names, r.steps().len() == 0, r.reads().len() == 0,
    ))]
    fn begin(store: Self::Storage, at: Cursor<'a>, names: Symbols<Value>,
        binding: Option<(&'a [u8],u64)>, bits: u16, pair: bool, used: bool) -> Self;

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.1.valid(),))]
    fn finish(self) -> (Vec<Node>, Checks, bool);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)),
        ensures r.is_ok() ==> {
            let rows = r.unwrap();
            let after = final(self).initial_nodes();
            &&& suffix_of(*old(at),*final(at))
            &&& final(self).formals() == old(self).formals() && final(self).reads() == old(self).reads()
            &&& if guard {
                &&& old(self).initial_nodes().len() <= after.len()
                &&& after.take(old(self).initial_nodes().len() as int) == old(self).initial_nodes()
                &&& final(self).steps() == old(self).steps().push(
                    (Phase::Guard,Some(rows),None,after.len() as usize))
            } else {
                &&& final(at).position == final(self).clause_end() && rows@ == final(self).explicit_rows()
                &&& final(self).steps() == old(self).steps()
            }
        },
    ))]
    fn predicate(&mut self, at: &mut Cursor<'a>, guard: bool) -> Result<Conditions,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == self.initial_nodes(), r.len() <= 4096,
    ))]
    fn predicate_nodes(&self) -> &[Node];

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == old(self).formals(), final(self).steps() == old(self).steps(),
            final(self).reads() == old(self).reads(),
    ))]
    fn seal(&mut self, size: usize) -> Symbols<Value>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), mode <= 2, detached == (mode == 2),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at)) && r.unwrap().0.bits <= 4096
            && final(self).formals() == old(self).formals() && final(self).reads() == old(self).reads()
            && final(self).steps() == old(self).steps().push(
                (Phase::Block(calls,mode,detached),
                    None,Some(r.unwrap().0),r.unwrap().1)),
    ))]
    fn block(&mut self, at: &mut Cursor<'a>, calls: bool, mode: u64, detached: bool)
        -> Result<(Value,usize),String>;
}

enum Prepared {
    Countdown,
    Bind(Procedure, Conditions, usize, Value, Option<Value>, usize),
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.body_shape(), self.at == 2, input_type(ret),
            prefix == old(host).initial_nodes().len(),
            forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i]),
            well_marked(*old(body)), well_marked(*old(post)), old(host).steps().len() == 0,
        ensures r.is_ok() ==> {
            let h = final(host).steps();
            let paired = self.code[1] == 11;
            &&& final(host).formals() == old(host).formals()
            &&& final(host).reads() == old(host).reads()
            &&& *final(post) == *old(post)
            &&& suffix_of(*old(body),*final(body)) && well_marked(*final(body))
            &&& match r.unwrap() {
                Prepared::Countdown => self.code[1] == 3 && self.code[2] == 44
                    && h.len() == 0 && *final(body) == *old(body),
                Prepared::Bind(p,g,n,v,f,size) => {
                    let j = if paired { 1int } else { 0 };
                    &&& self.code[1] == if paired { 11int } else { 4 }
                    &&& p.code == self.code && p.valid() && p.at == p.code[1]
                    &&& h.len() == if paired { 3int } else { 1 }
                    &&& h[j].0 == Phase::Block(true,j as u64,false)
                    &&& h[j].3 == size && h[j].2.is_some() && output_words(h[j].2.unwrap(),ret,v)
                    &&& if paired {
                        &&& h[0].0 == Phase::Guard && Some(g) == h[0].1 && n == h[0].3 && n >= prefix
                        &&& h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0
                        &&& f.is_some() && all_available(f.unwrap().lanes@)
                        &&& h[2].2.is_some() && output_words(h[2].2.unwrap(),ret,f.unwrap())
                    } else { g.len() == 0 && n == prefix && f.is_none() }
                },
            }
        },
    ))]
    fn prepare<'a,H: BodyHost<'a>>(self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        ret: Type, prefix: usize, host: &mut H) -> Result<Prepared,ContractError<'a>>
    {
        use ContractError::*;
        let mut guard = Vec::new();
        let mut end = prefix;
        let mut main: Option<Value> = None;
        let mut size: usize = 0;
        let mut other: Option<Value> = None;
        let mut plan = Procedure { code: self.code, at: self.at };
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(plan.code == self.code && plan.valid() && plan.body_shape() && plan.at < plan.code[1]),
                verus_proof_expr!(host.formals() == old(host).formals() && host.reads() == old(host).reads()),
                verus_proof_expr!(input_type(ret) && *post == *old(post) && well_marked(*post)),
                verus_proof_expr!(well_marked(*old(body)) && well_marked(*body) && suffix_of(*old(body),*body)),
                verus_proof_expr!(plan.at == 2 ==> *body == *old(body)),
                verus_proof_expr!(main.is_some() ==> host.steps()[if self.code[1] == 11 { 1int } else { 0 }].3 == size),
                verus_proof_expr!(plan.body_prefix(host.steps(),prefix,ret,&guard,end,&main,&other)),
                verus_proof_expr!(host.steps().len() == 0 ==> host.initial_nodes() == old(host).initial_nodes()),
                verus_proof_expr!(prefix == old(host).initial_nodes().len()),
                verus_proof_expr!(forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i])),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(32 - plan.at);
            #[cfg(verus_keep_ghost)]
            let start = *body;
            let phase = match plan.next(body,post) {
                Ok(Some(p)) => p,
                Ok(None) => return Err(Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(start,*body));
                suffix_step(*old(body),start,*body);
            }
            match phase {
                Phase::Matched => {}
                Phase::Guard => {
                    guard = match host.predicate(body,true) {
                        Ok(g) => g,
                        Err(e) => return Err(Host(e)),
                    };
                    let nodes = host.predicate_nodes();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|i:int| 0 <= i < prefix implies predicate_node(#[trigger] nodes@[i]) by {
                            assert(nodes@[i] == old(host).initial_nodes()[i]);
                        }
                    }
                    end = match predicate_end(nodes,prefix,true) {
                        Ok(n) => n,
                        Err(_) => return Err(Return(ReturnError::GuardArithmetic)),
                    };
                }
                Phase::Block(calls,mode,detached) => {
                    let (v,n) = match host.block(body,calls,mode,detached) {
                        Ok(x) => x,
                        Err(e) => return Err(Host(e)),
                    };
                    if detached {
                        other = Some(match v.returned(ret,detached,n) {
                            Ok(v) => v,
                            Err(e) => return Err(Return(e)),
                        });
                    } else {
                        main = Some(v);
                        size = n;
                    }
                }
                Phase::Countdown => return Ok(Prepared::Countdown),
                Phase::BadCountdown => return Err(Return(ReturnError::LoopShape)),
                Phase::Bind => {
                    let v = match main.unwrap().returned(ret,false,0) {
                        Ok(v) => v,
                        Err(e) => return Err(Return(e)),
                    };
                    return Ok(Prepared::Bind(plan,guard,end,v,other,size));
                }
                _ => return Err(Return(ReturnError::Suffix)),
            }
            #[cfg(verus_keep_ghost)]
            proof! { suffix_step(*old(body),start,*body); }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Countdown {
    pub guard: u64,
    pub invariant: u64,
    pub step: u64,
    pub exit: u64,
}

#[derive(Debug)]
pub enum LoopError<'a> {
    Expected(u64, &'a str),
    Eof,
    Literal,
    Suffix,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn loop_codes(post: Seq<Token<'_>>) -> [u64; 26] {
        let eq = post.len() > 2 && post[2].body == 17;
        [14u64,40,15,41,19,40,16,42,20,40,12,40,2,40,21,43,3,10,4,40,3,10,
            22,23,if eq { 17u64 } else { 18u64 },if eq { 25u64 } else { 44u64 }]
    }

    pub open spec fn loop_at(body: Seq<Token<'_>>, post: Seq<Token<'_>>, i: int,
        name: Seq<u8>, binding: Option<(&[u8], u64)>) -> Option<u64>
        recommends 0 <= i < 26
    {
        let ts = if i < 22 { body } else { post };
        let j = if i < 22 { i } else { i-22 };
        let code = loop_codes(post)[i];
        if j >= ts.len() { None }
        else if code > 40 { argument_value(ts[j].raw.spec_bytes(), binding) }
        else if (if code == 40 { ts[j].raw.spec_bytes() == name } else { ts[j].body == code }) {
            Some(0u64)
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r, loop_codes(post@)),
))]
fn countdown(post: &[Token<'_>]) -> [u64; 26] {
    let look = if post.len() > 2 { post[2].body } else { 0 };
    generated_body::omega_countdown([look]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < 26, code <= 44,
    ensures r.0 == (i >= 22), r.1 == (if code < 40 { 0int } else if code == 40 { 1 } else { 2 }),
        r.2 < 4, code > 40 ==> r.2 == code - 41,
))]
fn loop_slot(i: usize, code: u64) -> (bool, u64, usize) {
    let (_, [post, kind, field]) = generated_body::omega_loop_slot([i as u64, code]);
    (post == 1, kind, field as usize)
}

impl<'a> Cursor<'a> {
    // Validate against both original slices before committing the body cursor.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() == (post.len() == 4 && (forall|i: int| 0 <= i < 26 ==>
                #[trigger] loop_at(old(self).tokens@, post@, i, name.spec_bytes(), binding).is_some())),
            r.is_ok() ==> {
                let body = old(self).tokens@;
                let c = r.unwrap();
                &&& body.len() >= 22 && suffix_of(*old(self),*final(self))
                &&& final(self).position == old(self).position + 22
                &&& final(self).tokens@ == body.skip(22)
                &&& Some(c.guard) == loop_at(body, post@, 3, name.spec_bytes(), binding)
                &&& Some(c.invariant) == loop_at(body, post@, 7, name.spec_bytes(), binding)
                &&& Some(c.step) == loop_at(body, post@, 15, name.spec_bytes(), binding)
                &&& if post[2].body == 17 { c.exit == 1 }
                    else { Some(c.exit) == loop_at(body, post@, 25, name.spec_bytes(), binding) }
            },
    ))]
    pub fn read_countdown(&mut self, post: &[Token<'a>], name: &str, binding: Option<(&[u8], u64)>)
        -> Result<Countdown, LoopError<'a>>
    {
        let body = self.tokens;
        let codes = countdown(post);
        let mut values = [0, 0, 0, 1];
        let mut i = 0;
        while i < 26 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(*self == *old(self)), verus_proof_expr!(body == self.tokens),
                verus_proof_expr!(self.position + body.len() <= 4096),
                verus_proof_expr!(ext_equal(codes, loop_codes(post@))),
                i <= 26, verus_proof_expr!(i <= 22 ==> i <= body.len()),
                verus_proof_expr!(i >= 22 ==> body.len() >= 22 && i <= 22 + post.len()),
                verus_proof_expr!(forall|k: int| 0 <= k < i ==>
                    #[trigger] loop_at(body@, post@, k, name.spec_bytes(), binding).is_some()),
                verus_proof_expr!(i > 3 ==> Some(values[0]) == loop_at(body@, post@, 3, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 7 ==> Some(values[1]) == loop_at(body@, post@, 7, name.spec_bytes(), binding)),
                verus_proof_expr!(i > 15 ==> Some(values[2]) == loop_at(body@, post@, 15, name.spec_bytes(), binding)),
                verus_proof_expr!(i <= 25 || post[2].body == 17 ==> values[3] == 1),
                verus_proof_expr!(i > 25 && post[2].body != 17 ==>
                    Some(values[3]) == loop_at(body@, post@, 25, name.spec_bytes(), binding)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((26 - i,));
            let code = codes[i];
            let (saved, kind, field) = loop_slot(i, code);
            let (ts, j) = if saved { (post, i - 22) } else { (body, i) };
            if j >= ts.len() {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some()); }
                return Err(if kind == 2 { LoopError::Eof } else { LoopError::Expected(code, "") });
            }
            let raw = ts[j].raw;
            if kind == 2 {
                let Some(n) = number_argument(raw.as_bytes(), binding, false, false).0
                    else { return Err(LoopError::Literal); };
                values[field] = n;
            } else {
                let ok = if kind == 1 { name_order(raw.as_bytes(), name.as_bytes()) == 0 }
                    else { ts[j].body == code };
                if !ok {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some());
                        assert(!(forall|k: int| 0 <= k < 26 ==>
                            #[trigger] loop_at(body@, post@, k, name.spec_bytes(), binding).is_some()));
                    }
                    return Err(LoopError::Expected(code, raw));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(loop_at(body@, post@, i as int, name.spec_bytes(), binding).is_some());
            }
            i += 1;
        }
        if !contract_accept(true, post.len() - 4, 0, 0) { return Err(LoopError::Suffix); }
        self.tokens = &body[22..];
        self.position += 22;
        Ok(Countdown { guard: values[0], invariant: values[1], step: values[2], exit: values[3] })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (expected == actual && (if finished { count == 0 } else { count > 0 })),
))]
fn contract_accept(finished: bool, count: usize, expected: usize, actual: usize) -> bool {
    generated_validation::omega_accept([finished as u64, count as u64, expected as u64, actual as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 6, symbol <= 11,
    ensures r <= 12, r == (if state == 0 {
        if symbol <= 4 { symbol as int } else if symbol == 11 { 12 } else { 0 }
    } else if symbol == 5 || symbol == 6 { symbol as int }
    else if state == 1 { 11 }
    else if (state == 2 || state == 6) && symbol == 7
        || state == 3 && (symbol == 8 || symbol == 9)
        || (state == 4 || state == 5) && symbol == 10 { symbol as int }
    else { 0 }),
))]
pub fn expression_action(state: u64, symbol: u64) -> u64 {
    generated_expr::omega_parse([state, symbol]).1[0]
}

// Operand marks are the one-based positions in the generated vocabulary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20, next <= 20,
    ensures r <= 11, r == (if param { 2int } else if mark == 2 {
        if next == 1 { 4 } else { 1 }
    } else if 1 <= mark <= 9 { mark + 2 }
    else if kind == 1 || kind == 2 { kind as int } else { 0 }),
))]
pub fn operand_symbol(mark: u64, kind: u64, param: bool, next: u64) -> u64 {
    generated_operand::omega_symbol([mark, kind, param as u64, next]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20, next <= 20, third <= 20,
    ensures r == (if mark == 14 { 1int }
        else if mark == 13 && next == 1 { 2 }
        else if mark == 12 && next == 1 && third == 17 {
            if lane { 4 } else if nested { 5 } else { 3 }
        } else { 0 }),
))]
pub fn named(mark: u64, next: u64, third: u64, lane: bool, nested: bool) -> u64 {
    generated_operand::omega_named([mark, next, third, lane as u64, nested as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (amount < 64 && value <= (u64::MAX >> amount)),
))]
pub fn can_shift(value: u64, amount: u64) -> bool {
    let cap = u64::MAX >> (amount % 64);
    #[cfg(verus_keep_ghost)]
    proof! { assert(1 <= (u64::MAX >> (amount % 64))) by(bit_vector); }
    generated_operand::omega_shift([value, amount, cap]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == (if !value.reg && value.bits <= 64 { 0int } else if local { 2 }
        else if index.is_none() { 1 }
        else if !value.reg || index.unwrap().reg || index.unwrap().bits > 64 { 4 }
        else if calls || mode == 3 { 3 } else { 5 }),
        (r[1] == 1) == (pos < value.slots), r[1] <= 1,
        r[2] == (if value.bits > 64 { 64int } else { value.bits as int }),
))]
fn subscript(value: Type, pos: u64, local: bool, index: Option<Type>, calls: bool, mode: u64)
    -> [u64; 3]
{
    let (vector, width) = match index { Some(i) => (i.reg, i.bits), None => (false, 0) };
    generated_operand::omega_index([
        value.reg as u64, value.bits as u64, value.slots as u64, pos, local as u64,
        index.is_some() as u64, vector as u64, width as u64, calls as u64, mode,
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source <= 5,
    ensures r == match source {
        1 if !present => 10int,
        1 if !number => 6,
        1 if !fits => 11,
        3 if !project => 7,
        _ if 1 <= source <= 3 && !closed => 8,
        _ if 1 <= source <= 2 && !valid => 9,
        3 if !one => 4,
        _ => source as int,
    },
))]
fn finish_index(source: u64, valid: bool, present: bool, number: bool, fits: bool,
    project: bool, closed: bool, one: bool) -> u64 {
    generated_operand::omega_finish_index([
        source, valid as u64, present as u64, number as u64, fits as u64,
        project as u64, closed as u64, one as u64,
    ]).1[0]
}

pub(crate) enum Operand<'a,'v> {
    Read,
    Fold,
    Call(&'a str, &'a [Token<'a>]),
    Whole(&'v Value),
    Word(Atom, u16),
    Dynamic(&'v Value, Atom),
}

#[derive(Debug)]
pub(crate) enum ReferenceError<'a> {
    Unbound, Scalar, Shape, Unchecked, Eof, Literal, Overflow, Projection, Close(&'a str), Range,
}
struct Visible<'v> {
    outer: &'v Symbols<Value>,
    local: Option<(&'v str,&'v Value)>,
}

impl<'v> Visible<'v> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), mark <= 20,
        ensures match r.1 {
            Some(v) => self.binding(name.spec_bytes()) == Some(*v),
            None => self.binding(name.spec_bytes()).is_none(),
        },
        r.0 == (if axis {
            if lane { 2int } else if self.binding(name.spec_bytes()).is_some() { 7 } else { 6 }
        } else if mark == 1 { 1 }
        else if lane { if mark == 9 { 3 } else { 2 } }
        else if self.binding(name.spec_bytes()).is_none() { 5 }
        else if mark == 9 { 4 } else { 0 }),
    ))]
    fn resolve(&self, name: &str, mark: u64, axis: bool, lane: bool) -> (u64,Option<&'v Value>) {
        let state = match self.local {
            Some((key,_)) => name_order(name.as_bytes(),key.as_bytes()) == 0,
            None => false,
        };
        let outer = self.outer.get(name);
        let [action,slot] = generated_decl::omega_reference([
            mark, axis as u64, lane as u64, state as u64, outer.is_some() as u64,
        ]).1;
        let value = match slot {
            1 => Some(self.local.unwrap().1),
            2 => outer,
            _ => None,
        };
        (action,value)
    }
}


#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Value> {
        closed spec fn binding(&self, key: Seq<u8>) -> Option<Value> {
            if self.contains(key) {
                let i = choose|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == key;
                Some(self.values@[i])
            } else { None }
        }
    }

    impl Visible<'_> {
        spec fn valid(&self) -> bool { self.outer.valid() }

        spec fn binding(&self, key: Seq<u8>) -> Option<Value> {
            match self.local {
                Some((name,v)) if name.spec_bytes() == key => Some(*v),
                _ => self.outer.binding(key),
            }
        }
    }

    closed spec fn indexed_value(ts: Seq<Token<'_>>, names: Visible<'_>, v: Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, checked: bool,
        result: Operand<'_,'_>) -> bool
    {
        let key = ts[1].raw.spec_bytes();
        let local = names_width(key,lane);
        let index = names.binding(key);
        let pos = if local { Some(lane.unwrap().1) } else { argument_value(key,binding) };
        &&& ts.len() >= 3 && ts[0].operand == 9 && ts[2].operand == 10
        &&& v.reg || v.bits > 64
        &&& match result {
            Operand::Word(a,bits) => {
                &&& local || index.is_none()
                &&& pos.is_some() && pos.unwrap() < v.lanes.len()
                &&& a == v.lanes@[pos.unwrap() as int]
                &&& bits == if v.bits > 64 { 64int } else { v.bits as int }
            },
            Operand::Dynamic(table,axis) => {
                &&& !local && index.is_some() && checked && v.reg && *table == v
                &&& !index.unwrap().reg && index.unwrap().bits <= 64
                &&& index.unwrap().lanes.len() == 1 && index.unwrap().lanes@[0] == axis
                &&& !pair || ts[1].operand != 14
            },
            _ => false,
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
            old(self).tokens.len() > 0, old(self).tokens[0].operand == 9,
        ensures r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> suffix_of(*old(self),*final(self))
                && final(self).position == old(self).position + 3
                && indexed_value(old(self).tokens@,*names,*v,lane,binding,pair,calls || mode == 3,r.unwrap()),
    ))]
    fn read_index<'v>(&mut self, names: &Visible<'_>, v: &'v Value,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, calls: bool, mode: u64)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        use ReferenceError::*;
        let ts = self.tokens;
        let raw = if ts.len() > 1 { ts[1].raw } else { "" };
        let (kind, binding_value) = names.resolve(raw,0,true,bound_spelling(raw,lane));
        let (number,index) = match kind {
            2 => (Some(lane.unwrap().1),None),
            7 => (None,binding_value),
            _ => (number_argument(raw.as_bytes(),binding,false,false).0,None),
        };
        let i = match number { Some(n) => n, None => 0 };
        let (shape,one) = match index {
            Some(t) => (Some(t.ty()),t.lanes.len() == 1),
            None => (None,false),
        };
        let [source,valid,width] = subscript(v.ty(),i,kind == 2,shape,calls,mode);
        let marks = layout(0);
        let project = ts.len() <= 1 || ts[1].operand != marks[3] || projection(pair,false,false);
        let closed = ts.len() >= 3 && ts[2].operand == marks[4];
        let result = match finish_index(source,valid == 1,ts.len() > 1,number.is_some(),
            i <= usize::MAX as u64,project,closed,one)
        {
            0 => return Err(Scalar),
            1 | 2 => Operand::Word(v.lanes[i as usize],width as u16),
            3 => Operand::Dynamic(v,index.unwrap().lanes[0]),
            4 => return Err(Shape),
            5 => return Err(Unchecked),
            6 => return Err(Literal),
            7 => return Err(Projection),
            8 => return Err(Close(if ts.len() > 2 { ts[2].raw } else { "" })),
            10 => return Err(Eof),
            11 => return Err(Overflow),
            _ => return Err(Range),
        };
        self.take(3,Slot::Span).unwrap();
        Ok(result)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), names.valid(),
        ensures r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> refers(old(self),final(self),name,names,lane,binding,pair,calls,mode,r.unwrap()),
    ))]
    fn read_reference<'v>(&mut self, name: &'a str, names: &Visible<'v>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool, calls: bool, mode: u64)
        -> Result<Operand<'a,'v>,ReferenceError<'a>>
    {
        let mark = if self.tokens.is_empty() { 0 } else { self.tokens[0].operand };
        let (source, base) = names.resolve(name,mark,false,bound_spelling(name,lane));
        #[cfg(verus_keep_ghost)]
        proof! { assert(suffix_of(*self,*self)); }
        match source {
            0 => Ok(Operand::Whole(base.unwrap())),
            1 => {
                self.take(1,Slot::Operand(source)).unwrap();
                Ok(Operand::Call(name,&[]))
            }
            2 => Ok(Operand::Word(Atom::Const(lane.unwrap().1),0)),
            3 => Err(ReferenceError::Scalar),
            4 => self.read_index(names,base.unwrap(),lane,binding,pair,calls,mode),
            _ => Err(ReferenceError::Unbound),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn refers(a: &Cursor<'_>, b: &Cursor<'_>, name: &str, names: &Visible<'_>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        calls: bool, mode: u64, value: Operand<'_,'_>) -> bool {
        let ts = a.tokens@;
        let mark = if ts.len() > 0 { ts[0].operand as int } else { 0int };
        let base = names.binding(name.spec_bytes());
        let local = names_width(name.spec_bytes(),lane);
        &&& suffix_of(*a,*b)
        &&& if mark == 1 {
            &&& match value { Operand::Call(n,p) => n == name && p.len() == 0, _ => false }
            &&& b.position == a.position + 1
        } else if local {
            &&& mark != 9 && *b == *a
            &&& value == Operand::Word(Atom::Const(lane.unwrap().1),0)
        } else {
            &&& base.is_some()
            &&& if mark == 9 {
                &&& b.position == a.position + 3
                &&& indexed_value(ts,*names,base.unwrap(),lane,binding,pair,calls || mode == 3,value)
            } else {
                &&& *b == *a
                &&& match value {
                    Operand::Whole(v) => *v == base.unwrap(),
                    _ => false,
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mark <= 20,
    ensures r[0] == (if reg || bits > 64 { 0int } else if bits == 0 { 1 }
            else if prior != 0 && prior != bits { 2 } else { 3 }),
        r[1] == (if mark == 10 { 10int } else { 8 }),
        r[0] == 1 ==> r[2] == prior, r[0] == 3 ==> r[2] == bits,
        r[3] == (if bits == 0 && value > largest { value } else { largest }),
))]
fn register_item(
    reg: bool, bits: u16, prior: u16, mark: u64, largest: u64, value: u64,
) -> [u64; 4] {
    let next = common_width(prior, bits, 0);
    generated_operand::omega_item([
        reg as u64, bits as u64, next as u64, mark, largest, value,
    ]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures fold ==> ext_equal(r, [1u64,8,18,19]),
        !fold ==> ext_equal(r, [1u64,8,31,5]),
))]
fn operand_form(fold: bool) -> [u64; 4] {
    generated_operand::omega_form([fold as u64]).1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Child {
    Complete, InvalidComparison, Save(u64, bool), Select(bool), Lane,
    Byte, Argument, Start(u64), Update,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= state <= 11,
    ensures r == (if state <= 2 { Child::Complete }
        else if state <= 4 && reg { Child::InvalidComparison }
        else if state == 3 { Child::Save(4, end == 9) }
        else if state == 4 { Child::Save(5, equal) }
        else if state == 5 { Child::Save(6, equal) }
        else if state == 6 { Child::Select(equal) }
        else if state == 7 { Child::Lane }
        else if state == 8 { Child::Byte }
        else if state == 9 { Child::Argument }
        else if state == 10 { Child::Start(11) }
        else { Child::Update }),
))]
fn child(state: u64, reg: bool, end: u64, equal: bool) -> Child {
    let (_, [action, eq]) = generated_operand::omega_child([state, reg as u64, end, equal as u64]);
    match action {
        0 => Child::InvalidComparison,
        1 => Child::Complete,
        4..=6 => Child::Save(action, eq == 1),
        7 => Child::Select(eq == 1),
        8 => Child::Lane,
        9 => Child::Byte,
        10 => Child::Argument,
        11 => Child::Start(action),
        _ => Child::Update,
    }
}

// A suspended frame owns the partial register and the entire pending operation.
// Select operands live on a separate stack, shared by nested selections.
struct Frame<'s> {
    state: u64,
    token: usize,
    pending: Option<(Value, Op, usize)>,
    equal: bool,
    work: Work<'s>,
}

// A suspended call owns its actual schedule, including the remaining phases.
enum Work<'s> {
    Plain,
    Register(Register),
    Argument(Box<Invocation<'s>>),
    Fold(usize, usize, Type),
}

// The formal types and the target stay together, even while a nested
// argument is being read. Only the bound words reach the SSA substitution.
pub(crate) struct Invocation<'s> {
    pub(crate) callee: &'s Compiled,
    pub(crate) args: Vec<Atom>,
    pub(crate) schedule: Call,
}

struct Register {
    bits: u16,
    literal: u64,
    lanes: Vec<Atom>,
}

struct Reduction {
    mode: u64,
    parent: bool,
}

pub(crate) struct Expression<'s> {
    frame: Frame<'s>,
    parents: Vec<Frame<'s>>,
    saved: Vec<Value>,
}

// One borrowed pair of names suffices, since folds cannot nest.
struct Lexical<'a> {
    outer: u16,
    rows: usize,
    index: &'a str,
    state: &'a str,
    bits: u16,
    current: Option<(usize,Value)>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Lexical<'_> {
        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.outer <= 4096 && self.rows <= 4096 && self.bits <= 4096
            &&& self.current.is_some() ==> self.bits > 0 && self.current.unwrap().0 < 64
                && self.current.unwrap().1.lanes.len() > 0 && self.current.unwrap().1.bits == self.bits
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= width <= 4096, rows <= 4096,
    ensures r.valid(), r.outer == width, r.rows == rows, r.bits == 0, r.current.is_none(),
))]
fn lexical<'a>(width: u16, rows: usize) -> Lexical<'a> {
    Lexical { outer: width, rows, index: "", state: "", bits: 0, current: None }
}

impl<'a> Lexical<'a> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r[0] == (if self.bits == 0 { 0int } else if self.current.is_some() { 2 } else { 1 }),
            r[1] == (if self.bits == 0 { self.outer } else { self.bits }), 1 <= r[1] <= 4096,
            (r[2] == 1) == (self.rows < 4096), r[2] <= 1,
    ))]
    fn plan(&self) -> [u64;3] {
        generated_decl::omega_fold_scope([
            self.bits as u64, self.current.is_some() as u64, self.rows as u64, self.outer as u64,
        ]).1
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), 1 <= bits <= 4096,
        ensures final(self).valid(), final(self).current.is_none(), final(self).bits == bits,
            final(self).index == index, final(self).state == state,
            final(self).outer == old(self).outer, final(self).rows == old(self).rows,
    ))]
    fn open(&mut self, index: &'a str, state: &'a str, bits: u16) {
        self.index = index;
        self.state = state;
        self.bits = bits;
        self.current = None;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(), final(self).bits == 0, final(self).current.is_none(),
            final(self).outer == old(self).outer, final(self).rows == old(self).rows,
    ))]
    fn close(&mut self) {
        *self = lexical(self.outer,self.rows);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), round < 64, started <= 64,
        ensures final(self).valid(), final(self).index == old(self).index, final(self).state == old(self).state,
            final(self).outer == old(self).outer, final(self).rows == old(self).rows, final(self).bits == old(self).bits,
            r[0] <= 2, r[0] != 0 ==> r[1] == round + 1,
            (r[0] == 1) == (r[0] != 0 && round == 0),
            (r[0] != 0) == (old(self).bits > 0 && old(self).rows < 4096 && value.bits == old(self).bits
                && value.lanes.len() > 0 && match old(self).current {
                    None => round == 0, Some((i,_)) => i + 1 == round && round == started,
                }),
            final(self).current == (if r[0] != 0 { Some((round,value)) } else { old(self).current }),
    ))]
    fn bind(&mut self, round: usize, value: Value, started: u64) -> [u64;2] {
        let [phase,width,room] = self.plan();
        if phase == 0 || value.bits != width as u16 || value.lanes.is_empty() { return [0,0]; }
        let expected = match &self.current { None => 0, Some((i,_)) => *i as u64 + 1 };
        let step = generated_expr::omega_resume([round as u64,started,expected,room]).1;
        if step[0] != 0 { self.current = Some((round,value)); }
        step
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), names.valid(),
        ensures r.0.valid(), r.0.outer == names, r.2 == (self.bits > 0),
            r.0.local.is_some() == self.current.is_some(),
            self.current.is_none() ==> r.1 == (if self.bits == 0 { lane } else { None }),
            self.current.is_some() ==> {
                &&& r.0.local.unwrap().0 == self.state && *r.0.local.unwrap().1 == self.current.unwrap().1
                &&& r.1.is_some() && r.1.unwrap().0@ == self.index.spec_bytes()
                &&& r.1.unwrap().1 == self.current.unwrap().0
            },
    ))]
    fn view<'v>(&'v self, names: &'v Symbols<Value>, lane: Option<(&'v [u8],u64)>)
        -> (Visible<'v>,Option<(&'v [u8],u64)>,bool)
    {
        match self.plan()[0] {
            0 => (Visible { outer: names, local: None },lane,false),
            1 => (Visible { outer: names, local: None },None,true),
            _ => {
                let (i,v) = self.current.as_ref().unwrap();
                (Visible { outer: names, local: Some((self.state,v)) },Some((self.index.as_bytes(),*i as u64)),true)
            },
        }
    }
}

pub(crate) enum EvalRequest<'a,'s> {
    Apply(usize, Op, [Value; 2]),
    Lookup(usize, Value, Atom),
    Select(usize, bool, [Value; 4]),
    Byte(usize, Atom, &'a [u8]),
    Inline(usize, Box<Invocation<'s>>),
}

pub(crate) trait EvalHost: WordHost + CallHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).sent().len() == 0, final(self).returned().len() == 0,
            final(self).submitted().len() == 0, final(self).failure().is_none(),
            final(self).bindings().len() == 0 && final(self).limits().len() == 0,
    ))]
    fn begin(&mut self, token: usize);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires condition.valid(), out.valid(),
        ensures final(self).failure().is_none(), final(self).bindings().len() == 0,
            final(self).limits().len() == 0,
            r.is_some() ==> r.unwrap().len() == out.count && out.bits <= 64,
    ))]
    fn projection(&mut self, condition: &Pair, out: &Pair, equal: bool) -> Option<Vec<Atom>>;

}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn typed_operands(&self, x: &Value, y: &Value, width: u16) -> bool {
            &&& self.valid() && self.left == x && self.right == y
            &&& self.bits == (if x.bits != 0 { x.bits } else if y.bits != 0 { y.bits } else { width })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires (args.len() == 2 || args.len() == 4), 1 <= width <= 4096,
    ensures {
        let cmp = args.len() == 4;
        let first = if cmp { pair_error(&args[3],&args[2],64) } else { None };
        &&& (match r { Err(e) => Some(e), Ok(_) => None }) ==
            (if first.is_some() { first } else { pair_error(&args[1],&args[0],width) })
        &&& r.is_ok() ==> {
            let (test,out) = r.unwrap();
            &&& test.is_some() == cmp
            &&& test.is_some() ==> test.unwrap().typed_operands(&args[3],&args[2],64)
            &&& out.typed_operands(&args[1],&args[0],width)
        }
    },
))]
pub(crate) fn expression_pairs<'a>(args: &'a [Value], width: u16)
    -> Result<(Option<Pair<'a>>,Pair<'a>),u64>
{
    let mut test: Option<Pair<'a>> = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            args.len() == 2 || args.len() == 4, 1 <= width, width <= 4096,
            verus_proof_expr!(match &test {
                Some(p) => args.len() == 4 && p.typed_operands(&args[3],&args[2],64)
                    && pair_error(&args[3],&args[2],64).is_none(),
                None => true,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((test.is_none() as usize,));
        let (_, [i,j,fallback,more]) = generated_wiring::omega_pair_order([
            args.len() as u64,test.is_some() as u64,width as u64,
        ]);
        let x = &args[i as usize];
        let y = &args[j as usize];
        let bits = generated_wiring::omega_pair_width([
            fallback,x.lanes.len() as u64,x.bits as u64,y.bits as u64,
        ]).1[0];
        if bits == 0 { return Err(2); }
        let p = pair(x,y,bits as u16)?;
        if more == 0 { return Ok((test,p)); }
        test = Some(p);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= width <= 4096, match item { EvalRequest::Inline(_,call) => call.closed(), _ => true },
    ensures match item {
        EvalRequest::Inline(_,call) => match r {
            Ok(v) => v.lanes.len() == call.schedule.sizes[4]
                && final(host).sent().len() == call.schedule.sizes[1]
                && final(host).submitted().len() == call.schedule.sizes[2] + call.schedule.sizes[3]
                && walked(final(host).sent(),final(host).returned(),final(host).submitted(),
                    call.callee.checks@,call.args@,call.callee.nodes@,call.callee.requires@,call.callee.result@,
                    v.lanes@,call.callee.nodes.len()+call.callee.requires.len()+call.callee.checks.len()+call.callee.result.len()),
            Err(_) => true,
        },
        _ => true,
    },
    match r { Ok(v) => v.lanes.len() > 0 && v.bits <= 4096, Err(_) => true },
))]
fn lower_request<'s,H: EvalHost>(item: EvalRequest<'_,'s>, host: &mut H, width: u16)
    -> Result<Value,ExprError<'s>>
{
    use EvalRequest::*;
    let (token,table,axis) = match item {
        Apply(at,op,parts) => {
            host.begin(at);
            let operands = match expression_pairs(&parts,width) {
                Ok((_,pair)) => pair,
                Err(code) => return Err(ExprError::Pair(code)),
            };
            return match operands.arithmetic(op,host) {
                Ok(v) => Ok(v),
                Err(e) => Err(ExprError::Host(e)),
            };
        }
        Select(at,eq,parts) => {
            host.begin(at);
            let (condition,out) = match expression_pairs(&parts,width) {
                Ok((test,out)) => (test.unwrap(),out),
                Err(code) => return Err(ExprError::Pair(code)),
            };
            let cached = host.projection(&condition,&out,eq);
            return match condition.choose(eq,&out,cached,host) {
                Ok(v) => Ok(v),
                Err(e) => Err(ExprError::Host(e)),
            };
        }
        Inline(at,call) => {
            host.begin(at);
            if !call.callee.aligned(call.args.len(),call.schedule.sizes) {
                return Err(ExprError::InvalidCall);
            }
            return match call.expand(host) {
                Ok(v) => Ok(v),
                Err(InlineError::Invalid) => Err(ExprError::InvalidCall),
                Err(InlineError::Host(e)) => Err(ExprError::Host(e)),
            };
        }
        Byte(at,i,text) => {
            if text.len() > 128 { return Err(ExprError::Text); }
            (at,Table::Text(text),i)
        }
        Lookup(at,ref v,i) => {
            if v.lanes.is_empty() || v.lanes.len() > 64 || v.bits > 64 { return Err(ExprError::Scalar); }
            (at,Table::Register(&v.lanes,v.bits),i)
        }
    };
    host.begin(token);
    match table.read(axis,width,host) {
        Ok((word,bits)) => {
            let mut lanes = Vec::new();
            lanes.push(word);
            Ok(Value { reg: false, bits, lanes })
        }
        Err(TableError::Literal) => Err(ExprError::Literal),
        Err(TableError::Host(e)) => Err(ExprError::Host(e)),
    }
}

pub(crate) struct OperandScope<'v> {
    pub names: &'v Symbols<Value>,
    pub types: &'v Symbols<Type>,
    pub used_width: bool,
    pub lane: Option<(&'v [u8], u64)>,
    pub binding: Option<(&'v [u8], u64)>,
    pub pair: bool,
    pub width: u16,
    pub calls: bool,
    pub mode: u64,
}

pub(crate) trait Reader<'a,'s>: EvalHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.names.valid(), r.types.checked_types(), 1 <= r.width <= 4096,
            forall|key:Seq<u8>| match #[trigger] r.names.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            },
    ))]
    fn inputs(&self) -> OperandScope<'_>;

    fn used_width(&mut self, used: bool);

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> r.unwrap().ready(),
    ))]
    fn scope(&self) -> Option<Scope<'s>>;
}

pub(crate) enum ReadError<'a,'s> {
    Operand(OperandError<'a>),
    Header(HeaderError<'a>),
    Action(ExprError<'s>),
    Call(CallError, &'a str, usize),
    State,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.reg == v.reg, r.bits == v.bits, r.lanes@ == v.lanes@,
))]
fn copy_value(v: &Value) -> Value {
    let mut lanes = Vec::with_capacity(v.lanes.len());
    lanes.extend_from_slice(&v.lanes);
    Value { reg: v.reg, bits: v.bits, lanes }
}

enum ExprStep<'a,'s> {
    Resume(Value),
    Read, Apply(usize, Op, [Value; 2]), Return(Value),
    Select(usize, bool, [Value; 4]),
    Byte(usize, Atom, &'a [u8]), Argument(usize, Option<Box<Invocation<'s>>>),
    Fold(Option<usize>, Value),
}

#[derive(Debug)]
pub(crate) enum ExprError<'s> {
    Argument(usize, usize, &'s Compiled), InvalidCall, Seed, Update(usize),
    Delimiter, Comparison, Scalar, Width, Comma, Capacity, Literal,
    Index, Text, Mark(u64,usize), Pair(u64), Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn bindable(raw: Value, ty: Type) -> bool {
        (raw.bits == 0 || raw.bits == ty.bits) && constants_fit(raw,ty.bits) && has_storage(raw,ty)
    }

    spec fn bound_value(raw: Value, ty: Type, v: Value) -> bool {
        &&& bindable(raw,ty)
        &&& v.bits == ty.bits && v.reg == ty.reg && v.lanes.len() == ty.slots
        &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] v.lanes@[j] == word_at(raw,j)
    }

    impl<'s> Invocation<'s> {
        spec fn signature(self) -> bool {
            &&& self.schedule.valid()
            &&& self.callee.sizes() == self.schedule.sizes
            &&& self.callee.countdown.is_none() && self.callee.fallback.len() == 0
            &&& forall|i:int| 0 <= i < self.callee.params.len() ==> input_type(#[trigger] self.callee.params[i])
        }

        spec fn waiting(self) -> bool {
            &&& self.signature() && self.schedule.phase == 1 && self.schedule.done > 0
            &&& self.args.len() == parameter_base(self.callee.params@, self.schedule.done - 1)
        }

        spec fn closed(self) -> bool {
            &&& self.signature() && self.schedule.rank() == self.callee.params.len() + 1
            &&& self.args.len() == parameter_base(self.callee.params@, self.callee.params.len() as int)
        }

        spec fn appended(self, prior: Self, raw: Value) -> bool {
            let i = prior.schedule.done - 1;
            let ty = prior.callee.params@[i];
            let base = prior.args.len() as int;
            &&& self.callee == prior.callee
            &&& self.schedule.sizes == prior.schedule.sizes && self.schedule.rank() == prior.schedule.rank()+1
            &&& self.args.len() == base + ty.slots
            &&& self.args@.take(base) == prior.args@
            &&& bindable(raw,ty)
            &&& forall|j:int| 0 <= j < ty.slots ==> #[trigger] self.args@[base+j] == word_at(raw,j)
        }
    }

    // Selection states 4, 5 and 6 own one, two and three saved operands.
    // At every depth the older frames own a prefix of the operand stack.
    spec fn stacked<'s>(ps: Seq<Frame<'s>>, n: int) -> bool
        decreases ps.len()
    {
        if ps.len() == 0 { n == 0 } else {
            let f = ps.last();
            &&& f.valid(ps.len() - 1)
            &&& f.held() <= n
            &&& stacked(ps.drop_last(), n - f.held())
        }
    }

    impl<'s> Expression<'s> {
        pub closed spec fn valid(&self) -> bool {
            &&& self.frame.valid(self.parents.len() as int)
            &&& self.frame.held() <= self.saved.len()
            &&& stacked(self.parents@, self.saved.len() - self.frame.held())
        }
    }

    impl<'s> Work<'s> {
        spec fn fits(self, state: u64) -> bool {
            match self {
                Work::Plain => state <= 6 || state == 8,
                Work::Register(r) => state == 7 && r.bits <= 64 && r.lanes.len() < 64,
                Work::Argument(c) => state == 9 && c.waiting(),
                Work::Fold(d,n,ty) => input_type(ty) && 1 <= n <= 64 && d <= n
                    && (if d == 0 { state == 10 } else { state == 11 }),
            }
        }
    }

    impl<'s> Frame<'s> {
        spec fn held(self) -> int {
            if 4 <= self.state <= 6 { self.state - 3 } else { 0 }
        }

        spec fn valid(self, depth: int) -> bool {
            &&& 1 <= self.state <= 11
            &&& (self.state == 1) == (depth == 0)
            &&& self.work.fits(self.state)
        }

        closed spec fn fresh(self, state: u64, token: usize) -> bool {
            &&& self.state == state
            &&& self.token == token
            &&& self.pending.is_none()
            &&& !self.equal
            &&& self.work.fits(state)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind == 0 || 3 <= kind <= 7 || kind == 12,
        work.fits(if kind == 0 { 1 } else if kind == 3 { 2 } else if kind == 4 { 3 }
            else if kind == 12 { 7 } else if kind == 6 { 8 } else if kind == 7 { 10 } else { 9 }),
    ensures r.work == work, r.fresh(if kind == 0 { 1 } else if kind == 3 { 2 }
        else if kind == 4 { 3 } else if kind == 12 { 7 } else if kind == 6 { 8 }
        else if kind == 7 { 10 } else { 9 }, token),
))]
fn new_frame<'s>(kind: u64, token: usize, work: Work<'s>) -> Frame<'s> {
    let state = generated_terminal::omega_frame([kind]).1[0];
    Frame { state, token, pending: None, equal: false, work }
}

impl<'s> Frame<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 1 <= self.state <= 11,
        ensures r.mode == (if !ready { 7u64 } else if self.pending.is_some() { 0u64 } else if self.state <= 6 { self.state } else { 1u64 }),
            r.mode <= 7, r.parent == (self.state != 1),
    ))]
    fn reduction(&self, ready: bool) -> Reduction {
        let (_, [mode, back]) = generated_terminal::omega_reduction([self.state, self.pending.is_some() as u64, ready as u64]);
        Reduction { mode, parent: back != 0 }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(saved)@ == old(saved)@.push(value),
            final(self).state == next, final(self).equal == equal,
            final(self).token == old(self).token, final(self).pending == old(self).pending,
            final(self).work == old(self).work,
    ))]
    fn save(&mut self, saved: &mut Vec<Value>, value: Value, next: u64, equal: bool) {
        self.state = next;
        self.equal = equal;
        saved.push(value);
    }
}


impl Register {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).lanes.len() < 64, old(self).bits <= 64,
            v.lanes.len() > 0, old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures r.is_ok() ==> final(self).lanes.len() < 64 && final(self).bits <= 64,
            r.is_ok() ==> old(c).tokens.len() > 0 && final(c).position == old(c).position + 1
                && final(c).tokens@ == old(c).tokens@.skip(1),
            match r {
                Err(e) => e is Scalar || e is Width || e is Comma || e is Literal || e is Capacity,
                Ok(None) => final(self).lanes@ == old(self).lanes@.push(v.lanes[0])
                    && old(c).tokens[0].operand == 8,
                Ok(Some(out)) => {
                    &&& old(c).tokens[0].operand == 10
                    &&& out.reg && out.bits == final(self).bits
                    &&& out.lanes@ == old(self).lanes@.push(v.lanes[0])
                    &&& 1 <= out.lanes.len() <= 64
                },
            },
    ))]
    fn lane<'s>(&mut self, c: &mut Cursor<'_>, v: Value) -> Result<Option<Value>, ExprError<'s>> {
        let item = v.lanes[0];
        let n = match item { Atom::Const(n) => n, _ => 0 };
        let mark = if c.tokens.is_empty() { 0 } else { c.tokens[0].operand };
        let [action, sep, next, high] = register_item(v.reg, v.bits, self.bits, mark, self.literal, n);
        match action {
            1 | 3 => {}
            2 => return Err(ExprError::Width),
            _ => return Err(ExprError::Scalar),
        }
        if c.take(1, Slot::Operand(sep)).is_err() { return Err(ExprError::Comma); }
        let bits = next as u16;
        let fits = literals_fit(0, bits, &[Atom::Const(high)]);
        let room = check_room(self.lanes.len() + 2, 64);
        let end = generated_terminal::omega_lane_end([sep, room as u64, fits as u64]).1[0];
        self.bits = bits;
        self.literal = high;
        self.lanes.push(item);
        match end {
            1 => Ok(None),
            2 => {
                let mut lanes = Vec::new();
                std::mem::swap(&mut self.lanes, &mut lanes);
                Ok(Some(Value { reg: true, bits, lanes }))
            }
            3 => Err(ExprError::Literal),
            _ => Err(ExprError::Capacity),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.valid(), r.frame.fresh(1,0)))]
pub(crate) fn expression<'s>() -> Expression<'s> {
    Expression { frame: new_frame(0, 0, Work::Plain), parents: Vec::new(), saved: Vec::new() }
}

impl<'s> Expression<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), frame.valid(old(self).parents.len() as int + 1), frame.held() == 0,
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame == frame,
    ))]
    fn push(&mut self, mut frame: Frame<'s>) {
        std::mem::swap(&mut self.frame, &mut frame);
        self.parents.push(frame);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.parents@.drop_last() == old(self).parents@);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).parents.len() > 0,
            stacked(old(self).parents@, old(self).saved.len() as int),
        ensures final(self).valid(),
            final(self).frame == old(self).parents@.last(),
            final(self).parents@ == old(self).parents@.drop_last(),
            final(self).saved == old(self).saved,
    ))]
    fn restore(&mut self) {
        self.frame = self.parents.pop().unwrap();
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), head is Group || head is Select || head is Register || head is Byte,
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved,
            final(self).frame.fresh(match head {
                Primary::Group => 2, Primary::Select => 3, Primary::Register => 7, _ => 8,
            }, token),
            head is Register ==> match final(self).frame.work {
                Work::Register(v) => v.bits == 0 && v.literal == 0 && v.lanes.len() == 0,
                _ => false,
            },
    ))]
    pub(crate) fn enter(&mut self, head: Primary<'_>, token: usize) {
        let (kind, work) = match head {
            Primary::Group => (3, Work::Plain),
            Primary::Select => (4, Work::Plain),
            Primary::Register => (12, Work::Register(Register { bits: 0, literal: 0, lanes: Vec::new() })),
            _ => (6, Work::Plain),
        };
        self.push(new_frame(kind, token, work));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), 1 <= count <= 64, input_type(ty),
        ensures final(self).valid(), final(self).parents@ == old(self).parents@.push(old(self).frame),
            final(self).saved == old(self).saved, final(self).frame.fresh(10, token),
            final(self).frame.work == Work::Fold(0, count, ty),
    ))]
    pub(crate) fn enter_fold(&mut self, count: usize, ty: Type, token: usize) {
        self.push(new_frame(7, token, Work::Fold(0, count, ty)));
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), call.valid(), call.rank() == 0, call.sizes == callee.sizes(),
            callee.countdown.is_none(), callee.fallback.len() == 0,
            forall|i:int| 0 <= i < callee.params.len() ==> input_type(#[trigger] callee.params[i]),
            old(c).position + old(c).tokens.len() <= 4096,
        ensures final(self).valid(), final(self).saved == old(self).saved,
            r.is_ok() == (callee.params.len() > 0 || head_mark(old(c).tokens@,0) == 5),
            match r {
                Err(n) => n == 5 && *final(c) == *old(c) && *final(self) == *old(self),
                Ok(Some(done)) => callee.params.len() == 0 && done.closed() && done.callee == callee
                    && done.schedule.sizes == call.sizes && *final(self) == *old(self)
                    && final(c).position == old(c).position + 1 && final(c).tokens@ == old(c).tokens@.skip(1),
                Ok(None) => callee.params.len() > 0 && *final(c) == *old(c)
                    && final(self).parents@ == old(self).parents@.push(old(self).frame)
                    && final(self).frame.fresh(9, token)
                    && match final(self).frame.work {
                        Work::Argument(a) => a.schedule.sizes == call.sizes && a.schedule.done == 1
                            && a.callee == callee && a.args.len() == 0,
                        _ => false,
                    },
            },
    ))]
    pub(crate) fn enter_call(&mut self, c: &mut Cursor<'_>, callee: &'s Compiled,
        mut call: Call, token: usize) -> Result<Option<Box<Invocation<'s>>>,u64>
    {
        let event = call.next();
        let invocation = Box::new(Invocation { callee, args: Vec::with_capacity(callee.inputs), schedule: call });
        match event {
            Some(CallItem::Argument(_mark, _)) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(_mark == 0); }
                self.push(new_frame(5, token, Work::Argument(invocation)));
                Ok(None)
            }
            Some(CallItem::Close(mark)) => {
                if c.take(1,Slot::Operand(mark)).is_err() { return Err(mark); }
                Ok(Some(invocation))
            }
            _ => unreachable!(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
            reduction.mode == (if old(self).frame.pending.is_some() { 0u64 }
                else if old(self).frame.state <= 6 { old(self).frame.state } else { 1u64 }),
            reduction.parent == (old(self).frame.state != 1),
            value.lanes.len() > 0, value.bits <= 4096,
            old(c).position + old(c).tokens.len() <= 4096,
            old(c).tokens.len() > 0 ==> old(c).tokens[0].operand <= 20,
        ensures r.is_ok() ==> final(self).valid() && suffix_of(*old(c),*final(c))
                && final(self).parents.len() <= old(self).parents.len(),
            match r {
                Err(ExprError::Argument(token,i,callee)) => {
                    &&& token == old(self).frame.token && *final(c) == *old(c)
                    &&& match old(self).frame.work {
                        Work::Argument(a) => a.callee == callee && i+1 == a.schedule.done
                            && i < a.callee.params.len() && !bindable(value,a.callee.params[i as int]),
                        _ => false,
                    }
                },
                Err(ExprError::Seed) => match old(self).frame.work {
                    Work::Fold(d,_,ty) => d == 0 && !bindable(value,ty) && *final(c) == *old(c),
                    _ => false,
                },
                Err(ExprError::Update(i)) => match old(self).frame.work {
                    Work::Fold(d,_,ty) => i+1 == d && !bindable(value,ty) && *final(c) == *old(c),
                    _ => false,
                },
                Err(_) => true,
                Ok(step) => match step {
                    ExprStep::Resume(v) => {
                        &&& old(self).parents.len() > 0
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                        &&& final(self).saved == old(self).saved
                        &&& final(c).position == old(c).position + 1
                        &&& v.lanes.len() > 0 && v.bits <= 4096
                        &&& if old(self).frame.state == 2 {
                            old(c).tokens[0].operand == 5 && v == value
                        } else {
                            &&& old(c).tokens[0].operand == 10 && v.reg
                            &&& match old(self).frame.work {
                                Work::Register(reg) => v.lanes@ == reg.lanes@.push(value.lanes[0]),
                                _ => false,
                            }
                        }
                    },
                    ExprStep::Return(v) => old(self).parents.len() == 0 && old(self).saved.len() == 0 && v == value,
                    ExprStep::Apply(pos,op,p) => old(self).frame.pending == Some((p[1],op,pos))
                        && final(self).frame.pending.is_none() && p[0] == value && *final(c) == *old(c)
                        && final(self).parents == old(self).parents && final(self).saved == old(self).saved
                        && final(self).frame.work == old(self).frame.work
                        && final(self).frame.token == old(self).frame.token,
                    ExprStep::Argument(token,next) => {
                        let ts = old(c).tokens@;
                        &&& ts.len() > 0 && final(c).position == old(c).position + 1
                        &&& final(c).tokens@ == ts.skip(1)
                        &&& token == old(self).frame.token && final(self).saved == old(self).saved
                        &&& match old(self).frame.work {
                            Work::Argument(prior) => {
                                &&& next.is_some() == (prior.schedule.done == prior.callee.params.len())
                                &&& match next {
                                    Some(done) => ts[0].operand == 5 && done.closed() && done.appended(*prior,value)
                                        && final(self).frame == old(self).parents@.last()
                                        && final(self).parents@ == old(self).parents@.drop_last(),
                                    None => ts[0].operand == 8 && final(self).parents == old(self).parents
                                        && final(self).frame.token == token
                                        && match final(self).frame.work {
                                            Work::Argument(a) => a.appended(*prior,value),
                                            _ => false,
                                        },
                                }
                            },
                            _ => false,
                        }
                    },
                    ExprStep::Fold(next,v) => {
                        let ts = old(c).tokens@;
                        &&& final(self).saved == old(self).saved
                        &&& ts.len() > 0 && final(c).position == old(c).position + 1
                        &&& final(c).tokens@ == ts.skip(1)
                        &&& match old(self).frame.work {
                            Work::Fold(d,n,ty) => {
                                &&& ts[0].operand == if d == 0 { 20int } else { 5 }
                                &&& bound_value(value,ty,v) && d <= n && next.is_some() == (d < n)
                                &&& match next {
                                    Some(j) => j == d && j < n
                                        && final(self).parents == old(self).parents
                                        && final(self).frame.work == Work::Fold((d+1) as usize,n,ty),
                                    None => final(self).frame == old(self).parents@.last()
                                        && final(self).parents@ == old(self).parents@.drop_last(),
                                }
                            },
                            _ => false,
                        }
                    },
                    ExprStep::Select(token,eq,p) => {
                        let s = old(self).saved@;
                        &&& token == old(self).frame.token && eq == old(self).frame.equal
                        &&& s.len() >= 3 && final(self).saved@ == s.take(s.len()-3)
                        &&& p[0] == value && p[1] == s[s.len()-1]
                        &&& p[2] == s[s.len()-2] && p[3] == s[s.len()-3]
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                    },
                    ExprStep::Byte(token,index,text) => {
                        let ts = old(c).tokens@;
                        &&& old(self).frame.state == 8 && token == old(self).frame.token
                        &&& !value.reg && value.bits <= 64 && index == value.lanes[0]
                        &&& ts.len() >= 3 && ts[0].operand == 8 && ts[2].operand == 5
                        &&& ts[1].decoded.is_some() && text@ == ts[1].decoded.unwrap()@
                        &&& final(c).position == old(c).position + 3 && final(c).tokens@ == ts.skip(3)
                        &&& final(self).frame == old(self).parents@.last()
                        &&& final(self).parents@ == old(self).parents@.drop_last()
                        &&& final(self).saved == old(self).saved
                    },
                    ExprStep::Read => final(self).parents == old(self).parents
                        && final(self).frame.token == old(self).frame.token
                        && (old(self).frame.state >= 9 ==> final(self).frame.work == old(self).frame.work),
                },
            },
    ))]
    fn reduce_child<'a>(&mut self, c: &mut Cursor<'a>, value: Value, reduction: Reduction)
        -> Result<ExprStep<'a,'s>, ExprError<'s>>
    {
        let f = &mut self.frame;
        if reduction.mode == 0 {
            let (x, op, at) = f.pending.take().unwrap();
            return Ok(ExprStep::Apply(at, op, [value, x]));
        }
        let at = c.position;
        let end = match c.infix(reduction.mode) {
            Infix::Reject => return Err(ExprError::Delimiter),
            Infix::Extend(op) => {
                f.pending = Some((value, op, at));
                return Ok(ExprStep::Read);
            }
            Infix::Return(end) => end,
        };
        let action = child(f.state, value.reg, end, f.equal);
        let step = match action {
            Child::Complete => {
                if !reduction.parent { return Ok(ExprStep::Return(value)); }
                ExprStep::Resume(value)
            }
            Child::InvalidComparison => return Err(ExprError::Comparison),
            Child::Save(next, eq) => {
                f.save(&mut self.saved, value, next, eq);
                return Ok(ExprStep::Read);
            }
            Child::Select(eq) => {
                let stack = &mut self.saved;
                ExprStep::Select(f.token, eq, [value, stack.pop().unwrap(),
                    stack.pop().unwrap(), stack.pop().unwrap()])
            }
            Child::Lane => {
                let Work::Register(reg) = &mut f.work else { unreachable!() };
                match reg.lane(c, value)? {
                    Some(register) => ExprStep::Resume(register),
                    None => return Ok(ExprStep::Read),
                }
            }
            Child::Byte => ExprStep::Byte(f.token, value.lanes[0], c.byte_tail(value.reg,value.bits)?),
            Child::Argument => {
                let mut work = Work::Plain;
                std::mem::swap(&mut f.work, &mut work);
                let Work::Argument(mut call) = work else { unreachable!() };
                let i = call.schedule.done - 1;
                let Some(v) = value.typed(call.callee.params[i]) else {
                    return Err(ExprError::Argument(f.token, i, call.callee));
                };
                #[cfg(verus_keep_ghost)]
                let prefix: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(call.args@));
                call.args.extend_from_slice(&v.lanes);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let n = prefix@.len();
                    assert(parameter_base(call.callee.params@, i+1) == call.args.len());
                    assert(ext_equal(call.args@.take(n as int), prefix@));
                    assert forall|j:int| 0 <= j < v.lanes.len() implies
                        #[trigger] call.args@[n+j] == word_at(value,j) by {
                        assert(call.args@[n+j] == v.lanes@[j]);
                    }
                }
                match call.schedule.next() {
                    Some(CallItem::Argument(mark,_)) => {
                        f.work = Work::Argument(call);
                        if c.take(1,Slot::Operand(mark)).is_err() { return Err(ExprError::Mark(mark,0)); }
                        return Ok(ExprStep::Argument(f.token, None));
                    }
                    Some(CallItem::Close(mark)) => {
                        if c.take(1,Slot::Operand(mark)).is_err() { return Err(ExprError::Mark(mark,0)); }
                        ExprStep::Argument(f.token, Some(call))
                    }
                    _ => unreachable!(),
                }
            }
            Child::Start(_) | Child::Update => {
                let Work::Fold(done, count, ty) = f.work else { unreachable!() };
                let Some(value) = value.typed(ty) else {
                    return Err(if done == 0 { ExprError::Seed } else { ExprError::Update(done-1) });
                };
                let (_, [mark, slot, _, scope, _]) = generated_operand::omega_step([
                    count as u64, done as u64, 0, 3, 0,
                ]);
                if c.take(1, Slot::Operand(mark)).is_err() {
                    return Err(ExprError::Mark(mark,0));
                }
                if scope != 10 {
                    f.work = Work::Fold(slot as usize, count, ty);
                    if let Child::Start(next) = action { f.state = next; }
                    let round = (slot-1) as usize;
                    return Ok(ExprStep::Fold(Some(round), value));
                }
                ExprStep::Fold(None, value)
            }
        };
        self.restore();
        Ok(step)
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures {
            let ts = old(self).tokens@;
            let valid = !reg && bits <= 64;
            let comma = head_mark(ts,0) == 8;
            let text = ts.len() >= 2 && ts[1].decoded.is_some();
            let close = head_mark(ts,2) == 5;
            &&& r.is_ok() == (valid && comma && text && close)
            &&& r.is_err() ==> *final(self) == *old(self)
            &&& match r {
                Ok(bytes) => ts.len() >= 3 && bytes@ == ts[1].decoded.unwrap()@
                    && final(self).position == old(self).position + 3 && final(self).tokens@ == ts.skip(3),
                Err(ExprError::Index) => !valid,
                Err(ExprError::Text) => valid && comma && !text,
                Err(ExprError::Mark(n,i)) => valid && ((!comma && n == 8 && i == 0)
                    || (comma && text && !close && n == 5 && i == 2)),
                Err(_) => false,
            }
        },
    ))]
    fn byte_tail<'s>(&mut self, reg: bool, bits: u16) -> Result<&'a [u8],ExprError<'s>> {
        let ts = self.tokens;
        let comma = if ts.is_empty() { 0 } else { ts[0].operand };
        let text = ts.len() >= 2 && ts[1].decoded.is_some();
        let close = if ts.len() < 3 { 0 } else { ts[2].operand };
        let plan = operand_form(false);
        let code = generated_operand::omega_text_end([
            reg as u64, bits as u64, comma, text as u64, close, plan[1], plan[2], plan[3],
        ]).1[0];
        match code {
            1 => {
                self.take(3, Slot::Span).unwrap();
                Ok(ts[1].decoded.as_ref().unwrap().as_slice())
            }
            0 => Err(ExprError::Index),
            31 => Err(ExprError::Text),
            n => Err(ExprError::Mark(n, if n == 5 { 2 } else { 0 })),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (!alias && !known),
))]
pub fn fresh_state(alias: bool, known: bool) -> bool {
    generated_operand::omega_fresh([alias as u64, known as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count < usize::MAX,
    ensures r.is_none() == (done == count),
        r.is_some() ==> r.unwrap() < count &&
            (if reverse { r.unwrap() + done + 1 == count }
             else { r.unwrap() == done && count - (r.unwrap() + 1) < count - done }),
))]
pub fn operand_step(count: usize, done: usize, reverse: bool) -> Option<usize> {
    let (_, [_, slot, _, _, _]) = generated_operand::omega_step([count as u64, done as u64, reverse as u64, 0, 0]);
    if slot == 0 { None } else { Some((slot - 1) as usize) }
}

#[derive(Debug, PartialEq, Eq)]
pub enum CallItem {
    Argument(u64, usize), Close(u64), Node(usize), Premise(usize), Check(usize), Result(usize),
}

pub struct Call {
    sizes: [usize; 5],
    phase: u64,
    done: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Call {
        pub closed spec fn lengths(&self) -> [usize; 5] { self.sizes }

        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.phase <= 5
            &&& forall|k:int| 0 <= k < 5 ==> #[trigger] self.sizes[k] < usize::MAX
            &&& self.done <= self.sizes[self.phase - 1]
        }

        // The independent schedule counts the closing parenthesis as one event.
        pub closed spec fn rank(&self) -> int {
            let n = self.sizes;
            self.done as int + (if self.phase > 1 { n[0]+1 } else { 0 })
                + (if self.phase > 2 { n[1] as int } else { 0 })
                + (if self.phase > 3 { n[2] as int } else { 0 })
                + (if self.phase > 4 { n[3] as int } else { 0 })
        }

        pub closed spec fn event(&self, e: Option<CallItem>) -> bool {
            let n = self.sizes;
            let p = self.rank();
            let nodes = n[0]+1;
            let premises = nodes+n[1];
            let checks = premises+n[2];
            let results = checks+n[3];
            match e {
                Some(CallItem::Argument(mark,i)) =>
                    i == p && i < n[0] && mark == (if i == 0 { 0int } else { 8 }),
                Some(CallItem::Close(mark)) => p == n[0] && mark == 5,
                Some(CallItem::Node(i)) => p == nodes+i && i < n[1],
                Some(CallItem::Premise(i)) => p == premises+i && i < n[2],
                Some(CallItem::Check(i)) => p == checks+i && i < n[3],
                Some(CallItem::Result(i)) => p == results+i && i < n[4],
                None => p == results+n[4],
            }
        }
    }
}

#[derive(Debug,PartialEq,Eq)]
pub(crate) enum CallError { Hidden, Shape }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|k:int| 0 <= k < 5 ==> #[trigger] sizes[k] < usize::MAX,
    ensures {
        let visible = first <= limit <= 4096 && 0 < slot <= limit &&
            if qualified { exact } else { first < slot };
        &&& r.is_ok() == (visible && !looped && fallback == 0)
        &&& (r == Err(CallError::Hidden)) == !visible
        &&& (r == Err(CallError::Shape)) == (visible && (looped || fallback > 0))
        &&& r.is_ok() ==> r.unwrap().valid() && r.unwrap().lengths() == sizes && r.unwrap().rank() == 0
    },
))]
pub(crate) fn start_call(slot: usize, first: usize, limit: usize, qualified: bool, exact: bool,
    looped: bool, fallback: usize, sizes: [usize;5]) -> Result<Call,CallError> {
    let phase = generated_operand::omega_call([
        slot as u64, first as u64, limit as u64, qualified as u64, exact as u64,
        looped as u64, fallback as u64,
    ]).1[0];
    match phase {
        0 => Err(CallError::Hidden),
        2 => Err(CallError::Shape),
        _ => Ok(Call { phase, sizes, done: 0 }),
    }
}

pub type Compiled = Function<Vec<Check>>;

#[derive(Clone,Copy)]
pub(crate) struct Scope<'s> {
    pub exports: &'s Exports<'s,Compiled>,
    pub first: usize,
    pub limit: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<C> GroupTrace for Function<C> {
        closed spec fn spelling(&self) -> Seq<u8> { vstd::utf8::encode_utf8(self.name@) }
    }

    impl Compiled {
        pub closed spec fn sizes(&self) -> [usize;5] {
            [self.params.len(), self.nodes.len(), self.requires.len(), self.checks.len(), self.result.len()]
        }
    }

    impl<'s> Scope<'s> {
        pub closed spec fn ready(&self) -> bool { self.exports.ready() }
    }

    impl<'a> Exports<'a,Compiled> {
        pub closed spec fn ready(&self) -> bool {
            &&& self.aligned()
            &&& forall|i:int,k:int| 0 <= i < self.funcs.values.len() && 0 <= k < 5 ==>
                #[trigger] self.funcs.values@[i].sizes()[k] < usize::MAX
            &&& forall|i:int,j:int| 0 <= i < self.funcs.values.len() &&
                0 <= j < self.funcs.values@[i].params.len() ==>
                    input_type(#[trigger] self.funcs.values@[i].params@[j])
        }
    }

    spec fn accessible(paths: Seq<&[Token<'_>]>, first: usize, limit: usize, i: int, p: &[Token<'_>]) -> bool {
        &&& first <= limit <= 4096 && 0 <= i < limit
        &&& if p.len() == 0 { first <= i }
            else { i < paths.len() && paths[i].len() == p.len()
                && forall|k:int| 0 <= k < p.len() ==>
                    #[trigger] paths[i][k].raw.spec_bytes() == p[k].raw.spec_bytes() }
    }
}

impl<'a> Exports<'a,Compiled> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            !self.funcs.contains(name.spec_bytes()) ==> r == Err(CallError::Hidden),
            forall|i:int| 0 <= i < self.funcs.keys.len() && #[trigger] self.funcs.keys@[i]@ == name.spec_bytes()
                ==> {
                    let target = self.funcs.values[i];
                    let visible = accessible(self.paths@,first,limit,i,path);
                    let looped = target.countdown.is_some();
                    let paired = target.fallback.len() > 0;
                    let sizes = target.sizes();
                    &&& (r == Err(CallError::Hidden)) == !visible
                    &&& (r == Err(CallError::Shape)) == (visible && (looped || paired))
                    &&& r.is_ok() == (visible && !looped && !paired)
                    &&& r.is_ok() ==> *r.unwrap().0 == target && r.unwrap().1.lengths() == sizes
                },
            r.is_ok() ==> {
                let (f,plan) = r.unwrap();
                &&& plan.valid() && plan.rank() == 0 && plan.sizes == f.sizes()
                &&& f.countdown.is_none() && f.fallback.len() == 0
                &&& forall|j:int| 0 <= j < f.params.len() ==> input_type(#[trigger] f.params@[j])
            },
    ))]
    pub(crate) fn resolve_call(&self, first: usize, limit: usize,
        name: &str, path: &[Token<'_>]) -> Result<(&Compiled,Call),CallError>
    {
        let Some(slot) = self.funcs.slot(name) else { return Err(CallError::Hidden) };
        let index = slot - 1;
        let qualified = !path.is_empty();
        let exact = qualified && same_path(self.paths[index],path);
        let target = &self.funcs.values[index];
        let sizes = [target.params.len(),target.nodes.len(),target.requires.len(),
            target.checks.len(),target.result.len()];
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(sizes,target.sizes())); }
        match start_call(slot,first,limit,qualified,exact,target.countdown.is_some(),
            target.fallback.len(),sizes) {
            Ok(schedule) => Ok((target,schedule)),
            Err(error) => Err(error),
        }
    }
}

impl Call {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).lengths() == old(self).lengths(), old(self).event(r),
            final(self).rank() == old(self).rank() + if r.is_some() { 1int } else { 0 },
    ))]
    pub fn next(&mut self) -> Option<CallItem> {
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.sizes == old(self).sizes),
                verus_proof_expr!(self.rank() == old(self).rank()),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((6 - self.phase,));
            let count = self.sizes[(self.phase-1) as usize];
            let i = self.done;
            let (_, [mark, slot, _, action, next]) = generated_operand::omega_step([
                count as u64, i as u64, 0, 1, self.phase,
            ]);
            if action == 7 { return None; }
            self.phase = next;
            self.done = slot as usize;
            return Some(match action {
                0 => continue,
                1 => CallItem::Argument(mark, i),
                2 => CallItem::Node(i),
                3 => CallItem::Premise(i),
                4 => CallItem::Check(i),
                5 => CallItem::Result(i),
                _ => CallItem::Close(mark),
            });
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match a {
        Atom::Param(i) => r.1 == i && r.0 == (if i < inputs { 1int } else { 0 }),
        Atom::Const(n) => r.1 == n && r.0 == 2,
        Atom::Temp(i) => r.1 == i && r.0 == (if i < prior { 3int } else { 0 }),
    },
))]
fn operand_source(a: Atom, inputs: usize, prior: usize) -> (u64,u64) {
    let (tag,n) = key(a);
    let (_, [source]) = generated_body::omega_source([tag,n,inputs as u64,prior as u64]);
    (source,n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source == 1 ==> n < inputs.len(), source == 3 ==> n < prior.len(),
    ensures r == match source {
        1 => Some(inputs[n as int]),
        2 => Some(literal),
        3 => Some(prior[n as int]),
        _ => None,
    },
))]
fn read_source<T: Copy>(source: u64, n: u64, literal: T, inputs: &[T], prior: &[T]) -> Option<T> {
    match source {
        1 => Some(inputs[n as usize]),
        2 => Some(literal),
        3 => Some(prior[n as usize]),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == actual(atom,args@,temps@),
))]
pub fn call_source(atom: Atom, args: &[Atom], temps: &[Atom]) -> Option<Atom> {
    let (source,n) = operand_source(atom,args.len(),temps.len());
    read_source(source,n,atom,args,temps)
}

type CallBound = (Edge, Option<Origin>);

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn mapped_bound(b: CallBound, a: Seq<Atom>, t: Seq<Atom>) -> Option<CallBound> {
        let x = actual(b.0.0,a,t);
        let y = actual(b.0.1,a,t);
        if x.is_some() && y.is_some() { Some(((x.unwrap(),y.unwrap()),b.1)) } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == mapped_bound(b,args@,temps@),
))]
fn call_bound(b: CallBound, args: &[Atom], temps: &[Atom]) -> Option<CallBound> {
    let ((x, y), reason) = b;
    let (lt, l) = key(x);
    let (rt, r) = key(y);
    let (_, [left, right, origin]) = generated_body::omega_obligation([
        lt, l, rt, r, args.len() as u64, temps.len() as u64, reason.is_some() as u64,
    ]);
    if origin == 0 { return None; }
    Some(((read_source(left,l,x,args,temps)?, read_source(right,r,y,args,temps)?),
        if origin == 1 { None } else { reason }))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires capacity <= 4096,
    ensures r == (count <= capacity),
))]
pub fn check_room(count: usize, capacity: usize) -> bool {
    generated_operand::omega_room([count as u64, capacity as u64]).1[0] == 1
}

#[derive(Clone, Copy)]
pub enum Primary<'a> {
    Register,
    Group,
    Select,
    Literal(u64),
    Qualified(&'a str, &'a [Token<'a>]),
    Byte,
    Fold,
    Name(&'a str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixError<'a> {
    Operand, Eof, Literal, Shift, Range, Fold, Projection,
    Identifier(&'a str), Shadow(&'a str), Open(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn head_mark(ts: Seq<Token<'_>>, i: int) -> u64 {
        if 0 <= i < ts.len() { ts[i].operand } else { 0 }
    }

    pub open spec fn colon_pair(ts: Seq<Token<'_>>, i: int) -> bool {
        0 <= i < ts.len() && ts[i].raw.spec_bytes().len() == 2
            && ts[i].raw.spec_bytes()[0] == b':' && ts[i].raw.spec_bytes()[1] == b':'
    }

    // Classify directly from the source tokens, independently of the intermediate actions.
    pub open spec fn prefix_at(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        pair: bool, lane: bool, folding: bool) -> (int, int)
    recommends ts.len() > 0
    {
        let a = ts[0].operand;
        let b = head_mark(ts, 1);
        if names_width(ts[0].raw.spec_bytes(), binding) { (2, if b == 11 { 3 } else { 1 }) }
        else if a == 1 { (3, 1) }
        else if a == 2 && b == 1 { (4, 2) }
        else if a == 9 { (12, 1) }
        else if 3 <= a <= 8 { (0, 1) }
        else if a != 2 && ts[0].kind == 2 { (2, if b == 11 { 3 } else { 1 }) }
        else if a != 2 && ts[0].kind != 1 { (0, 1) }
        else if colon_pair(ts, 1) { (5, 1) }
        else if a == 14 {
            let correct = if pair { b == 15 && head_mark(ts, 2) == 16 } else { b != 15 };
            (if correct { 1 } else { 10 }, if b == 15 { 3 } else { 1 })
        }
        else if a == 13 && b == 1 { (6, 1) }
        else if a == 12 && b == 1 && head_mark(ts, 3) == 17 {
            (if lane { 8 } else if folding { 9 } else { 7 }, 1)
        }
        else { (1, 1) }
    }

    pub open spec fn well_named(t: Token<'_>, binding: Option<(&[u8], u64)>) -> bool {
        t.kind == 1 && t.operand != 14 && !names_width(t.raw.spec_bytes(), binding)
    }

    pub open spec fn path_prefix(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>, i: int) -> bool {
        forall|j:int| 0 <= j < i ==> (if j % 2 == 0 { well_named(#[trigger] ts[j], binding) }
            else { colon_pair(ts,j) })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == names_width(s.spec_bytes(), binding),
))]
fn bound_spelling(s: &str, binding: Option<(&[u8], u64)>) -> bool {
    match binding {
        Some((key, _)) => name_order(s.as_bytes(), key) == 0,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() > 0, forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20,
    ensures (r.0 as int, r.1 as int) == prefix_at(ts@, binding, pair, lane, folding),
))]
fn opening(ts: &[Token<'_>], binding: Option<(&[u8], u64)>, pair: bool, lane: bool, folding: bool)
    -> (u64, usize)
{
    let a = ts[0].operand;
    let b = if ts.len() > 1 { ts[1].operand } else { 0 };
    let param = parameter(bound_spelling(ts[0].raw, binding), 1, false).0 == 2;
    let action = expression_action(0, operand_symbol(a, ts[0].kind, param, b));
    let path = ts.len() > 1 && declaration(2, ts[1].raw.as_bytes(), 0) == 3;
    let third = if ts.len() > 3 { ts[3].operand } else { 0 };
    let form = named(a, b, third, lane, folding);
    let [shift, dot] = generated_operand::omega_suffix([b]).1;
    let valid = projection(pair, dot != 0, ts.len() > 2 && ts[2].operand == 16);
    let (_, [kind, span]) = generated_terminal::omega_opening([
        action, path as u64, form, (shift != 0) as u64, (dot != 0) as u64, valid as u64,
    ]);
    (kind, span as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ts.len() <= 4096, colon_pair(ts@,1),
        forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20,
    ensures r.is_ok() ==> {
        let i = r.unwrap() as int;
        &&& 2 <= i && i + 1 < ts.len() && i % 2 == 0
        &&& path_prefix(ts@, binding, i)
        &&& well_named(ts[i], binding) && ts[i+1].operand == 1
    },
))]
fn call_head<'a>(ts: &'a [Token<'a>], binding: Option<(&[u8], u64)>)
    -> Result<usize, PrefixError<'a>>
{
    let mut i = 0usize;
    while i < ts.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            ts.len() <= 4096, i % 2 == 0, i <= ts.len(),
            verus_proof_expr!(colon_pair(ts@,1) && path_prefix(ts@, binding, i as int)),
            verus_proof_expr!(forall|j:int| 0 <= j < ts.len() ==> #[trigger] ts[j].operand <= 20),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(ts.len() - i);
        let name = ts[i].raw;
        let shadow = parameter(bound_spelling(name, binding), 0, false).0 == 1;
        let check = identifier(ts[i].kind, ts[i].operand, shadow);
        let next = if i+1 < ts.len() { ts[i+1].raw } else { "" };
        let more = i+1 < ts.len() && declaration(2, next.as_bytes(), 0) == 3;
        let open = i+1 < ts.len() && ts[i+1].operand == 1;
        match generated_terminal::omega_component([check, more as u64, open as u64]).1[0] {
            0 => return Err(PrefixError::Identifier(name)),
            2 => return Err(PrefixError::Shadow(name)),
            3 => return Ok(i),
            1 => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(colon_pair(ts@,i+1));
                    assert(path_prefix(ts@, binding, i+2));
                }
                i += 2;
            }
            _ => return Err(PrefixError::Open(next)),
        }
    }
    Err(PrefixError::Eof)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn primary_read(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        pair: bool, lane: bool, folding: bool, n: int, v: Primary<'_>) -> bool {
        let (tag, span) = prefix_at(ts, binding, pair, lane, folding);
        &&& ts.len() > 0
        &&& 1 <= n <= ts.len()
        &&& tag != 5 ==> span == n
        &&& match v {
            Primary::Name(name) => tag == 1 && name == ts[0].raw,
            Primary::Literal(x) => {
                let value = argument_value(type_arg(ts,0), binding);
                let amount = argument_value(type_arg(ts,2), binding);
                &&& tag == 2 && value.is_some()
                &&& if n == 1 { x == value.unwrap() } else {
                    &&& n == 3 && amount.is_some() && amount.unwrap() < 64
                    &&& value.unwrap() <= (u64::MAX >> amount.unwrap())
                    &&& x == (value.unwrap() << amount.unwrap())
                }
            },
            Primary::Group => tag == 3,
            Primary::Select => tag == 4,
            Primary::Qualified(name, path) => {
                &&& tag == 5 && n >= 4 && n % 2 == 0
                &&& name == ts[n-2].raw && ts[n-1].operand == 1
                &&& path@ == ts.take(n-3) && path_prefix(ts,binding,n-2)
                &&& well_named(ts[n-2],binding)
            },
            Primary::Byte => tag == 6,
            Primary::Fold => tag == 7,
            Primary::Register => tag == 12,
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            forall|i:int| 0 <= i < old(self).tokens.len() ==> #[trigger] old(self).tokens[i].operand <= 20,
        ensures match r {
            Err(_) => *final(self) == *old(self),
            Ok(v) => {
                let n = final(self).position - old(self).position;
                &&& primary_read(old(self).tokens@, binding, pair, lane, folding, n, v)
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
            },
        },
    ))]
    pub fn read_primary(&mut self, binding: Option<(&[u8], u64)>, pair: bool, lane: bool, folding: bool)
        -> Result<Primary<'a>, PrefixError<'a>>
    {
        let ts = self.tokens;
        if ts.is_empty() { return Err(PrefixError::Operand); }
        let (kind, mut span) = opening(ts, binding, pair, lane, folding);
        let value = match kind {
            1 => Primary::Name(ts[0].raw),
            2 => {
                let Some(value) = number_argument(ts[0].raw.as_bytes(), binding, false, false).0
                    else { return Err(PrefixError::Literal); };
                if span == 1 { Primary::Literal(value) } else {
                    if ts.len() < 3 { return Err(PrefixError::Eof); }
                    let Some(amount) = number_argument(ts[2].raw.as_bytes(), binding, false, false).0
                        else { return Err(PrefixError::Literal); };
                    if !can_shift(value, amount) { return Err(PrefixError::Shift); }
                    Primary::Literal(value << amount)
                }
            }
            3 => Primary::Group,
            4 => Primary::Select,
            5 => {
                let i = call_head(ts, binding)?;
                span = i + 2;
                Primary::Qualified(ts[i].raw, &ts[..i-1])
            }
            6 => Primary::Byte,
            7 => Primary::Fold,
            8 => return Err(PrefixError::Range),
            9 => return Err(PrefixError::Fold),
            10 => return Err(PrefixError::Projection),
            12 => Primary::Register,
            _ => return Err(PrefixError::Operand),
        };
        self.take(span, Slot::Span).unwrap();
        Ok(value)
    }
}

#[derive(Debug)]
pub(crate) enum OperandError<'a> {
    Prefix(PrefixError<'a>),
    Reference(&'a str, ReferenceError<'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn operand_read<'a,'s>(prior: Expression<'s>, next: Expression<'s>,
        start: Cursor<'a>, end: Cursor<'a>, names: &Visible<'_>, lane: Option<(&[u8],u64)>,
        binding: Option<(&[u8],u64)>, pair: bool, folding: bool, calls: bool, mode: u64,
        value: Operand<'a,'_>) -> bool {
        exists|k: Primary<'a>, m: Cursor<'a>|
            primary_read(start.tokens@,binding,pair,lane.is_some(),folding,m.position-start.position,k)
            && suffix_of(start,m) && suffix_of(m,end)
            && #[trigger] requested(prior,next,start.position,k,m,end,names,lane,binding,pair,calls,mode,value)
    }

    spec fn requested<'a,'s>(prior: Expression<'s>, next: Expression<'s>, start: usize,
        head: Primary<'a>, mid: Cursor<'a>, end: Cursor<'a>, names: &Visible<'_>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        calls: bool, mode: u64, value: Operand<'a,'_>) -> bool {
        match head {
            Primary::Name(name) => prior == next && refers(&mid,&end,name,names,lane,binding,pair,calls,mode,value),
            Primary::Literal(n) => prior == next && mid == end && value == Operand::Word(Atom::Const(n),0),
            Primary::Qualified(n,p) => prior == next && mid == end && value == Operand::Call(n,p),
            Primary::Fold => prior == next && mid == end && value == Operand::Fold,
            _ => {
                &&& value == Operand::Read
                &&& next.parents@ == prior.parents@.push(prior.frame)
                &&& next.saved == prior.saved
                &&& next.frame.fresh(match head {
                    Primary::Group => 2, Primary::Select => 3, Primary::Register => 7, _ => 8,
                },start)
                &&& if head is Byte {
                    head_mark(mid.tokens@,0) == 1 && end.position == mid.position + 1
                } else { end == mid }
            },
        }
    }
}

impl<'s> Expression<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), names.valid(),
        ensures r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
                &&& final(c).position > old(c).position
                &&& operand_read(*old(self),*final(self),*old(c),*final(c),names,lane,binding,pair,
                    folding,calls,mode,r.unwrap())
            },
    ))]
    fn operand<'a,'v>(&mut self, c: &mut Cursor<'a>, names: &Visible<'v>,
        lane: Option<(&[u8],u64)>, binding: Option<(&[u8],u64)>, pair: bool,
        folding: bool, calls: bool, mode: u64) -> Result<Operand<'a,'v>,OperandError<'a>>
    {
        let token = c.position;
        let h = match c.read_primary(binding,pair,lane.is_some(),folding) {
            Ok(h) => h,
            Err(e) => return Err(OperandError::Prefix(e)),
        };
        #[cfg(verus_keep_ghost)]
        let mid: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(suffix_of(*old(c),*c));
            assert(suffix_of(*c,*c));
            type_suffix(*old(c),*c,*c);
        }
        let item = match h {
            Primary::Name(name) => match c.read_reference(name,names,lane,binding,pair,calls,mode) {
                Ok(v) => v,
                Err(e) => return Err(OperandError::Reference(name,e)),
            },
            Primary::Literal(n) => Operand::Word(Atom::Const(n),0),
            Primary::Qualified(name,path) => Operand::Call(name,path),
            Primary::Fold => Operand::Fold,
            _ => {
                if let Primary::Byte = h {
                    let open = operand_form(false)[0];
                    c.take(1,Slot::Operand(open)).unwrap();
                }
                self.enter(h,token);
                Operand::Read
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(suffix_of(mid@,*c));
            type_suffix(*old(c),mid@,*c);
            assert(requested(*old(self),*self,token,h,mid@,*c,names,lane,binding,pair,calls,mode,item));
            assert(primary_read(old(c).tokens@,binding,pair,lane.is_some(),folding,mid@.position-token,h));
            assert(c.position > token);
            assert(operand_read(*old(self),*self,*old(c),*c,names,lane,binding,pair,folding,calls,mode,item));
        }
        Ok(item)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(c).position + old(c).tokens.len() <= 4096,
            scope.is_some() ==> scope.unwrap().ready(),
        ensures r.is_ok() ==> {
            &&& final(self).valid() && final(self).saved == old(self).saved
            &&& suffix_of(*old(c),*final(c))
            &&& match r { Ok(Some(call)) => call.closed(), _ => true }
        },
    ))]
    fn read_call<'a>(&mut self, c: &mut Cursor<'a>, scope: Option<Scope<'s>>,
        name: &'a str, path: &'a [Token<'a>], token: usize)
        -> Result<Option<Box<Invocation<'s>>>,ReadError<'a,'s>>
    {
        let Some(env) = scope else {
            return Err(ReadError::Call(CallError::Hidden,name,token));
        };
        let (callee,schedule) = match env.exports.resolve_call(env.first,env.limit,name,path) {
            Ok(call) => call,
            Err(e) => return Err(ReadError::Call(e,name,token)),
        };
        match self.enter_call(c,callee,schedule,token) {
            Ok(call) => Ok(call),
            Err(mark) => Err(ReadError::Action(ExprError::Mark(mark,0))),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), marked_types(*old(c)), old(scope).valid(),
        ensures final(scope).valid(), r.is_ok() ==> {
            &&& final(self).valid() && suffix_of(*old(c),*final(c)) && marked_types(*final(c))
            &&& final(c).position > old(c).position
            &&& match r {
                Ok(Some(v)) => v.lanes.len() > 0 && v.bits <= 4096,
                _ => true,
            }
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn fetch<'a,H:Reader<'a,'s>>(&mut self, c: &mut Cursor<'a>, host: &mut H, scope: &mut Lexical<'a>)
        -> Result<Option<Value>,ReadError<'a,'s>>
    {
        use ReadError::Action;
        let token = c.position;
        let src = host.inputs();
        let (names,lane,folding) = scope.view(src.names,src.lane);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|key:Seq<u8>| match #[trigger] names.binding(key) {
                Some(v) => v.lanes.len() > 0 && v.bits <= 4096,
                None => true,
            } by {
                if names.binding(key) != src.names.binding(key) {
                    assert(names.local.is_some());
                    assert(scope.current.is_some());
                }
            }
        }
        let item = match self.operand(c,&names,lane,src.binding,src.pair,folding,src.calls,src.mode) {
            Ok(item) => item,
            Err(e) => return Err(ReadError::Operand(e)),
        };
        #[cfg(verus_keep_ghost)]
        let mid: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        let task = match item {
            Operand::Read => return Ok(None),
            Operand::Whole(v) => return Ok(Some(copy_value(v))),
            Operand::Word(a,bits) => {
                let mut lanes = Vec::new();
                lanes.push(a);
                return Ok(Some(Value { reg: false, bits, lanes }));
            }
            Operand::Dynamic(v,index) => EvalRequest::Lookup(token,copy_value(v),index),
            Operand::Fold => {
                let (index,count,state,ty,used) = match c.fold_header(&src) {
                    Ok(header) => header,
                    Err(e) => return Err(ReadError::Header(e)),
                };
                scope.open(index,state,ty.bits);
                host.used_width(used);
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                self.enter_fold(count,ty,token);
                return Ok(None);
            }
            Operand::Call(name,path) => {
                let pending = self.read_call(c,host.scope(),name,path,token)?;
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(c),mid@,*c); }
                let Some(call) = pending else { return Ok(None); };
                EvalRequest::Inline(token,call)
            }
        };
        match lower_request(task,host,scope.plan()[1] as u16) {
            Ok(v) => Ok(Some(v)),
            Err(e) => Err(Action(e)),
        }
    }
}

// The first update starts strictly beyond the previous body. Subsequent
// updates rewind to that exact token, increasing the bounded round number.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires marked_types(*old(c)),
    ensures r.is_ok() ==> suffix_of(*old(c),*final(c))
        && marked_types(*final(c)) && final(c).position > old(c).position,
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub(crate) fn evaluate_expression<'a,'s,H:Reader<'a,'s>>(c: &mut Cursor<'a>, host: &mut H)
    -> Result<Value,ReadError<'a,'s>>
{
    let base = host.inputs();
    let mut scope = lexical(base.width,base.names.values.len());
    let mut stack = expression();
    let mut body = *c;
    let mut started = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! { assert(suffix_of(*old(c),*c)); }
    let mut child: Option<Value> = None;
    #[cfg(verus_keep_ghost)]
    let mut path: Ghost<Seq<Frame<'s>>> = verus_exec_expr!(Ghost(stack.parents@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(scope.valid() && stack.valid() && marked_types(*old(c)) && marked_types(*c)),
            verus_proof_expr!(suffix_of(*old(c),body) && suffix_of(*old(c),*c)),
            verus_proof_expr!(started > 0 ==> body.position > old(c).position),
            verus_proof_expr!(match &child {
                None => true,
                Some(v) => c.position > old(c).position && v.lanes.len() > 0 && v.bits <= 4096,
            }),
            verus_proof_expr!(stack.parents.len() <= path@.len()
                && stack.parents@ == path@.take(stack.parents.len() as int)),
            body.position <= c.position, started <= 64,
        ]);
        // Without reading or advancing the fold, a reduction either asks for an
        // operand, pops a frame, or finishes the pending operation in this frame.
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((body.tokens.len(),64u64-started,c.tokens.len(),
            child.is_some() as usize,stack.parents.len(),stack.frame.pending.is_some() as usize));
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Cursor<'a>> = verus_exec_expr!(Ghost(*c));
        let plan = stack.frame.reduction(child.is_some());
        if plan.mode == 7 {
            child = stack.fetch(c,host,&mut scope)?;
            #[cfg(verus_keep_ghost)]
            {
                path = verus_exec_expr!(Ghost(stack.parents@));
                proof! {
                    type_suffix(*old(c),before@,*c);
                    assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
                }
            }
            continue;
        }
        let step = match stack.reduce_child(c,child.take().unwrap(),plan) {
            Ok(step) => step,
            Err(e) => return Err(ReadError::Action(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(c),before@,*c);
            assert(ext_equal(stack.parents@,path@.take(stack.parents.len() as int)));
        }
        let task = match step {
            ExprStep::Read | ExprStep::Argument(_,None) => continue,
            ExprStep::Return(v) => return Ok(v),
            ExprStep::Resume(v) => { child = Some(v); continue; }
            ExprStep::Apply(at,op,parts) => EvalRequest::Apply(at,op,parts),
            ExprStep::Select(at,eq,parts) => EvalRequest::Select(at,eq,parts),
            ExprStep::Byte(at,index,text) => EvalRequest::Byte(at,index,text),
            ExprStep::Argument(at,Some(call)) => EvalRequest::Inline(at,call),
            ExprStep::Fold(None,v) => {
                scope.close();
                child = Some(v);
                continue;
            }
            ExprStep::Fold(Some(round),v) => {
                let [mode,next] = scope.bind(round,v,started);
                if mode == 0 { return Err(ReadError::State); }
                if mode == 1 {
                    body = *c;
                } else {
                    *c = body;
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(c),body,body); }
                }
                started = next;
                continue;
            }
        };
        child = match lower_request(task,host,scope.plan()[1] as u16) {
            Ok(v) => Some(v),
            Err(e) => return Err(ReadError::Action(e)),
        };
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Infix {
    Reject,
    Extend(Op),
    Return(u64),
}

#[cfg(verus_keep_ghost)]
verus! {
    // After a completed value, only the six punctuation marks can be consumed.
    pub(crate) closed spec fn infix_at(state: u64, t: Seq<Token<'_>>) -> Infix {
        let m = if t.len() == 0 { 0u64 } else { t[0].operand };
        if m == 3 { Infix::Extend(Op::Add) }
        else if m == 4 { Infix::Extend(Op::Sub) }
        else if state == 1 { Infix::Return(11) }
        else if (state == 2 || state == 6) && m == 5 { Infix::Return(7) }
        else if state == 3 && m == 6 { Infix::Return(8) }
        else if state == 3 && m == 7 { Infix::Return(9) }
        else if (state == 4 || state == 5) && m == 8 { Infix::Return(10) }
        else { Infix::Reject }
    }
}

impl Cursor<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 1 <= state <= 6, old(self).position + old(self).tokens.len() <= 4096,
            old(self).tokens.len() > 0 ==> old(self).tokens[0].operand <= 20,
        ensures
            r == infix_at(state, old(self).tokens@),
            if r == Infix::Reject || r == Infix::Return(11) {
                *final(self) == *old(self)
            } else {
                &&& old(self).tokens.len() > 0
                &&& final(self).position == old(self).position + 1
                &&& final(self).tokens@ == old(self).tokens@.skip(1)
            },
    ))]
    pub(crate) fn infix(&mut self, state: u64) -> Infix {
        let ts = self.tokens;
        let mark = if ts.is_empty() { 0 } else { ts[0].operand };
        let action = expression_action(state, operand_symbol(mark, 0, false, 0));
        let (_, [route, count]) = generated_operand::omega_continuation([action]);
        if count != 0 {
            self.tokens = &ts[count as usize..];
            self.position += count as usize;
        }
        match route {
            0 => Infix::Reject,
            1 => Infix::Extend(Op::Add),
            2 => Infix::Extend(Op::Sub),
            _ => Infix::Return(action),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parsed_form(word: Seq<u8>, bind: bool, open: u8, sep: u8, close: u8) -> TypeForm {
        if word.len() == 3 && word[0] == b'U' && word[1] == b'6' && word[2] == b'4' {
            if bind { TypeForm::Invalid } else { TypeForm::U64 }
        } else if word.len() == 3 && word[0] == b'N' && word[1] == b'a' && word[2] == b't' {
            if !bind && open == 91 && sep == 93 { TypeForm::Natural } else { TypeForm::Invalid }
        } else if word.len() == 3 && word[0] == b'R' && word[1] == b'e' && word[2] == b'g' {
            if bind || open != 91 { TypeForm::Invalid }
            else if sep == 93 { TypeForm::Register }
            else if sep == 44 && close == 93 { TypeForm::SizedRegister }
            else { TypeForm::Invalid }
        } else { TypeForm::Alias }
    }
}

/// The same byte spelling selects the type constructor or forbids its redeclaration.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == parsed_form(word@, bind, open, sep, close),
))]
pub fn type_form(word: &[u8], bind: bool, open: u8, sep: u8, close: u8) -> TypeForm {
    let (a, b, c) = if word.len() == 3 { (word[0], word[1], word[2]) } else { (0, 0, 0) };
    let (_, [head]) = generated_expr::omega_type_word([
        word.len() as u64, a as u64, b as u64, c as u64,
    ]);
    let (_, [form]) = generated_expr::omega_type_form([
        head, if bind {1} else {0}, open as u64, sep as u64, close as u64,
    ]);
    match form {
        1 => TypeForm::Alias,
        2 => TypeForm::U64,
        3 => TypeForm::Natural,
        4 => TypeForm::Register,
        5 => TypeForm::SizedRegister,
        _ => TypeForm::Invalid,
    }
}

/// Token count after a parameter. Zero rejects the signature.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if sep == b',' { 1int }
        else if sep != b')' || !arrow { 0int }
        else if !open { 2int }
        else if flag && comma { 5int } else { 0int }),
))]
pub fn signature(sep: u8, arrow: bool, open: bool, flag: bool, comma: bool) -> usize {
    let (_, [tokens]) = generated_expr::omega_signature([
        sep as u64, arrow as u64, open as u64, flag as u64, comma as u64,
    ]);
    tokens as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if pair { dot && one } else { !dot }),
))]
pub fn projection(pair: bool, dot: bool, one: bool) -> bool {
    let (_, [ok]) = generated_expr::omega_projection([pair as u64, dot as u64, one as u64]);
    ok == 1
}

/// Return zero for an invalid declaration, before narrowing either dimension.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r != 0) == (1 <= bits && (if reg { 1 <= slots <= 64 && bits <= 64 } else { bits <= 4096 })),
        r != 0 ==> r == bits,
))]
pub fn declared_width(reg: bool, slots: u64, bits: u64) -> u16 {
    let (_, [width]) = generated_expr::omega_extent([if reg {1} else {0}, slots, bits]);
    width as u16
}

/// Register flag, token span, then length and width offsets (zero for defaults).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !matches!(form, TypeForm::Alias | TypeForm::Invalid),
    ensures match form {
        TypeForm::U64 => ext_equal(r, [0u64,1,0,0]),
        TypeForm::Natural => ext_equal(r, [0u64,4,0,2]),
        TypeForm::Register => ext_equal(r, [1u64,4,2,0]),
        TypeForm::SizedRegister => ext_equal(r, [1u64,6,2,4]),
        _ => false,
    },
))]
pub fn builtin(form: TypeForm) -> [u64; 4] {
    let tag = match form {
        TypeForm::U64 => 2,
        TypeForm::Natural => 3,
        TypeForm::Register => 4,
        TypeForm::SizedRegister => 5,
        _ => unreachable!(),
    };
    generated_operand::omega_builtin([tag]).1
}

/// Validate the original numbers before narrowing a count or a width.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !reg ==> length == 1,
    ensures r.is_some() == (1 <= bits && (if reg { 1 <= length <= 64 && bits <= 64 } else { bits <= 4096 })),
        r.is_some() ==> 1 <= r.unwrap().0 <= 64 && r.unwrap().1 == bits,
        r.is_some() && reg ==> r.unwrap().0 == length,
        r.is_some() && !reg ==> 64 * (r.unwrap().0 - 1) < bits <= 64 * r.unwrap().0,
))]
pub fn storage(reg: bool, length: u64, bits: u64) -> Option<(usize, u16)> {
    let width = declared_width(reg, length, bits);
    if width == 0 { return None; }
    let (_, [words]) = generated_operand::omega_storage([reg as u64, length, bits / 64, bits % 64]);
    Some((words as usize, width))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == (if !fresh { 4int } else if sep == b',' { 1int }
            else if sep != b')' || !arrow { 0int } else if !open { 2int }
            else if flag && comma { 3int } else { 0int }),
        1 <= r.0 <= 3 ==> r.1 == (if r.0 == 3 { 5int } else { r.0 as int }),
))]
pub fn header(fresh: bool, sep: u8, arrow: bool, open: bool, flag: bool, comma: bool) -> (u64, usize) {
    let span = signature(sep, arrow, open, flag, comma);
    let (_, [action]) = generated_operand::omega_header([span as u64, fresh as u64]);
    (action, span)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parameter_action(ts: Seq<Token<'_>>, fresh: bool) -> u64 {
        if !fresh { 4 }
        else if ts.len() > 0 && ts[0].look.sep == b',' { 1 }
        else if ts.len() < 2 || ts[0].look.sep != b')' || !ts[1].look.arrow { 0 }
        else if ts.len() < 3 || !ts[2].look.open { 2 }
        else if ts.len() >= 5 && ts[3].look.flag && ts[4].look.comma { 3 }
        else { 0 }
    }

    pub open spec fn witness_entry(ts: Seq<Token<'_>>, pair: bool) -> Result<bool, (u64, usize)> {
        let at = pair as int;
        if pair && (ts.len() == 0 || ts[0].operand != 5) { Err((5, 0)) }
        else if ts.len() <= at || !ts[at].look.witness { Ok(false) }
        else if ts.len() <= at + 1 || ts[at + 1].operand != 1 { Err((1, (at + 1) as usize)) }
        else { Ok(true) }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
        ensures
            r == parameter_action(old(self).tokens@, fresh),
            r == 0 || r == 4 ==> *final(self) == *old(self),
            1 <= r <= 3 ==> {
                let span = if r == 3 { 5int } else { r as int };
                &&& span <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(span)
                &&& final(self).position == old(self).position + span
            },
    ))]
    pub fn after_parameter(&mut self, fresh: bool) -> u64 {
        let ts = self.tokens;
        let (action, span) = header(fresh, if ts.is_empty() { 0 } else { ts[0].look.sep },
            ts.len() >= 2 && ts[1].look.arrow, ts.len() >= 3 && ts[2].look.open,
            ts.len() >= 4 && ts[3].look.flag, ts.len() >= 5 && ts[4].look.comma);
        if 1 <= action && action <= 3 { self.take(span, Slot::Span).unwrap(); }
        action
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, at <= 1, open == at + 1,
        ensures
            r == witness_entry(old(self).tokens@, at == 1),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let span = at as int + 2 * (r.unwrap() as int);
                &&& span <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(span)
                &&& final(self).position == old(self).position + span
            },
    ))]
    pub fn after_result(&mut self, at: usize, open: usize) -> Result<bool, (u64, usize)> {
        let ts = self.tokens;
        let closed = !ts.is_empty() && ts[0].operand == 5;
        let given = at < ts.len() && ts[at].look.witness;
        let opened = open < ts.len() && ts[open].operand == 1;
        let (_, [mark, offset, span]) = generated_operand::omega_result_header([
            at as u64, closed as u64, given as u64, opened as u64,
        ]);
        if mark != 0 { return Err((mark, offset as usize)); }
        if span != 0 { self.take(span as usize, Slot::Span).unwrap(); }
        Ok(given)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= count <= 4096, mode <= 2,
    ensures
        r.0 == (if mode == 0 { 0int } else if done == count { 5 } else if done == 0 { 0 } else { 8 }),
        (r.1 == 0) == (done == count),
        r.2 == (mode == 2 && done < count),
        done < count ==> r.1 == done + 1 && r.1 <= count && count - r.1 < count - done,
))]
pub fn formal(count: usize, done: usize, mode: u64) -> (u64, usize, bool) {
    let (_, [sep, next, named, _, _]) = generated_operand::omega_step([count as u64, done as u64, 0, mode, 0]);
    (sep, next as usize, named == 1)
}

#[derive(Debug, PartialEq, Eq)]
pub enum InputError { Mark(u64), Name, Literal, Eof, Shape }

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096, done <= count <= 4096,
        ensures
            final(self).position + final(self).tokens.len() == old(self).position + old(self).tokens.len(),
            r.is_ok() ==> {
                &&& input_head(*old(self),*final(self),count as int,done as int,given,name)
                &&& r.unwrap() == (if done == count { 0int } else { done + 1 })
            },
    ))]
    pub fn input_header(&mut self, count: usize, done: usize, given: bool, name: &str)
        -> Result<usize, InputError>
    {
        let (sep, next, named) = formal(count, done, if given { 2 } else { 0 });
        if self.take(1, Slot::Operand(sep)).is_err() { return Err(InputError::Mark(sep)); }
        if named {
            if self.take(1, Slot::Name(name)).is_err() { return Err(InputError::Name); }
            let assign = layout(0)[2];
            if self.take(1, Slot::Operand(assign)).is_err() { return Err(InputError::Mark(assign)); }
        }
        Ok(next)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_head(a: Cursor<'_>, b: Cursor<'_>, count: int, k: int, given: bool, name: &str) -> bool {
        let ts = a.tokens@;
        let start = if k == 0 { 0int } else { 1 };
        let n = if !given { 0int } else if k == count { 1 } else { start + 2 };
        &&& suffix_of(a,b) && b.position == a.position + n
        &&& given && k == count ==> ts[0].operand == 5
        &&& given && k < count ==> {
            &&& k > 0 ==> ts[0].operand == 8
            &&& ts[start].raw.spec_bytes() == name.spec_bytes()
            &&& ts[start+1].operand == 19
        }
    }

    pub open spec fn input_width(ty: Type, j: int) -> int {
        if ty.reg { ty.bits as int }
        else if j + 1 == ty.slots { ty.bits - 64*j }
        else { 64 }
    }

    pub open spec fn bounds_written(ty: Type, n: int) -> int {
        if ty.reg { if ty.bits < 64 { n } else { 0 } }
        else if n == ty.slots && ty.bits < 64*n { 1 } else { 0 }
    }

    pub open spec fn word_span(ty: Type, given: bool, n: int) -> int {
        if !given { 0 } else if ty.reg || ty.slots > 1 { 2*n } else { n }
    }

    pub open spec fn bound_words(ty: Type, first: int, given: bool, binding: Option<(&[u8], u64)>,
        ts: Seq<Token<'_>>, lanes: Seq<Atom>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        start: int, n: int) -> bool
    {
        &&& lanes.len() == n
        &&& words.len() == (if given { first+n } else { 0int })
        &&& limits.len() == start + bounds_written(ty,n)
        &&& word_span(ty,given,n) <= ts.len()
        &&& forall|j: int| 0 <= j < n ==> {
            let width = input_width(ty,j);
            let list = ty.reg || ty.slots > 1;
            let at = if list { 2*j + 1 } else { j };
            &&& #[trigger] lanes[j] == Atom::Param((first+j) as usize)
            &&& given ==> argument_value(ts[at].raw.spec_bytes(),binding) == Some(words[first+j])
            &&& given && list ==> ts[at-1].operand == (if j == 0 { 9int } else { 8 })
            &&& width < 64 ==> {
                let k = start + (if ty.reg { j } else { 0int });
                &&& k < limits.len()
                &&& limits[k] == ((first+j) as usize, width as u8)
            }
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            first <= 4096*64, 1 <= ty.slots <= 64, 1 <= ty.bits <= 4096,
            ty.reg ==> ty.bits <= 64,
            !ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots,
            old(lanes).len() == 0, old(words).len() == (if given { first as int } else { 0int }),
        ensures r.is_ok() ==> {
            let ts = old(self).tokens@;
            let list = given && (ty.reg || ty.slots > 1);
            let used = word_span(ty,given,ty.slots as int) + list as int;
            &&& r.unwrap() == first + ty.slots
            &&& used <= ts.len()
            &&& list ==> ts[used-1].operand == 10
            &&& final(self).position == old(self).position + used
            &&& final(self).tokens@ == ts.skip(used)
            &&& final(words)@.take(old(words)@.len() as int) == old(words)@
            &&& final(limits)@.take(old(limits)@.len() as int) == old(limits)@
            &&& bound_words(ty, first as int, given, binding, ts, final(lanes)@,
                final(words)@, final(limits)@, old(limits)@.len() as int, ty.slots as int)
        },
    ))]
    pub fn bind_words(&mut self, ty: Type, first: usize, given: bool, binding: Option<(&[u8], u64)>,
        lanes: &mut Vec<Atom>, words: &mut Vec<u64>, limits: &mut Vec<(usize,u8)>)
        -> Result<usize, InputError>
    {
        let mut pos = 0;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                first <= 4096*64, 1 <= ty.slots, ty.slots <= 64, pos <= ty.slots,
                1 <= ty.bits, ty.bits <= 4096,
                verus_proof_expr!(ty.reg ==> ty.bits <= 64),
                verus_proof_expr!(!ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots),
                verus_proof_expr!(old(self).position + old(self).tokens.len() <= 4096),
                verus_proof_expr!(self.position == old(self).position + word_span(ty,given,pos as int)),
                verus_proof_expr!(self.tokens@ == old(self).tokens@.skip(word_span(ty,given,pos as int))),
                verus_proof_expr!(old(words)@.len() == (if given { first as int } else { 0int })),
                verus_proof_expr!(words@.take(old(words)@.len() as int) == old(words)@),
                verus_proof_expr!(limits@.take(old(limits)@.len() as int) == old(limits)@),
                verus_proof_expr!(bound_words(ty, first as int, given, binding, old(self).tokens@,
                    lanes@, words@, limits@, old(limits)@.len() as int, pos as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(ty.slots - pos);
            let (mark, step) = input_step(ty, first, pos, given, words.len());
            if self.take(1, Slot::Operand(mark)).is_err() { return Err(InputError::Mark(mark)); }
            match step {
                InputStep::Invalid => return Err(InputError::Shape),
                InputStep::End(end) => return Ok(end),
                InputStep::Word { index, next, read, narrow } => {
                    lanes.push(Atom::Param(index));
                    if read {
                        let Ok(word) = self.take(1, Slot::Span) else { return Err(InputError::Eof); };
                        let Some(v) = number_argument(word[0].raw.as_bytes(), binding, false, false).0
                            else { return Err(InputError::Literal); };
                        words.push(v);
                    }
                    if let Some(width) = narrow { limits.push((index,width)); }
                    pos = next;
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Value {
    pub reg: bool,
    pub bits: u16,
    pub lanes: Vec<Atom>,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn parameter_base(params: Seq<Type>, i: int) -> int
        decreases i
    {
        if i <= 0 { 0 } else { parameter_base(params,i-1) + params[i-1].slots }
    }

    // Relate a whole argument to its exact input span. Preserve both
    // earlier vectors so later arguments cannot rewrite an earlier word.
    pub open spec fn input_field(a: Cursor<'_>, b: Cursor<'_>, end: Cursor<'_>,
        names: Seq<&str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        prior: Seq<u64>, bounds: Seq<(usize,u8)>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        lanes: Seq<Atom>) -> bool
    {
        let ty = params[k];
        let list = given && (ty.reg || ty.slots > 1);
        let used = word_span(ty,given,ty.slots as int) + list as int;
        &&& input_head(a,b,params.len() as int,k,given,names[k])
        &&& suffix_of(b,end) && end.position == b.position + used
        &&& list ==> b.tokens[used-1].operand == 10
        &&& words.take(prior.len() as int) == prior
        &&& limits.take(bounds.len() as int) == bounds
        &&& bound_words(ty,parameter_base(params,k),given,binding,b.tokens@,lanes,
                words,limits,bounds.len() as int,ty.slots as int)
    }

    #[verifier::opaque]
    pub open spec fn input_prefix<'a>(start: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        words: Seq<u64>, limits: Seq<(usize,u8)>) -> bool
        decreases k
    {
        if k <= 0 {
            start == end && words.len() == 0 && limits.len() == 0
        } else {
            exists|a:Cursor<'a>,b:Cursor<'a>,previous:Seq<u64>,bounds:Seq<(usize,u8)>,lanes:Seq<Atom>| {
                &&& input_prefix(start,a,names,params,k-1,given,binding,previous,bounds)
                &&& #[trigger] input_field(a,b,end,names,params,k-1,given,binding,previous,bounds,words,limits,lanes)
            }
        }
    }

    proof fn extend_inputs<'a>(start: Cursor<'a>, a: Cursor<'a>, b: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, k: int, given: bool, binding: Option<(&[u8], u64)>,
        old_words: Seq<u64>, old_limits: Seq<(usize,u8)>, words: Seq<u64>, limits: Seq<(usize,u8)>,
        lanes: Seq<Atom>)
        requires 0 <= k < params.len(), suffix_of(start,a),
            input_prefix(start,a,names,params,k,given,binding,old_words,old_limits),
            input_field(a,b,end,names,params,k,given,binding,old_words,old_limits,words,limits,lanes),
        ensures input_prefix(start,end,names,params,k+1,given,binding,words,limits), suffix_of(start,end)
    {
        assert(ext_equal(b.tokens@,start.tokens@.skip(b.position-start.position)));
        assert(ext_equal(end.tokens@,start.tokens@.skip(end.position-start.position)));
        reveal_with_fuel(input_prefix,2);
        assert(input_prefix(start,a,names,params,k+1-1,given,binding,old_words,old_limits));
        assert(input_field(a,b,end,names,params,k+1-1,given,binding,old_words,old_limits,words,limits,lanes));
        assert(input_prefix(start,end,names,params,k+1,given,binding,words,limits));
    }

    pub open spec fn input_list<'a>(start: Cursor<'a>, end: Cursor<'a>,
        names: Seq<&'a str>, params: Seq<Type>, given: bool, binding: Option<(&[u8], u64)>,
        words: Seq<u64>, limits: Seq<(usize,u8)>) -> bool
    {
        let n = params.len() as int;
        exists|a:Cursor<'a>| #[trigger] input_prefix(start,a,names,params,n,given,binding,words,limits)
            && input_head(a,end,n,n,given,"")
    }

    pub open spec fn input_type(ty: Type) -> bool {
        &&& 1 <= ty.slots <= 64 && 1 <= ty.bits <= 4096
        &&& ty.reg ==> ty.bits <= 64
        &&& !ty.reg ==> 64*(ty.slots-1) < ty.bits <= 64*ty.slots
    }

    pub open spec fn input_row(params: Seq<Type>, i: int, v: Value, ready: bool) -> bool {
        &&& v.reg == params[i].reg && v.bits == params[i].bits
        &&& v.lanes.len() == if ready { params[i].slots as int } else { 0int }
        &&& forall|j: int| 0 <= j < v.lanes.len() ==> {
            let p = parameter_base(params,i)+j;
            &&& 0 <= p < 4096*64
            &&& #[trigger] v.lanes[j] == Atom::Param(p as usize)
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            params.len() == names.len() == old(values).len() <= 4096,
            old(words).len() == 0, old(limits).len() == 0,
            forall|i: int| 0 <= i < params.len() ==> input_type(#[trigger] params[i]),
            forall|i: int| 0 <= i < params.len() ==> input_row(params@,i,#[trigger] old(values)[i],false),
        ensures r.is_ok() ==> {
            &&& input_list(*old(self),*final(self),names@,params@,given,binding,final(words)@,final(limits)@)
            &&& suffix_of(*old(self),*final(self))
            &&& r.unwrap() == parameter_base(params@,params.len() as int)
            &&& final(words).len() == (if given { r.unwrap() as int } else { 0int })
            &&& !given ==> final(self).position == old(self).position && final(self).tokens@ == old(self).tokens@
            &&& final(values).len() == params.len()
            &&& forall|i: int| 0 <= i < params.len()
                ==> input_row(params@,i,#[trigger] final(values)[i],true)
        },
    ))]
    pub fn bind_inputs(&mut self, params: &[Type], names: &[&str], given: bool,
        binding: Option<(&[u8], u64)>, values: &mut [Value], words: &mut Vec<u64>,
        limits: &mut Vec<(usize,u8)>) -> Result<usize, (usize, InputError)>
    {
        let mut k = 0;
        let mut first = 0;
        #[cfg(verus_keep_ghost)]
        proof! { reveal(input_prefix); }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                params.len() == values.len(), names.len() == params.len(),
                k <= params.len(), params.len() <= 4096,
                verus_proof_expr!(first <= 64*k),
                verus_proof_expr!(first == parameter_base(params@,k as int)),
                verus_proof_expr!(suffix_of(*old(self),*self)),
                verus_proof_expr!(input_prefix(*old(self),*self,names@,params@,k as int,given,binding,words@,limits@)),
                verus_proof_expr!(self.position + self.tokens.len() <= 4096),
                verus_proof_expr!(!given ==> self.position == old(self).position && self.tokens@ == old(self).tokens@),
                verus_proof_expr!(words.len() == (if given { first as int } else { 0int })),
                verus_proof_expr!(forall|i: int| 0 <= i < params.len() ==> input_type(#[trigger] params[i])),
                verus_proof_expr!(forall|i: int| 0 <= i < params.len()
                    ==> input_row(params@,i,#[trigger] values[i],i < k)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(params.len() - k);
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let name = if k < names.len() { names[k] } else { "" };
            let next = match self.input_header(params.len(),k,given,name) {
                Err(e) => return Err((k,e)),
                Ok(0) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(input_head(before,*self,params.len() as int,k as int,given,""));
                        assert(ext_equal(self.tokens@,old(self).tokens@.skip(self.position-old(self).position)));
                        assert(input_list(*old(self),*self,names@,params@,given,binding,words@,limits@));
                    }
                    return Ok(first);
                }
                Ok(next) => next,
            };
            #[cfg(verus_keep_ghost)]
            let start = *self;
            #[cfg(verus_keep_ghost)]
            let snapshot: Ghost<(Seq<u64>, Seq<(usize,u8)>)> = verus_exec_expr!(Ghost((words@,limits@)));
            first = match self.bind_words(params[k],first,given,binding,
                &mut values[k].lanes,words,limits) {
                Err(e) => return Err((k,e)),
                Ok(end) => end,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(input_row(params@, k as int, values[k as int], true));
                assert(parameter_base(params@,next as int) == first);
                extend_inputs(*old(self),before,start,*self,names@,params@,k as int,given,binding,
                    snapshot@.0,snapshot@.1,words@,limits@,values[k as int].lanes@);
            }
            k = next;
        }
    }
}

pub enum InputStep {
    End(usize),
    Word { index: usize, next: usize, read: bool, narrow: Option<u8> },
    Invalid,
}

// A single cursor numbers the inputs and the optional witness. At the
// closing delimiter, the next argument starts exactly past the last word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first <= 4096 * 64, 1 <= ty.slots <= 64, pos <= ty.slots,
        1 <= ty.bits <= 4096, ty.reg ==> ty.bits <= 64,
        !ty.reg ==> 64 * (ty.slots - 1) < ty.bits <= 64 * ty.slots,
    ensures
        r.0 == (if !given || (!ty.reg && ty.slots == 1) { 0int }
            else if pos == 0 { 9 } else if pos == ty.slots { 10 } else { 8 }),
        match r.1 {
            InputStep::Invalid => given && written != first + pos,
            InputStep::End(end) => pos == ty.slots && end == first + ty.slots &&
                (given ==> written == end),
            InputStep::Word { index, next, read, narrow } => {
                let width = if ty.reg { ty.bits as int } else if pos + 1 < ty.slots { 64int }
                    else { ty.bits - 64 * pos };
                pos < ty.slots && next == pos + 1 && next <= ty.slots &&
                ty.slots - next < ty.slots - pos && index == first + pos &&
                first <= index < first + ty.slots && read == given &&
                (read ==> written == index && written + 1 == first + next) &&
                (narrow.is_some() == (width < 64)) &&
                (narrow.is_some() ==> 1 <= narrow.unwrap() == width)
            },
        },
))]
pub fn input_step(ty: Type, first: usize, pos: usize, given: bool, written: usize) -> (u64, InputStep) {
    let (_, [raw, index, next, action, bits]) = generated_decl::omega_position([
        first as u64, ty.slots as u64, pos as u64, given as u64, written as u64,
        ty.reg as u64, ty.bits as u64, (ty.bits % 64) as u64,
    ]);
    let mark = layout(raw as u8)[5];
    let step = match action {
        0 => InputStep::End(index as usize),
        1 | 2 => {
            let narrow = if bits == 0 { None } else { Some(bits as u8) };
            InputStep::Word { index: index as usize, next: next as usize, read: action == 2, narrow }
        }
        _ => InputStep::Invalid,
    };
    (mark, step)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= bits <= 4096, pos < words <= 64,
        reg ==> bits <= 64,
        !reg ==> 64 * (words - 1) < bits <= 64 * words,
    ensures 1 <= r <= 64,
        reg ==> r == bits,
        !reg && pos + 1 < words ==> r == 64,
        !reg && pos + 1 == words ==> 64 * pos + r == bits,
))]
pub fn live_width(reg: bool, bits: u16, words: usize, pos: usize) -> u16 {
    let (_, [width]) = generated_decl::omega_live([
        reg as u64, bits as u64, (bits % 64) as u64, words as u64, pos as u64,
    ]);
    width as u16
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == (bits < 64 && !known),
))]
pub fn needs_bound(bits: u16, known: bool) -> bool {
    generated_decl::omega_bound([bits as u64, known as u64]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn word_cap(bits: u16) -> u64 {
        if bits == 0 || bits > 64 { 0 } else { u64::MAX >> (64u16 - bits) }
    }

    pub open spec fn with_limits(prefix: Seq<(Atom, Atom)>, widths: Seq<(usize, u8)>, n: int)
        -> Seq<(Atom, Atom)>
        decreases n
    {
        if n <= 0 { prefix }
        else {
            let before = with_limits(prefix, widths, n - 1);
            let (index, bits) = widths[n - 1];
            let pair = (Atom::Param(index), Atom::Const(word_cap(bits as u16)));
            if bits >= 64 || prefix.contains(pair) { before } else { before.push(pair) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == word_cap(bits),
))]
pub fn limit(bits: u16) -> u64 {
    let (_, [_, shift]) = generated_decl::omega_bound([bits as u64, 0]);
    if shift == 64 { 0 } else { u64::MAX >> shift }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match request { WordLimit::Bits(bits) => bits <= 4096, _ => true },
    ensures r == match request {
        WordLimit::Bits(bits) => if bits < 64 { Some(((a, Atom::Const(word_cap(bits))),1u64)) } else { None },
        WordLimit::Index(n) => Some(((a, Atom::Const(n)),2u64)),
        WordLimit::Exact(Op::Add) => Some(((a, Atom::Const(0)),3u64)),
        WordLimit::Exact(Op::Sub) => Some(((a, Atom::Const(0)),4u64)),
    },
))]
pub fn obligation(a: Atom, request: WordLimit) -> Option<((Atom, Atom), u64)> {
    let args = match request {
        WordLimit::Bits(bits) => [0, bits as u64, 0],
        WordLimit::Index(n) => [1, 0, n],
        WordLimit::Exact(Op::Add) => [2, 0, 0],
        WordLimit::Exact(Op::Sub) => [3, 0, 0],
    };
    let (_, [reason, bound, shift]) = generated_decl::omega_obligation(args);
    if reason == 0 { return None; }
    let rhs = if shift < 64 { u64::MAX >> shift } else { bound };
    Some(((a, Atom::Const(rhs)), reason))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == if bits < 64 { Some((a, Atom::Const(word_cap(bits)))) } else { None },
))]
pub fn local_bound(a: Atom, bits: u16) -> Option<(Atom, Atom)> {
    match obligation(a, WordLimit::Bits(bits)) {
        Some((pair,_)) => Some(pair),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == prefix@.contains(pair),
))]
fn has_bound(prefix: &[(Atom, Atom)], pair: (Atom, Atom)) -> bool {
    let mut i = 0;
    while i < prefix.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= prefix.len(),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> prefix@[j] != pair),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(prefix.len() - i);
        if same_bound(prefix[i], pair) { return true; }
        i += 1;
    }
    false
}

// Only the original conditions participate in lookup. The layout pass
// supplies narrow word indices in input order, once per input word.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(rows)@.take(old(rows)@.len() as int) == old(rows)@,
        final(rows)@ == with_limits(old(rows)@, widths@, widths@.len() as int),
))]
pub fn append_limits(rows: &mut Vec<(Atom, Atom)>, widths: &[(usize, u8)]) {
    let explicit = rows.len();
    let mut i = 0;
    while i < widths.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= widths.len(), explicit <= rows.len(),
            verus_proof_expr!(explicit == old(rows)@.len()),
            verus_proof_expr!(rows@.take(explicit as int) == old(rows)@),
            verus_proof_expr!(rows@ == with_limits(old(rows)@, widths@, i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(widths.len() - i);
        let (index, width) = widths[i];
        let pair = (Atom::Param(index), Atom::Const(limit(width as u16)));
        let known = has_bound(&rows[..explicit], pair);
        if needs_bound(width as u16, known) {
            rows.push(pair);
        }
        i += 1;
    }
}

/// Two known widths must agree. An unsized literal inherits the other width.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        left == 0 && right == 0 ==> r == fallback,
        left != 0 && right != 0 && left != right ==> r == 0,
        left != 0 && (right == 0 || right == left) ==> r == left,
        left == 0 && right != 0 ==> r == right,
))]
pub fn common_width(left: u16, right: u16, fallback: u16) -> u16 {
    let (_, [width]) = generated_expr::omega_common([left as u64, right as u64, fallback as u64]);
    width as u16
}

/// Scalar-only contexts still allow multiple words of a single integer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (lreg == rreg && left == right && 1 <= left <= 64 && (!scalar || !lreg)),
))]
pub fn same_shape(lreg: bool, left: usize, rreg: bool, right: usize, scalar: bool) -> bool {
    let (_, [count]) = generated_expr::omega_lanes([
        if lreg {1} else {0}, left as u64, if rreg {1} else {0}, right as u64, if scalar {1} else {0},
    ]);
    count != 0
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Type {
    pub reg: bool,
    pub slots: usize,
    pub bits: u16,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target <= 4096,
    ensures r == (if source != 0 { 0int } else if target > 64 { 64 } else { target as int }),
))]
pub fn literal_width(source: u16, target: u16) -> u8 {
    generated_operand::omega_literal_width([source as u64, target as u64]).1[0] as u8
}

/// Width zero marks a conflict. The left shape determines the proposed
/// storage. Both operands must still match it, including the register tag.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left.slots <= 64, left.bits <= 4096, right.bits <= 4096, 1 <= fallback <= 4096,
    ensures r.reg == left.reg, r.slots <= 64, r.bits <= 4096,
        (r.bits == 0) == (left.bits != 0 && right.bits != 0 && left.bits != right.bits),
        r.bits != 0 ==> r.bits == (if left.bits != 0 { left.bits }
            else if right.bits != 0 { right.bits } else { fallback }),
        r.reg ==> r.slots == left.slots,
        !r.reg && r.bits > 0 ==> 64 * (r.slots - 1) < r.bits <= 64 * r.slots,
))]
pub fn expression_type(left: Type, right: Type, fallback: u16) -> Type {
    let bits = common_width(left.bits, right.bits, fallback);
    let (_, [slots]) = generated_operand::omega_storage([
        left.reg as u64, left.slots as u64, (bits / 64) as u64, (bits % 64) as u64,
    ]);
    Type { reg: left.reg, slots: slots as usize, bits }
}

/// 1 keeps the storage, 2 reads an unsized scalar through limb_source.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64,
        target.bits == 0 || source.bits == 0 || source.bits == target.bits,
    ensures r <= 2,
        (r == 1) == (target.bits != 0 && source.reg == target.reg
            && source.slots == target.slots && target.slots > 0 && (!source.reg || target.bits <= 64)
            && (source.bits == target.bits || (source.reg && source.bits == 0))),
        (r == 2) == (target.bits != 0 && !source.reg && !target.reg && source.bits == 0 && source.slots == 1),
))]
fn binding(source: Type, target: Type) -> u64 {
    let exact = same_shape(source.reg, source.slots, target.reg, target.slots, target.bits > 64);
    let (_, [plan]) = generated_expr::omega_binding([
        source.bits as u64, target.bits as u64, exact as u64,
        source.reg as u64, target.reg as u64, source.slots as u64,
    ]);
    plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target.slots <= 64, target.bits <= 4096,
        target.bits == 0 || left.bits == 0 || left.bits == target.bits,
        target.bits == 0 || right.bits == 0 || right.bits == target.bits,
    ensures r.0 <= 5, r.1 == target.slots,
        (r.0 == 0) == (target.bits == 0),
        (r.0 == 1) == (target.bits != 0 && !fits),
        r.0 == 2 ==> 1 <= target.bits <= 64 && fits,
        r.0 == 3 ==> target.bits > 64 && fits,
        r.0 == 4 ==> 1 <= target.bits <= 64 && fits,
        r.0 == 5 ==> target.bits > 64 && fits && !target.reg,
        (r.0 >= 4) == (fits && target.bits > 0 && target.slots > 0
            && left.reg == target.reg && right.reg == target.reg
            && (!target.reg || target.bits <= 64)
            && left.slots == (if left.bits == 0 && !left.reg { 1usize } else { target.slots })
            && right.slots == (if right.bits == 0 && !right.reg { 1usize } else { target.slots })),
        r.0 >= 4 ==> r.2 == (if left.bits == 0 && !left.reg { 2int } else { 1int }),
        r.0 >= 4 ==> r.3 == (if right.bits == 0 && !right.reg { 2int } else { 1int }),
))]
pub fn resolve(left: Type, right: Type, target: Type, fits: bool) -> (u64, usize, u64, u64) {
    let a = binding(left, target);
    let b = binding(right, target);
    let (_, [path, slots]) = generated_operand::omega_resolve([
        target.bits as u64, fits as u64, a, b, target.slots as u64,
    ]);
    (path, slots as usize, a, b)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (match a { Atom::Const(n) => n <= cap, _ => false }),
))]
pub fn literal_fits(a: Atom, cap: u64) -> bool {
    let (origin, value) = key(a);
    let (_, [ok]) = generated_expr::omega_literal_fits([origin, value, cap]);
    ok == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits <= 4096,
    ensures r == (source != 0 || bits == 0 ||
        forall|j: int| 0 <= j < lanes@.len() ==> match #[trigger] lanes@[j] {
            Atom::Const(n) => n <= word_cap(if bits > 64 { 64u16 } else { bits }),
            _ => false,
        }),
))]
pub fn literals_fit(source: u16, bits: u16, lanes: &[Atom]) -> bool {
    let width = literal_width(source, bits);
    if width == 0 { return true; }
    let cap = limit(width as u16);
    let mut i = 0;
    while i < lanes.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= lanes.len(), source == 0, bits != 0,
            verus_proof_expr!(cap == word_cap(if bits > 64 { 64u16 } else { bits })),
            verus_proof_expr!(forall|j: int| 0 <= j < i ==> match #[trigger] lanes@[j] {
                Atom::Const(n) => n <= cap, _ => false,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(lanes.len() - i);
        if !literal_fits(lanes[i], cap) { return false; }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn scalar_literal(v: Value) -> bool {
        !v.reg && v.bits == 0
    }

    pub open spec fn constants_fit(v: Value, bits: u16) -> bool {
        v.bits != 0 || bits == 0 ||
            forall|j: int| 0 <= j < v.lanes.len() ==> match #[trigger] v.lanes@[j] {
                Atom::Const(n) => n <= word_cap(if bits > 64 { 64u16 } else { bits }),
                _ => false,
            }
    }

    pub open spec fn has_storage(v: Value, ty: Type) -> bool {
        v.reg == ty.reg && v.lanes.len() == (if scalar_literal(v) { 1int } else { ty.slots as int })
    }

    pub open spec fn word_at(v: Value, i: int) -> Atom {
        if i < v.lanes.len() { v.lanes@[i] } else { Atom::Const(0) }
    }

    pub open spec fn bound_plan(v: Value, count: usize, plan: u64) -> bool {
        if scalar_literal(v) { plan == 2 && v.lanes.len() == 1 }
        else { plan == 1 && v.lanes.len() == count }
    }
}

// Plan 1 reads exact storage. Plan 2 reads the low literal and supplies
// zero above it. Shape and width have already been checked by resolve.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= plan <= 2, pos < 64, lanes.len() > 0,
        plan == 1 ==> pos < lanes.len(),
    ensures r == (if plan == 2 && pos > 0 { Atom::Const(0) } else { lanes@[pos as int] }),
))]
fn limb_source(plan: u64, lanes: &[Atom], pos: usize) -> Atom {
    match generated_expr::omega_limb_source([plan, pos as u64]).1[0] {
        1 => lanes[pos],
        _ => Atom::Const(0),
    }
}

impl Value {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.reg == self.reg, r.slots == self.lanes.len(), r.bits == self.bits,
    ))]
    pub fn ty(&self) -> Type {
        Type { reg: self.reg, bits: self.bits, slots: self.lanes.len() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires input_type(ty), self.bits <= 4096,
        ensures
            r.is_some() == ((self.bits == 0 || self.bits == ty.bits)
                && constants_fit(self, ty.bits) && has_storage(self, ty)),
            r.is_some() ==> {
                let v = r.unwrap();
                &&& v.reg == ty.reg && v.bits == ty.bits && v.lanes.len() == ty.slots
                &&& forall|i: int| 0 <= i < ty.slots ==> v.lanes@[i] == word_at(self, i)
            },
    ))]
    pub fn typed(self, ty: Type) -> Option<Self> {
        let count = ty.slots;
        let fits = literals_fit(self.bits, ty.bits, &self.lanes);
        let plan = generated_expr::omega_materialize([
            self.bits as u64, self.reg as u64, self.lanes.len() as u64, ty.bits as u64,
            ty.reg as u64, count as u64, fits as u64,
        ]).1[0];
        if plan == 0 { return None; }
        let mut lanes = self.lanes;
        if plan == 2 {
            #[cfg(verus_keep_ghost)]
            let low = lanes[0];
            while lanes.len() < count {
                #[cfg(verus_keep_ghost)]
                verus_builtin::invariant([
                    plan == 2, count <= 64, 1 <= lanes.len(), lanes.len() <= count,
                    verus_proof_expr!(lanes@[0] == low),
                    verus_proof_expr!(forall|j: int| 1 <= j < lanes.len() ==> lanes@[j] == Atom::Const(0)),
                ]);
                #[cfg(verus_keep_ghost)]
                verus_builtin::decreases(count - lanes.len());
                let zero = limb_source(plan, &lanes, lanes.len());
                lanes.push(zero);
            }
        }
        Some(Value { reg: ty.reg, bits: ty.bits, lanes })
    }
}

pub(crate) struct Pair<'a> {
    pub(crate) left: &'a Value,
    pub(crate) right: &'a Value,
    pub(crate) plans: (u64, u64),
    pub(crate) bits: u16,
    pub(crate) count: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn valid(&self) -> bool {
            &&& 1 <= self.count <= 64 && 1 <= self.bits <= 4096
            &&& self.left.reg == self.right.reg
            &&& self.left.reg ==> self.bits <= 64
            &&& !self.left.reg ==> 64 * (self.count - 1) < self.bits <= 64 * self.count
            &&& bound_plan(*self.left, self.count, self.plans.0)
            &&& bound_plan(*self.right, self.count, self.plans.1)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn pair_error(left: &Value, right: &Value, default: u16) -> Option<u64> {
        let bits = if left.bits != 0 { left.bits } else if right.bits != 0 { right.bits } else { default };
        let conflict = left.bits != 0 && right.bits != 0 && left.bits != right.bits;
        let fits = constants_fit(*left, bits) && constants_fit(*right, bits);
        let slots = if left.reg { left.lanes.len() as int } else { (bits + 63) / 64 };
        let ty = Type { reg: left.reg, bits, slots: slots as usize };
        let shape = slots > 0 && (!left.reg || bits <= 64)
            && has_storage(*left, ty) && has_storage(*right, ty);
        if left.lanes.len() > 64 || left.bits > 4096 || right.bits > 4096 { Some(2) }
        else if conflict { Some(0) }
        else if !fits { Some(1) }
        else if !shape { Some(if bits <= 64 { 2 } else { 3 }) }
        else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left.lanes.len() <= 64, left.bits <= 4096, right.bits <= 4096,
        1 <= default <= 4096,
    ensures
        (match r { Err(e) => Some(e), Ok(_) => None }) == pair_error(left,right,default),
        r.is_ok() ==> {
            let bits = if left.bits != 0 { left.bits } else if right.bits != 0 { right.bits } else { default };
            let slots = if left.reg { left.lanes.len() as int } else { (bits + 63) / 64 };
            &&& r.unwrap().valid()
            &&& r.unwrap().bits == bits && r.unwrap().count == slots
            &&& r.unwrap().left == left && r.unwrap().right == right
        },
))]
pub(crate) fn pair<'a>(left: &'a Value, right: &'a Value, default: u16) -> Result<Pair<'a>, u64> {
    let target = expression_type(left.ty(), right.ty(), default);
    let fits = literals_fit(left.bits, target.bits, &left.lanes)
        && literals_fit(right.bits, target.bits, &right.lanes);
    let (path, count, a, b) = resolve(left.ty(), right.ty(), target, fits);
    if path < 4 { return Err(path); }
    Ok(Pair { left, right, plans: (a, b), bits: target.bits, count })
}

impl Pair<'_> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), pos < self.count,
        ensures r == (word_at(*self.left, pos as int), word_at(*self.right, pos as int)),
    ))]
    pub(crate) fn at(&self, pos: usize) -> (Atom, Atom) {
        (limb_source(self.plans.0, &self.left.lanes, pos),
         limb_source(self.plans.1, &self.right.lanes, pos))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == !matches!(atom, Atom::Temp(_)),
))]
pub fn fallback_source(atom: Atom) -> bool {
    generated_wiring::omega_available([key(atom).0, 0]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (nodes == 0),
))]
pub fn fallback_path(nodes: usize) -> bool {
    generated_wiring::omega_available([0, nodes as u64]).1[1] == 1
}

#[derive(Debug)]
pub(crate) enum ReturnError {
    Predicate,
    GuardArithmetic,
    Missing,
    LoopShape,
    Shape,
    Computation,
    Source,
    Duplicate,
    Guard,
    Otherwise,
    Suffix,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn fits_output(v: Value, ty: Type) -> bool {
        (v.bits == 0 || v.bits == ty.bits) && constants_fit(v,ty.bits) && has_storage(v,ty)
    }

    pub open spec fn output_words(v: Value, ty: Type, out: Value) -> bool {
        &&& out.bits == ty.bits && out.reg == ty.reg && out.lanes.len() == ty.slots
        &&& forall|i:int| 0 <= i < ty.slots ==> #[trigger] out.lanes@[i] == word_at(v,i)
    }

    pub open spec fn available_word(a: Atom) -> bool {
        !matches!(a,Atom::Temp(_))
    }

    pub open spec fn all_available(words: Seq<Atom>) -> bool {
        forall|i:int| 0 <= i < words.len() ==> available_word(#[trigger] words[i])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == all_available(words@),
))]
fn available_words(words: &[Atom]) -> bool {
    let mut i = 0;
    while i < words.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= words.len(),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> available_word(#[trigger] words@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(words.len() - i);
        if !fallback_source(words[i]) { return false; }
        i += 1;
    }
    true
}

impl Value {
    // A failed branch cannot refer to a temporary, even through an alias.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires input_type(ty), self.bits <= 4096,
        ensures
            r.is_ok() == (fits_output(self,ty) && (!fail || nodes == 0 && all_available(self.lanes@))),
            r.is_ok() ==> output_words(self,ty,r.unwrap()),
            r.is_ok() && fail ==> all_available(r.unwrap().lanes@),
            fail && nodes != 0 ==> matches!(r,Err(ReturnError::Computation)),
            fail && nodes == 0 && r.is_err() ==> matches!(r,Err(ReturnError::Source)),
            !fail && r.is_err() ==> matches!(r,Err(ReturnError::Shape)),
    ))]
    pub(crate) fn returned(self, ty: Type, fail: bool, nodes: usize) -> Result<Self,ReturnError> {
        let ready = !fail || available_words(&self.lanes);
        let shaped = self.typed(ty);
        let code = generated_body::omega_returned([
            fail as u64, nodes as u64, shaped.is_some() as u64, ready as u64,
        ]).1[0];
        match code {
            1 => {
                let out = shaped.unwrap();
                #[cfg(verus_keep_ghost)]
                proof! {
                    if fail {
                        assert forall|i:int| 0 <= i < out.lanes.len() implies
                            available_word(#[trigger] out.lanes@[i]) by {
                            assert(out.lanes@[i] == word_at(self,i));
                        }
                    }
                }
                Ok(out)
            }
            2 => Err(ReturnError::Computation),
            3 => Err(ReturnError::Source),
            _ => Err(ReturnError::Shape),
        }
    }
}

#[derive(Debug)]
pub(crate) enum ContractError<'a> {
    Loop(LoopError<'a>),
    Mark(u64, &'a str),
    Return(ReturnError),
    Host(String),
}

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
#[derive(Debug)]
pub struct Function<C> {
    pub name: String,
    pub inputs: usize,
    pub params: Vec<Type>,
    pub output: Type,
    pub checks: C,
    pub witness: Vec<u64>,
    pub requires: Conditions,
    pub guard: Conditions,
    // Initial SSA nodes evaluate only input comparisons, even on fallback.
    pub predicate_len: usize,
    pub nodes: Vec<Node>,
    pub result: Vec<Atom>,
    pub fallback: Vec<Atom>,
    pub post: Conditions,
    pub otherwise: Conditions,
    pub countdown: Option<Countdown>,
}

// The cursor owns the first error. A failed action can only request stop.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 6,
    ensures r == (if failed { 0 } else if done == 2 && widths > 0 { 3 }
        else if done == 2 || done == 3 { if nodes > 0 { 4 } else { 5 } }
        else { done + 1 }),
        !failed ==> done < r <= 7,
))]
pub(crate) fn function_request(done: u64, widths: usize, nodes: usize, failed: bool) -> u64 {
    generated_decl::omega_entrance([done, widths as u64, nodes as u64, failed as u64]).1[0]
}

struct FunctionRead<'a,H> {
    name: &'a str,
    open: u64,
    sig: Signature<'a>,
    same: bool,
    count: usize,
    witness: Vec<u64>,
    implicit: Vec<(usize,u8)>,
    host: H,
    pre: Conditions,
    prefix: usize,
    post: Cursor<'a>,
    body: Option<Definition>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a,H: BodyHost<'a>> FunctionRead<'a,H> {
        pub closed spec fn ready(&self, h: Opening<'a>, start: Cursor<'a>, at: Cursor<'a>, done: u64) -> bool {
            let i = h.input;
            let src = start.tokens@;
            let offset = self.post.position - start.position;
            let end = offset + self.post.tokens.len();
            &&& self.open == 12 && self.name == h.name && self.sig == i.sig && self.count == i.count
            &&& self.witness == i.witness && self.implicit == i.implicit && self.same == h.same
            &&& input_type(self.sig.output) && self.sig.names.len() > 0
            &&& well_marked(start) && suffix_of(start,at)
            &&& done == 1 ==> at == start
            &&& 1 <= done <= 5 ==> {
                &&& self.host.formals().valid() && self.host.steps().len() == 0 && self.host.reads().len() == 0
                &&& done == 2 ==> self.pre@ == self.host.explicit_rows()
                &&& done >= 3 ==> self.pre@ == with_limits(self.host.explicit_rows(),self.implicit@,self.implicit.len() as int)
                &&& 2 <= done < 5 ==> at.position == self.host.clause_end()
                &&& done < 4 ==> self.prefix == 0
                &&& done >= 4 ==> self.prefix == self.host.initial_nodes().len()
                    && forall|k:int| 0 <= k < self.prefix ==> predicate_node(#[trigger] self.host.initial_nodes()[k])
                &&& done == 5 ==> {
                    &&& self.post.position == self.host.clause_end() && well_marked(self.post)
                    &&& 0 <= offset <= end < src.len()
                    &&& ext_equal(self.post.tokens@,src.subrange(offset,end))
                    &&& src[end].body == 12 && at.position == start.position + end + 1
                    &&& forall|k:int| 0 <= k < self.post.tokens.len() ==> #[trigger] self.post.tokens[k].body != 12
                }
            }
            &&& done == 6 ==> {
                let d = self.body.unwrap();
                &&& self.body.is_some() && at.position > start.position
                &&& d.keep == d.countdown.is_none()
                &&& d.countdown.is_some() ==> !self.sig.pair && !self.sig.output.reg && self.same && self.count == 1
                &&& !self.sig.pair ==> d.guard.len() == 0 && d.out.fallback.len() == 0
                &&& self.host.reads().len() == (if self.sig.pair { 3int } else if d.keep { 1int } else { 0int })
            }
        }
    }
}

pub(crate) struct Definition {
    keep: bool,
    pub guard: Conditions,
    pub prefix: usize,
    pub out: Outputs,
    pub countdown: Option<Countdown>,
}

#[derive(Debug)]
pub(crate) enum DefinitionError<'a> {
    Header(HeaderError<'a>),
    Body(&'a str, ContractError<'a>),
}

#[cfg(verus_keep_ghost)]
verus! {
    // The input words must be those read at the signature's own token offsets.
    impl<'a> Opening<'a> {
pub closed spec fn header_for(&self, origin: Cursor<'a>, next: Cursor<'a>,
            binding: Option<(&[u8],u64)>, types: &Symbols<Type>) -> bool {
            &&& origin.tokens.len() > 0 && self.name == origin.tokens[0].raw
            &&& suffix_of(origin,next) && next.position > origin.position
            &&& exists|from: Cursor<'a>, to: Cursor<'a>| {
                &&& suffix_of(origin,from) && from.position == origin.position + 1
                &&& #[trigger] self.input.complete(from,to,binding,*types,false)
                &&& to.tokens.len() > 0 && to.tokens[0].body == 33
                &&& suffix_of(to,next) && next.position == to.position + 1
            }
        }

        spec fn supplies(self, f: Compiled) -> bool {
            let i = self.input;
            &&& f.name@ == self.name@
            &&& f.inputs == i.count && f.witness == i.witness
            &&& f.params == i.sig.params && f.output == i.sig.output
            &&& !i.sig.pair ==> f.guard.len() == 0 && f.fallback.len() == 0
            &&& f.countdown.is_some() ==> !i.sig.pair && !f.output.reg &&
                f.inputs == 1 && f.checks.len() == 0
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(self)), marked_types(*old(self)), types.checked_types(), words.valid(),
        ensures r.is_ok() ==> {
            let (f,_,n) = r.unwrap();
            &&& n == f.nodes.len()
            &&& suffix_of(*old(self),*final(self)) && well_marked(*final(self))
            &&& final(self).position > old(self).position
            &&& exists|h: Opening<'a>, at: Cursor<'a>| {
                &&& #[trigger] h.header_for(*old(self),at,binding,types)
                &&& suffix_of(at,*final(self)) && final(self).position > at.position
                &&& h.supplies(f)
            }
        },
    ))]
    pub(crate) fn read_function<H: BodyHost<'a>>(&mut self, types: &Symbols<Type>,
        binding: Option<(&'a [u8],u64)>, words: &Vocabulary, store: H::Storage)
        -> Result<(Compiled,bool,usize),DefinitionError<'a>>
    {
        use ContractError::*;
        let mut pending = Some(store);
        let mut read: Option<FunctionRead<'a,H>> = None;
        let mut done = 0;
        let mut fault = None;
        #[cfg(verus_keep_ghost)]
        let mut head: Ghost<Option<(Opening<'a>,Cursor<'a>)>> = verus_exec_expr!(Ghost(None));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                done <= 6,
                verus_proof_expr!(well_marked(*old(self)) && marked_types(*old(self)) && types.checked_types() && words.valid()),
                verus_proof_expr!(fault.is_none() && done == 0 ==> read.is_none() && pending.is_some() && *self == *old(self)),
                verus_proof_expr!(fault.is_none() && done > 0 ==>
                    head@.is_some() && read.is_some() && well_marked(*self)
                    && head@.unwrap().0.header_for(*old(self),head@.unwrap().1,binding,types)
                    && match &read {
                        Some(f) => f.ready(head@.unwrap().0,head@.unwrap().1,*self,done),
                        None => false,
                    }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(if fault.is_some() { 0 } else { 7 - done });
            let (widths,nodes) = match &read {
                Some(f) if fault.is_none() => (f.implicit.len(), f.host.predicate_nodes().len()),
                _ => (0,0),
            };
            let action = function_request(done,widths,nodes,fault.is_some());
            match action {
                0 => return Err(fault.unwrap()),
                1 => match self.opening(types,binding,false) {
                    Err(e) => fault = Some(DefinitionError::Header(e)),
                    Ok(h) => {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            suffix_step(*old(self),*self,*self);
                            assert(h.header_for(*old(self),*self,binding,types));
                        }
                        #[cfg(verus_keep_ghost)]
                        { head = verus_exec_expr!(Ghost(Some((h,*self)))); }
                        let Inputs { sig, symbols, count, witness, implicit } = h.input;
                        let host = H::begin(pending.take().unwrap(),*self,symbols,binding,
                            sig.output.bits,sig.pair,sig.used);
                        read = Some(FunctionRead { name:h.name, open:h.open, sig, same:h.same, count, witness,
                            implicit, host, pre:Vec::new(), prefix:0, post:*self, body:None });
                    },
                },
                7 => {
                    let f = read.unwrap();
                    let (nodes,checks,used) = f.host.finish();
                    let n = nodes.len();
                    let output = f.body.unwrap().assemble(f.name.to_string(), f.sig, f.count, f.witness,
                        f.pre, nodes, checks.ordered(), Vec::new());
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let (h,start) = head@.unwrap();
                        suffix_step(*old(self),start,*self);
                        assert(h.supplies(output));
                        assert(exists|s: Opening<'a>, a: Cursor<'a>| {
                            &&& #[trigger] s.header_for(*old(self),a,binding,types)
                            &&& suffix_of(a,*self) && self.position > a.position
                            &&& s.supplies(output)
                        }) by {
                            assert(h.header_for(*old(self),start,binding,types));
                        }
                    }
                    return Ok((output,used,n));
                },
                _ => {
                    #[cfg(verus_keep_ghost)]
                    let before = *self;
                    let f = read.as_mut().unwrap();
                    let error = match action {
                        2 => match f.host.predicate(self,false) {
                            Ok(rows) => { f.pre = rows; None },
                            Err(e) => Some(Host(e)),
                        },
                        3 => { append_limits(&mut f.pre,&f.implicit); None },
                        4 => match predicate_end(f.host.predicate_nodes(),0,false) {
                            Ok(n) => { f.prefix = n; None },
                            Err(_) => Some(Return(ReturnError::Predicate)),
                        },
                        5 => match self.defer(f.open) {
                            Some(post) => {
                                #[cfg(verus_keep_ghost)]
                                proof! {
                                    assert forall|i:int| 0 <= i < post.tokens.len() implies
                                        #[trigger] post.tokens[i].body <= 33 && post.tokens[i].raw.spec_bytes().len() > 0 by {
                                        assert(post.tokens[i] == before.tokens[i]);
                                    }
                                    let start = head@.unwrap().1;
                                    let pos = post.position - start.position;
                                    assert(ext_equal(post.tokens@,start.tokens@.subrange(pos,pos + post.tokens.len())));
                                    assert(before.tokens[post.tokens.len() as int] == start.tokens[pos + post.tokens.len()]);
                                }
                                f.post = post;
                                None
                            },
                            None => Some(Return(ReturnError::Missing)),
                        },
                        _ => {
                            let key = words.word(0,layout(0)[3] as usize);
                            match definition(self,&mut f.post,f.sig.output,f.sig.pair,f.count,
                                f.same,f.prefix,f.sig.names[0],binding,key,&mut f.host) {
                                Ok(d) => { f.body = Some(d); None },
                                Err(e) => Some(e),
                            }
                        },
                    };
                    if let Some(e) = error {
                        fault = Some(DefinitionError::Body(f.sig.names[0],e));
                    } else {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            suffix_step(head@.unwrap().1,before,*self);
                            if done == 2 && action > 3 {
                                assert(f.implicit.len() == 0);
                                assert(with_limits(f.host.explicit_rows(),f.implicit@,0) == f.host.explicit_rows());
                            }
                        }
                    }
                },
            }
            done = action;
        }
    }
}

impl Definition {
    // The host owns the ordered map. The accepted loop plan supplies no
    // local rows, while the two ordinary plans retain the whole map.
    #[cfg_attr(verus_keep_ghost, verus_spec(f =>
        requires self.keep == self.countdown.is_none(),
        ensures f.name == name, f.inputs == count, f.params == sig.params, f.output == sig.output,
            f.witness == witness, f.requires == pre, f.guard == self.guard, f.nodes == nodes,
            f.predicate_len == self.prefix, f.countdown == self.countdown,
            f.result == self.out.result, f.fallback == self.out.fallback,
            f.post == self.out.post, f.otherwise == self.out.otherwise,
            f.checks == if self.countdown.is_none() { local } else { empty },
    ))]
    fn assemble<C>(self, name: String, sig: Signature<'_>, count: usize, witness: Vec<u64>,
        pre: Conditions, nodes: Vec<Node>, local: C, empty: C) -> Function<C>
    {
        let checks = if self.keep { local } else { empty };
        Function {
            name, inputs: count, params: sig.params, output: sig.output, checks, witness,
            requires: pre, guard: self.guard, predicate_len: self.prefix, nodes,
            result: self.out.result, fallback: self.out.fallback, post: self.out.post,
            otherwise: self.out.otherwise, countdown: self.countdown,
        }
    }
}

// Connect both consumers of the saved contract to the actual body reader.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_marked(*old(body)), well_marked(*old(post)), input_type(ret),
        old(host).formals().valid(), old(host).steps().len() == 0, old(host).reads().len() == 0,
        prefix == old(host).initial_nodes().len(),
        forall|i:int| 0 <= i < prefix ==> predicate_node(#[trigger] old(host).initial_nodes()[i]),
    ensures r.is_ok() ==> {
        let d = r.unwrap();
        let h = final(host).steps();
        let rows = final(host).reads();
        let src = old(body).tokens@;
        let saved = old(post).tokens@;
        let names = old(host).formals();
        let o = d.out;
        &&& suffix_of(*old(body),*final(body))
        &&& d.keep == d.countdown.is_none()
        &&& d.countdown.is_some() == (src.len() > 0 && src[0].body == 14)
        &&& if d.countdown.is_some() {
            let c = d.countdown.unwrap();
            &&& !pair && !ret.reg && same && inputs == 1
            &&& h.len() == 0 && rows.len() == 0 && d.guard.len() == 0 && d.prefix == prefix
            &&& o.result@ == seq![Atom::Param(0)] && o.fallback.len() == 0
            &&& o.post.len() == 0 && o.otherwise.len() == 0
            &&& final(body).position == old(body).position + 22 && *final(post) == *old(post)
            &&& saved.len() == 4
            &&& Some(c.guard) == loop_at(src,saved,3,name.spec_bytes(),binding)
            &&& Some(c.invariant) == loop_at(src,saved,7,name.spec_bytes(),binding)
            &&& Some(c.step) == loop_at(src,saved,15,name.spec_bytes(),binding)
            &&& if saved[2].body == 17 { c.exit == 1 }
                else { Some(c.exit) == loop_at(src,saved,25,name.spec_bytes(),binding) }
        } else {
            let j = if pair { 1int } else { 0 };
            let v = rows[0].1.values@.last();
            &&& final(post).tokens.len() == 0
            &&& rows.len() == h.len() && h.len() == if pair { 3int } else { 1 }
            &&& h[j].0 == Phase::Block(true,j as u64,false) && h[j].2.is_some()
            &&& output_words(h[j].2.unwrap(),ret,v) && o.result == v.lanes
            &&& rows[0].0 == equality_clause(!pair) && publishes(rows[0].1,names,key@,v)
            &&& rows[0].2 == o.post && o.post.len() > 0 && rows[0].3@ == d.guard@
            &&& if pair {
                let f = rows[1].1.values@.last();
                &&& h[0].0 == Phase::Guard && h[0].1 == Some(d.guard)
                &&& h[0].3 == d.prefix && d.prefix >= prefix
                &&& h[2].0 == Phase::Block(false,2,true) && h[2].3 == 0 && h[2].2.is_some()
                &&& output_words(h[2].2.unwrap(),ret,f) && o.fallback == f.lanes
                &&& all_available(f.lanes@) && publishes(rows[1].1,names,key@,f)
                &&& rows[1].0 == complement_clause() && rows[2].0 == fallback_clause()
                &&& rows[1].1 == rows[2].1 && rows[1].4 == h[1].3 && rows[2].4 == 0
                &&& rows[2].2 == o.otherwise
            } else {
                &&& d.guard.len() == 0 && d.prefix == prefix && rows[0].4 == h[0].3
                &&& o.fallback.len() == 0 && o.otherwise.len() == 0
            }
        }
    },
))]
fn definition<'a,H: BodyHost<'a>>(body: &mut Cursor<'a>, post: &mut Cursor<'a>,
    ret: Type, pair: bool, inputs: usize, same: bool, prefix: usize,
    name: &str, binding: Option<(&[u8],u64)>, key: &[u8], host: &mut H)
    -> Result<Definition,ContractError<'a>>
{
    let look = if body.tokens.is_empty() { 0 } else { body.tokens[0].body };
    let plan = procedure(look,pair,inputs,ret.reg,same);
    #[cfg(verus_keep_ghost)]
    proof! {
        if look == 14 {
            assert(plan.code[1] == 3);
        } else if pair {
            assert(plan.code[1] == 11);
        } else {
            assert(plan.code[1] == 4);
        }
    }
    let keep = plan.code[32] == 1;
    match plan.prepare(body,post,ret,prefix,host)? {
        Prepared::Countdown => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(look == 14 && !pair && !ret.reg && same && inputs == 1); }
            let c = match body.read_countdown(post.tokens,name,binding) {
                Ok(c) => c,
                Err(e) => return Err(ContractError::Loop(e)),
            };
            let mut result = Vec::new();
            result.push(Atom::Param(0));
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(result@,seq![Atom::Param(0)]));
                assert(suffix_of(*old(body),*body));
            }
            let out = Outputs { result, fallback: Vec::new(), post: Vec::new(), otherwise: Vec::new() };
            return Ok(Definition { keep, guard: Vec::new(), prefix, out, countdown: Some(c) });
        }
        Prepared::Bind(plan,guard,end,success,fallback,size) => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(look != 14 && pair == fallback.is_some()); }
            let names = host.seal(size);
            let mut result_key = Vec::new();
            result_key.extend_from_slice(key);
            let out = plan.contract(body,post,names,result_key,success,fallback,&guard,size,host)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ext_equal(result_key@,key@));
                assert(host.reads()[0].1.values@.last() == success);
                if pair {
                    assert(host.reads()[1].1.values@.last() == fallback.unwrap());
                    assert(publishes(host.reads()[1].1,old(host).formals(),key@,fallback.unwrap()));
                }
                assert(publishes(host.reads()[0].1,old(host).formals(),key@,success));
            }
            return Ok(Definition { keep, guard, prefix: end, out, countdown: None });
        }
    }
}

pub(crate) struct Outputs {
    pub result: Vec<Atom>,
    pub fallback: Vec<Atom>,
    pub post: Conditions,
    pub otherwise: Conditions,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn publishes(table: Symbols<Value>, base: Symbols<Value>, key: Seq<u8>, v: Value) -> bool {
        &&& table.valid()
        &&& table.keys@.drop_last() == base.keys@
        &&& table.keys@.last()@ == key
        &&& table.values@ == base.values@.push(v)
    }

    type Bindings = (Symbols<Value>,Seq<u8>,Value,Option<Value>);

    impl Procedure {
        pub closed spec fn contract_prefix(&self, rows: Seq<(ContractRead,Symbols<Value>,Conditions,Conditions,usize)>,
            initial: Bindings, pair: bool, done: u64, names: &Symbols<Value>, spare: &Option<Value>,
            guard: Seq<(Atom,Atom)>, equations: &Conditions, otherwise: &Conditions, observed: usize) -> bool {
            let (base,key,success,fallback) = initial;
            let names = *names;
            let equations = *equations;
            let otherwise = *otherwise;
            let limit = if pair { 3int } else { 1 };
            &&& pair == fallback.is_some() && rows.len() <= limit
            &&& rows.len() == if done == 4 { limit } else { done as int }
            &&& names.valid() && names.values.len() > 0
            &&& if rows.len() <= 1 {
                publishes(names,base,key,success) && *spare == fallback
            } else {
                publishes(names,base,key,fallback.unwrap()) && *spare == Some(success)
            }
            &&& rows.len() > 0 ==> {
                let row = rows[0];
                &&& row.0 == equality_clause(!pair) && publishes(row.1,base,key,success)
                &&& row.2 == equations && equations.len() > 0 && row.3@ == guard
                &&& rows.len() == 1 ==> observed == row.4
            }
            &&& rows.len() >= 2 ==> {
                let row = rows[1];
                row.0 == complement_clause() && row.1 == names && row.4 == observed
            }
            &&& if rows.len() == 3 {
                let row = rows[2];
                row.0 == fallback_clause() && row.1 == names && row.2 == otherwise && row.4 == 0
            } else { otherwise.len() == 0 }
        }
    }
}

pub(crate) trait ContractHost<'a>: BodyTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires well_marked(*old(at)), names.valid(),
            phase == equality_clause(true) || phase == equality_clause(false)
                || phase == complement_clause() || phase == fallback_clause(),
        ensures r.is_ok() ==> suffix_of(*old(at),*final(at))
            && final(self).steps() == old(self).steps()
            && final(self).reads() == old(self).reads().push(
                (phase,*names,r.unwrap().0,r.unwrap().1,r.unwrap().2)),
    ))]
    fn clause(&mut self, phase: ContractRead, at: &mut Cursor<'a>, names: &Symbols<Value>,
        guard: &[(Atom,Atom)]) -> Result<(Conditions,Conditions,usize), String>;
}

impl Procedure {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).at >= old(self).code[1],
            well_marked(*old(body)), well_marked(*old(post)),
        ensures r.is_ok() ==> final(self).valid() && final(self).at >= final(self).code[1]
            && *final(body) == *old(body) && well_marked(*final(post))
            && suffix_of(*old(post),*final(post))
            && match r.unwrap() {
                Phase::Clause(q) => q == equality_clause(true) || q == equality_clause(false)
                    || q == complement_clause() || q == fallback_clause(),
                Phase::Finish => true,
                _ => false,
            },
    ))]
    fn request<'a>(&mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>)
        -> Result<Phase,ContractError<'a>>
    {
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.at >= self.code[1]),
                verus_proof_expr!(well_marked(*body) && *body == *old(body)),
                verus_proof_expr!(well_marked(*old(post)) && well_marked(*post)),
                verus_proof_expr!(suffix_of(*old(post),*post)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(32 - self.at);
            #[cfg(verus_keep_ghost)]
            let before = *post;
            let phase = match self.next(body,post) {
                Ok(Some(phase)) => phase,
                Ok(None) => return Err(ContractError::Return(ReturnError::Suffix)),
                Err((code,raw)) => return Err(ContractError::Mark(code,raw)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(suffix_of(before,*post));
                suffix_step(*old(post),before,*post);
            }
            if !matches!(phase,Phase::Matched) { return Ok(phase); }
        }
    }
}

impl Symbols<Value> {
    // Binding always appends. Exchange the last value without touching the
    // sorted key index or copying either vector of output words.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).values.len() > 0,
        ensures final(self).valid(), final(self).keys == old(self).keys,
            final(self).order == old(self).order,
            final(self).values@ == old(self).values@.drop_last().push(replacement),
            r == old(self).values@.last(),
    ))]
    fn switch_result(&mut self, replacement: Value) -> Value {
        let current = self.values.pop().unwrap();
        self.values.push(replacement);
        #[cfg(verus_keep_ghost)]
        proof! { self.same_index(*old(self)); }
        current
    }
}
struct ClauseStep {
    next: u64,
    exchange: bool,
    table: u64,
    observe: bool,
    saved: bool,
}

// The procedure decoder admits exactly one contract read per mode.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires done <= 3,
        match phase {
            Phase::Clause(q) => q == equality_clause(true) || q == equality_clause(false)
                || q == complement_clause() || q == fallback_clause(),
            Phase::Finish => true,
            _ => false,
        },
    ensures r.next <= 4,
        r.exchange == (r.next == 2),
        r.table == if r.next == 1 { 1int } else if r.next == 3 { 2int } else { 0int },
        r.observe == (r.next == 1 || r.next == 2),
        r.saved == (r.next == 4 && pair),
        (r.next == 1) == (done == 0 && phase == Phase::Clause(equality_clause(!pair))),
        (r.next == 2) == (done == 1 && pair && phase == Phase::Clause(complement_clause())),
        (r.next == 3) == (done == 2 && pair && phase == Phase::Clause(fallback_clause())),
        (r.next == 4) == (done == (if pair { 3int } else { 1 }) && phase == Phase::Finish),
))]
fn clause_step(pair: bool, done: u64, phase: Phase) -> ClauseStep {
    let mode = match phase { Phase::Clause(q) => q.mode, _ => 0 };
    let [next,swap,table,observe,saved] = generated_tokens::omega_contract([pair as u64, done, mode]).1;
    ClauseStep { next, exchange: swap == 1, table, observe: observe == 1, saved: saved == 1 }
}


impl Procedure {
    // The only live result occupies the last row. Keep the displaced
    // success value for the output, and read both failure clauses after
    // the exchange. Ordinary returns use just the first clause.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.at >= self.code[1], well_marked(*old(body)),
            well_marked(*old(post)), base.valid(), old(host).reads().len() == 0,
        ensures r.is_ok() ==> {
            let o = r.unwrap();
            let rows = final(host).reads();
            &&& final(host).steps() == old(host).steps()
            &&& *final(body) == *old(body) && final(post).tokens.len() == 0
            &&& rows.len() == if fallback.is_some() { 3int } else { 1 }
            &&& rows[0].0 == if fallback.is_some() { equality_clause(false) } else { equality_clause(true) }
            &&& publishes(rows[0].1,base,key@,success)
            &&& rows[0].2 == o.post && o.post.len() > 0
            &&& rows[0].3@ == guard@
            &&& o.result == success.lanes
            &&& if fallback.is_some() {
                &&& rows[1].0 == complement_clause() && rows[2].0 == fallback_clause()
                &&& publishes(rows[1].1,base,key@,fallback.unwrap())
                &&& rows[1].1 == rows[2].1 && rows[1].4 == size
                &&& rows[2].2 == o.otherwise && rows[2].4 == 0
                &&& o.fallback == fallback.unwrap().lanes
            } else { rows[0].4 == size && o.fallback.len() == 0 && o.otherwise.len() == 0 }
        },
    ))]
    fn contract<'a,H: ContractHost<'a>>(mut self, body: &mut Cursor<'a>, post: &mut Cursor<'a>,
        base: Symbols<Value>, key: Vec<u8>, success: Value, fallback: Option<Value>,
        guard: &[(Atom,Atom)], size: usize, host: &mut H) -> Result<Outputs,ContractError<'a>>
    {
        use ContractError::*;
        use ReturnError::*;
        #[cfg(verus_keep_ghost)]
        let initial: Ghost<Bindings> = verus_exec_expr!(Ghost((base,key@,success,fallback)));
        let mut names = base;
        if names.bind(key,success).is_none() { return Err(Return(Duplicate)); }
        let pair = fallback.is_some();
        let mut spare = fallback;
        let mut done = 0u64;
        let mut equations = Vec::new();
        let mut otherwise = Vec::new();
        let mut observed = size;
        let mut saved = false;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(names.keys@.drop_last(),base.keys@));
            assert(names.keys@.last()@ == key@);
            assert(publishes(names,base,key@,success));
        }
        while done < 4 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.at >= self.code[1]),
                verus_proof_expr!(*body == *old(body) && well_marked(*body) && well_marked(*post)),
                verus_proof_expr!(host.steps() == old(host).steps() && done <= 4),
                verus_proof_expr!(self.contract_prefix(host.reads(),initial@,pair,done,&names,&spare,
                    guard@,&equations,&otherwise,observed)),
                verus_proof_expr!(done == 4 ==> post.tokens.len() == 0 && size == observed && saved == pair),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(4 - done);
            let phase = self.request(body,post)?;
            let step = clause_step(pair,done,phase);
            let action = step.next;
            if action == 0 { return Err(Return(Suffix)); }
            if action == 4 {
                if !contract_accept(true,post.tokens.len(),size,observed) { return Err(Return(Suffix)); }
                saved = step.saved;
                done = action;
                continue;
            }
            let Phase::Clause(read) = phase else { return Err(Return(Suffix)); };
            if step.exchange {
                let other = spare.take().unwrap();
                spare = Some(names.switch_result(other));
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (start,k,primary,_) = initial@;
                    assert(ext_equal(start.values@.push(primary).drop_last(),start.values@));
                    assert(publishes(names,start,k,other));
                }
            }
            #[cfg(verus_keep_ghost)]
            let before = *post;
            let scope: &[(Atom,Atom)] = if read.detached { &[] } else { guard };
            let (values,enabled,nodes) = match host.clause(read,post,&names,scope) {
                Ok(v) => v,
                Err(e) => return Err(Host(e)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                suffix_step(before,before,*post);
                assert(host.reads()[done as int].1 == names);
            }
            if step.table == 1 {
                if !contract_accept(false,values.len(),1,success_guard(guard,&enabled) as usize) {
                    return Err(Return(Guard));
                }
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(enabled@,guard@)); }
                equations = values;
            } else if step.table == 2 {
                if !fallback_path(nodes) { return Err(Return(Otherwise)); }
                otherwise = values;
            }
            if step.observe { observed = nodes; }
            done = action;
        }
        let live = names.values.pop().unwrap().lanes;
        let (result,failed) = if saved {
            (spare.unwrap().lanes,live)
        } else {
            (live,Vec::new())
        };
        Ok(Outputs { result, fallback: failed, post: equations, otherwise })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 40 <= action <= 46,
    ensures r == operation(post,action),
))]
fn branch(post: bool, action: u64) -> Phase {
    let (_, [scope, mode, tag, detached, views]) = generated_validation::omega_branch([post as u64, action]);
    match tag {
        1 => Phase::Guard,
        2 => Phase::Block(scope == 1, mode, detached == 1),
        4 => Phase::Countdown,
        5 => Phase::BadCountdown,
        6 => Phase::Bind,
        7 => Phase::Clause(ContractRead {
            calls: scope == 1, mode,
            detached: detached == 1, views: views == 1,
        }),
        _ => Phase::Finish,
    }
}

// Decode an ordered node. Only lookup_key may commute an addition.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tag <= 6,
    ensures r == (if tag == 6 { Node::Select { left: a, right: b, yes: c, no: d } }
        else if tag == 0 || tag == 3 {
            Node::Binary(if tag == 0 { Op::Add } else { Op::Sub }, a, b)
        } else { Node::Limb { op: if tag < 3 { Op::Add } else { Op::Sub },
            x: a, y: b, carry: c, high: tag == 2 || tag == 5 } }),
))]
fn decode_node(tag: u64, a: Atom, b: Atom, c: Atom, d: Atom) -> Node {
    let (_, [kind,sub,high,_,_]) = generated_ssa::omega_parts([tag]);
    let op = if sub == 1 { Op::Sub } else { Op::Add };
    match kind {
        0 => Node::Binary(op, a, b),
        2 => Node::Select { left: a, right: b, yes: c, no: d },
        _ => Node::Limb { op, x: a, y: b, carry: c, high: high == 1 },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires form <= 2,
    ensures r == (if form == 0 {
        Node::Binary(op, if swap { b } else { a }, if swap { a } else { b })
    } else {
        Node::Limb { op, x: if swap { b } else { a }, y: if swap { a } else { b },
                     carry, high: form == 2 }
    }),
))]
pub fn arithmetic_node(op: Op, form: u64, swap: bool, a: Atom, b: Atom, carry: Atom) -> Node {
    let sub = match op { Op::Add => 0, Op::Sub => 1 };
    let (_, [tag, x, y, c]) = generated_ssa::omega_arithmetic([sub, form, swap as u64]);
    let source = [a, b, carry];
    decode_node(tag, source[x as usize], source[y as usize], source[c as usize], Atom::Param(0))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= ty.slots <= 64, 1 <= ty.bits <= 4096,
    ensures r == (if ty.reg || ty.bits > 64 {
            (Atom::Const(1), Atom::Const(0), ty.slots, 64u16, !hit)
        } else { (yes, no, if hit { ty.slots } else { 0usize }, ty.bits, !hit) }),
        (r.2 == 0) == (!hit && !ty.reg && ty.bits <= 64),
))]
pub fn select_seed(ty: Type, yes: Atom, no: Atom, hit: bool) -> (Atom, Atom, usize, u16, bool) {
    let (_, [on, off, slots, width, emit]) = generated_wiring::omega_seed([
        ty.reg as u64, ty.bits as u64, ty.slots as u64, hit as u64,
    ]);
    let source = [yes, no, Atom::Const(1), Atom::Const(0)];
    (source[on as usize], source[off as usize], slots as usize, width as u16, emit == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 4, ty.bits <= 4096,
    ensures r <= 2,
        (r == 1) == (body == used && (mode == 2 || mode == 3) && !ty.reg && ty.bits <= 64),
        (r == 2) == (body == used && (mode == 2 || mode == 3) && ty.reg && ty.bits <= 64),
))]
pub fn project(mode: u64, ty: Type, body: usize, used: usize) -> u64 {
    generated_ssa::omega_project([mode, ty.reg as u64, ty.bits as u64, body as u64, used as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires plan <= 2,
    ensures r.0 == (if plan == 2 && shared.is_none() { direct }
        else if plan == 2 || (plan == 1 && direct.is_none()) { shared }
        else { None }),
        r.1 == (if plan != 0 && shared.is_some() && direct.is_some() {
            Some((shared.unwrap(), direct.unwrap()))
        } else { None }),
))]
pub fn reuse(
    plan: u64, shared: Option<Atom>, direct: Option<Atom>,
) -> (Option<Atom>, Option<(Atom, Atom)>) {
    let (_, [source, both]) = generated_ssa::omega_reuse([
        plan, shared.is_some() as u64, direct.is_some() as u64,
    ]);
    let pair = if both == 1 { Some((shared.unwrap(), direct.unwrap())) } else { None };
    ([None, shared, direct][source as usize], pair)
}

// Only two complete selection hits can supply a pair. The zero sentinel
// leaves every slot (including temporary 0) available to the SSA.
pub struct Projections {
    slots: Vec<u16>,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Projections {
        pub closed spec fn snapshot(&self) -> Self { *self }

        pub closed spec fn other(&self, a: Atom) -> Option<Atom> {
            match a {
                Atom::Temp(i) if i < self.slots.len() && self.slots@[i as int] > 0 =>
                    Some(Atom::Temp((self.slots@[i as int]-1) as usize)),
                _ => None,
            }
        }

        pub open spec fn sound(&self, read: spec_fn(Atom) -> u64) -> bool {
            forall|a:Atom| #[trigger] self.other(a).is_some() ==>
                read(self.other(a).unwrap()) == read(a)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|a:Atom| r.other(a).is_none(),
))]
pub fn projections() -> Projections {
    Projections { slots: Vec::new() }
}

impl Projections {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> forall|a:Atom| self.other(a).is_none(),
    ))]
    pub fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.other(a),
    ))]
    pub fn get(&self, a: Atom) -> Option<Atom> {
        if let Atom::Temp(i) = a {
            if i < self.slots.len() && self.slots[i] != 0 {
                return Some(Atom::Temp((self.slots[i]-1) as usize));
            }
        }
        None
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires i < 4096, j < 4096,
        ensures final(self).other(Atom::Temp(i)) == Some(Atom::Temp(j)),
            final(self).other(Atom::Temp(j)) == Some(Atom::Temp(i)),
            forall|a:Atom| a != Atom::Temp(i) && a != Atom::Temp(j) ==>
                #[trigger] final(self).other(a) == old(self).other(a),
            forall|read:spec_fn(Atom) -> u64| old(self).sound(read)
                && read(Atom::Temp(i)) == read(Atom::Temp(j)) ==> #[trigger] final(self).sound(read),
    ))]
    pub fn remember(&mut self, i: usize, j: usize) {
        let end = if i < j { j } else { i };
        while self.slots.len() <= end {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                end < 4096, i <= end, j <= end,
                verus_proof_expr!(old(self).slots.len() <= self.slots.len()),
                verus_proof_expr!(forall|k:int| 0 <= k < self.slots.len() ==>
                    self.slots@[k] == (if k < old(self).slots.len() { old(self).slots@[k] } else { 0u16 })),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((end + 1 - self.slots.len(),));
            self.slots.push(0);
        }
        self.slots[i] = (j+1) as u16;
        self.slots[j] = (i+1) as u16;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|a:Atom| a != Atom::Temp(i) && a != Atom::Temp(j) implies
                #[trigger] self.other(a) == old(self).other(a) by {
                if let Atom::Temp(k) = a {
                    if k < self.slots.len() { let value = self.slots@[k as int]; }
                }
            }
        }
    }
}

type ViewPos = [u64; 4];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn view_rank(p: ViewPos) -> int {
        8*p[0] + 4*p[1] + 2*p[2] + p[3]
    }

    pub open spec fn within_view(p: ViewPos, last: ViewPos) -> bool {
        p[0] <= last[0] <= 1 && p[1] <= last[1] <= 1 &&
        p[2] <= last[2] <= 1 && p[3] <= last[3] <= 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires within_view(p,last),
    ensures r.is_none() == (p == last),
        r.is_some() ==> within_view(r.unwrap(),last) && view_rank(r.unwrap()) > view_rank(p),
        forall|q:ViewPos| #[trigger] within_view(q,last) && view_rank(q) > view_rank(p) ==>
            r.is_some() && view_rank(q) >= view_rank(r.unwrap()),
))]
fn next_view(p: ViewPos, last: ViewPos) -> Option<ViewPos> {
    let [end,a,b,c,d] = generated_terminal::omega_next_view([
        p[0],p[1],p[2],p[3],last[0],last[1],last[2],last[3],
    ]).1;
    if end == 1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(p,last)); }
        None
    } else {
        Some([a,b,c,d])
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // This is the body index, which can include nonzero limbs. Only
    // selections are queried here. Words has its own arithmetic index.
    pub open spec fn selection_rows(rows: Seq<(NodeKey,usize)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|j:int| 0 <= j < rows.len() && rows[j].0[0] == 6 ==>
            read(Atom::Temp(#[trigger] rows[j].1)) == selected_word(decode(rows[j].0),read)
    }

    pub open spec fn body_slots(idx: &NodeIndex) -> bool {
        idx.valid() && forall|j:int| 0 <= j < idx.entries().len() ==> idx.entries()[j].1 == j
    }

    pub proof fn selections_from_body(idx: &NodeIndex, body: Seq<Node>, read: spec_fn(Atom) -> u64)
        requires body_slots(idx), idx.entries().len() == body.len(),
            forall|i:int| 0 <= i < body.len() ==> body[i].has_key(idx.entries()[i].0),
            reads_body(body,body.len() as int,read),
        ensures selection_rows(idx.entries(),read),
    {
        assert forall|j:int| 0 <= j < idx.entries().len() && idx.entries()[j].0[0] == 6 implies
            read(Atom::Temp(#[trigger] idx.entries()[j].1)) ==
                selected_word(decode(idx.entries()[j].0),read) by {
            let n = body[j];
            assert(n.has_key(idx.entries()[j].0));
            assert(n is Select) by { match n { Node::Select {..} => {}, _ => {} } }
            assert(read(Atom::Temp(j as usize)) == word_value(body[(j as usize) as int],read));
        }
    }

    pub open spec fn local_temp(t: Atom) -> bool {
        match t { Atom::Temp(i) => i < 4096, _ => false }
    }

    impl Projections {
        pub open spec fn limits(&self, a: [Atom;4]) -> ViewPos {
            [self.other(a[0]).is_some() as u64, self.other(a[1]).is_some() as u64,
             self.other(a[2]).is_some() as u64, self.other(a[3]).is_some() as u64]
        }

        pub open spec fn operand(&self, a: Atom, pos: u64) -> Atom {
            if pos == 0 { a } else { self.other(a).unwrap() }
        }

        pub open spec fn candidate(&self, a: [Atom;4], p: ViewPos) -> Node {
            Node::Select {
                left: self.operand(a[0],p[0]), right: self.operand(a[1],p[1]),
                yes: self.operand(a[2],p[2]), no: self.operand(a[3],p[3]),
            }
        }

        pub open spec fn hit(&self, idx: &NodeIndex, a: [Atom;4], p: ViewPos, i: int) -> bool {
            0 <= i < idx.entries().len() && self.candidate(a,p).has_key(idx.entries()[i].0)
        }

        pub open spec fn skipped(&self, idx: &NodeIndex, a: [Atom;4], end: int) -> bool {
            forall|p:ViewPos,i:int| within_view(p,self.limits(a)) && view_rank(p) < end ==>
                !#[trigger] self.hit(idx,a,p,i)
        }

        proof fn skip(&self, idx: &NodeIndex, a: [Atom;4], p: ViewPos, k: NodeKey, end: int)
            requires
                within_view(p,self.limits(a)), self.skipped(idx,a,view_rank(p)),
                self.candidate(a,p).has_key(k),
                forall|i:int| 0 <= i < idx.entries().len() ==> idx.entries()[i].0 != k,
                forall|q:ViewPos| #[trigger] within_view(q,self.limits(a)) &&
                    view_rank(q) > view_rank(p) ==> view_rank(q) >= end,
            ensures self.skipped(idx,a,end),
        {
            assert forall|q:ViewPos,i:int| within_view(q,self.limits(a)) && view_rank(q) < end
                implies !#[trigger] self.hit(idx,a,q,i) by {
                if view_rank(q) == view_rank(p) && self.hit(idx,a,q,i) {
                    assert(ext_equal(q,p));
                    let n = self.candidate(a,p);
                    node_key_iff(n,n,k,idx.entries()[i].0);
                }
            }
        }
    }
}

impl Projections {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires pos <= self.other(a).is_some() as u64,
        ensures r == self.operand(a,pos),
    ))]
    fn at(&self, a: Atom, pos: u64) -> Atom {
        if pos == 0 { a } else { self.get(a).unwrap() }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires idx.valid(),
        ensures match r {
            None => self.skipped(idx,a,16),
            Some(t) => exists|p:ViewPos,i:int| within_view(p,self.limits(a))
                && #[trigger] self.hit(idx,a,p,i) && t == Atom::Temp(idx.entries()[i].1)
                && self.skipped(idx,a,view_rank(p)),
        },
        body_slots(idx) && r.is_some() ==> local_temp(r.unwrap()) &&
            (match r.unwrap() { Atom::Temp(i) => i < idx.entries().len(), _ => false }),
        forall|read:spec_fn(Atom) -> u64| r.is_some() && self.sound(read)
            && #[trigger] selection_rows(idx.entries(),read) ==> read(r.unwrap()) ==
                (if read(a[0]) <= read(a[1]) { read(a[2]) } else { read(a[3]) }),
    ))]
    pub fn selection(&self, idx: &NodeIndex, a: [Atom;4]) -> Option<Atom> {
        let last = [self.get(a[0]).is_some() as u64, self.get(a[1]).is_some() as u64,
                    self.get(a[2]).is_some() as u64, self.get(a[3]).is_some() as u64];
        let mut p = [0u64;4];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(idx.valid()),
                verus_proof_expr!(last == self.limits(a)),
                verus_proof_expr!(within_view(p,last)),
                verus_proof_expr!(self.skipped(idx,a,view_rank(p))),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(15 - view_rank(p)),));
            let node = Node::Select {
                left: self.at(a[0],p[0]), right: self.at(a[1],p[1]),
                yes: self.at(a[2],p[2]), no: self.at(a[3],p[3]),
            };
            let key = node.lookup_key();
            if let Some(slot) = idx.get(&key) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let i = choose|i:int| 0 <= i < idx.entries().len() && idx.entries()[i] == (key,slot);
                    assert(self.hit(idx,a,p,i));
                    if body_slots(idx) { assert(slot == i); }
                    assert forall|read:spec_fn(Atom) -> u64| self.sound(read)
                        && #[trigger] selection_rows(idx.entries(),read) implies read(Atom::Temp(slot)) ==
                        (if read(a[0]) <= read(a[1]) { read(a[2]) } else { read(a[3]) }) by {
                        assert(read(Atom::Temp(idx.entries()[i].1)) == selected_word(decode(key),read));
                    }
                }
                return Some(Atom::Temp(slot));
            }
            let Some(next) = next_view(p,last) else {
                #[cfg(verus_keep_ghost)]
                proof! { self.skip(idx,a,p,key,16); }
                return None;
            };
            #[cfg(verus_keep_ghost)]
            proof! { self.skip(idx,a,p,key,view_rank(next)); }
            p = next;
        }
    }
}


impl Projections {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires body_slots(idx),
        ensures r.is_some() ==> node is Select && local_temp(r.unwrap())
                && (match r.unwrap() { Atom::Temp(i) => i < idx.entries().len(), _ => false }),
            forall|read:spec_fn(Atom) -> u64| r.is_some() && self.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==>
                    read(r.unwrap()) == selected_word(node,read),
    ))]
    pub(crate) fn probe(&self, idx: &NodeIndex, node: Node) -> Option<Atom> {
        let Node::Select { left, right, yes, no } = node else { return None };
        self.selection(idx,[left,right,yes,no])
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn ssa_indexed(idx: &NodeIndex, nodes: Seq<Node>) -> bool {
        body_slots(idx) && idx.entries().len() == nodes.len() &&
            forall|i:int| 0 <= i < nodes.len() ==> nodes[i].has_key(idx.entries()[i].0)
    }

    pub open spec fn width_key(a: Atom, width: Option<u16>) -> Option<(Atom,Atom)> {
        match width {
            Some(bits) if bits < 64 => Some((a,Atom::Const(word_cap(bits)))),
            _ => None,
        }
    }
}

impl NodeIndex {
    // Probing an equivalent selection borrows its existing value. Ordinary
    // materialization (even a direct hit) keeps the requested lane check.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ssa_indexed(old(self),old(nodes)@), body <= old(nodes).len(),
            base + old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures ssa_indexed(final(self),final(nodes)@), base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            (forall|i:int| 0 <= i < old(nodes).len() && !retry
                && (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged())
                ==> r == Some((Atom::Temp(i as usize),width_key(Atom::Temp(i as usize),width)))),
            match r {
                None => final(nodes)@ == old(nodes)@ && base + old(nodes).len() == 4096 &&
                    forall|i:int| 0 <= i < old(nodes).len() ==>
                        old(nodes)@[i] != node && old(nodes)@[i] != node.exchanged(),
                Some((a,key)) => if final(nodes)@ != old(nodes)@ {
                    final(nodes)@ == old(nodes)@.push(node) && a == Atom::Temp(old(nodes).len())
                        && key == width_key(a,width)
                } else {
                    (key == None && old(nodes).len() == body &&
                        alternate(Intern::Source(a),node,old(nodes)@)) ||
                    match a {
                        Atom::Temp(i) => i < old(nodes).len() && (
                            (key == width_key(a,width) && (old(nodes)@[i as int] == node
                                || old(nodes)@[i as int] == node.exchanged()
                                || alternate(Intern::Reuse(i),node,old(nodes)@))) ||
                            (retry && node is Select && key == None &&
                                forall|read: spec_fn(Atom) -> u64| views.sound(read)
                                    && #[trigger] reads_body(old(nodes)@,old(nodes).len() as int,read)
                                    ==> read(a) == word_value(node,read))
                        ),
                        _ => false,
                    }
                },
            },
    ))]
    pub(crate) fn bind_ssa(&mut self, nodes: &mut Vec<Node>, node: Node, base: usize,
        body: usize, cache: &mut WordCache, views: &Projections, retry: bool, width: Option<u16>)
        -> Option<(Atom,Option<(Atom,Atom)>)>
    {
        if retry {
            if let Some(t) = views.probe(self,node) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read: spec_fn(Atom) -> u64| views.sound(read)
                        && #[trigger] reads_body(nodes@,nodes.len() as int,read)
                        implies read(t) == word_value(node,read) by {
                        selections_from_body(self,nodes@,read);
                        assert(read(t) == selected_word(node,read));
                    }
                }
                return Intern::Source(t).binding(width);
            }
        }
        self.record(nodes,node,base,body,cache).binding(width)
    }
}

pub(crate) enum Local {
    Width(Option<(Atom,Atom)>),
    Word(Atom,WordLimit),
    Call(CallBound),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn intended(req: Local) -> Option<Check> {
        match req {
            Local::Width(Some(k)) => Some((k,Origin::Width)),
            Local::Width(None) => None,
            Local::Word(a,WordLimit::Bits(b)) => if b < 64 {
                Some(((a,Atom::Const(word_cap(b))),Origin::Width))
            } else { None },
            Local::Word(a,WordLimit::Index(n)) => Some(((a,Atom::Const(n)),Origin::Index)),
            Local::Word(a,WordLimit::Exact(Op::Add)) => Some(((a,Atom::Const(0)),Origin::Overflow)),
            Local::Word(a,WordLimit::Exact(Op::Sub)) => Some(((a,Atom::Const(0)),Origin::Underflow)),
            Local::Call((k,Some(reason))) => Some((k,reason)),
            Local::Call((k,None)) => Some((k,Origin::Call)),
        }
    }

    pub(crate) closed spec fn local_recorded(a: &Checks, b: &Checks, req: Local, ok: bool) -> bool {
        match intended(req) {
            None => ok && *b == *a,
            Some(row) => a.registered(b,row,ok),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(table).valid(), match req { Local::Word(_,WordLimit::Bits(b)) => b <= 4096, _ => true },
    ensures final(table).valid(), local_recorded(old(table),final(table),req,r),
))]
pub(crate) fn apply_local(table: &mut Checks, req: Local) -> bool {
    let (key, reason) = match req {
        Local::Width(Some(k)) => (k,Origin::Width),
        Local::Width(None) => return true,
        Local::Call((k,r)) => (k,match r { Some(text) => text, None => Origin::Call }),
        Local::Word(a,limit) => {
            let Some((k,code)) = obligation(a,limit) else { return true };
            let why = match code {
                1 => Origin::Width,
                2 => Origin::Index,
                3 => Origin::Overflow,
                4 => Origin::Underflow,
                _ => unreachable!(),
            };
            (k,why)
        }
    };
    register(table,key,reason)
}

#[derive(PartialEq,Debug)]
pub(crate) enum Full { Nodes, Bounds }

impl NodeIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(table).valid(), ssa_indexed(old(self),old(nodes)@), body <= old(nodes).len(),
            base + old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
            match width { Some(bits) => bits <= 4096, None => true },
        ensures final(table).valid(), ssa_indexed(final(self),final(nodes)@), base + final(nodes).len() <= 4096,
            final(cache).aligned(final(nodes)@.take(body as int)),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            match r {
                Err(Full::Nodes) => *final(table) == *old(table) && final(nodes)@ == old(nodes)@
                    && base + old(nodes).len() == 4096,
                Err(Full::Bounds) => *final(table) == *old(table) && old(table).reasons.len() >= 4096,
                Ok(a) => {
                    &&& final(nodes)@ == old(nodes)@ ||
                        (final(nodes)@ == old(nodes)@.push(node) && a == Atom::Temp(old(nodes).len()))
                    &&& local_recorded(old(table),final(table),Local::Width(width_key(a,width)),true)
                        || (final(nodes)@ == old(nodes)@ && *final(table) == *old(table)
                            && (retry || body == old(nodes).len()))
                    &&& forall|i:int| 0 <= i < old(nodes).len() && !retry &&
                        (old(nodes)@[i] == node || old(nodes)@[i] == node.exchanged()) ==>
                        a == Atom::Temp(i as usize) &&
                        local_recorded(old(table),final(table),Local::Width(width_key(a,width)),true)
                },
            },
    ))]
    pub(crate) fn bind_checked(&mut self, nodes: &mut Vec<Node>, node: Node,
        base: usize, body: usize, cache: &mut WordCache, views: &Projections, retry: bool,
        width: Option<u16>, table: &mut Checks) -> Result<Atom,Full>
    {
        let Some((a,k)) = self.bind_ssa(nodes,node,base,body,cache,views,retry,width)
            else { return Err(Full::Nodes) };
        if !apply_local(table,Local::Width(k)) { return Err(Full::Bounds); }
        Ok(a)
    }
}

// The host supplies a second view only from a complete pair returned by reuse.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if view == Some(left) { left } else { right }),
        forall|read: spec_fn(Atom) -> u64|
            (view.is_some() ==> read(view.unwrap()) == read(right)) ==>
                #[trigger] read(r) == read(right),
))]
pub fn bind_view(left: Atom, right: Atom, view: Option<Atom>) -> Atom {
    if let Some(other) = view {
        if same_bound((left, right), (other, right)) { return other; }
    }
    right
}

// Shortest prefix after retaining a check. Both sides may be temporary.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn retained(a: Atom, body: usize) -> bool {
        match a { Atom::Temp(i) => i < body, _ => true }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 4097, r == depth_needed(a),
        forall|limit:usize| limit <= 4096 ==> (r <= limit) == #[trigger] retained(a,limit),
))]
fn needed(a: Atom) -> usize {
    let (tag, i) = key(a);
    generated_decl::omega_needed([tag,i]).1[0] as usize
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Origin { Width, Index, Overflow, Underflow, Call }

impl Origin {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == match self {
            Origin::Width => "bit width",
            Origin::Index => "register index",
            Origin::Overflow => "multiword overflow",
            Origin::Underflow => "multiword underflow",
            Origin::Call => "call precondition",
        },
    ))]
    pub fn text(self) -> &'static str {
        match self {
            Origin::Width => "bit width",
            Origin::Index => "register index",
            Origin::Overflow => "multiword overflow",
            Origin::Underflow => "multiword underflow",
            Origin::Call => "call precondition",
        }
    }
}

pub type Check = (Edge, Origin);

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
pub(crate) struct Checks {
    reasons: Vec<Check>,
    order: Vec<u16>,
    pub prefix: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn depth_needed(a: Atom) -> int {
        match a { Atom::Temp(i) => if i < 4096 { i + 1 } else { 4097 }, _ => 0 }
    }

    pub open spec fn rank(a: Atom) -> int {
        match a {
            Atom::Param(i) => i as int,
            Atom::Const(n) => 18446744073709551616 + n,
            Atom::Temp(i) => 36893488147419103232 + i,
        }
    }

    pub open spec fn edge_before(a: Edge, b: Edge) -> bool {
        rank(a.0) < rank(b.0) || (rank(a.0) == rank(b.0) && rank(a.1) < rank(b.1))
    }

    pub open spec fn covered_checks(rows: Seq<Check>, n: usize) -> bool {
        forall|i:int| 0 <= i < rows.len() ==> retained(#[trigger] rows[i].0.0,n) && retained(rows[i].0.1,n)
    }

    impl Checks {
        pub closed spec fn rows(&self) -> Seq<Check> {
            Seq::new(self.order.len() as nat, |i:int| self.reasons@[self.order@[i] as int])
        }

        pub closed spec fn valid(&self) -> bool {
            &&& self.reasons.len() <= 4096
            &&& self.order.len() == self.reasons.len()
            &&& forall|i:int| 0 <= i < self.order.len() ==>
                #[trigger] self.order@[i] < self.reasons.len()
            &&& forall|i:int,j:int| 0 <= i < j < self.reasons.len() ==>
                edge_before(#[trigger] self.rows()[i].0, #[trigger] self.rows()[j].0)
            &&& forall|n:usize| n <= 4096 ==>
                (self.prefix <= n) == #[trigger] covered_checks(self.rows(),n)
        }

        closed spec fn contains(&self, k: Edge) -> bool {
            exists|i:int| 0 <= i < self.reasons.len() && #[trigger] self.rows()[i].0 == k
        }

        closed spec fn gap(&self, k: Edge, p: int) -> bool {
            &&& 0 <= p <= self.reasons.len()
            &&& forall|i:int| 0 <= i < p ==> edge_before(#[trigger] self.rows()[i].0,k)
            &&& forall|i:int| p <= i < self.reasons.len() ==> edge_before(k,#[trigger] self.rows()[i].0)
        }

        closed spec fn registered(&self, next: &Self, row: Check, ok: bool) -> bool {
            &&& next.valid()
            &&& ok == (self.reasons.len() < 4096 || self.contains(row.0))
            &&& if !ok || self.contains(row.0) { *next == *self }
                else { exists|p:int| self.gap(row.0,p) &&
                    next.rows() == #[trigger] self.rows().insert(p,row) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.reasons.len() == 0, r.prefix == 0,
))]
pub(crate) fn empty_checks() -> Checks {
    Checks { reasons: Vec::new(), order: Vec::new(), prefix: 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <= 2, (r == 0) == (a == b), (r == 1) == edge_before(a,b), (r == 2) == edge_before(b,a),
))]
pub(crate) fn edge_order(a: Edge, b: Edge) -> u64 {
    let (i,x) = key(a.0);
    let (j,y) = key(a.1);
    let (s,u) = key(b.0);
    let (t,v) = key(b.1);
    generated_terminal::omega_edge_order([i,x,j,y,s,u,t,v]).1[0]
}

impl Checks {
    // Only 16-bit indices move during insertion. The parser freezes the rows once.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r@ == self.rows(),
    ))]
    pub(crate) fn ordered(&self) -> Vec<Check> {
        let mut out = Vec::with_capacity(self.order.len());
        while out.len() < self.order.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                self.valid(), out.len() <= self.order.len(),
                verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] == self.reasons@[self.order@[i] as int]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.order.len()-out.len(),));
            let slot = self.order[out.len()] as usize;
            out.push(self.reasons[slot]);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(out@,self.rows())); }
        out
    }

    // Probe the tail first. Checks on successive SSA outputs usually append.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_none() == self.contains(k), r.is_some() ==> self.gap(k,r.unwrap() as int),
    ))]
    fn vacancy(&self, k: Edge) -> Option<usize> {
        let rows = &self.order;
        #[cfg(verus_keep_ghost)]
        let sorted: Ghost<Seq<Check>> = verus_exec_expr!(Ghost(self.rows()));
        let mut lo = 0;
        let mut hi = rows.len();
        while lo < hi {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                self.valid(), lo <= hi, hi <= rows.len(),
                verus_proof_expr!(rows@ == self.order@),
                verus_proof_expr!(sorted@ == self.rows()),
                verus_proof_expr!(forall|i:int| 0 <= i < lo ==> edge_before(#[trigger] sorted@[i].0,k)),
                verus_proof_expr!(forall|i:int| hi <= i < rows.len() ==> edge_before(k,#[trigger] sorted@[i].0)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((hi-lo,));
            let mid = if hi == rows.len() { hi-1 } else { (lo+hi)/2 };
            let index = rows[mid] as usize;
            let cmp = edge_order(k,self.reasons[index].0);
            let [a,b,hit] = generated_terminal::omega_probe([
                lo as u64,mid as u64,hi as u64,cmp,
            ]).1;
            if hit == 1 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.rows()[mid as int].0 == k); }
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i:int| 0 <= i < a implies edge_before(#[trigger] self.rows()[i].0,k) by {
                    if cmp == 2 && i < mid { assert(edge_before(self.rows()[i].0,self.rows()[mid as int].0)); }
                }
                assert forall|i:int| b <= i < rows.len() implies edge_before(k,#[trigger] self.rows()[i].0) by {
                    if cmp == 1 && mid < i { assert(edge_before(self.rows()[mid as int].0,self.rows()[i].0)); }
                }
            }
            lo = a as usize;
            hi = b as usize;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i < rows.len() implies #[trigger] self.rows()[i].0 != k by {}
        }
        Some(lo)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).reasons.len() < 4096, old(self).gap(row.0,p as int),
            prefix == vstd::math::max(old(self).prefix as int,
                vstd::math::max(depth_needed(row.0.0),depth_needed(row.0.1))),
        ensures final(self).valid(), final(self).rows() == old(self).rows().insert(p as int,row),
    ))]
    fn add(&mut self, p: usize, row: Check, prefix: usize) {
        self.order.insert(p,self.reasons.len() as u16);
        self.reasons.push(row);
        self.prefix = prefix;
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = old(self).rows();
            let b = self.rows();
            assert forall|i:int| 0 <= i < self.order.len() implies
                #[trigger] self.order@[i] < self.reasons.len() by {
                if i != p { assert(old(self).order@[if i < p {i} else {i-1}] < a.len()); }
            }
            assert(ext_equal(b,a.insert(p as int,row)));
            assert forall|i:int,j:int| 0 <= i < j < b.len() implies
                edge_before(#[trigger] b[i].0, #[trigger] b[j].0) by {
                if i != p && j != p {
                    assert(edge_before(a[if i < p {i} else {i-1}].0,a[if j < p {j} else {j-1}].0));
                }
            }
            assert forall|n:usize| n <= 4096 implies
                (prefix <= n) == #[trigger] covered_checks(b,n) by {
                assert((prefix <= n) == (old(self).prefix <= n &&
                    retained(row.0.0,n) && retained(row.0.1,n)));
                if prefix <= n {
                    assert(covered_checks(a,n));
                    assert forall|i:int| 0 <= i < b.len() implies
                        retained(#[trigger] b[i].0.0,n) && retained(b[i].0.1,n) by {
                        if i != p { assert(retained(a[if i < p {i} else {i-1}].0.0,n)); }
                    }
                } else if covered_checks(b,n) {
                    assert(retained(b[p as int].0.0,n) && retained(b[p as int].0.1,n));
                    assert forall|i:int| 0 <= i < a.len() implies
                        retained(#[trigger] a[i].0.0,n) && retained(a[i].0.1,n) by {
                        assert(retained(b[if i < p {i} else {i+1}].0.0,n));
                    }
                    assert(covered_checks(a,n));
                    assert(old(self).prefix <= n);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (used < 4096), r.1 == (used <= 4096),
        r.2 == vstd::math::max(prior as int,vstd::math::max(depth_needed(pair.0),depth_needed(pair.1))),
))]
pub(crate) fn registration(used: usize, prior: usize, pair: (Atom,Atom)) -> (bool,bool,usize) {
    let (_, [fresh,duplicate,prefix]) = generated_validation::omega_register([
        used as u64, prior as u64, needed(pair.0) as u64, needed(pair.1) as u64,
    ]);
    (fresh != 0,duplicate != 0,prefix as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(table).valid(),
    ensures final(table).valid(), old(table).registered(final(table),(key,reason),r),
))]
pub(crate) fn register(table: &mut Checks, key: Edge, reason: Origin) -> bool {
    let (fresh, duplicate, prefix) = registration(table.reasons.len(),table.prefix,key);
    let Some(p) = table.vacancy(key) else { return duplicate; };
    if !fresh { return false; }
    table.add(p,(key,reason),prefix);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(table.rows() == old(table).rows().insert(p as int,(key,reason)));
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires body <= size <= 4096,
    ensures r == if !enabled || (size != body && checks > body) { None }
        else if retained(pair.0,body) { Some(pair) }
        else if retained(pair.1,body) { Some((pair.1,pair.0)) }
        else { None },
))]
fn sum_order(enabled: bool, body: usize, size: usize, checks: usize, pair: (Atom,Atom))
    -> Option<(Atom,Atom)>
{
    match generated_decl::omega_regroup([
        enabled as u64, body as u64, size as u64, checks as u64,
        needed(pair.0) as u64, needed(pair.1) as u64,
    ]).1[0] {
        1 => Some(pair),
        2 => Some((pair.1,pair.0)),
        _ => None,
    }
}

impl WordCache {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == if *self is Off || pair.0 == pair.1 { 0u64 }
            else if after { if sum { 2u64 } else { 0u64 } }
            else if body == size { 1u64 } else { 0u64 },
    ))]
    fn equation_step(&self, after: bool, body: usize, size: usize, sum: bool, pair: (Atom,Atom)) -> u64 {
        let same = same_bound(pair, (pair.1, pair.0));
        generated_ssa::omega_equation_step([
            after as u64, body as u64, size as u64, !matches!(self, Self::Off) as u64,
            sum as u64, same as u64,
        ]).1[0]
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires body <= nodes.len() <= 4096, old(self).aligned(nodes@.take(body as int)),
        ensures final(self).aligned(nodes@.take(body as int)),
            (*final(self) is Off) == (*old(self) is Off),
            r == pair || r.0 == r.1,
            forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(nodes@,body as int,read) &&
                (view.is_some() ==> read(view.unwrap()) == read(pair.1)) ==>
                read(pair.0) == read(r.0) && read(pair.1) == read(r.1),
    ))]
    fn normalize(&mut self, nodes: &[Node], body: usize, pair: (Atom,Atom), view: Option<Atom>)
        -> (Atom,Atom)
    {
        let x = pair.0;
        let y = bind_view(x,pair.1,view);
        if self.equation_step(false, body, nodes.len(), false, (x,y)) == 1 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(nodes@.take(body as int),nodes@)); }
            self.prepare(nodes);
            if let WordCache::Ready(w) = self {
                let result = word_equation(x,y,&w.roots);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read: spec_fn(Atom) -> u64| #[trigger] reads_body(nodes@,body as int,read) &&
                        (view.is_some() ==> read(view.unwrap()) == read(pair.1)) implies
                        read(pair.0) == read(result.0) && read(pair.1) == read(result.1) by {
                        assert(w.reflects(read));
                    }
                }
                return result;
            }
        }
        (x,y)
    }
}

impl NodeIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).entries().len() == old(nodes).len(),
            body <= old(nodes).len() <= 4096, old(cache).aligned(old(nodes)@.take(body as int)),
        ensures final(self).valid(), final(self).entries().len() == final(nodes).len(),
            final(self).entries() == old(self).entries().take(final(nodes).len() as int),
            final(nodes)@ == old(nodes)@.take(final(nodes).len() as int),
            final(nodes)@.take(body as int) == old(nodes)@.take(body as int),
            final(cache).aligned(final(nodes)@.take(body as int)),
            r == pair || r.0 == r.1,
            r != pair ==> (
                (forall|read:spec_fn(Atom) -> u64| #[trigger] reads_body(old(nodes)@,body as int,read) &&
                    (views.other(pair.1).is_some() ==> read(views.other(pair.1).unwrap()) == read(pair.1)) ==>
                    read(pair.0) == read(r.0) && read(pair.1) == read(r.1))
                || (sum && !(*old(cache) is Off) && retained(r.0,body)
                    && (r.0 == pair.0 || r.0 == pair.1)
                    && forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(old(nodes)@,read) ==>
                        read(pair.0) == read(pair.1))
            ),
            final(nodes).len() == old(nodes).len() || {
                &&& sum && !(*old(cache) is Off) && final(nodes).len() == body && checks <= body
                &&& r.0 == r.1 && retained(r.0,body)
                &&& r.0 == pair.0 || r.0 == pair.1
                &&& forall|read: spec_fn(Atom) -> nat| #[trigger] sum_interpretation(old(nodes)@,read) ==>
                    read(pair.0) == read(pair.1) && sum_bounded(old(nodes)@,0,body,r.0,read)
            },
    ))]
    pub(crate) fn equation(&mut self, nodes: &mut Vec<Node>, body: usize, cache: &mut WordCache,
        views: &Projections, checks: usize, pair: (Atom,Atom), sum: bool) -> (Atom,Atom)
    {
        let eq = cache.normalize(nodes,body,pair,views.get(pair.1));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(nodes@.take(nodes.len() as int),nodes@));
            assert(ext_equal(self.entries().take(nodes.len() as int),self.entries()));
        }
        let enabled = cache.equation_step(true, body, nodes.len(), sum, eq) == 2;
        let Some((checked,written)) = sum_order(enabled,body,nodes.len(),checks,eq) else { return eq };
        if !same_sum(nodes,body,checked,written) { return eq; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> nat| #[trigger] sum_interpretation(nodes@,read) implies
                read(pair.0) == read(pair.1) && sum_bounded(nodes@,0,body,checked,read) by {
                assert(read(checked) == read(written));
            }
        }
        self.rewind(body);
        nodes.truncate(body);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(nodes@.take(body as int),nodes@)); }
        (checked,checked)
    }
}

#[derive(Clone, Copy)]
pub struct Term {
    pub base: Atom,
    pub add: u64,
    pub range: Interval,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn left_over(prefix: Seq<Node>, node: Node) -> Option<Atom> {
        match node {
            Node::Binary(Op::Sub, Atom::Temp(i), y) if i < prefix.len() =>
                match prefix[i as int] {
                    Node::Binary(Op::Add, a, b) =>
                        if y == b { Some(a) } else if y == a { Some(b) } else { None },
                    _ => None,
                },
            _ => None,
        }
    }
}

// A checked exact sum still has both of its original operands. Limb
// outputs can wrap and therefore cannot supply this equality.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == left_over(prefix@,node),
        r.is_some() ==> match node {
            Node::Binary(Op::Sub, Atom::Temp(i), y) => i < prefix.len()
                && forall|read: spec_fn(Atom) -> u64|
                    read(Atom::Temp(i)) == word_value(prefix@[i as int], read) ==>
                        read(Atom::Temp(i)) >= read(y) && word_value(node, read) == #[trigger] read(r.unwrap()),
            _ => false,
        },
))]
pub fn remainder(prefix: &[Node], node: Node) -> Option<Atom> {
    let (op, sum, y, _, _) = node.ordered();
    let (src, idx) = key(sum);
    if generated_validation::omega_sum_index([op, src, idx, prefix.len() as u64]).1[0] == 0 {
        return None;
    }
    let i = idx as usize;
    let (tag, a, b, _, _) = prefix[i].ordered();
    let (x, z, d) = (key(a), key(b), key(y));
    let slot = generated_word::omega_remainder([tag, x.0, x.1, z.0, z.1, d.0, d.1]).1[0];
    [None, Some(a), Some(b)][slot as usize]
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (at > 0 && !seen),
))]
pub(crate) fn chain_edge(at: usize, seen: bool) -> bool {
    generated_ssa::omega_chain_edge([at as u64, seen as u64]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    impl BackendFunction<'_> {
        pub closed spec fn base_ranges(&self) -> Seq<Interval> {
            passes(self.pre@,seq![],Seq::new(self.inputs as nat, |i:int| Interval { lo:0, hi:u64::MAX }),self.inputs as int)
        }

        pub closed spec fn ranges_ok(&self, ranges: &Option<Vec<Interval>>) -> bool {
            ranges.is_some() ==> ranges.unwrap()@ == self.base_ranges()
        }

        pub closed spec fn proof_item(&self, kind: u64, i: int) -> Option<Edge> {
            if kind == 1 {
                let node = self.nodes@[i];
                let rs = self.base_ranges();
                match (left_over(self.nodes@.take(i),node),node) {
                    (Some(other),Node::Binary(Op::Sub,sum,paid)) if sum != paid &&
                        endpoint(paid,rs).hi > endpoint(other,rs).lo + endpoint(paid,rs).lo =>
                            Some((other,paid)),
                    _ => None,
                }
            } else {
                let src = if kind == 2 {
                    OrderSource::Node(i as usize,self.nodes@[i])
                } else {
                    let (pair,why) = self.checks@[i];
                    OrderSource::Check(pair,why == Origin::Call)
                };
                order_goal(src,self.inputs,self.predicate_len,self.fallback.len()>0,self.countdown.is_some())
            }
        }

        pub closed spec fn proof_prefix(&self, kind: u64, n: int, seed: Seq<Edge>) -> Seq<Edge>
            decreases n
        {
            if n <= 0 { seed } else {
                let prev = self.proof_prefix(kind,n-1,seed);
                match self.proof_item(kind,n-1) {
                    Some(e) => prev.push(e),
                    None => prev,
                }
            }
        }
    }
}

impl BackendFunction<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires kind == 0 && end == 0 || (kind == 1 || kind == 2) && end == self.nodes.len()
            || kind == 3 && end == self.checks.len(),
        ensures final(out)@ == self.proof_prefix(kind,end as int,old(out)@),
    ))]
    fn proof_pass(&self, kind: u64, end: usize, out: &mut Vec<Edge>) {
        let mut ranges: Option<Vec<Interval>> = None;
        let mut i = 0usize;
        while i < end {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= end,
                verus_proof_expr!(kind == 0 && end == 0 || (kind == 1 || kind == 2) && end == self.nodes.len()
                    || kind == 3 && end == self.checks.len()),
                verus_proof_expr!(self.ranges_ok(&ranges)),
                verus_proof_expr!(out@ == self.proof_prefix(kind,i as int,old(out)@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(end-i);
            let (_,idx,_,next) = node_step(0,i,end,0).unwrap();
            let item = if kind == 1 {
                let node = self.nodes[idx];
                let (prefix,_) = self.nodes.split_at(idx);
                if let Some(other) = remainder(prefix,node) {
                    if ranges.is_none() {
                        ranges = Some(premise_ranges(self.inputs,self.pre));
                    }
                    match debit_input(node,other,ranges.as_ref().unwrap()) {
                        Some(paid) => Some((other,paid)),
                        None => None,
                    }
                } else { None }
            } else {
                let src = if kind == 2 {
                    OrderSource::Node(idx,self.nodes[idx])
                } else {
                    let (pair,why) = self.checks[idx];
                    OrderSource::Check(pair,matches!(why,Origin::Call))
                };
                order_pair(src,self.inputs,self.predicate_len,!self.fallback.is_empty(),self.countdown.is_some())
            };
            #[cfg(verus_keep_ghost)]
            proof! { assert(item == self.proof_item(kind,i as int)); }
            if let Some(pair) = item { out.push(pair); }
            i = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r@ == if debit {
            self.proof_prefix(1,self.nodes.len() as int,seq![])
        } else {
            self.proof_prefix(3,self.checks.len() as int,self.proof_prefix(2,self.nodes.len() as int,seq![]))
        },
    ))]
    pub(crate) fn proof_targets(&self, debit: bool) -> Vec<Edge> {
        let [first,n,second,m] = generated_ssa::omega_proof_passes([
            debit as u64,self.nodes.len() as u64,self.checks.len() as u64,
        ]).1;
        let mut out = Vec::new();
        self.proof_pass(first,n as usize,&mut out);
        self.proof_pass(second,m as usize,&mut out);
        out
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> {
            let path = r.unwrap()@;
            &&& path.len() >= 2 && path[0] == low && path.last() == high
            &&& path_steps(path,self.pre@,if self.fallback.len()>0 && self.countdown.is_none()
                && self.predicate_len <= self.nodes.len() { self.guard@ } else { seq![] })
        },
    ))]
    pub(crate) fn order_path(&self, low: Atom, high: Atom) -> Option<Vec<Atom>> {
        let (_,count) = input_scope(self.nodes.len(),self.predicate_len,
            !self.fallback.is_empty(),self.countdown.is_some(),self.guard.len());
        let (active,_) = self.guard.split_at(count);
        #[cfg(verus_keep_ghost)]
        proof! {
            if count == self.guard.len() { assert(ext_equal(active@,self.guard@)); }
            if count == 0 { assert(ext_equal(active@,seq![])); }
        }
        order_path(low,high,self.inputs,self.countdown.is_some(),self.pre,active)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (at+1 >= path.len()),
        r.is_some() ==> r.unwrap().0 == (path@[0],path@[at as int],path@[at+1]) && r.unwrap().1 == at+1,
))]
pub(crate) fn chain_span(path: &[Atom], at: usize) -> Option<((Atom,Atom,Atom),usize)> {
    if at >= path.len() || at+1 == path.len() { return None; }
    let [start,mid,end] = generated_ssa::omega_chain_span([at as u64]).1;
    Some(((path[start as usize],path[mid as usize],path[end as usize]),end as usize))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.borrow == [row[0],row[1],row[2]], r.inputs == [row[3],row[4],row[5]],
))]
pub(crate) fn order_bit(row: ProofPins) -> OrderBit {
    let [ab,bc,ac,x,y,z] = row;
    OrderBit { borrow: [ab,bc,ac], inputs: [x,y,z] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == [row[0],row[1],row[3],row[4],row[5]],
))]
pub(crate) fn debit_bit(row: ProofPins) -> [u16;5] {
    let [carry,borrow,_,a,b,incoming] = row;
    [carry,borrow,a,b,incoming]
}

// Only called for a matched exact subtraction. Unguarded ranges can
// already justify it, even if the lower bound would exceed one word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires matches!(node, Node::Binary(Op::Sub, _, _)),
    ensures match node {
        Node::Binary(Op::Sub, sum, paid) =>
            r == if sum != paid && endpoint(paid, rs@).hi > endpoint(other, rs@).lo + endpoint(paid, rs@).lo {
                Some(paid)
            } else { None },
        _ => false,
    },
))]
pub(crate) fn debit_input(node: Node, other: Atom, rs: &[Interval]) -> Option<Atom> {
    let (_, sum, paid, _, _) = node.ordered();
    let a = input_range(other, rs);
    let b = input_range(paid, rs);
    if covered((paid, b.hi), (sum, a.lo.saturating_add(b.lo)), false, false, 0) {
        None
    } else {
        Some(paid)
    }
}


// The caller supplies the defining node only for a checked earlier temporary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.range == range,
        (r.base, r.add) == term_origin(atom,source),
))]
pub fn term(atom: Atom, range: Interval, source: Option<Node>) -> Term {
    let (base, add) = if let Some(node) = source {
        let (tag, a, b, _, _) = node.ordered();
        let (x, y) = (key(a), key(b));
        let slot = generated_word::omega_offset_source([tag, x.0, y.0]).1[0] as usize;
        [(atom, 0), (a, y.1), (b, x.1)][slot]
    } else { (atom, 0) };
    Term { base, add, range }
}

// Apply the offset difference and strict step before clamping either end.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures {
        let n = bound + to - from - strict as int;
        r == if n < 0 { 0int } else if n > u64::MAX { u64::MAX as int } else { n }
    },
))]
fn translate(bound: u64, from: u64, to: u64, strict: bool) -> u64 {
    let wide = bound as u128 + to as u128;
    wide.saturating_sub(from as u128 + strict as u128).min(u64::MAX as u128) as u64
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == (if yes.0 == left && inclusive < yes.1 { inclusive } else { yes.1 }),
        r.1 == (if no.0 == right && strict < no.1 { strict } else { no.1 }),
))]
fn select_caps(
    left: Atom, right: Atom, yes: (Atom, u64), no: (Atom, u64), inclusive: u64, strict: u64,
) -> (u64, u64) {
    let (a, b, y, n) = (key(left), key(right), key(yes.0), key(no.0));
    let (_, [on, off]) = generated_wiring::omega_select_caps([
        a.0, a.1, b.0, b.1, y.0, y.1, n.0, n.1, yes.1, no.1, inclusive, strict,
    ]);
    (on, off)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn value(t: Term, read: spec_fn(Atom) -> u64) -> int {
        read(t.base) + t.add
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|read: spec_fn(Atom) -> u64|
        left.range.lo <= #[trigger] value(left, read) <= left.range.hi &&
        right.range.lo <= value(right, read) <= right.range.hi &&
        yes.range.lo <= value(yes, read) <= yes.range.hi &&
        no.range.lo <= value(no, read) <= no.range.hi ==>
        r.lo <= (if value(left, read) <= value(right, read) {
            value(yes, read)
        } else { value(no, read) }) <= r.hi,
))]
pub fn select_interval(left: Term, right: Term, yes: Term, no: Term) -> Interval {
    let (on_hi, off_hi) = select_caps(
        left.base, right.base, (yes.base, yes.range.hi), (no.base, no.range.hi),
        translate(right.range.hi, left.add, yes.add, false),
        translate(left.range.hi, right.add, no.add, true),
    );
    // MAX - y <= MAX - x reverses the offsets as well as the comparison.
    let (on, off) = select_caps(
        right.base, left.base, (yes.base, u64::MAX - yes.range.lo), (no.base, u64::MAX - no.range.lo),
        translate(u64::MAX - left.range.lo, yes.add, right.add, false),
        translate(u64::MAX - right.range.lo, no.add, left.add, true),
    );
    let (a, b) = (key(left.base), key(right.base));
    let order = generated_word::omega_select_order([
        a.0, a.1, b.0, b.1, left.add, right.add, left.range.lo, left.range.hi,
        right.range.lo, right.range.hi,
    ]).1[0];
    let (_, [lo, hi]) = generated_word::omega_select_join([
        order, u64::MAX - on, on_hi, u64::MAX - off, off_hi,
    ]);
    Interval { lo, hi }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn choice_input(idx: &NodeIndex, views: &Projections, read: spec_fn(Atom) -> u64) -> bool {
        views.sound(read) && selection_rows(idx.entries(),read)
            && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
    }

    impl Pair<'_> {
        pub closed spec fn picked(&self, out: &Pair, read: spec_fn(Atom) -> u64,
            equal: bool, i: int) -> u64 {
            let a = unsigned(*self.left,read,self.count as int);
            let b = unsigned(*self.right,read,self.count as int);
            if (if equal { a == b } else { a <= b }) { read(word_at(*out.left,i)) }
            else { read(word_at(*out.right,i)) }
        }

        pub closed spec fn chain_prefix(&self, idx: &NodeIndex, views: &Projections,
            equal: bool, on: Atom, off: Atom, done: usize, pending: bool, prior: Atom) -> bool {
            forall|read:spec_fn(Atom) -> u64| views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==> read(prior) ==
                    chosen(*self.left,*self.right,read,equal,done as int,pending,on,off)
        }

        pub closed spec fn projected_prefix(&self, idx: &NodeIndex, before: &Projections,
            views: &Projections, equal: bool, out: &Pair, flag: Option<Atom>, lanes: Seq<Atom>) -> bool {
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,before,read) ==>
                views.sound(read) && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                && forall|i:int| 0 <= i < lanes.len() ==>
                    read(#[trigger] lanes[i]) == self.picked(out,read,equal,i)
        }
    }

    // Interpret the completed words by their highest differing position.
    pub open spec fn prefix_choice(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, n: int) -> bool
        decreases n,
    {
        if n <= 0 { true }
        else {
            let a = read(word_at(left, n-1));
            let b = read(word_at(right, n-1));
            if a == b { prefix_choice(left, right, read, equal, n-1) }
            else { !equal && a < b }
        }
    }

    pub open spec fn word_scale(n: int) -> int
        decreases n,
    {
        if n <= 0 { 1 } else { 18446744073709551616 * word_scale(n-1) }
    }

    pub open spec fn unsigned(v: Value, read: spec_fn(Atom) -> u64, n: int) -> int
        decreases n,
    {
        if n <= 0 { 0 }
        else { unsigned(v, read, n-1) + read(word_at(v, n-1)) * word_scale(n-1) }
    }

    proof fn higher_word(lo: int, hi: int, scale: int, a: u64, b: u64)
        requires 0 <= lo < scale, 0 <= hi < scale,
        ensures 0 <= lo + a * scale < 18446744073709551616 * scale,
            (lo + a * scale == hi + b * scale) == (a == b && lo == hi),
            (lo + a * scale <= hi + b * scale) == (if a == b { lo <= hi } else { a < b }),
    {
        assert(0 <= a * scale && (a + 1) * scale <= 18446744073709551616 * scale)
            by(nonlinear_arith) requires 0 < scale, 0 <= a < 18446744073709551616;
        assert((a + 1) * scale == a * scale + scale) by(nonlinear_arith);
        assert(a < b ==> a * scale + scale <= b * scale) by(nonlinear_arith) requires 0 < scale;
        assert(b < a ==> b * scale + scale <= a * scale) by(nonlinear_arith) requires 0 < scale;
    }

    pub proof fn whole_choice(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, n: int)
        requires 0 <= n <= 64,
        ensures 0 <= unsigned(left, read, n) < word_scale(n),
            0 <= unsigned(right, read, n) < word_scale(n),
            prefix_choice(left, right, read, equal, n) == (if equal {
                unsigned(left, read, n) == unsigned(right, read, n)
            } else { unsigned(left, read, n) <= unsigned(right, read, n) }),
        decreases n,
    {
        if n > 0 {
            whole_choice(left, right, read, equal, n-1);
            let a = read(word_at(left, n-1));
            let b = read(word_at(right, n-1));
            let lo = unsigned(left, read, n-1);
            let hi = unsigned(right, read, n-1);
            higher_word(lo, hi, word_scale(n-1), a, b);
            higher_word(hi, lo, word_scale(n-1), b, a);
        }
    }

    // A pending forward test still needs to reject strict greater.
    pub open spec fn chosen(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, done: int, pending: bool, on: Atom, off: Atom) -> u64
    {
        let take = if pending && read(word_at(left, done)) < read(word_at(right, done)) {
            !equal
        } else { prefix_choice(left, right, read, equal, done) };
        if take { read(on) } else { read(off) }
    }

    pub proof fn projection_equivalent(left: Value, right: Value, read: spec_fn(Atom) -> u64,
        equal: bool, count: int, yes: Atom, no: Atom)
        requires read(Atom::Const(1)) == 1, read(Atom::Const(0)) == 0, 1 <= count <= 64,
        ensures ({
            let flag = chosen(left, right, read, equal, count, false, Atom::Const(1), Atom::Const(0));
            &&& flag <= 1
            &&& (flag == 1) == (if equal {
                unsigned(left, read, count) == unsigned(right, read, count)
            } else { unsigned(left, read, count) <= unsigned(right, read, count) })
            &&& chosen(left, right, read, equal, count, false, yes, no)
                == (if flag == 1 { read(yes) } else { read(no) })
        }),
    {
        whole_choice(left, right, read, equal, count);
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), body_slots(idx),
        ensures r.is_some() ==> local_temp(r.unwrap()),
            forall|read:spec_fn(Atom) -> u64| r.is_some() && views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read) ==> read(r.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off),
    ))]
    fn probe_chain(&self, idx: &NodeIndex, views: &Projections,
        equal: bool, on: Atom, off: Atom) -> Option<Atom>
    {
        let (mut done, mut pending, mut prior) = (0usize, false, on);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()),
                verus_proof_expr!(body_slots(idx)),
                done <= self.count, !pending || done < self.count,
                verus_proof_expr!(done > 0 || pending ==> local_temp(prior)),
                verus_proof_expr!(self.chain_prefix(idx,views,equal,on,off,done,pending,prior)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node)) = self.select_step(equal,done,pending,prior,on,off)
                else { return Some(prior); };
            let Some(t) = views.probe(idx,node) else { return None };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| views.sound(read)
                    && #[trigger] selection_rows(idx.entries(),read) implies read(t) ==
                        chosen(*self.left,*self.right,read,equal,next as int,wait,on,off) by {
                    assert(read(t) == selected_word(node,read));
                }
            }
            done = next;
            pending = wait;
            prior = t;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), body_slots(idx), 1 <= plan <= 2,
        ensures
            r.is_some() ==> local_temp(r.unwrap()),
            forall|read:spec_fn(Atom) -> u64| old(views).sound(read)
                && #[trigger] selection_rows(idx.entries(),read)
                && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
                && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                ==> final(views).sound(read) && (r.is_some() ==> read(r.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off)),
    ))]
    fn probe_output(&self, idx: &NodeIndex, views: &mut Projections, equal: bool, plan: u64,
        flag: Option<Atom>, on: Atom, off: Atom) -> Option<Atom>
    {
        let shared = match flag {
            Some(f) => views.probe(idx,result_node(f,on,off)),
            None => None,
        };
        if generated_ssa::omega_seek([plan,shared.is_some() as u64]).1[0] == 0 { return None; }
        let direct = self.probe_chain(idx,views,equal,on,off);
        let (output, pair) = reuse(plan,shared,direct);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|read:spec_fn(Atom) -> u64| views.sound(read)
                && #[trigger] selection_rows(idx.entries(),read)
                && read(Atom::Const(1)) == 1 && read(Atom::Const(0)) == 0
                && (flag.is_some() ==> read(flag.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,Atom::Const(1),Atom::Const(0)))
                && shared.is_some() implies read(shared.unwrap()) ==
                    chosen(*self.left,*self.right,read,equal,self.count as int,false,on,off) by {
                projection_equivalent(*self.left,*self.right,read,equal,self.count as int,on,off);
            }
        }
        if let Some((Atom::Temp(i),Atom::Temp(j))) = pair { views.remember(i,j); }
        output
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), body_slots(idx), mode <= 4,
        ensures
            r.0.is_some() || r.1 ==> body == used && (mode == 2 || mode == 3) && out.bits <= 64,
            r.1 ==> !out.left.reg,
            r.0.is_some() ==> r.0.unwrap().len() == out.count,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read)
                ==> final(views).sound(read)
                    && (r.0.is_some() ==> self.choices(out,equal,read,r.0.unwrap()@)),
    ))]
    pub(crate) fn selection(&self, out: &Pair, equal: bool, mode: u64, body: usize,
        used: usize, idx: &NodeIndex, views: &mut Projections) -> (Option<Vec<Atom>>,bool)
    {
        let ty = Type { reg: out.left.reg, bits: out.bits, slots: out.count };
        let plan = project(mode,ty,body,used);
        if plan == 0 { return (None,false); }
        let cached = self.projected(idx,views,equal,out,plan);
        let retry = generated_ssa::omega_retry([plan,(!views.is_empty()) as u64]).1[0] == 1;
        (cached,retry)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), body_slots(idx), 1 <= plan <= 2,
        ensures r.is_some() ==> r.unwrap().len() == out.count,
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read) ==>
                final(views).sound(read) && (r.is_some() ==> forall|i:int| 0 <= i < out.count ==>
                    read(#[trigger] r.unwrap()@[i]) == self.picked(out,read,equal,i)),
    ))]
    pub(crate) fn projected(&self, idx: &NodeIndex, views: &mut Projections,
        equal: bool, out: &Pair, plan: u64) -> Option<Vec<Atom>>
    {
        let flag = self.probe_chain(idx,views,equal,Atom::Const(1),Atom::Const(0));
        let mut lanes = Vec::new();
        let mut ok = true;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid()), verus_proof_expr!(out.valid()),
                verus_proof_expr!(body_slots(idx)), plan >= 1, plan <= 2,
                lanes.len() <= out.count,
                verus_proof_expr!(self.projected_prefix(idx,&old(views).snapshot(),views,equal,out,flag,lanes@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((out.count - lanes.len(), ok as usize));
            let (_, [action,i]) = generated_ssa::omega_walk([
                plan,out.count as u64,lanes.len() as u64,flag.is_some() as u64,ok as u64,
            ]);
            if action == 0 { return None; }
            if action == 1 { return Some(lanes); }
            let (a,b) = out.at(i as usize);
            let shared = if action == 2 { flag } else { None };
            let Some(word) = self.probe_output(idx,views,equal,plan,shared,a,b) else {
                ok = false;
                continue;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_input(idx,old(views),read) implies
                    read(word) == self.picked(out,read,equal,i as int) by {
                    projection_equivalent(*self.left,*self.right,read,equal,self.count as int,a,b);
                }
            }
            // A miss on the first lane needs no output allocation.
            if lanes.is_empty() { lanes = Vec::with_capacity(out.count); }
            lanes.push(word);
        }
    }

    // Every emitted node advances a word or consumes its reverse test.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), done <= self.count, pending ==> done < self.count,
        ensures r.is_none() == (done == self.count),
            r.is_some() ==> {
                let (next, wait, node) = r.unwrap();
                let a = word_at(*self.left, done as int);
                let b = word_at(*self.right, done as int);
                &&& next <= self.count
                &&& wait ==> next < self.count
                &&& 2 * next + (wait as int) > 2 * done + (pending as int)
                &&& wait == (!pending && (equal || done != 0))
                &&& next == (if wait { done as int } else { done + 1 })
                &&& node == (if wait {
                    Node::Select { left: b, right: a, yes: prior, no: if equal { off } else { on } }
                } else { Node::Select { left: a, right: b, yes: prior, no: off } })
                &&& forall|read: spec_fn(Atom) -> u64|
                    read(prior) == chosen(*self.left, *self.right, read, equal, done as int, pending, on, off)
                    ==> #[trigger] selected_word(node, read)
                        == chosen(*self.left, *self.right, read, equal, next as int, wait, on, off)
            },
    ))]
    pub(crate) fn select_step(&self, equal: bool, done: usize, pending: bool,
        prior: Atom, on: Atom, off: Atom) -> Option<(usize, bool, Node)>
    {
        let pos = match operand_step(self.count, done, false) {
            Some(i) => i,
            None => return None,
        };
        let (a, b) = self.at(pos);
        let (_, [next, wait, x, y, t, f]) = generated_expr::omega_order_plan([
            equal as u64, pos as u64, pending as u64,
        ]);
        let source = [a, b, prior, on, off];
        let node = Node::Select {
            left: source[x as usize], right: source[y as usize],
            yes: source[t as usize], no: source[f as usize],
        };
        Some((next as usize, wait == 1, node))
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if lookup {
        Node::Select { left: index, right: Atom::Const(pos), yes: lane, no: next }
    } else {
        Node::Select { left: Atom::Const(1), right: predicate, yes, no }
    }),
))]
fn select_word(
    lookup: bool, index: Atom, pos: u64, lane: Atom, next: Atom, predicate: Atom, yes: Atom, no: Atom,
) -> Node {
    let (_, [x, y, t, f]) = generated_wiring::omega_select_word([lookup as u64]);
    let source = [index, Atom::Const(pos), lane, next,
                  Atom::Const(1), predicate, yes, no];
    Node::Select { left: source[x as usize], right: source[y as usize],
                   yes: source[t as usize], no: source[f as usize] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Node::Select { left: index, right: Atom::Const(pos), yes: lane, no: next }),
))]
pub fn lookup_node(index: Atom, pos: u64, lane: Atom, next: Atom) -> Node {
    let pad = Atom::Const(0);
    select_word(true, index, pos, lane, next, pad, pad, pad)
}

#[derive(Clone, Copy)]
pub enum Table<'a> {
    Register(&'a [Atom], u16),
    Text(&'a [u8]),
}

#[derive(Debug, PartialEq)]
pub(crate) enum TableError {
    Literal,
    Host(String),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Table<'_> {
        pub open spec fn register(self) -> bool { matches!(self, Table::Register(..)) }

        pub open spec fn elements(self) -> Seq<Atom> {
            match self {
                Table::Register(a, _) => a@,
                Table::Text(s) => Seq::new(s.len() as nat, |i:int| Atom::Const(s[i] as u64)),
            }
        }

        pub open spec fn valid(self) -> bool {
            match self {
                Table::Register(a, bits) => 1 <= a.len() <= 64 && bits <= 64,
                Table::Text(s) => s.len() <= 128,
            }
        }

        pub open spec fn tests(self) -> int {
            self.elements().len() - (self.register() as int)
        }

        pub open spec fn base(self) -> Atom {
            if self.register() { self.elements().last() } else { Atom::Const(0) }
        }

        pub open spec fn output(self, t: Seq<(Node, Option<u16>, Atom)>, done: int) -> Atom {
            if done == 0 { self.base() } else { t[done-1].2 }
        }

        pub open spec fn prefix(self, axis: Atom, width: u16,
            t: Seq<(Node, Option<u16>, Atom)>, limits: Seq<(int, Atom, WordLimit)>) -> bool {
            &&& t.len() <= self.tests()
            &&& forall|i:int| 0 <= i < t.len() ==> {
                let pos = self.tests() - i - 1;
                &&& #[trigger] t[i].0 == (Node::Select {
                    left: axis, right: Atom::Const(pos as u64),
                    yes: self.elements()[pos], no: self.output(t,i) })
                &&& t[i].1.is_none()
            }
            &&& if self.register() {
                &&& limits.len() == t.len() + 1
                &&& limits[0] == (0int, axis, WordLimit::Index(self.tests() as u64))
                &&& forall|i:int| 0 <= i < t.len() ==>
                    #[trigger] limits[i+1] == (i+1, t[i].2, WordLimit::Bits(width))
            } else { limits.len() == 0 && width == 64 }
        }

        // The next test prepends one position. A text miss keeps zero.
        pub proof fn projection(self, axis: Atom, width: u16,
            t: Seq<(Node, Option<u16>, Atom)>, limits: Seq<(int, Atom, WordLimit)>,
            read: spec_fn(Atom) -> u64, done: int)
            requires self.valid(), self.prefix(axis,width,t,limits), 0 <= done <= t.len(),
                self.tests() - done <= read(axis),
                self.register() ==> read(axis) < self.elements().len(),
                forall|n:u64| #[trigger] read(Atom::Const(n)) == n,
                forall|i:int| 0 <= i < t.len() ==>
                    read(#[trigger] t[i].2) == selected_word(t[i].0, read),
            ensures read(self.output(t,done)) == if read(axis) < self.elements().len() {
                read(self.elements()[read(axis) as int])
            } else { 0u64 },
            decreases done,
        {
            let pos = self.tests() - done;
            if done > 0 {
                let node = t[done-1].0;
                assert(node == (Node::Select { left: axis, right: Atom::Const(pos as u64),
                    yes: self.elements()[pos], no: self.output(t,done-1) }));
                assert(read(t[done-1].2) == selected_word(node,read));
                if read(axis) > pos { self.projection(axis,width,t,limits,read,done-1); }
            }
        }
    }
}

impl Table<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), pos < self.elements().len(),
        ensures r == self.elements()[pos as int],
    ))]
    fn at(self, pos: usize) -> Atom {
        match self {
            Self::Register(lanes, _) => lanes[pos],
            Self::Text(s) => Atom::Const(s[pos] as u64),
        }
    }

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), fallback <= 4096,
        ensures r.0 == self.tests(), r.1 == self.register(), r.2 <= 64,
            r.2 == match self {
                Table::Register(_, bits) => if bits == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { bits },
                Table::Text(_) => 64u16,
            },
    ))]
    fn plan(self, fallback: u16) -> (usize, bool, u16) {
        let (reg, n, width) = match self {
            Self::Register(a, bits) => (1u64, a.len(), bits),
            Self::Text(s) => (0, s.len(), 0),
        };
        let (_, [count, check, bits]) = generated_operand::omega_lookup([reg, n as u64, width as u64, fallback as u64]);
        (count as usize, check == 1, bits as u16)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), fallback <= 4096, old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures match r {
            Err(TableError::Host(e)) => final(host).failure() == Some(e),
            Err(TableError::Literal) => self.register() && final(host).bindings().len() == 0,
            Ok((word,bits)) => {
                let t = final(host).bindings();
                &&& final(host).failure().is_none()
                &&& self.prefix(axis,bits,t,final(host).limits())
                &&& t.len() == self.tests() && word == self.output(t,t.len() as int)
                &&& bits == match self {
                    Table::Register(_, source) => if source == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { source },
                    Table::Text(_) => 64u16,
                }
            }
        },
    ))]
    pub(crate) fn read<H: WordHost>(self, axis: Atom, fallback: u16, host: &mut H)
        -> Result<(Atom,u16), TableError>
    {
        let (count, check, bits) = self.plan(fallback);
        let mut word = if check {
            if let Err(e) = host.check(axis, WordLimit::Index(count as u64)) {
                return Err(TableError::Host(e));
            }
            if let Self::Register(lanes, source) = self {
                if !literals_fit(source, bits, lanes) { return Err(TableError::Literal); }
            }
            self.at(count)
        } else {
            Atom::Const(0)
        };
        let mut done = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && bits <= 64 && count == self.tests()
                    && check == self.register() && done <= count),
                verus_proof_expr!(bits == match self {
                    Table::Register(_, source) => if source == 0 { if fallback <= 64 { fallback } else { 64u16 } } else { source },
                    Table::Text(_) => 64u16,
                }),
                verus_proof_expr!(host.failure().is_none() && host.bindings().len() == done
                    && self.prefix(axis,bits,host.bindings(),host.limits())
                    && word == self.output(host.bindings(),done as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(count - done + 1),));
            let Some(pos) = operand_step(count, done, true) else { return Ok((word, bits)); };
            let node = lookup_node(axis, pos as u64, self.at(pos), word);
            word = match host.bind(node, None) {
                Ok(a) => a,
                Err(e) => return Err(TableError::Host(e)),
            };
            if check {
                if let Err(e) = host.check(word, WordLimit::Bits(bits)) {
                    return Err(TableError::Host(e));
                }
            }
            done += 1;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn selected_word(node: Node, read: spec_fn(Atom) -> u64) -> u64 {
        match node {
            Node::Select { left, right, yes, no } =>
                if read(left) <= read(right) { read(yes) } else { read(no) },
            _ => 0,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Node::Select { left: Atom::Const(1), right: predicate, yes, no }),
        forall|read: spec_fn(Atom) -> u64| read(Atom::Const(1)) == 1 && read(predicate) <= 1 ==>
            #[trigger] selected_word(r, read) == (if read(predicate) == 1 { read(yes) } else { read(no) }),
))]
pub fn result_node(predicate: Atom, yes: Atom, no: Atom) -> Node {
    let pad = Atom::Const(0);
    select_word(false, pad, 0, pad, pad, predicate, yes, no)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn actual(a: Atom, args: Seq<Atom>, temps: Seq<Atom>) -> Option<Atom> {
        match a {
            Atom::Param(i) => if i < args.len() { Some(args[i as int]) } else { None },
            Atom::Temp(i) => if i < temps.len() { Some(temps[i as int]) } else { None },
            Atom::Const(_) => Some(a),
        }
    }

    pub open spec fn applied(node: Node, args: Seq<Atom>, temps: Seq<Atom>) -> Option<Node> {
        match node {
            Node::Binary(op, a, b) => {
                let x = actual(a, args, temps);
                let y = actual(b, args, temps);
                if x.is_some() && y.is_some() { Some(Node::Binary(op, x.unwrap(), y.unwrap())) } else { None }
            },
            Node::Limb { op, x, y, carry, high } => {
                let a = actual(x, args, temps);
                let b = actual(y, args, temps);
                let c = actual(carry, args, temps);
                if a.is_some() && b.is_some() && c.is_some() {
                    Some(Node::Limb { op, x: a.unwrap(), y: b.unwrap(), carry: c.unwrap(), high })
                } else { None }
            },
            Node::Select { left, right, yes, no } => {
                let a = actual(left, args, temps);
                let b = actual(right, args, temps);
                let c = actual(yes, args, temps);
                let d = actual(no, args, temps);
                if a.is_some() && b.is_some() && c.is_some() && d.is_some() {
                    Some(Node::Select { left: a.unwrap(), right: b.unwrap(), yes: c.unwrap(), no: d.unwrap() })
                } else { None }
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == applied(node,args@,temps@),
))]
pub fn inline_node(node: Node, args: &[Atom], temps: &[Atom]) -> Option<Node> {
    let (tag, left, right, third, fourth) = node.ordered();
    let used = generated_ssa::omega_parts([tag]).1[4];
    let a = call_source(left,args,temps)?;
    let b = call_source(right,args,temps)?;
    let c = if used >= 3 { call_source(third,args,temps)? } else { third };
    let d = if used >= 4 { call_source(fourth,args,temps)? } else { fourth };
    Some(decode_node(tag,a,b,c,d))
}

// The trace records requests before the caller deduplicates them.
// Its indexes are relative to this call, including nested calls.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait CallTrace {
        spec fn sent(&self) -> Seq<Node>;
        spec fn returned(&self) -> Seq<Atom>;
        spec fn submitted(&self) -> Seq<CallBound>;
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait CallTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> CallTrace for T {}

#[derive(Debug)]
pub(crate) enum InlineError {
    Invalid,
    Host(String),
}

// No callback controls the schedule or picks an operand.
pub(crate) trait CallHost: CallTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).sent() == old(self).sent().push(node)
            && final(self).returned() == old(self).returned().push(r.unwrap())
            && final(self).submitted() == old(self).submitted(),
    ))]
    fn intern(&mut self, node: Node) -> Result<Atom, InlineError>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> final(self).sent() == old(self).sent()
            && final(self).returned() == old(self).returned()
            && final(self).submitted() == old(self).submitted().push(b),
    ))]
    fn submit(&mut self, b: CallBound) -> Result<(), InlineError>;
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn original(p: Seq<(Atom,Atom)>, local: Seq<Check>, i:int)
        -> CallBound {
        if i < p.len() { (p[i],None) }
        else { let c=local[i-p.len()]; (c.0,Some(c.1)) }
    }

    pub open spec fn walked(sent: Seq<Node>, t: Seq<Atom>, checks: Seq<CallBound>,
        inherited: Seq<Check>, args: Seq<Atom>, nodes: Seq<Node>,
        pre: Seq<(Atom,Atom)>, outputs: Seq<Atom>, lanes: Seq<Atom>, n: int) -> bool {
        &&& n == t.len() + checks.len() + lanes.len()
        &&& sent.len() == t.len() <= nodes.len()
        &&& checks.len() <= pre.len() + inherited.len()
        &&& lanes.len() <= outputs.len()
        &&& checks.len() > 0 ==> t.len() == nodes.len()
        &&& lanes.len() > 0 ==> t.len() == nodes.len() && checks.len() == pre.len()+inherited.len()
        &&& forall|i:int| 0 <= i < t.len() ==> Some(#[trigger] sent[i])
            == applied(nodes[i], args, t.take(i))
        &&& forall|i:int| 0 <= i < checks.len() ==> Some(#[trigger] checks[i])
            == mapped_bound(original(pre,inherited,i), args, t)
        &&& forall|i:int| 0 <= i < lanes.len() ==> Some(#[trigger] lanes[i])
            == actual(outputs[i], args, t)
    }
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (n == self.inputs && sizes[1] == self.nodes.len() && sizes[2] == self.requires.len()
            && sizes[3] == self.checks.len() && sizes[4] == self.result.len()
            && self.output.slots == self.result.len() && 1 <= self.output.slots <= 64
            && 1 <= self.output.bits <= 4096),
    ))]
    pub(crate) fn aligned(&self, n: usize, sizes: [usize;5]) -> bool {
        generated_validation::omega_aligned([
            n as u64, sizes[1] as u64, sizes[2] as u64, sizes[3] as u64, sizes[4] as u64,
            self.inputs as u64, self.nodes.len() as u64, self.requires.len() as u64,
            self.checks.len() as u64, self.result.len() as u64, self.output.slots as u64,
            self.output.bits as u64,
        ]).1[0] == 1
    }
}

impl<'s> Invocation<'s> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.closed(),
            self.args.len() == self.callee.inputs, self.schedule.sizes[1] == self.callee.nodes.len(),
            self.schedule.sizes[2] == self.callee.requires.len(), self.schedule.sizes[3] == self.callee.checks.len(),
            self.schedule.sizes[4] == self.callee.result.len(), self.callee.output.slots == self.callee.result.len(),
            1 <= self.callee.output.slots <= 64, 1 <= self.callee.output.bits <= 4096,
            old(host).sent().len() == 0, old(host).returned().len() == 0, old(host).submitted().len() == 0,
        ensures r.is_ok() ==> {
            let v = r.unwrap();
            &&& self.args.len() == self.callee.inputs
            &&& v.reg == self.callee.output.reg && v.bits == self.callee.output.bits && v.lanes.len() == self.callee.output.slots
            &&& 1 <= v.lanes.len() <= 64 && 1 <= v.bits <= 4096
            &&& final(host).sent().len() == self.callee.nodes.len()
            &&& final(host).submitted().len() == self.callee.requires.len() + self.callee.checks.len()
            &&& walked(final(host).sent(),final(host).returned(),final(host).submitted(),
                self.callee.checks@,self.args@,self.callee.nodes@,self.callee.requires@,self.callee.result@,v.lanes@,
                self.callee.nodes.len()+self.callee.requires.len()+self.callee.checks.len()+self.callee.result.len())
        },
    ))]
    fn expand<H: CallHost>(self, host: &mut H) -> Result<Value, InlineError> {
        use InlineError::Invalid;
        let source = self.callee;
        let (nodes,pre,results,output) = (&source.nodes,&source.requires,&source.result,source.output);
        let mut steps = self.schedule;
        let mut temps = Vec::with_capacity(nodes.len());
        let mut lanes = Vec::with_capacity(results.len());
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(steps.valid()),
                verus_proof_expr!(steps.sizes[0] == self.callee.params.len() && steps.sizes[1] == nodes.len()),
                verus_proof_expr!(steps.sizes[2] == pre.len() && steps.sizes[3] == source.checks.len()),
                verus_proof_expr!(steps.sizes[4] == results.len() && output.slots == results.len()),
                verus_proof_expr!(source == self.callee),
                verus_proof_expr!(nodes == &source.nodes && pre == &source.requires && results == &source.result),
                verus_proof_expr!(output == source.output && self.args.len() == source.inputs),
                verus_proof_expr!(1 <= output.slots <= 64 && 1 <= output.bits <= 4096),
                verus_proof_expr!(temps@ == host.returned()),
                verus_proof_expr!(walked(host.sent(),host.returned(),host.submitted(),
                    source.checks@,self.args@,nodes@,pre@,results@,lanes@,
                    steps.rank() - self.callee.params.len() - 1)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(nodes.len() + pre.len() + results.len()
                + steps.sizes[3] + steps.sizes[0] + 1 - steps.rank()),));
            let Some(step) = steps.next() else {
                return Ok(Value { reg: output.reg, bits: output.bits, lanes });
            };
            match step {
                CallItem::Node(i) => {
                    let Some(node) = inline_node(nodes[i], &self.args, &temps) else { return Err(Invalid) };
                    let slot = host.intern(node)?;
                    #[cfg(verus_keep_ghost)]
                    let before: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(temps@));
                    temps.push(slot);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(ext_equal(temps@.take(i as int),before@));
                        assert forall|j:int| 0 <= j < i implies
                            #[trigger] temps@.take(j) == before@.take(j) by {
                            assert(ext_equal(temps@.take(j),before@.take(j)));
                        }
                    }
                }
                CallItem::Premise(_) | CallItem::Check(_) => {
                    let b = match step {
                        CallItem::Premise(i) => (pre[i], None),
                        CallItem::Check(i) => {
                            let (pair, reason) = source.checks[i];
                            (pair, Some(reason))
                        }
                        _ => unreachable!(),
                    };
                    let Some(bound) = call_bound(b, &self.args, &temps) else { return Err(Invalid) };
                    host.submit(bound)?;
                }
                CallItem::Result(i) => {
                    let Some(a) = call_source(results[i], &self.args, &temps) else { return Err(Invalid) };
                    lanes.push(a);
                }
                _ => return Err(Invalid),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordLimit {
    Index(u64),
    Exact(Op),
    Bits(u16),
}

// A fresh trace for one expression, before interning and check deduplication.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait WordTrace {
        spec fn bindings(&self) -> Seq<(Node, Option<u16>, Atom)>;
        spec fn limits(&self) -> Seq<(int, Atom, WordLimit)>;
        spec fn equations(&self) -> Seq<((Atom, Atom), bool, (Atom, Atom))>;
        spec fn failure(&self) -> Option<String>;
    }

    pub open spec fn prior(t: Seq<(Node, Option<u16>, Atom)>, i: int) -> Atom {
        if i == 0 { Atom::Const(0) } else { t[2*i-1].2 }
    }

    pub open spec fn chain(x: &Value, y: &Value, op: Op, bits: u16,
        t: Seq<(Node, Option<u16>, Atom)>, words: Seq<Atom>) -> bool {
        &&& t.len() == (if bits <= 64 { words.len() } else { 2*words.len() })
        &&& forall|i:int| 0 <= i < words.len() ==> {
            let a = word_at(*x, i);
            let b = word_at(*y, i);
            let low = #[trigger] words[i];
            if bits <= 64 {
                t[i] == (Node::Binary(op, a, b), Some(bits), low)
            } else {
                let carry = prior(t, i);
                &&& t[2*i] == (Node::Limb { op, x:a, y:b, carry, high:false }, None, low)
                &&& t[2*i+1].0 == (Node::Limb { op, x:a, y:b, carry, high:true })
                &&& t[2*i+1].1.is_none()
            }
        }
    }

    // Per-node premise from limits::limb. The two outputs are interpreted
    // separately, so the caller need not assume that they form a pair.
    pub open spec fn evaluated_word(entry: (Node, Option<u16>, Atom),
        read: spec_fn(Atom) -> u64) -> bool {
        match entry.0 {
            Node::Limb { op, x, y, carry, high } => {
                let a = read(x);
                let b = read(y);
                let c = read(carry);
                let radix = 18446744073709551616int;
                let raw = if op == Op::Add { a + b + c } else { a - b - c };
                let flag = if raw < 0 || raw >= radix { 1int } else { 0 };
                c <= 1 ==> read(entry.2) == (if high { flag }
                    else if op == Op::Add { raw - flag*radix } else { raw + flag*radix })
            },
            _ => false,
        }
    }

    pub proof fn whole_arithmetic(x: &Value, y: &Value, op: Op, v: &Value,
        t: Seq<(Node, Option<u16>, Atom)>, read: spec_fn(Atom) -> u64, n: int)
        requires v.bits > 64, 0 <= n <= v.lanes.len(), read(Atom::Const(0)) == 0,
            chain(x, y, op, v.bits, t, v.lanes@),
            forall|i:int| 0 <= i < t.len() ==> #[trigger] evaluated_word(t[i], read),
        ensures read(prior(t, n)) <= 1,
            if op == Op::Add {
                unsigned(*v, read, n) + read(prior(t, n))*word_scale(n)
                    == unsigned(*x, read, n) + unsigned(*y, read, n)
            } else {
                unsigned(*x, read, n) + read(prior(t, n))*word_scale(n)
                    == unsigned(*v, read, n) + unsigned(*y, read, n)
            },
        decreases n,
    {
        if n > 0 {
            let i = n - 1;
            whole_arithmetic(x, y, op, v, t, read, i);
            let a = read(word_at(*x, i));
            let b = read(word_at(*y, i));
            let c = read(prior(t, i));
            let d = read(prior(t, n));
            let w = read(v.lanes@[i]);
            let s = word_scale(i);
            let radix = 18446744073709551616int;
            assert(evaluated_word(t[2*i], read));
            assert(evaluated_word(t[2*i+1], read));
            if op == Op::Add {
                assert(w + d*radix == a + b + c);
                assert(w*s + d*(radix*s) == a*s + b*s + c*s)
                    by(nonlinear_arith) requires w + d*radix == a + b + c;
            } else {
                assert(a + d*radix == w + b + c);
                assert(a*s + d*(radix*s) == w*s + b*s + c*s)
                    by(nonlinear_arith) requires a + d*radix == w + b + c;
            }
        }
    }

    pub open spec fn final_limits(op: Op, bits: u16, n: int, flag: Atom, low: Atom,
        checks: Seq<(int, Atom, WordLimit)>) -> bool {
        if bits <= 64 || 64*n < bits { checks.len() == 0 }
        else {
            &&& checks.len() == (if 64*n == bits { 1nat } else { 2 })
            &&& checks[0] == (2*n, flag, WordLimit::Exact(op))
            &&& 64*n > bits ==> checks[1] ==
                (2*n, low, WordLimit::Bits((bits - 64*(n-1)) as u16))
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait WordTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> WordTrace for T {}

pub(crate) trait WordHost: WordTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).failure().is_none(),
        ensures final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
                r.is_ok() ==> final(self).bindings() ==
            old(self).bindings().push((node, width, r.unwrap()))
            && final(self).equations() == old(self).equations()
            && final(self).limits() == old(self).limits(),
    ))]
    fn bind(&mut self, node: Node, width: Option<u16>) -> Result<Atom, String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).failure().is_none(),
        ensures final(self).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
                r.is_ok() ==> final(self).bindings() == old(self).bindings()
            && final(self).limits() == old(self).limits().push(
                (old(self).bindings().len() as int, value, limit)),
    ))]
    fn check(&mut self, value: Atom, limit: WordLimit) -> Result<(), String>;
}

#[derive(Debug, PartialEq)]
pub(crate) enum RelationError {
    Computed,
    Host(String),
}

pub(crate) trait RelationHost: WordHost {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).failure().is_none(),
        ensures final(self).equations() == old(self).equations().push((pair, sum, r)),
            final(self).bindings() == old(self).bindings(),
            final(self).failure().is_none(),
    ))]
    fn equation(&mut self, pair: (Atom, Atom), sum: bool) -> (Atom, Atom);
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn input_word(v: &Value, i: int) -> bool {
        !matches!(word_at(*v,i), Atom::Temp(_))
    }

    // Keep a lookup of t[i] from recursively triggering lookups of t[i-1].
    #[verifier::opaque]
    pub open spec fn borrow_in(t: Seq<(Node, Option<u16>, Atom)>, i: int) -> Atom {
        if i == 0 { Atom::Const(0) } else { t[i-1].2 }
    }

    // t records high nodes only. For a <= b the chain computes b - a.
    pub open spec fn borrows(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>) -> bool {
        forall|i:int| 0 <= i < t.len() ==> {
            let entry = #[trigger] t[i];
            &&& input_word(a,i) && input_word(b,i)
            &&& entry.1.is_none()
            &&& entry.0 == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,i), y: word_at(*a,i),
                carry: borrow_in(t,i) })
        }
    }

    pub proof fn whole_order(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>,
        read: spec_fn(Atom) -> u64, n: int)
        requires 1 <= n <= t.len() <= 64, borrows(a,b,t), read(Atom::Const(0)) == 0,
            forall|i:int| 0 <= i < t.len() ==> #[trigger] evaluated_word(t[i], read),
        ensures read(t[n-1].2) <= 1,
            (read(t[n-1].2) == 0) == (unsigned(*a, read, n) <= unsigned(*b, read, n)),
        decreases n,
    {
        if n > 1 {
            whole_order(a,b,t,read,n-1);
            whole_choice(*a,*b,read,false,n-1);
        }
        reveal_with_fuel(prefix_choice, 2);
        let x = read(word_at(*a,n-1));
        let y = read(word_at(*b,n-1));
        reveal(borrow_in);
        let carry = if n == 1 { Atom::Const(0) } else { t[n-2].2 };
        assert(read(carry) <= 1);
        assert((read(carry) == 0) == prefix_choice(*a,*b,read,false,n-1));
        assert(evaluated_word(t[n-1],read));
        assert((read(t[n-1].2) == 0) == (x + read(carry) <= y));
        assert((x + read(carry) <= y) == prefix_choice(*a,*b,read,false,n));
        whole_choice(*a,*b,read,false,n);
    }

    proof fn extend_borrows(a: &Value, b: &Value, t: Seq<(Node, Option<u16>, Atom)>,
        high: Node, word: Atom)
        requires borrows(a,b,t), input_word(a,t.len() as int), input_word(b,t.len() as int),
            high == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,t.len() as int), y: word_at(*a,t.len() as int),
                carry: if t.len() == 0 { Atom::Const(0) } else { t.last().2 } }),
        ensures borrows(a,b,t.push((high,None,word))),
    {
        let rows = t.push((high,None,word));
        assert forall|i:int| 0 <= i < rows.len() implies {
            let entry = #[trigger] rows[i];
            &&& input_word(a,i) && input_word(b,i)
            &&& entry.1.is_none()
            &&& entry.0 == (Node::Limb { op: Op::Sub, high: true,
                x: word_at(*b,i), y: word_at(*a,i),
                carry: borrow_in(rows,i) })
        } by {
            assert(borrow_in(rows,i) == if i < t.len() { borrow_in(t,i) }
                else if i == 0 { Atom::Const(0) } else { t.last().2 }) by { reveal(borrow_in); }
            if i < t.len() { assert(rows[i] == t[i]); }
        }
    }

    pub open spec fn compared(x: &Value, y: &Value, op: u64, bits: u16, sum: bool,
        t: Seq<(Node, Option<u16>, Atom)>, views: Seq<((Atom, Atom), bool, (Atom, Atom))>,
        eq0: Seq<(Atom,Atom)>, le0: Seq<(Atom,Atom)>, eq: Seq<(Atom,Atom)>, le: Seq<(Atom,Atom)>,
        n: int, total: int) -> bool {
        let a = if op == 1 { x } else { y };
        let b = if op == 1 { y } else { x };
        &&& if op == 3 {
            &&& views.len() == n && t.len() == 0 && le == le0
            &&& eq.len() == eq0.len()+n
            &&& forall|i:int| 0 <= i < eq0.len() ==> #[trigger] eq[i] == eq0[i]
            &&& forall|i:int| 0 <= i < n ==> #[trigger] views[i] ==
                ((word_at(*x,i),word_at(*y,i)), sum, eq[eq0.len()+i])
        } else if bits <= 64 {
            &&& views.len() == 0 && t.len() == 0 && eq == eq0
            &&& le.len() == le0.len()+n
            &&& forall|i:int| 0 <= i < le0.len() ==> #[trigger] le[i] == le0[i]
            &&& forall|i:int| 0 <= i < n ==> #[trigger] le[le0.len()+i] ==
                (word_at(*a,i),word_at(*b,i))
        } else {
            &&& views.len() == 0 && t.len() == n && eq == eq0
            &&& borrows(a,b,t)
            &&& le == (if n == total { le0.push((t[n-1].2, Atom::Const(0))) } else { le0 })
        }
    }
}

impl Pair<'_> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).bindings().len() == 0, old(host).limits().len() == 0,
            old(host).failure().is_none(),
        ensures final(host).failure() == match r { Ok(_) => None, Err(e) => Some(e) },
            r.is_ok() ==> {
            let v = r.unwrap();
            let t = final(host).bindings();
            &&& v.lanes.len() == self.count && v.bits == self.bits && v.reg == self.left.reg
            &&& chain(self.left, self.right, op, self.bits, t, v.lanes@)
            &&& final_limits(op, self.bits, self.count as int, prior(t, self.count as int),
                v.lanes@.last(), final(host).limits())
        },
    ))]
    pub(crate) fn arithmetic<H: WordHost>(&self, op: Op, host: &mut H) -> Result<Value, String> {
        let mut lanes = Vec::with_capacity(self.count);
        let mut flag = Atom::Const(0);
        let sub = match op { Op::Add => 0, Op::Sub => 1 };
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && lanes.len() <= self.count),
                verus_proof_expr!(host.failure().is_none()),
                verus_proof_expr!(sub == if op == Op::Add { 0int } else { 1 }),
                verus_proof_expr!(chain(self.left, self.right, op, self.bits, host.bindings(), lanes@)),
                verus_proof_expr!(self.bits > 64 ==> flag == prior(host.bindings(), lanes.len() as int)),
                verus_proof_expr!(final_limits(op, self.bits, lanes.len() as int,
                    flag, lanes@.last(), host.limits())),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - lanes.len() + 1),));
            let (_, next, _) = formal(self.count, lanes.len(), 0);
            if next == 0 {
                return Ok(Value { reg: self.left.reg, bits: self.bits, lanes });
            }
            let pos = next - 1;
            let (a, b) = self.at(pos);
            // Independent lanes have no offset within a wider value.
            let base = if self.left.reg { 0 } else { 64 * pos as u64 };
            let (_, [form, exact, width]) =
                generated_expr::omega_limb_plan([sub, base, self.bits as u64]);
            if form == 0 {
                let node = arithmetic_node(op, 0, false, a, b, Atom::Const(0));
                lanes.push(host.bind(node, Some(width as u16))?);
            } else {
                let carry = if form == 1 { Atom::Const(0) } else { flag };
                let low = host.bind(arithmetic_node(op, 1, false, a, b, carry), None)?;
                flag = host.bind(arithmetic_node(op, 2, false, a, b, carry), None)?;
                if exact != 0 {
                    host.check(flag, WordLimit::Exact(if exact == 1 { Op::Add } else { Op::Sub }))?;
                }
                if width != 0 {
                    host.check(low, WordLimit::Bits(width as u16))?;
                }
                lanes.push(low);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), 1 <= op <= 3, 1 <= next <= self.count,
        ensures {
            let pos = next - 1;
            let a = word_at(*self.left,pos);
            let b = word_at(*self.right,pos);
            let le = op == 1;
            if op == 3 {
                r.0 == (if !self.left.reg && self.bits == 64 && before == body { 3int } else { 2 })
                    && r.1 == (a,b)
            } else if self.bits <= 64 {
                r.0 == 1 && r.1 == (if le { (a,b) } else { (b,a) })
            } else if !input_word(self.left,pos) || !input_word(self.right,pos) {
                r.0 == 0
            } else {
                r.0 == (if next == self.count { 5int } else { 4 })
                    && r.1 == (if le { (b,a) } else { (a,b) }) && r.2 == (next > 1)
            }
        },
    ))]
    fn relation(&self, op: u64, before: usize, body: usize, next: usize) -> (u64, (Atom, Atom), bool) {
        let (a,b) = self.at(next-1);
        let (_, [action, swap, incoming]) = generated_body::omega_row([
            op, self.left.reg as u64, self.bits as u64, before as u64, body as u64,
            next as u64, self.count as u64, key(a).0, key(b).0,
        ]);
        (action, if swap == 0 { (a,b) } else { (b,a) }, incoming == 1)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), 1 <= op <= 3, old(host).bindings().len() == 0,
            old(host).equations().len() == 0, old(host).failure().is_none(),
        ensures match r {
            Ok(_) => final(host).failure().is_none() &&
                compared(self.left, self.right, op, self.bits,
                    !self.left.reg && self.bits == 64 && before == body,
                    final(host).bindings(), final(host).equations(),
                    old(equal)@, old(ordered)@, final(equal)@, final(ordered)@,
                    self.count as int, self.count as int),
            Err(RelationError::Computed) => {
                let i = final(host).bindings().len() as int;
                &&& final(host).failure().is_none() && i < self.count
                &&& op != 3 && self.bits > 64
                &&& final(equal)@ == old(equal)@ && final(ordered)@ == old(ordered)@
                &&& !input_word(self.left,i) || !input_word(self.right,i)
            },
            Err(RelationError::Host(e)) => final(host).failure() == Some(e),
        },
    ))]
    pub(crate) fn comparison<H: RelationHost>(&self, op: u64, before: usize, body: usize,
        equal: &mut Vec<(Atom,Atom)>, ordered: &mut Vec<(Atom,Atom)>, host: &mut H)
        -> Result<(), RelationError>
    {
        let mut done = 0;
        let mut prior = Atom::Const(0);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && done <= self.count && 1 <= op <= 3),
                verus_proof_expr!(host.failure().is_none()),
                verus_proof_expr!(compared(self.left, self.right, op, self.bits,
                    !self.left.reg && self.bits == 64 && before == body,
                    host.bindings(), host.equations(), old(equal)@, old(ordered)@,
                    equal@, ordered@, done as int, self.count as int)),
                verus_proof_expr!(op != 3 && self.bits > 64 && done > 0 ==>
                    prior == host.bindings()[done-1].2),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - done + 1),));
            let (_, next, _) = formal(self.count, done, 0);
            if next == 0 { return Ok(()); }
            let (action, pair, incoming) = self.relation(op, before, body, next);
            match action {
                0 => return Err(RelationError::Computed),
                1 => ordered.push(pair),
                2 | 3 => equal.push(host.equation(pair, action == 3)),
                _ => {
                    let carry = if incoming { prior } else { Atom::Const(0) };
                    let high = arithmetic_node(Op::Sub, 2, false, pair.0, pair.1, carry);
                    #[cfg(verus_keep_ghost)]
                    let bindings: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
                    prior = match host.bind(high, None) {
                        Ok(word) => word,
                        Err(e) => return Err(RelationError::Host(e)),
                    };
                    if action == 5 { ordered.push((prior, Atom::Const(0))); }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let a = if op == 1 { self.left } else { self.right };
                        let b = if op == 1 { self.right } else { self.left };
                        extend_borrows(a,b,bindings@,high,prior);
                    }
                }
            }
            done = next;
        }
    }
}



#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn choice_values(t: Seq<(Node, Option<u16>, Atom)>, read: spec_fn(Atom) -> u64) -> bool {
        forall|i:int| 0 <= i < t.len() ==>
            read((#[trigger] t[i]).2) == selected_word(t[i].0, read)
    }

    proof fn previous_choice(t: Seq<(Node, Option<u16>, Atom)>, node: Node, word: Atom,
        read: spec_fn(Atom) -> u64)
        requires choice_values(t.push((node,None,word)),read),
        ensures choice_values(t,read), read(word) == selected_word(node,read),
    {
        let rows = t.push((node,None,word));
        let n = t.len() as int;
        assert(read(rows[n].2) == selected_word(rows[n].0,read));
        assert forall|i:int| 0 <= i < n implies
            read(#[trigger] t[i].2) == selected_word(t[i].0,read) by { assert(t[i] == rows[i]); }
    }

    pub open spec fn checked_choices(t: Seq<(Node, Option<u16>, Atom)>,
        checks: Seq<(int, Atom, WordLimit)>, width: u16) -> bool {
        &&& t.len() == checks.len()
        &&& forall|i:int| 0 <= i < t.len() ==> {
            let node = t[i].0;
            &&& #[trigger] checks[i] == (i+1,t[i].2,WordLimit::Bits(width))
            &&& t[i].1.is_none() && matches!(node, Node::Select { .. })
        }
    }

    impl Pair<'_> {
        pub closed spec fn predicate_prefix(&self, t: Seq<(Node, Option<u16>, Atom)>,
            equal: bool, on: Atom, off: Atom, done: usize, pending: bool, prior: Atom) -> bool {
            forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read) ==>
                read(prior) == chosen(*self.left,*self.right,read,equal,done as int,pending,on,off)
        }
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
        ensures match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(word) => {
                let t = final(host).bindings();
                &&& final(host).failure().is_none()
                &&& t.len() == 2*self.count - ((!equal) as int)
                &&& checked_choices(t,final(host).limits(),width)
                &&& self.predicate_prefix(t,equal,on,off,self.count,false,word)
            },
        },
    ))]
    fn predicate<H: WordHost>(&self, equal: bool, on: Atom, off: Atom, width: u16, host: &mut H)
        -> Result<Atom, String>
    {
        let (mut done, mut pending, mut prior) = (0usize, false, on);
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && host.failure().is_none()),
                done <= self.count, !pending || done < self.count,
                verus_proof_expr!(host.bindings().len() == 2*done + (pending as int)
                    - ((!equal && done > 0) as int)),
                verus_proof_expr!(!equal && done == 0 ==> !pending),
                verus_proof_expr!(checked_choices(host.bindings(),host.limits(),width)),
                verus_proof_expr!(self.predicate_prefix(host.bindings(),equal,on,off,done,pending,prior)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(2*self.count - 2*done - (pending as int)),));
            let Some((next, wait, node)) = self.select_step(equal,done,pending,prior,on,off)
                else { return Ok(prior); };
            #[cfg(verus_keep_ghost)]
            let old_rows: Ghost<Seq<(Node,Option<u16>,Atom)>> = verus_exec_expr!(Ghost(host.bindings()));
            let word = host.bind(node, None)?;
            host.check(word, WordLimit::Bits(width))?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = host.bindings();
                let before = old_rows@;
                assert forall|read: spec_fn(Atom) -> u64| #[trigger] choice_values(t,read) implies
                    read(word) == chosen(*self.left,*self.right,read,equal,next as int,wait,on,off) by {
                    previous_choice(before,node,word,read);
                }
            }
            prior = word;
            done = next;
            pending = wait;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Pair<'_> {
        pub closed spec fn shared(&self) -> bool { self.left.reg || self.bits > 64 }

        pub closed spec fn width(&self, i: int) -> u16 {
            if self.left.reg { self.bits }
            else if i+1 < self.count { 64u16 }
            else { (self.bits - 64*i) as u16 }
        }

        // Rows before base are the comparison chain. A complete probe
        // reuses the lane vector and asks only for the width checks.
        pub closed spec fn produced(&self, t: Seq<(Node, Option<u16>, Atom)>,
            checks: Seq<(int,Atom,WordLimit)>, lanes: Seq<Atom>, cached: Option<Seq<Atom>>,
            base: int, flag: Atom, done: int) -> bool {
            let hit = cached.is_some();
            let shared = self.shared();
            &&& 0 <= base && (hit ==> base == 0)
            &&& lanes.len() == if hit { self.count as int } else { done }
            &&& hit ==> lanes == cached.unwrap() && self.bits <= 64
            &&& t.len() == base + (if !hit && shared { done } else { 0int })
            &&& checks.len() == base + (if hit || shared { done } else { 0int })
            &&& forall|i:int| 0 <= i < done ==> {
                let a = word_at(*self.left,i);
                let b = word_at(*self.right,i);
                let out = #[trigger] lanes[i];
                if hit {
                    checks[i] == (0int,out,WordLimit::Bits(self.bits))
                } else if shared {
                    &&& t[base+i] == (Node::Select {
                        left:Atom::Const(1), right:flag, yes:a, no:b }, None::<u16>, out)
                    &&& checks[base+i] == (base+i+1,out,WordLimit::Bits(self.width(i)))
                } else { out == flag }
            }
        }

        pub closed spec fn choices(&self, out: &Pair, equal: bool, read: spec_fn(Atom) -> u64,
            lanes: Seq<Atom>) -> bool {
            forall|i:int| 0 <= i < out.count ==> read(#[trigger] lanes[i]) == self.picked(out,read,equal,i)
        }

        pub closed spec fn seed_result(&self, out: &Pair, equal: bool,
            read: spec_fn(Atom) -> u64, flag: Atom) -> bool {
            if out.shared() {
                read(flag) == chosen(*self.left,*self.right,read,equal,self.count as int,false,
                    Atom::Const(1),Atom::Const(0))
            } else { read(flag) == self.picked(out,read,equal,0) }
        }

        proof fn pick_all(&self, out: &Pair, equal: bool, t: Seq<(Node,Option<u16>,Atom)>,
            checks: Seq<(int,Atom,WordLimit)>, lanes: Seq<Atom>, cached: Option<Vec<Atom>>,
            base: int, flag: Atom, read: spec_fn(Atom) -> u64)
            requires self.valid(), out.valid(),
                out.produced(t,checks,lanes,if cached.is_some() { Some(cached.unwrap()@) } else { None },
                    base,flag,out.count as int),
                read(Atom::Const(0)) == 0, read(Atom::Const(1)) == 1, choice_values(t,read),
                cached.is_some() ==> self.choices(out,equal,read,cached.unwrap()@),
                cached.is_none() ==> self.seed_result(out,equal,read,flag),
            ensures self.choices(out,equal,read,lanes),
        {
            assert forall|i:int| 0 <= i < out.count implies
                read(#[trigger] lanes[i]) == self.picked(out,read,equal,i) by {
                if cached.is_none() && out.shared() {
                    projection_equivalent(*self.left,*self.right,read,equal,self.count as int,
                        word_at(*out.left,i),word_at(*out.right,i));
                    assert(read(lanes[i]) == selected_word(t[base+i].0,read));
                }
            }
        }
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), old(host).failure().is_none(),
            slots == if hit || self.shared() { self.count } else { 0usize },
            !hit ==> old(lanes).len() == 0,
            hit ==> old(lanes).len() == self.count && self.bits <= 64
                && old(host).bindings().len() == 0,
            old(host).limits().len() == old(host).bindings().len(),
        ensures match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(()) => {
                let n = old(host).bindings().len() as int;
                &&& final(host).failure().is_none()
                &&& final(lanes).len() == self.count
                &&& final(host).bindings().take(n) == old(host).bindings()
                &&& final(host).limits().take(n) == old(host).limits()
                &&& self.produced(final(host).bindings(),final(host).limits(),final(lanes)@,
                    (if hit { Some(old(lanes)@) } else { None }),n,flag,self.count as int)
            },
        },
    ))]
    fn outputs<H: WordHost>(&self, lanes: &mut Vec<Atom>, hit: bool, flag: Atom,
        slots: usize, host: &mut H)
        -> Result<(),String>
    {
        let mut done = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && host.failure().is_none() && done <= self.count),
                verus_proof_expr!(old(host).limits().len() == old(host).bindings().len()),
                verus_proof_expr!(slots == if hit || self.shared() { self.count } else { 0usize }),
                verus_proof_expr!(slots == 0 ==> self.count == 1),
                verus_proof_expr!(host.bindings().take(old(host).bindings().len() as int) == old(host).bindings()),
                verus_proof_expr!(host.limits().take(old(host).limits().len() as int) == old(host).limits()),
                verus_proof_expr!(self.produced(host.bindings(),host.limits(),lanes@,
                    (if hit { Some(old(lanes)@) } else { None }),
                    old(host).bindings().len() as int,flag,done as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((verus_proof_expr!(self.count - done + 1),));
            let action = generated_expr::omega_pick_output([hit as u64,slots as u64,done as u64]).1[0];
            match action {
                0 => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(slots == 0 ==> done > 0);
                        assert(slots > 0 ==> done == slots);
                        assert(done == self.count);
                    }
                    return Ok(());
                }
                1 => lanes.push(flag),
                2 => host.check(lanes[done], WordLimit::Bits(self.bits))?,
                _ => {
                    let (a,b) = self.at(done);
                    let width = live_width(self.left.reg, self.bits, self.count, done);
                    let word = host.bind(result_node(flag,a,b), None)?;
                    host.check(word, WordLimit::Bits(width))?;
                    lanes.push(word);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let n = old(host).bindings().len() as int;
                assert(ext_equal(host.bindings().take(n),old(host).bindings()));
                assert(ext_equal(host.limits().take(n),old(host).limits()));
            }
            done += 1;
        }
    }
}

impl Pair<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), out.valid(), old(host).failure().is_none(),
            old(host).bindings().len() == 0, old(host).limits().len() == 0,
            cached.is_some() ==> cached.unwrap().len() == out.count && out.bits <= 64,
        ensures match r {
            Err(e) => final(host).failure() == Some(e),
            Ok(v) => {
                let t = final(host).bindings();
                let checks = final(host).limits();
                let base = if cached.is_some() { 0int } else { 2*self.count - ((!equal) as int) };
                let width = if out.shared() { 64u16 } else { out.bits };
                &&& final(host).failure().is_none()
                &&& v.reg == out.left.reg && v.bits == out.bits && v.lanes.len() == out.count
                &&& checked_choices(t.take(base),checks.take(base),width)
                &&& t.len() == base + (if cached.is_none() && out.shared() { out.count as int } else { 0int })
                &&& checks.len() == base + (if cached.is_some() || out.shared() { out.count as int } else { 0int })
                &&& forall|i:int| 0 <= i < out.count && (cached.is_some() || out.shared()) ==>
                    #[trigger] checks[base+i] == (if cached.is_some() { 0int } else { base+i+1 },
                        v.lanes@[i],WordLimit::Bits(out.width(i)))
                &&& forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                    && read(Atom::Const(0)) == 0 && read(Atom::Const(1)) == 1
                    && (cached.is_some() ==> self.choices(out,equal,read,cached.unwrap()@))
                    ==> self.choices(out,equal,read,v.lanes@)
            },
        },
    ))]
    pub(crate) fn choose<H: WordHost>(&self, equal: bool, out: &Pair,
        cached: Option<Vec<Atom>>, host: &mut H) -> Result<Value,String>
    {
        let (a,b) = out.at(0);
        let ty = Type { reg: out.left.reg, bits: out.bits, slots: out.count };
        let (on,off,count,width,emit) = select_seed(ty,a,b,cached.is_some());
        let flag = if emit { self.predicate(equal,on,off,width,host)? } else { Atom::Const(0) };
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<(Node,Option<u16>,Atom)>,Option<Vec<Atom>>)> =
            verus_exec_expr!(Ghost((host.bindings(),cached)));
        let mut lanes = match cached {
            Some(words) => words,
            None => Vec::with_capacity(out.count),
        };
        out.outputs(&mut lanes,!emit,flag,count,host)?;
        let result = Value { reg:ty.reg, bits:ty.bits, lanes };
        #[cfg(verus_keep_ghost)]
        proof! {
            let (chain,view) = before@;
            let t = host.bindings();
            let base = chain.len() as int;
            assert forall|read:spec_fn(Atom) -> u64| #[trigger] choice_values(t,read)
                && read(Atom::Const(0)) == 0 && read(Atom::Const(1)) == 1
                && (view.is_some() ==> self.choices(out,equal,read,view.unwrap()@))
                implies self.choices(out,equal,read,result.lanes@) by {
                if emit {
                    assert(choice_values(chain,read)) by {
                        assert forall|i:int| 0 <= i < base implies
                            read((#[trigger] chain[i]).2) == selected_word(chain[i].0,read) by {
                            assert(chain[i] == t[i]);
                        }
                    }
                    assert(read(flag) == chosen(*self.left,*self.right,read,equal,
                        self.count as int,false,on,off));
                    whole_choice(*self.left,*self.right,read,equal,self.count as int);
                    assert(self.seed_result(out,equal,read,flag));
                }
                self.pick_all(out,equal,t,host.limits(),result.lanes@,view,base,flag,read);
            }
        }
        Ok(result)
    }
}

pub enum BitStep {
    More { name: [u8; 4], layout: u64, digit: u64, next: u64, rest: i128 },
    End { tag: u8, layout: u64 },
}

/// Each live step preserves the signed remainder after removing its low bit.
/// Terminal layouts encode the remaining signed value plus four.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires c <= 1,
    ensures match r {
        Err(TermError::Digit) => (x > 0 || y > 0) && n % 2 != conversion(op,x as int,y as int,c as int) % 2,
        Err(TermError::Terminal) => x == 0 && y == 0 && n != conversion(op,0,0,c as int),
        Ok(BitStep::End { tag, layout }) => n == conversion(op,0,0,c as int) &&
            x == 0 && y == 0 && tag == (if op == Op::Sub { 115int } else { 97int })
            && layout == (if op == Op::Sub { 4 - c } else { 4 + c }),
        Ok(BitStep::More { name, layout, digit, next, rest }) => n == digit + 2 * rest &&
            (x > 0 || y > 0) && next <= 1 && digit <= 1 && layout == 1 + next
            && name[0] == (if op == Op::Sub { 115int } else { 97int })
            && name[1] == 48 + x % 2 && name[2] == 48 + y % 2 && name[3] == 48 + c
            && (if op == Op::Sub {
                (next == 1) == (x % 2 < y % 2 + c)
                && x - y - c == digit + 2 * (x / 2 - y / 2 - next)
            } else {
                (next == 1) == (x % 2 + y % 2 + c >= 2)
                && x + y + c == digit + 2 * (x / 2 + y / 2 + next)
            }),
    },
))]
pub fn bit_step(op: Op, x: u64, y: u64, c: u64, n: i128) -> Result<BitStep, TermError> {
    let sub = match op { Op::Sub => 1u64, Op::Add => 0 };
    let [end, tag, left, right, incoming, sum, threshold] =
        generated::omega_bit_route([sub, x, y, x % 2, y % 2, c]).1;
    let (high, [digit]) = omega_reduce([sum, threshold]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(x == 2 * (x / 2) + x % 2 && y == 2 * (y / 2) + y % 2);
        if op == Op::Sub {
            assert(!high == (x % 2 < y % 2 + c));
            assert(x % 2 - y % 2 - c == digit - (if high { 0int } else { 2int }));
        } else {
            assert(high == (x % 2 + y % 2 + c >= 2));
            assert(x % 2 + y % 2 + c == digit + (if high { 2int } else { 0int }));
        }
    }
    let (seen, rest, neg, lo, hi) = signed_half(n);
    let [action, next, layout] = generated_emit::omega_bit_check([
        end, sub, high as u64, digit, seen, neg, lo, hi,
    ]).1;
    match action {
        0 => Err(TermError::Digit),
        1 => Ok(BitStep::More {
            name: [tag as u8, left as u8, right as u8, incoming as u8],
            layout, digit, next, rest,
        }),
        2 => Ok(BitStep::End { tag: tag as u8, layout }),
        _ => Err(TermError::Terminal),
    }
}

/// Insert the child at byte 5 of the result and byte r.3 of the cell.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= layout <= 2, digit <= 1,
    ensures
        r.0 == [b'(', b' ', b'b', if digit == 0 { b'0' } else { b'1' }, b' ', b' ', b')'],
        r.1 == (if layout == 1 {
            [b'(', b' ', name[0], name[1], name[2], name[3], b' ', b' ', b'd', b'e', b'a', b'd', b' ', b')']
        } else {
            [b'(', b' ', name[0], name[1], name[2], name[3], b' ', b'd', b'e', b'a', b'd', b' ', b' ', b')']
        }),
        r.2 == 5 && r.3 == (if layout == 1 { 7int } else { 12 }),
        r.2 < r.0.len() && r.3 < r.1.len(),
))]
pub fn bit_frame(name: [u8; 4], layout: u64, digit: u64) -> ([u8; 7], [u8; 14], usize, usize) {
    let (_, bytes) = generated_emit::omega_bit_frame([
        name[0] as u64, name[1] as u64, name[2] as u64, name[3] as u64, layout, digit,
    ]);
    (
        [bytes[0] as u8, bytes[1] as u8, bytes[2] as u8, bytes[3] as u8,
         bytes[4] as u8, bytes[5] as u8, bytes[6] as u8],
        [bytes[7] as u8, bytes[8] as u8, bytes[9] as u8, bytes[10] as u8,
         bytes[11] as u8, bytes[12] as u8, bytes[13] as u8, bytes[14] as u8,
         bytes[15] as u8, bytes[16] as u8, bytes[17] as u8, bytes[18] as u8,
         bytes[19] as u8, bytes[20] as u8],
        bytes[21] as usize, bytes[22] as usize,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 3 <= layout <= 5,
    ensures r.1 <= r.0.len(),
        r == (match layout {
            3 => ([b'd', b'e', b'f', b'i', b'c', b'i', b't', 0, 0], 7usize),
            4 => ([b'n', b'0', 0, 0, 0, 0, 0, 0, 0], 2usize),
            _ => ([b'(', b' ', b'b', b'1', b' ', b'n', b'0', b' ', b')'], 9usize),
        }),
))]
pub fn bit_tail(layout: u64) -> ([u8; 9], usize) {
    let (_, [a, b, c, d, e, f, g, h, i, len]) = generated_emit::omega_bit_tail([layout]);
    ([a as u8, b as u8, c as u8, d as u8, e as u8, f as u8, g as u8, h as u8, i as u8], len as usize)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn conversion(op: Op, x: int, y: int, c: int) -> int {
        if op == Op::Sub { x - y - c } else { x + y + c }
    }

    // The arithmetic definition fixes both child positions independently
    // of the generated layouts. The digit of a negative difference is mod 2.
    #[verifier::opaque]
    pub open spec fn mm0_term(op: Op, x: int, y: int, c: int, number: bool) -> Seq<u8>
        decreases x + y,
    {
        if x <= 0 && y <= 0 {
            if c == 0 { seq![b'n',b'0'] }
            else if op == Op::Sub { seq![b'd',b'e',b'f',b'i',b'c',b'i',b't'] }
            else { seq![b'(',b' ',b'b',b'1',b' ',b'n',b'0',b' ',b')'] }
        } else if x < 0 || y < 0 { Seq::empty() }
        else {
            let t = conversion(op, x % 2, y % 2, c);
            let high = t < 0 || t >= 2;
            let child = mm0_term(op, x / 2, y / 2, if high { 1 } else { 0 }, number);
            let close = seq![b' ',b')'];
            if number { seq![b'(',b' ',b'b',(48 + t % 2) as u8,b' '] + child + close }
            else {
                let open = seq![b'(',b' ',if op == Op::Sub { b's' } else { b'a' },
                    (48 + x % 2) as u8,(48 + y % 2) as u8,(48 + c) as u8,b' '];
                if high { open + seq![b'd',b'e',b'a',b'd',b' '] + child + close }
                else { open + child + seq![b' ',b'd',b'e',b'a',b'd'] + close }
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn leaf_text(op: Op, carry: u64, layout: u64, tail: [u8; 9], len: usize)
        requires carry <= 1,
            layout == (if op == Op::Sub { 4 - carry } else { 4 + carry }),
            (tail, len) == match layout {
                3 => ([b'd',b'e',b'f',b'i',b'c',b'i',b't',0,0], 7usize),
                4 => ([b'n',b'0',0,0,0,0,0,0,0], 2usize),
                _ => ([b'(',b' ',b'b',b'1',b' ',b'n',b'0',b' ',b')'], 9usize),
            },
        ensures
            tail@.take(len as int) == mm0_term(op, 0, 0, carry as int, true),
            tail@.take(len as int) == mm0_term(op, 0, 0, carry as int, false),
    {
        reveal(mm0_term);
        vstd::assert_seqs_equal!(tail@.take(len as int), mm0_term(op, 0, 0, carry as int, true));
    }

    proof fn frame_text(op: Op, x: int, y: int, c: int, next: int, digit: int,
        bits: [u8; 7], cell: [u8; 14], split: int)
        requires x >= 0, y >= 0, x + y > 0, 0 <= c <= 1, 0 <= next <= 1, 0 <= digit <= 1,
            conversion(op,x % 2,y % 2,c) == digit + (if op == Op::Sub { -2 * next } else { 2 * next }),
            bits == [b'(',b' ',b'b',(48 + digit) as u8,b' ',b' ',b')'],
            cell[0] == 40, cell[1] == 32, cell[2] == (if op == Op::Sub { 115int } else { 97 }),
            cell[3] == 48 + x%2, cell[4] == 48 + y%2, cell[5] == 48 + c, cell[6] == 32,
            cell[7] == (if next == 0 { 32int } else { 100 }),
            cell[8] == (if next == 0 { 100int } else { 101 }),
            cell[9] == (if next == 0 { 101int } else { 97 }),
            cell[10] == (if next == 0 { 97int } else { 100 }),
            cell[11] == (if next == 0 { 100int } else { 32 }),
            cell[12] == 32, cell[13] == 41, split == (if next == 0 { 7int } else { 12 }),
        ensures
            mm0_term(op,x,y,c,true) == bits@.take(5) + mm0_term(op,x/2,y/2,next,true) + bits@.skip(5),
            mm0_term(op,x,y,c,false) == cell@.take(split) + mm0_term(op,x/2,y/2,next,false) + cell@.skip(split),
    {
        reveal(mm0_term);
        let t = conversion(op,x%2,y%2,c);
        assert(t%2 == digit);
        assert((t < 0 || t >= 2) == (next == 1));
        vstd::assert_seqs_equal!(bits@.take(5), seq![b'(',b' ',b'b',(48+digit) as u8,b' ']);
        vstd::assert_seqs_equal!(bits@.skip(5), seq![b' ',b')']);
        let open = seq![b'(',b' ',cell[2],cell[3],cell[4],cell[5],b' '];
        if next == 1 {
            vstd::assert_seqs_equal!(cell@.take(12), open + seq![b'd',b'e',b'a',b'd',b' ']);
            vstd::assert_seqs_equal!(cell@.skip(12), seq![b' ',b')']);
        } else {
            vstd::assert_seqs_equal!(cell@.take(7), open);
            vstd::assert_seqs_equal!(cell@.skip(7), seq![b' ',b'd',b'e',b'a',b'd',b' ',b')']);
        }
    }
}

// Complement a negative n before halving so i128::MIN fits as well.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 <= 1, n == r.0 + 2 * r.1,
        r.2 == (if n < 0 { 1int } else { 0int }),
        r.3 + 18446744073709551616int * r.4 == (if n < 0 { -1 - n } else { n as int }),
))]
fn signed_half(n: i128) -> (u64, i128, u64, u64, u64) {
    let m = if n < 0 { (-(n + 1)) as u128 } else { n as u128 };
    let digit = (m % 2) as u64;
    let half = (m / 2) as i128;
    let low = (m % 18446744073709551616u128) as u64;
    let high = (m / 18446744073709551616u128) as u64;
    if n < 0 { (1 - digit, -1 - half, 1, low, high) }
    else { (digit, half, 0, low, high) }
}

#[derive(Debug)]
pub enum TermError { Digit, Terminal }

/// Only the caller's private buffers can contain a rejected prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires carry <= 1,
    ensures
        r.is_ok() == (n == conversion(op, x as int, y as int, carry as int)),
        r.is_ok() ==> r == Ok(if op == Op::Sub { b's' } else { b'a' }),
        r.is_ok() ==> final(expected)@ == old(expected)@ + mm0_term(op, x as int, y as int, carry as int, true),
        r.is_ok() ==> final(actual)@ == old(actual)@ + mm0_term(op, x as int, y as int, carry as int, false),
    decreases x as int + y,
))]
pub fn write_terms(op: Op, x: u64, y: u64, carry: u64, n: i128,
    expected: &mut Vec<u8>, actual: &mut Vec<u8>) -> Result<u8, TermError>
{
    match bit_step(op, x, y, carry, n)? {
        BitStep::End { tag, layout } => {
            let (tail, len) = bit_tail(layout);
            #[cfg(verus_keep_ghost)]
            proof! { leaf_text(op, carry, layout, tail, len); }
            expected.extend_from_slice(&tail[..len]);
            actual.extend_from_slice(&tail[..len]);
            Ok(tag)
        }
        BitStep::More { name, layout, digit, next, rest } => {
            let (bits, cell, cut, split) = bit_frame(name, layout, digit);
            #[cfg(verus_keep_ghost)]
            proof! {
                frame_text(op, x as int, y as int, carry as int, next as int, digit as int,
                    bits, cell, split as int);
            }
            expected.extend_from_slice(&bits[..cut]);
            actual.extend_from_slice(&cell[..split]);
            let tag = write_terms(op, x / 2, y / 2, next, rest, expected, actual)?;
            expected.extend_from_slice(&bits[cut..]);
            actual.extend_from_slice(&cell[split..]);
            Ok(tag)
        }
    }
}

/// A final word flush consumes no byte. A final comment is already complete.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 2,
    ensures r <= 2,
        (r == 0) == (size > 65535 || pos > size),
        (r == 1) == (pos <= size <= 65535 && (pos < size || mode == 1)),
        (r == 2) == (pos == size && size <= 65535 && mode != 1),
))]
pub fn cursor(size: usize, pos: usize, mode: u64) -> u64 {
    generated_tokens::omega_cursor([size as u64, pos as u64, mode]).1[0]
}

// For a fixed byte cursor the only possible handoffs are batch -> word
// -> ordinary scan -> quoted byte. A text continuation consumes a byte.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn scan_rank(mode: u64, phase: u64) -> int {
        if phase >= 2 { 0 } else if phase == 1 { 3 } else if mode == 1 { 2 } else { 1 }
    }

    pub open spec fn unicode_blank(c: u64) -> bool {
        c == 133 || c == 160 || c == 5760 || 8192 <= c <= 8202 ||
        c == 8232 || c == 8233 || c == 8239 || c == 8287 || c == 12288
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 2, x[1] <= 255, x[2] <= 255, x[3] <= 255, x[4] <= 4294967295,
        x[1] < 128 ==> x[4] < 128,
        1 <= x[5] <= 4, x[6] <= size <= 65535, x[7] <= 65535, x[8] <= 4096,
    ensures r[0] <= 2, r[3] <= 4 || r[3] == 7,
        (r[3] == 7) == (x[6] == size && x[0] != 1), x[6] <= r[1] <= x[6] + 4,
        r[2] == (if x[0] == 0 && r[3] != 7 { x[6] } else { x[7] }),
        (r[3] == 4) == (x[6] < size && x[0] == 0 && x[8] == 4096 && !unicode_blank(x[4])
            && !(9 <= x[1] <= 13) && x[1] != 32 && !(x[1] == 47 && x[2] == 47)),
        (r[3] == 3) == (x[6] < size && x[0] == 0 && x[1] == 34 && x[8] < 4096),
        r[3] == 3 || r[3] == 2 ==> r[0] == 0,
        x[0] != 1 && (r[3] == 2 || (r[0] == 1 && r[3] == 1)) ==> x[8] < 4096,
        x[0] == 1 && x[1] == 0 ==> r[0] == 0 && r[1] == x[6] && r[3] == 2,
))]
fn scan_window(size: usize, x: [u64; 9]) -> [u64; 4] {
    generated_tokens::omega_window([
        x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],size as u64,
    ]).1
}


/// A delimiter can remain at the cursor only after delivering a word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 2, x[1] <= 255, x[2] <= 255, x[3] <= 255, x[4] <= 4294967295,
        x[1] < 128 ==> x[4] < 128,
        1 <= x[5] <= 4, x[7] <= x[6] <= size <= 65535, x[8] <= 4096,
        x[0] == 1 ==> x[7] < x[6] && x[8] < 4096, depth <= 64,
    ensures r[0] <= 2, r[3] <= 7,
        (r[3] == 7) == (x[6] == size && x[0] != 1),
        r[4] == (if r[3] == 1 && r[1] + 8 <= size { 1int } else if r[3] == 3 { 2 } else { 0 }),
        1 <= r[3] <= 3 ==> r[1] <= size && r[5] <= 64 &&
            (x[6] < r[1] || (r[1] == x[6] && scan_rank(r[0], r[4]) < scan_rank(x[0], 0))),
        r[3] != 2 && r[3] != 6 ==> r[5] == depth,
        r[3] == 2 ==> r[5] == (if r[1] == x[6] { depth as int }
            else if x[1] == 40 || x[1] == 91 { depth + 1 }
            else if (x[1] == 41 || x[1] == 93) && depth > 0 { depth - 1 } else { depth as int }),
        r[3] == 6 ==> r[1] > x[6] && depth == 64 && (x[1] == 40 || x[1] == 91),
        r[2] == (if x[0] == 0 && r[3] != 7 { x[6] } else { x[7] }),
        r[3] == 1 ==> r[2] <= x[6] < r[1] <= size && (r[0] == 1 ==> x[8] < 4096),
        r[3] == 2 ==> r[2] < r[1] <= size && x[6] <= r[1] && x[8] < 4096 && r[0] == 0,
        r[3] == 2 && x[6] == r[1] ==> x[0] == 1 && r[0] == 0,
        r[3] == 3 ==> r[0] == 0 && r[2] == r[1] == x[6] && x[1] == 34 && x[8] < 4096,
        r[3] == 4 ==> x[8] == 4096,
        r[3] == 0 ==> r[1] == x[6],
        x[0] == 1 && x[1] == 0 ==> r[0] == 0 && r[1] == x[6] && r[3] == 2,
))]
pub fn scanner_step(size: usize, x: [u64; 9], depth: u64) -> [u64; 6] {
    let [mode, end, start, event] = scan_window(size, x);
    generated_scanner::omega_deliver([
        mode, end, start, event, x[0], x[6], size as u64, depth, x[1],
    ]).1
}

/// Even an empty ASCII prefix returns to a single window at the same byte.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 2, start <= pos, pos + 8 <= size <= 65535, depth <= 64,
    ensures r[0] == mode, r[2] == start, r[3] == 1, r[5] == depth,
        pos <= r[1] <= pos + 8, r[1] <= size,
        r[4] == (if r[1] == pos + 8 && r[1]+8 <= size { 1int } else { 0 }),
        r[1] == pos ==> scan_rank(r[0], r[4]) < scan_rank(mode, 1),
))]
pub fn scanner_block(size: usize, pos: usize, start: usize, mode: u64, b: [u8; 8], depth: u64) -> [u64; 6] {
    let (_, [len]) = omega_ascii_run([mode, b[0] as u64, b[1] as u64, b[2] as u64, b[3] as u64,
        b[4] as u64, b[5] as u64, b[6] as u64, b[7] as u64]);
    generated_scanner::omega_block([mode, pos as u64, start as u64, len, size as u64, depth]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires depth <= 64,
    ensures r.is_none() == (depth == 64 && (c == 40 || c == 91)),
        r.is_some() ==> r.unwrap() <= 64 &&
            r.unwrap() == (if c == 40 || c == 91 { depth + 1 }
                else if (c == 41 || c == 93) && depth > 0 { depth - 1 } else { depth as int }),
))]
pub fn nesting(depth: u64, c: u8) -> Option<u64> {
    let (_, [action]) = generated_scanner::omega_nesting([depth, c as u64]);
    match action {
        65 => None,
        _ => Some(action),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8,
    ensures r[0] <= 7, r[1] <= 5, c == 0 ==> r[1] == 0,
        (r[1] == 1) == (state == 0 && c == 34),
        state == 8 ==> r[0] == 0 && r[1] == (if c == 34 { 3int } else { 0 }),
        state == 6 ==> r[0] == 7 && r[1] == (if c == 92 { 3int } else { 0 }),
        state == 7 ==> r[0] == 2 && r[1] == (if c == 117 { 3int } else { 0 }),
        r[1] == 2 ==> 1 <= r[2] <= 255,
        (r[1] == 4 || r[1] == 5) == (2 <= state <= 5 &&
            (48 <= c <= 57 || 65 <= c <= 70 || 97 <= c <= 102)),
        r[1] == 4 || r[1] == 5 ==> r[2] <= 15 && (r[1] == 5) == (state == 5),
        r[1] == 4 ==> r[0] == state + 1,
))]
pub fn text_step(state: u64, c: u8) -> [u64; 3] {
    generated_text::omega_text_step([state, c as u64]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    // Constraints on the first character only. Later bytes may start the
    // next character or be zero padding at the end of the source.
    pub open spec fn utf8_window(b: [u8; 4]) -> bool {
        b[0] < 128 || (
            194 <= b[0] <= 244 && 128 <= b[1] <= 191
            && (b[0] >= 224 ==> 128 <= b[2] <= 191)
            && (b[0] >= 240 ==> 128 <= b[3] <= 191)
            && (b[0] == 224 ==> b[1] >= 160)
            && (b[0] == 237 ==> b[1] < 160)
            && (b[0] == 240 ==> b[1] >= 144)
            && (b[0] == 244 ==> b[1] < 144)
        )
    }

    pub open spec fn unicode_scalar(c: int) -> bool {
        0 <= c <= 0x10ffff && !(0xd800 <= c <= 0xdfff)
    }

    // Radix weights and byte offsets define both directions independently
    // of the generated additions and choice of width.
    pub open spec fn utf8_value(b: [u8; 4], c: int, n: int) -> bool {
        unicode_scalar(c) && utf8_window(b) && (
            (n == 1 && c < 128 && c == b[0])
            || (n == 2 && 128 <= c < 2048 && 194 <= b[0] <= 223
                && c == (b[0]-192)*64 + (b[1]-128))
            || (n == 3 && 2048 <= c < 65536 && 224 <= b[0] <= 239
                && c == (b[0]-224)*4096 + (b[1]-128)*64 + (b[2]-128))
            || (n == 4 && 65536 <= c && 240 <= b[0] <= 244
                && c == (b[0]-240)*262144 + (b[1]-128)*4096 + (b[2]-128)*64 + (b[3]-128))
        )
    }
}

/// Width is bounded even before establishing a UTF-8 character boundary.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures 1 <= r.1 <= 4, bytes[0] < 128 ==> r.0 == bytes[0],
        utf8_window(bytes) ==> utf8_value(bytes, r.0 as int, r.1 as int),
))]
pub fn source_scalar(bytes: [u8; 4]) -> (u32, u64) {
    let a = bytes[0] as u64;
    let (_, [c, width]) = generated_text::omega_source_scalar([
        a, a % 32, a % 16, bytes[1] as u64 % 64, bytes[2] as u64 % 64, bytes[3] as u64 % 64,
    ]);
    (c as u32, width)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == unicode_scalar(c as int),
        r.is_some() ==> utf8_value(r.unwrap().0, c as int, r.unwrap().1 as int),
        r.is_some() ==> forall|i: int| r.unwrap().1 <= i < 4 ==> r.unwrap().0[i] == 0,
))]
pub fn scalar_bytes(c: u64) -> Option<([u8; 4], usize)> {
    let (_, [b0, b1, b2, b3, width]) = generated_text::omega_scalar_bytes([
        c, c % 64, c / 64 % 64, c / 4096 % 64, c / 262144 % 8,
    ]);
    #[cfg(verus_keep_ghost)]
    proof! {
        // Recompose the base-64 payload before reasoning about UTF-8 tags.
        let v = c as int;
        assert(v == 64 * (v / 64) + v % 64);
        assert(v / 64 == 64 * (v / 4096) + v / 64 % 64);
        assert(v / 4096 == 64 * (v / 262144) + v / 4096 % 64);
        let bytes = [b0 as u8,b1 as u8,b2 as u8,b3 as u8];
        assert((width != 0) == unicode_scalar(v));
        if width == 4 {
            assert(65536 <= v <= 1114111);
            assert(v / 262144 % 8 == v / 262144);
            assert(b0 == 240 + v / 262144);
            assert(b1 == 128 + v / 4096 % 64 && b2 == 128 + v / 64 % 64 && b3 == 128 + v % 64);
            assert(v == (b0-240)*262144 + (b1-128)*4096 + (b2-128)*64 + (b3-128));
            assert(b0 == 240 ==> b1 >= 144);
            assert(b0 == 244 ==> b1 < 144);
            assert(utf8_value(bytes,v,4));
        } else if width == 3 {
            assert(2048 <= v < 65536);
            assert(v / 4096 % 64 == v / 4096);
            assert(b0 == 224 + v / 4096);
            assert(b1 == 128 + v / 64 % 64 && b2 == 128 + v % 64 && b3 == 0);
            assert(v == (b0-224)*4096 + (b1-128)*64 + (b2-128));
            assert(b0 == 224 ==> b1 >= 160);
            assert(b0 == 237 ==> b1 < 160);
            assert(utf8_value(bytes,v,3));
        } else if width == 2 {
            assert(128 <= v < 2048);
            assert(v / 64 % 64 == v / 64);
            assert(b0 == 192 + v / 64);
            assert(b1 == 128 + v % 64 && b2 == 0 && b3 == 0);
            assert(v == (b0-192)*64 + (b1-128));
            assert(utf8_value(bytes,v,2));
        } else if width == 1 {
            assert(b0 == v && b1 == 0 && b2 == 0 && b3 == 0);
            assert(utf8_value(bytes,v,1));
        } else {
            assert(width == 0);
        }
    }
    if width == 0 { None } else { Some(([b0 as u8, b1 as u8, b2 as u8, b3 as u8], width as usize)) }
}

/// Invalid, scalar, pending high surrogate, or embedded zero.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires high <= 65535, u <= 65535,
    ensures r.0 <= 3, r.1 <= 6, r.2 <= 65535,
        (r.0 == 2) == (high == 0 && 55296 <= u <= 56319),
        (r.0 == 3) == (high == 0 && u == 0),
        (r.0 == 1) == ((high == 0 && u > 0 && !(55296 <= u <= 57343)) ||
            (55296 <= high <= 56319 && 56320 <= u <= 57343)),
        r.0 == 2 ==> r.1 == 6 && r.2 == u,
        r.0 == 1 ==> r.1 == 0 && r.2 == 0 && 1 <= r.3 <= 1114111 &&
            r.3 == (if high == 0 { u as int } else { 65536 + (high-55296)*1024 + (u-56320) }),
))]
pub fn finish_unit(high: u64, u: u64) -> (u64, u64, u64, u64) {
    let (_, [event, state, pending, value]) =
        generated_text::omega_finish([high, u, high % 1024, u % 1024]);
    (event, state, pending, value)
}

/// Feed one byte, including the zero sentinel. The prefix never includes
/// a completed unit, even when a second surrogate must immediately follow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8, high <= 65535, prefix <= 4095,
        state == 2 ==> prefix == 0, state == 3 ==> prefix <= 15, state == 4 ==> prefix <= 255,
    ensures r[0] <= 7, r[1] <= 65535, r[2] <= 4095, r[3] <= 5,
        r[0] == 2 ==> r[2] == 0, r[0] == 3 ==> r[2] <= 15, r[0] == 4 ==> r[2] <= 255,
        c == 0 ==> r[3] == 0, (r[3] == 1) == (state == 0 && c == 34),
        state == 8 ==> r[3] == (if c == 34 { 3int } else { 0 }),
        r[3] == 2 ==> 1 <= r[4] <= 255,
        r[3] == 4 ==> 1 <= r[4] <= 1114111 && !(55296 <= r[4] <= 57343),
        r[3] == 5 ==> state == 5 && high == 0 && prefix == 0,
))]
pub fn decode_byte(state: u64, high: u64, prefix: u64, c: u8) -> [u64; 5] {
    let [next, event, value] = text_step(state, c);
    let (_, [unit]) = generated_text::omega_partial([event, prefix, value]);
    let (action, mode, pending, scalar) = if event == 5 {
        finish_unit(high, unit)
    } else {
        (0, 0, 0, 0)
    };
    generated_scanner::omega_decode([event, next, high, unit, value, action, mode, pending, scalar]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires event <= 5, used <= 128, 2 <= phase <= 3, next <= 7,
        event == 2 ==> 1 <= value <= 255, event == 4 ==> unicode_scalar(value as int),
    ensures ({
        let width = if event == 2 { 1int } else if event != 4 { 0 }
            else if value < 128 { 1 } else if value < 2048 { 2 }
            else if value < 65536 { 3 } else { 4 };
        let action = if event == 0 || event == 5 { event as int }
            else if event == 1 { if phase == 2 { 1 } else { 7 } }
            else if used + width > 128 { 6 } else { 2 };
        r.0[0] == action && r.0[1] == (if action == 1 || action == 2 || action == 7 { 1int } else { 0 })
            && r.0[2] == (if event == 1 { 8int } else { next as int })
            && r.0[3] == (if action == 2 { width } else { 0int })
            && (event == 2 ==> r.1[0] == value)
            && (event == 4 ==> utf8_value(r.1, value as int, width))
    }),
))]
fn quote_write(event: u64, value: u64, used: usize, phase: u64, next: u64) -> ([u64; 4], [u8; 4]) {
    let (b, width) = if event == 4 {
        scalar_bytes(value).unwrap()
    } else {
        ([0; 4], 0)
    };
    let (_, [action, advance, decoder, count, a, b, c, d]) = generated_scanner::omega_output([
        event, used as u64, width as u64, phase, next, value % 256,
        b[0] as u64, b[1] as u64, b[2] as u64, b[3] as u64,
    ]);
    ([action, advance, decoder, count], [a as u8, b as u8, c as u8, d as u8])
}

/// One quoted input byte. Only a continuing step can append to the buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 8, high <= 65535, prefix <= 4095,
        state == 2 ==> prefix == 0, state == 3 ==> prefix <= 15, state == 4 ==> prefix <= 255,
        used <= 128, 2 <= phase <= 3, pos >= size ==> c == 0,
    ensures
        r.0[0] <= 2 || 5 <= r.0[0] <= 7,
        state == 8 && r.0[0] == 2 ==> c == 34 && r.0[5] == 0,
        c == 0 ==> r.0[0] == 0,
        (r.0[0] == 1) == (state == 0 && c == 34 && phase == 2),
        (r.0[0] == 7) == (state == 0 && c == 34 && phase == 3),
        r.0[0] == 1 || r.0[0] == 2 || r.0[0] == 7 ==> pos < r.0[1] <= size && r.0[1] == pos + 1,
        r.0[0] == 0 || r.0[0] == 5 || r.0[0] == 6 ==> r.0[1] == pos,
        r.0[0] != 2 ==> r.0[5] == 0,
        r.0[5] <= 4, used + r.0[5] <= 128,
        r.0[0] == 2 ==> r.0[2] <= 7 && r.0[3] <= 65535 && r.0[4] <= 4095
            && (r.0[2] == 2 ==> r.0[4] == 0) && (r.0[2] == 3 ==> r.0[4] <= 15)
            && (r.0[2] == 4 ==> r.0[4] <= 255),
))]
pub fn quote_step(state: u64, high: u64, prefix: u64, c: u8, used: usize, phase: u64,
                  pos: usize, size: usize) -> ([u64; 6], [u8; 4]) {
    let _ = size;
    let [next, pending, digits, event, value] = decode_byte(state, high, prefix, c);
    let ([action, advance, decoder, count], bytes) = quote_write(event, value, used, phase, next);
    ([action, pos as u64 + advance, decoder, pending, digits, count], bytes)
}

#[cfg(verus_keep_ghost)]
verus! {
    // Read left to right, independently of the writer's two-digit groups.
    pub open spec fn decimal_read(s: Seq<u8>, acc: int, value: int) -> bool
        decreases s.len(),
    {
        if s.len() == 0 { acc == value }
        else { 48 <= s[0] <= 57 && decimal_read(s.drop_first(), 10 * acc + s[0] - 48, value) }
    }

    pub open spec fn decimal_text(b: [u8; 40], start: int, value: int, negative: bool) -> bool {
        let sign = negative && value != 0;
        let first = if sign { start + 1 } else { start };
        0 <= start < 40 && 1 <= first < 40
            && (sign ==> b[start] == 45)
            && (value == 0 ==> first == 39 && b[first] == 48)
            && (value > 0 ==> 49 <= b[first] <= 57)
            && decimal_read(b@.subrange(first, 40), 0, value)
    }

    pub open spec fn decimal_limit(k: int) -> int
        decreases k,
    {
        if k <= 0 { 1 } else { 10 * decimal_limit(k - 1) }
    }
}

/// Write a signed magnitude into the suffix of a fixed buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures decimal_text(r.0, r.1 as int, magnitude as int, negative),
))]
pub fn decimal(magnitude: u128, negative: bool) -> ([u8; 40], usize) {
    let mut out = [0u8; 40];
    let mut at = 40usize;
    let mut n = magnitude;
    #[cfg(verus_keep_ghost)]
    proof! { assert(u128::MAX < decimal_limit(39)) by(compute); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            2 <= at && at <= 40,
            verus_proof_expr!(n < decimal_limit(at - 1)),
            (n == 0) == (magnitude == 0),
            verus_proof_expr!(n == 0 ==> at == 40),
            verus_proof_expr!(decimal_read(out@.subrange(at as int, 40), n as int, magnitude as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((at,));
        let pair = (n % 100) as u64;
        let q = n / 100;
        let (_, [lo, hi, action]) = generated_emit::omega_decimal_pair([
            (q % 18446744073709551616u128) as u64, (q / 18446744073709551616u128) as u64,
            pair / 10, pair % 10, negative as u64,
        ]);
        #[cfg(verus_keep_ghost)]
        let before = out;
        out[at - 1] = lo as u8;
        out[at - 2] = hi as u8;
        let first = if hi == 0 { at - 1 } else { at - 2 };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_limit, 3);
            assert(at == 2 ==> n < 10);
            assert(at == 3 ==> n < 100);
            assert((hi == 0) == (n < 10));
            assert((action == 1) == (q > 0));
        }
        let mut start = first;
        if action > 1 {
            start -= 1;
            out[start] = action as u8;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_limit, 3);
            reveal_with_fuel(decimal_read, 3);
            let suffix = out@.subrange(first as int, 40);
            let rest = before@.subrange(at as int, 40);
            if hi == 0 {
                vstd::assert_seqs_equal!(suffix.drop_first(), rest);
            } else {
                vstd::assert_seqs_equal!(suffix.drop_first().drop_first(), rest);
            }
            assert(decimal_read(suffix, q as int, magnitude as int));
        }
        if action != 1 { return (out, start); }
        at = first;
        n = q;
    }
}

/// Append one ASCII digit exactly when the whole decimal value fits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (48 <= c <= 57 && 10 * prefix + c - 48 <= u64::MAX),
        r.is_some() ==> r.unwrap() == 10 * prefix + c - 48,
))]
pub fn decimal_step(prefix: u64, c: u8) -> Option<u64> {
    use self::generated_tokens::{
        omega_decimal_append, omega_decimal_digit, omega_decimal_last, omega_decimal_path,
    };
    let (_, [path]) = omega_decimal_path([prefix, c as u64]);
    if path == 0 {
        return None;
    }
    let (_, [digit]) = omega_decimal_digit([c as u64]);
    let (_, [value]) = if path == 1 {
        omega_decimal_append([prefix, digit])
    } else {
        omega_decimal_last([digit])
    };
    Some(value)
}

/// Events 1 and 2 advance, 3 finishes, 4 reports a non-byte before any field error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 <= 4,
        (r.0 == 1) == (pos < 128 && slot <= 128 && count <= 128 && 1 <= raw <= 255 && raw != 64),
        (r.0 == 2) == (pos < 128 && slot < count <= 128 && raw == 64),
        (r.0 == 3) == (pos <= 128 && count <= 128 && slot == count && raw == 0),
        (r.0 == 4) == (pos <= 128 && slot <= 128 && raw > 255),
        raw > 255 || count > 128 ==> r.1 == pos && r.2 == slot,
        r.0 == 1 || r.0 == 2 ==> r.1 == pos + 1 && r.1 <= 128,
        r.0 == 1 ==> r.2 == slot,
        r.0 == 2 ==> r.2 == slot + 1 && r.2 <= count,
))]
pub fn render_step(pos: usize, slot: usize, count: usize, raw: u64) -> (u8, usize, usize) {
    if pos > 128 || slot > 128 { return (0, pos, slot); }
    let (_, [event, next, field]) = generated_emit::omega_render_step([
        pos as u64, slot as u64, count as u64, raw,
    ]);
    (event as u8, next as usize, field as usize)
}

// A function's substitution is optional. Its shared comparison certificate
// is emitted just once, on the first substitution in declaration order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (seen || changed),
        r.1 == [
            if changed { 1u64 } else { 0u64 }, if changed { 2u64 } else { 0u64 },
            if changed && !seen { 3u64 } else { 0u64 },
            if changed && !seen { 4u64 } else { 0u64 },
            if changed && !seen { 5u64 } else { 0u64 }, 6u64, 7u64, 8u64,
        ],
))]
pub fn finite_files(changed: bool, seen: bool) -> (bool, [u64; 8]) {
    let (_, [next, a,b,c,d,e,f,g,h]) = generated_emit::omega_finite_files([changed as u64, seen as u64]);
    (next == 1, [a,b,c,d,e,f,g,h])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nodes <= i64::MAX, checks <= i64::MAX, active <= cases,
    ensures
        r.is_none() == (nodes != 0 && active == 0),
        r.is_some() ==> r.unwrap().0 == nodes + looped as int
            && r.unwrap().1 == nodes + looped as int + checks && r.unwrap().2 == cases - active,
))]
pub fn coverage(nodes: usize, looped: bool, checks: usize, cases: usize, active: usize)
    -> Option<(u64, u64, u64)>
{
    let (_, [ok, count, obligations, fallback]) = generated_scout::omega_coverage([
        nodes as u64, looped as u64, checks as u64, cases as u64, active as u64,
    ]);
    if ok == 0 { None } else { Some((count, obligations, fallback)) }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Writer {
    Proof,
    Rust(usize, RustFile),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckStage {
    Circuit,
    Sample,
    Replay,
    Report,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires code <= 4,
    ensures r == match code {
        1 => Some(CheckStage::Circuit),
        2 => Some(CheckStage::Sample),
        3 => Some(CheckStage::Replay),
        4 => Some(CheckStage::Report),
        _ => None,
    },
))]
fn check_stage(code: u64) -> Option<CheckStage> {
    match code {
        1 => Some(CheckStage::Circuit),
        2 => Some(CheckStage::Sample),
        3 => Some(CheckStage::Replay),
        4 => Some(CheckStage::Report),
        _ => None,
    }
}

pub struct OutputPlan {
    pub slots: [bool; 10],
    pub writers: [Option<Writer>; 4],
    pub stages: [Option<CheckStage>; 4],
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires slot == 0 || slot == 2 || slot == 3 || slot == 4 || slot == 7,
    ensures r == match slot {
        2 => Some(Writer::Rust(2usize, RustFile::Module)),
        3 => Some(Writer::Rust(3usize, RustFile::Driver)),
        4 => Some(Writer::Proof),
        7 => Some(Writer::Rust(7usize, RustFile::Program)),
        _ => None,
    },
))]
fn writer(slot: u64) -> Option<Writer> {
    let mode = match slot {
        2 => RustFile::Module,
        3 => RustFile::Driver,
        4 => return Some(Writer::Proof),
        7 => RustFile::Program,
        _ => return None,
    };
    Some(Writer::Rust(slot as usize,mode))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (replay && (!finite || functions != 1)),
        r.is_some() ==> {
            let p = r.unwrap();
            let program = Some(Writer::Rust(7usize, RustFile::Program));
            &&& p.slots == [replay, finite, module, module, true, true, true, true, true, true]
            &&& p.writers[0] == Some(Writer::Proof)
            &&& p.writers[1] == if module { Some(Writer::Rust(2usize,RustFile::Module)) } else { program }
            &&& p.writers[2] == if module { Some(Writer::Rust(3usize,RustFile::Driver)) } else { None }
            &&& p.writers[3] == if module { program } else { None }
            &&& p.stages[0] == if finite { Some(CheckStage::Circuit) } else { None }
            &&& p.stages[1] == Some(CheckStage::Sample)
            &&& p.stages[2] == if replay { Some(CheckStage::Replay) } else { None }
            &&& p.stages[3] == Some(CheckStage::Report)
            &&& p.stages[2].is_some() ==> functions == 1 && p.stages[0].is_some()
        },
))]
pub fn outputs(module: bool, finite: bool, replay: bool, functions: usize) -> Option<OutputPlan> {
    let (_, [ok, rows, circuits, lib, driver, mm0, mm1, mmb, program, native, report, a,b,c,d,e,f,g,h]) =
        generated_emit::omega_outputs([module as u64, finite as u64, replay as u64, functions as u64]);
    if ok == 0 { return None; }
    Some(OutputPlan {
        slots: [rows == 1, circuits == 1, lib == 1, driver == 1, mm0 == 1,
            mm1 == 1, mmb == 1, program == 1, native == 1, report == 1],
        writers: [writer(a),writer(b),writer(c),writer(d)],
        stages: [check_stage(e),check_stage(f),check_stage(g),check_stage(h)],
    })
}

// The definition table is unsliced. Preparation, projection and the driver
// consume the same absolute ordinal, including when there is no next row.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(at) <= end,
    ensures r.is_none() == (*old(at) == end),
        r.is_none() ==> *final(at) == end,
        r.is_some() ==> r.unwrap() == *old(at) && r.unwrap() < end &&
            *final(at) == *old(at) + 1 && *final(at) <= end,
))]
pub(crate) fn next_function(at: &mut usize, end: usize) -> Option<usize> {
    let (_, id, _, next) = node_step(0,*at,end,0)?;
    *at = next;
    Some(id)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RustFile {
    Program,
    Module,
    Driver,
}

/// A position in the file or function plan. Only definition, dispatch
/// and check rows can contain more than one item.
pub struct Visits<'a> {
    plan: &'a [u64],
    file: bool,
    count: usize,
    pos: usize,
    item: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> Visits<'a> {
        pub closed spec fn width(&self, p: int) -> int {
            let a = self.plan[p];
            if a == 0 { 0 }
            else if (if self.file { a == 4 || a == 8 } else { a == 19 }) { self.count as int }
            else { 1 }
        }

        pub closed spec fn valid(&self) -> bool {
            &&& self.pos <= self.plan.len() <= 16
            &&& self.item == 0 || (self.pos < self.plan.len() && self.item < self.width(self.pos as int))
        }

        pub closed spec fn first(&self, plan: &[u64], file: bool, count: usize) -> bool {
            self.plan == plan && self.file == file && self.count == count && self.pos == 0 && self.item == 0
        }

        pub closed spec fn hit(&self, next: &Self, p: int, a: u64, i: usize) -> bool {
            &&& self.pos <= p < self.plan.len()
            &&& forall|k: int| self.pos <= k < p ==> #[trigger] self.width(k) == 0
            &&& a == self.plan[p] && i == self.item && i < self.width(p)
            &&& if i+1 == self.width(p) { next.pos == p+1 && next.item == 0 }
                else { next.pos == p && next.item == i+1 }
        }

        pub closed spec fn progress(&self, next: &Self, r: Option<(u64,usize)>) -> bool {
            &&& next.plan == self.plan && next.file == self.file && next.count == self.count
            &&& match r {
                None => next.pos == self.plan.len() &&
                    forall|k: int| self.pos <= k < self.plan.len() ==> #[trigger] self.width(k) == 0,
                Some((a,i)) => {
                    &&& next.pos > self.pos || (next.pos == self.pos && next.item > self.item)
                    &&& self.hit(next, if next.item == 0 { next.pos - 1 } else { next.pos as int }, a, i)
                },
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires plan.len() <= 16,
    ensures r.valid(), r.first(plan, file, count),
))]
pub fn visits(plan: &[u64], file: bool, count: usize) -> Visits<'_> {
    Visits { plan, file, count, pos: 0, item: 0 }
}

impl<'a> Visits<'a> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).progress(final(self), r),
    ))]
    pub fn next(&mut self) -> Option<(u64, usize)> {
        while self.pos < self.plan.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.plan == old(self).plan),
                verus_proof_expr!(self.file == old(self).file && self.count == old(self).count),
                verus_proof_expr!(old(self).pos <= self.pos && self.item == old(self).item),
                verus_proof_expr!(forall|k: int| old(self).pos <= k < self.pos ==>
                    #[trigger] old(self).width(k) == 0),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.plan.len() - self.pos,));
            let p = self.pos;
            let a = self.plan[p];
            let i = self.item;
            let [emit, pos, item] = generated_program::omega_visit([
                self.file as u64, a, p as u64, i as u64, self.count as u64,
            ]).1;
            self.pos = pos as usize;
            self.item = item as usize;
            if emit != 0 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(old(self).hit(self, p as int, a, i)); }
                return Some((a, i));
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(old(self).width(p as int) == 0); }
        }
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn file_sequence(file: RustFile, loops: bool) -> Seq<u64> {
        match file {
            RustFile::Program => seq![0u64,3,4,5,6,7,8,9],
            RustFile::Module => seq![if loops { 1u64 } else { 0 },2,4,0,0,0,0,0],
            RustFile::Driver => seq![0u64,0,0,5,6,7,8,9],
        }
    }
}

/// A module never emits main. Only a module with a loop needs the feature.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == file_sequence(file,loops),
))]
pub fn file_plan(file: RustFile, loops: bool) -> [u64; 8] {
    generated_program::omega_file_plan([file_mode(file), loops as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match file { RustFile::Program => 0u64, RustFile::Module => 1, RustFile::Driver => 2 },
))]
fn file_mode(file: RustFile) -> u64 {
    match file { RustFile::Program => 0, RustFile::Module => 1, RustFile::Driver => 2 }
}

pub enum FileFields<'a, T> {
    Fixed,
    Define(bool, &'a T),
    Dispatch(usize, &'a T),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= action <= 9, action == 4 || action == 8 ==> i < functions.len(),
    ensures r.0 < 8, r.0 == (if action <= 4 { action - 1 } else { action - 2 }),
        match action {
            4 => r.1 == FileFields::Define(file == RustFile::Module, &functions[i as int]),
            8 => r.1 == FileFields::Dispatch(i, &functions[i as int]),
            _ => r.1 == FileFields::Fixed,
        },
))]
pub fn file_fields<T>(action: u64, file: RustFile, i: usize, functions: &[T])
    -> (usize, FileFields<'_, T>)
{
    let lib = match file { RustFile::Module => 1, _ => 0 };
    let [kind, layout, number, index] =
        generated_program::omega_file_fields([action, lib, i as u64]).1;
    let fields = match kind {
        0 => FileFields::Fixed,
        3 => FileFields::Dispatch(number as usize, &functions[index as usize]),
        _ => FileFields::Define(kind == 2, &functions[index as usize]),
    };
    (layout as usize, fields)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn function_order(module: bool, looped: bool, guard: bool, pred: bool) -> Seq<u64> {
        seq![
            if !module { 0u64 } else if pred { 2 } else { 1 },
            if !module { 0u64 } else if looped { 3 } else if !guard { 4 } else if pred { 6 } else { 5 },
            if module && !looped { 7u64 } else { 0 },
            if module && !looped { 8u64 } else { 0 },
            if module && !looped && guard { 9u64 } else { 0 },
            if module { 10u64 } else { 0 }, 11u64, if pred { 12u64 } else { 0 }, 13u64,
            if looped { 14u64 } else { 0 }, if module && looped { 15u64 } else { 0 },
            if looped { 16u64 } else { 0 }, if guard { 17u64 } else { 0 }, 18u64,19u64,20u64
        ]
    }
}

/// The first six slots carry the contract. Predicate statements and
/// preconditions precede a possible early return, then body and local checks.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0@ == function_order(module, countdown, guard, prefix != 0),
        r.1 == (if module { prefix } else { 0usize }),
))]
pub fn function_plan(module: bool, countdown: bool, guard: bool, prefix: usize)
    -> ([u64; 16], usize)
{
    let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,end] = generated_program::omega_function_plan([
        module as u64, countdown as u64, guard as u64, prefix as u64,
    ]).1;
    ([a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p],end as usize)
}

// Each form has a fixed arity, independent of the values it carries.
pub enum FunctionFields<'a> {
    Fixed,
    Checks,
    Statements(bool, usize, &'a [Node]),
    Condition(u64, Option<u64>),
    Signature(&'a str, u64, u64),
    Number(u64),
    Pair(u64, u64),
    List(u64),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= action <= 20, prefix <= nodes.len(),
        action == 3 || action == 15 || action == 16 ==> countdown.is_some(),
    ensures r.0 < 24,
        match action {
            1 | 2 => r == (8usize, FunctionFields::List((9 + action) as u64)),
            3 => r == (10usize, FunctionFields::Number(countdown.unwrap().exit)),
            4 => r == (11usize, FunctionFields::Fixed),
            5 | 6 => r == (12usize, FunctionFields::List((7 + action) as u64)),
            7 | 12 | 18 => match r.1 {
                FunctionFields::Statements(spec, start, body) => {
                    &&& r.0 == (if action == 7 { 1int } else { 0 })
                    &&& spec == (action == 7)
                    &&& start == (if action == 18 { prefix as int } else { 0 })
                    &&& body@ == nodes@.subrange(start as int,
                        if action == 12 { prefix as int } else { nodes.len() as int })
                },
                _ => false,
            },
            8 | 9 => r == ((action + 5) as usize, FunctionFields::List((6 + action) as u64)),
            10 => r == (15usize, FunctionFields::Fixed),
            11 => r == (16usize, FunctionFields::Signature(name, inputs as u64, outputs as u64)),
            13 => r == (17usize, FunctionFields::Condition(10, None)),
            14 => r == (18usize, FunctionFields::Fixed),
            15 => r == (19usize, FunctionFields::Number(countdown.unwrap().invariant)),
            16 => r == (20usize, FunctionFields::Pair(countdown.unwrap().guard, countdown.unwrap().step)),
            17 => r == (21usize, FunctionFields::Condition(12, Some(17))),
            19 => r == (22usize, FunctionFields::Checks),
            _ => r == (23usize, FunctionFields::List(16)),
        },
))]
pub fn function_fields<'a>(
    action: u64, name: &'a str, inputs: usize, outputs: usize,
    nodes: &'a [Node], prefix: usize, countdown: Option<Countdown>,
) -> (usize, FunctionFields<'a>) {
    let d = match countdown {
        Some(d) => d,
        None => Countdown { guard: 0, step: 0, exit: 0, invariant: 0 },
    };
    let [form, template, x, y] = generated_program::omega_function_fields([
        action, inputs as u64, outputs as u64, prefix as u64, nodes.len() as u64,
        d.exit, d.invariant, d.guard, d.step,
    ]).1;
    let fields = match form {
        0 => FunctionFields::Fixed,
        1 => FunctionFields::Checks,
        2 => FunctionFields::Statements(template != 0, x as usize, &nodes[x as usize..y as usize]),
        3 => FunctionFields::Condition(x, if y == 0 { None } else { Some(y) }),
        4 => FunctionFields::Signature(name, x, y),
        5 => FunctionFields::Number(x),
        6 => FunctionFields::Pair(x, y),
        _ => FunctionFields::List(x),
    };
    (template as usize, fields)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (native && (left == Atom::Const(0) || right == Atom::Const(u64::MAX))),
        r ==> forall|read: spec_fn(Atom) -> u64|
            read(Atom::Const(0)) == 0 && read(Atom::Const(u64::MAX)) == u64::MAX ==>
                #[trigger] read(left) <= read(right),
))]
pub fn always_le(native: bool, left: Atom, right: Atom) -> bool {
    let (a, b) = (key(left), key(right));
    generated_rust::omega_always_le([native as u64, a.0, a.1, b.0, b.1]).1[0] == 1
}

// A list has one set of punctuation, even when there are many lanes.
// Only the field keys vary per item.
#[derive(Clone, Copy)]
struct ListPlan {
    data: u64,
    prefix: Option<usize>,
    open: u8,
    close: u8,
    sep: [u8; 4],
    ns: usize,
    head: [u8; 4],
    nh: usize,
    gap: [u8; 5],
    ng: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl ListPlan {
        pub closed spec fn fits(self, field: u64) -> bool {
            &&& 10 <= field <= 17
            &&& self.data == (if field <= 11 { 0int } else if field <= 13 { 1 }
                else if field == 14 || field == 16 { 2 } else { 3 })
            &&& self.prefix == (if field == 11 || field == 13 { Some(9usize) } else { None })
            &&& self.open == (if field >= 16 { b'[' } else { 0u8 })
            &&& self.close == (if field >= 16 { b']' } else { 0u8 })
            &&& self.ns <= 4 && self.nh <= 4 && self.ng <= 5
            &&& self.sep@.take(self.ns as int) == list_separator(field)
            &&& self.head@.take(self.nh as int) == list_head(field)
            &&& self.gap@.take(self.ng as int) == list_gap(field)
        }
    }

    pub open spec fn list_separator(field: u64) -> Seq<u8> {
        if field >= 16 { seq![b',',b' '] } else { seq![b' ',b'&',b'&',b' '] }
    }

    pub open spec fn list_head(field: u64) -> Seq<u8> {
        if field == 14 || field == 15 { seq![b'r',b'.',b'1',b'['] } else { Seq::empty() }
    }

    pub open spec fn list_gap(field: u64) -> Seq<u8> {
        if field <= 13 { seq![b' ',b'<',b'=',b' '] }
        else if field <= 15 { seq![b']',b' ',b'=',b'=',b' '] }
        else { Seq::empty() }
    }

    pub open spec fn list_keys(field: u64, i: int, x: Atom, y: Atom)
        -> ((int,int), (int,int))
    {
        if field <= 13 { (rust_key(x), rust_key(y)) }
        else if field <= 15 { ((3, i), rust_key(x)) }
        else { (rust_key(x), (0,0)) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 10 <= field <= 17,
    ensures r.fits(field),
))]
fn list_fields(field: u64) -> ListPlan {
    let [data, p, l, r, ns, a,b,c,d, nh, e,f,g,h, ng, i,j,k,m,n] =
        generated_rust::omega_list_fields([field]).1;
    let plan = ListPlan {
        data, prefix: if p == 0 { None } else { Some(p as usize) }, open: l as u8, close: r as u8,
        sep: [a as u8,b as u8,c as u8,d as u8], ns: ns as usize,
        head: [e as u8,f as u8,g as u8,h as u8], nh: nh as usize,
        gap: [i as u8,j as u8,k as u8,m as u8,n as u8], ng: ng as usize,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(plan.sep@.take(plan.ns as int), list_separator(field)));
        assert(ext_equal(plan.head@.take(plan.nh as int), list_head(field)));
        assert(ext_equal(plan.gap@.take(plan.ng as int), list_gap(field)));
    }
    plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 10 <= field <= 17,
    ensures r[0] <= 3, r[2] <= 2,
        ((r[0] as int, r[1] as int), (r[2] as int, r[3] as int))
            == list_keys(field, i as int, x, y),
))]
fn list_item(field: u64, i: usize, x: Atom, y: Atom) -> [u64; 4] {
    let (a, b) = (key(x), key(y));
    generated_rust::omega_list_item([field, i as u64, a.0, a.1, b.0, b.1]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn entry_parts(field: u64, i: int, x: Atom, y: Atom, more: bool,
                                 before: Seq<u8>, after: Seq<u8>, first: Seq<u8>, second: Seq<u8>) -> bool {
        let (a, b) = list_keys(field, i, x, y);
        let head = (if more { before + list_separator(field) } else { before }) + list_head(field);
        &&& spells(first, a)
        &&& if field <= 15 { spells(second, b) } else { second.len() == 0 }
        &&& after == head + first + list_gap(field) + second
    }

    #[verifier::opaque]
    pub open spec fn list_entry(field: u64, i: int, x: Atom, y: Atom, more: bool,
                                before: Seq<u8>, after: Seq<u8>) -> bool {
        exists|a, b| entry_parts(field, i, x, y, more, before, after, a, b)
    }

    proof fn finish_entry(field: u64, i: int, x: Atom, y: Atom, more: bool,
                          before: Seq<u8>, after: Seq<u8>, left: Seq<u8>, right: Seq<u8>)
        requires entry_parts(field, i, x, y, more, before, after, left, right),
        ensures list_entry(field, i, x, y, more, before, after),
    {
        reveal(list_entry);
    }
}

impl ListPlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.fits(field),
        ensures list_entry(field, i as int, x, y, more, old(out)@, final(out)@),
    ))]
    fn append(&self, out: &mut Vec<u8>, field: u64, i: usize, x: Atom, y: Atom, more: bool) {
        let [first, a, second, b] = list_item(field, i, x, y);
        if more { out.extend_from_slice(&self.sep[..self.ns]); }
        out.extend_from_slice(&self.head[..self.nh]);
        #[cfg(verus_keep_ghost)]
        let head: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        write_field(out, first, a);
        #[cfg(verus_keep_ghost)]
        let left: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@.skip(head@.len() as int)));
        #[cfg(verus_keep_ghost)]
        proof! {
            let pre = if more { old(out)@ + list_separator(field) } else { old(out)@ };
            assert(ext_equal(head@, pre + list_head(field)));
            assert(ext_equal(out@, head@ + left@));
        }
        if self.ng != 0 {
            out.extend_from_slice(&self.gap[..self.ng]);
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(out@, head@ + left@ + list_gap(field))); }
            write_field(out, second, b);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let pre = head@ + left@ + list_gap(field);
            let right = out@.skip(pre.len() as int);
            if field <= 15 {
                assert(self.ng != 0);
                assert(out@.take(pre.len() as int) == pre);
                assert(spells(right, (second as int, b as int)));
            } else {
                assert(self.ng == 0);
                assert(ext_equal(out@, pre));
                assert(right.len() == 0);
            }
            assert(ext_equal(out@, pre + right));
            finish_entry(field, i as int, x, y, more, old(out)@, out@, left@, right);
        }
    }
}

pub enum ListRow {
    Item(usize, bool),
    Done,
    Omit,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn omitted(bounds: Seq<(Atom, Atom)>, i: int, native: bool) -> bool {
        native && (bounds[i].0 == Atom::Const(0) || bounds[i].1 == Atom::Const(u64::MAX))
    }
}

/// Find exactly the first retained slot. Only native bounds may be skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires *old(cursor) <= size, native ==> size == bounds.len(),
    ensures match r {
        ListRow::Item(i, sep) => *old(cursor) <= i < size && sep == (*old(cursor) > 0)
            && *final(cursor) == i + 1
            && !omitted(bounds@, i as int, native)
            && (forall|j:int| *old(cursor) <= j < i ==> omitted(bounds@, j, native))
            && (!native ==> i == *old(cursor)),
        ListRow::Done => (!native || *old(cursor) > 0) && *final(cursor) == *old(cursor)
            && (forall|j:int| *old(cursor) <= j < size ==> omitted(bounds@, j, native)),
        ListRow::Omit => native && *old(cursor) == 0 && *final(cursor) == 0
            && (forall|j:int| 0 <= j < size ==> omitted(bounds@, j, native)),
    },
))]
pub fn list_next(bounds: &[(Atom, Atom)], size: usize, cursor: &mut usize, native: bool)
    -> ListRow
{
    let from = *cursor;
    let mut i = from;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            from <= i, i <= size, !native || size == bounds.len(), native || i == from,
            verus_proof_expr!(from == *old(cursor) && from == *cursor),
            verus_proof_expr!(forall|j:int| from <= j < i ==> omitted(bounds@, j, native)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size - i,));
        let (left, right) = if i < bounds.len() {
            bounds[i]
        } else {
            (Atom::Const(0), Atom::Const(0))
        };
        let (a, b) = (key(left), key(right));
        let (_, [event, next]) = generated_rust::omega_list_step([
            i as u64, size as u64, from as u64, native as u64, a.0, a.1, b.0, b.1,
        ]);
        match event {
            0 => return ListRow::Done,
            1 => i = next as usize,
            4 => return ListRow::Omit,
            _ => {
                *cursor = next as usize;
                return ListRow::Item(i, event == 3);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::opaque]
    pub open spec fn list_record(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>,
                                  from: int, i: int, more: bool, prior: Seq<u8>, next: Seq<u8>) -> bool {
        let (x,y) = if field <= 13 { bs[i] } else { (vs[i],Atom::Const(0)) };
        &&& 0 <= from <= i < (if field <= 13 { bs.len() } else { vs.len() })
        &&& !omitted(bs, i, native)
        &&& forall|j: int| from <= j < i ==> #[trigger] omitted(bs, j, native)
        &&& list_entry(field, i, x, y, more, prior, next)
    }

    // A record stores the input index and the output immediately before
    // that entry. The gaps must contain exactly the omitted comparisons.
    pub open spec fn list_history(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>,
                                  cursor: int, text: Seq<u8>, log: Seq<(int,Seq<u8>)>) -> bool {
        let initial = if field >= 16 { seq![b'['] } else { Seq::empty() };
        &&& if log.len() == 0 { cursor == 0 && text == initial }
            else { log[0].1 == initial && log.last().0 + 1 == cursor }
        &&& forall|k: int| 0 <= k < log.len() ==> {
            let (i, prior) = #[trigger] log[k];
            let from = if k == 0 { 0int } else { log[k-1].0 + 1 };
            let next = if k+1 == log.len() { text } else { log[k+1].1 };
            &&& list_record(field, native, bs, vs, from, i, k > 0, prior, next)
        }
    }

    #[verifier::opaque]
    pub open spec fn list_prefix(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>,
                                 cursor: int, text: Seq<u8>) -> bool {
        exists|log| list_history(field, native, bs, vs, cursor, text, log)
    }

    proof fn start_list(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>, text: Seq<u8>)
        requires text == (if field >= 16 { seq![b'['] } else { Seq::empty() }),
        ensures list_prefix(field, native, bs, vs, 0, text),
    {
        reveal(list_prefix);
        assert(list_history(field, native, bs, vs, 0, text, Seq::empty()));
    }

    proof fn extend_list(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>,
                         cursor: int, i: int, before: Seq<u8>, after: Seq<u8>, x: Atom, y: Atom)
        requires
            list_prefix(field, native, bs, vs, cursor, before),
            0 <= cursor <= i < (if field <= 13 { bs.len() } else { vs.len() }),
            (x,y) == (if field <= 13 { bs[i] } else { (vs[i],Atom::Const(0)) }),
            !omitted(bs, i, native),
            forall|j: int| cursor <= j < i ==> #[trigger] omitted(bs, j, native),
            list_entry(field, i, x, y, cursor > 0, before, after),
        ensures list_prefix(field, native, bs, vs, i + 1, after),
    {
        reveal(list_prefix);
        let prev = choose|l| list_history(field, native, bs, vs, cursor, before, l);
        let log = prev.push((i,before));
        if prev.len() > 0 {
            assert(prev[prev.len()-1].0 >= 0) by { reveal(list_record); }
            assert(log[0] == prev[0]);
        }
        assert(log.last() == (i,before));
        assert forall|k: int| 0 <= k < log.len() implies {
            let (index, prior) = #[trigger] log[k];
            let from = if k == 0 { 0int } else { log[k-1].0 + 1 };
            let next = if k+1 == log.len() { after } else { log[k+1].1 };
            &&& list_record(field, native, bs, vs, from, index, k > 0, prior, next)
        } by {
            if k > 0 { assert(log[k-1] == prev[k-1]); }
            if k < prev.len() {
                assert(log[k] == prev[k]);
                if k+1 < prev.len() { assert(log[k+1] == prev[k+1]); }
                else { assert(log[k+1].1 == before); }
            } else {
                assert(log[k] == (i,before));
                assert((cursor > 0) == (k > 0));
                assert(list_record(field, native, bs, vs, cursor, i, k > 0, before, after))
                    by { reveal(list_record); }
            }
        }
        assert(list_history(field, native, bs, vs, i+1, after, log));
    }

    pub open spec fn list_result(field: u64, native: bool, bs: Seq<(Atom,Atom)>, vs: Seq<Atom>,
                                 r: Option<Vec<u8>>) -> bool {
        let size = if field <= 13 { bs.len() } else { vs.len() };
        match r {
            None => native && forall|j: int| 0 <= j < size ==> #[trigger] omitted(bs, j, native),
            Some(bytes) => exists|cursor: int, text: Seq<u8>|
                0 <= cursor <= size && (!native || cursor > 0) &&
                (forall|j: int| cursor <= j < size ==> #[trigger] omitted(bs, j, native)) &&
                #[trigger] list_prefix(field, native, bs, vs, cursor, text) &&
                bytes@ == (if field >= 16 { text.push(b']') } else { text }),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires plan.fits(field), native ==> field <= 13,
    ensures list_result(field, native, bounds@, values@, r),
))]
fn write_list(plan: ListPlan, field: u64, native: bool, bounds: &[(Atom,Atom)], values: &[Atom])
    -> Option<Vec<u8>>
{
    let mut text = Vec::new();
    if plan.open != 0 { text.push(plan.open); }
    let size = if plan.data < 2 { bounds.len() } else { values.len() };
    let mut cursor = 0;
    #[cfg(verus_keep_ghost)]
    proof! { start_list(field, native, bounds@, values@, text@); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(plan.fits(field)),
            verus_proof_expr!(native ==> field <= 13),
            verus_proof_expr!(size == (if field <= 13 { bounds.len() } else { values.len() })),
            cursor <= size,
            verus_proof_expr!(list_prefix(field, native, bounds@, values@, cursor as int, text@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size - cursor,));
        #[cfg(verus_keep_ghost)]
        let from = cursor;
        match list_next(bounds, size, &mut cursor, native) {
            ListRow::Item(i, more) => {
                let (x,y) = if plan.data < 2 { bounds[i] } else { (values[i],Atom::Const(0)) };
                #[cfg(verus_keep_ghost)]
                let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(text@));
                plan.append(&mut text, field, i, x, y, more);
                #[cfg(verus_keep_ghost)]
                proof! {
                    extend_list(field, native, bounds@, values@, from as int, i as int, prior@, text@, x, y);
                }
            }
            ListRow::Done => {
                if plan.close != 0 { text.push(plan.close); }
                return Some(text);
            }
            ListRow::Omit => return None,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 10 <= field <= 17, native ==> field == 10 || field == 12,
    ensures
        r.is_some() ==> r.unwrap().1 == (if field == 11 || field == 13 { Some(9usize) } else { None }),
        list_result(field, native, if field <= 11 { pre@ } else { guard@ },
            if field == 14 || field == 16 { result@ } else { fallback@ },
            match r { None => None, Some((bytes,_)) => Some(bytes) }),
))]
pub fn list_text(field: u64, native: bool, pre: &[(Atom,Atom)], guard: &[(Atom,Atom)],
                 result: &[Atom], fallback: &[Atom]) -> Option<(Vec<u8>,Option<usize>)> {
    let plan = list_fields(field);
    let bounds = if plan.data == 0 { pre } else { guard };
    let values = if plan.data == 2 { result } else { fallback };
    match write_list(plan, field, native, bounds, values) {
        None => None,
        Some(text) => Some((text,plan.prefix)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures bug ==> ext_equal(r, [1u64,2,3,4,5,6,7,8,9,10]),
        !bug ==> ext_equal(r, [1u64,2,3,0,0,0,0,0,0,10]),
))]
pub fn smt_steps(bug: bool) -> [u64; 10] {
    generated_scout::omega_smt_steps([bug as u64]).1
}

// Failure 1 selects [result, x] and 2 selects [x, y] for bvult.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !pred || matches!(node, Node::Limb { op: Op::Sub, high: true, .. }),
    ensures match node {
        Node::Binary(op, x, y) => r.0[0] == x && r.0[1] == y &&
            if op == Op::Add { ext_equal(r.1, [0u64,2,0,1]) }
            else { ext_equal(r.1, [1u64,2,0,2]) },
        Node::Select { left, right, yes, no } =>
            ext_equal(r.0, [left,right,yes,no]) && ext_equal(r.1, [2u64,4,0,0]),
        Node::Limb { op, x, y, carry, high } =>
            r.0[0] == x && r.0[1] == y && r.0[2] == carry &&
            if pred { ext_equal(r.1, [5u64,3,0,0]) }
            else { ext_equal(r.1, [if high { 4u64 } else { 3 }, 3,
                if op == Op::Add { 1 } else { 2 }, 0]) },
    },
))]
pub fn smt_node(node: Node, pred: bool) -> ([Atom; 4], [u64; 4]) {
    let p = node.emission(false);
    (p.args, generated_scout::omega_smt_node([p.statement, p.kind, pred as u64]).1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 2, token <= 6,
    ensures r == if !ok { 7int }
        else if state == 0 && token == 1 { 1 }
        else if state == 0 && token == 2 && !more { 5 }
        else if state == 0 && token == 3 { 6 }
        else if state == 1 && token == 4 { 2 }
        else if state == 2 && token == 6 { 3 }
        else if state == 2 && token == 5 && complete && !more { 4 }
        else { 0 },
))]
pub fn model_line(state: u64, token: u64, ok: bool, more: bool, complete: bool) -> u64 {
    generated_scout::omega_model_line([state, token, ok as u64, more as u64, complete as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (size > 0 && (size == 1 || first != 48) && index < inputs),
        r.is_some() ==> r.unwrap() == index,
))]
pub fn model_slot(size: usize, first: u8, index: u64, inputs: usize) -> Option<usize> {
    let (_, [ok]) = generated_scout::omega_model_slot([size as u64, first as u64, index, inputs as u64]);
    if ok == 1 { Some(index as usize) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (!used && width == 64),
))]
pub fn model_value(used: bool, width: usize) -> bool {
    generated_scout::omega_model_value([used as u64, width as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires n <= u64::MAX / 2,
    ensures r.is_some() == (c == 48 || c == 49),
        r.is_some() ==> r.unwrap() == n * 2 + (c - 48),
))]
pub fn model_bit(n: u64, c: u8) -> Option<u64> {
    let (_, [ok, value]) = generated_scout::omega_model_bit([n, c as u64]);
    if ok == 1 { Some(value) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 4,
    ensures state < r <= 9,
        r == match state {
            0 => if words == 0 { 1int } else { 2 },
            1 => if ok { 2 } else { 6 },
            2 => if ok { 5 } else if loops { 7 } else if words == inputs { 3 } else { 4 },
            3 => if hit { 8 } else { 4 },
            _ => if !ok { 7 } else if hit { 8 } else { 9 },
        },
        r == 8 ==> hit && (state == 3 || state == 4 && ok),
))]
pub fn scout_step(state: u64, words: usize, inputs: usize, loops: bool, ok: bool, hit: bool) -> u64 {
    generated_scout::omega_scout([state, words as u64, inputs as u64, loops as u64,
        ok as u64, hit as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (if k < 5 { k as int } else { 5int }),
        r.1 == (if k >= 5 && k % 2 == 1 { guards } else { 0usize }),
))]
pub fn sample_plan(k: usize, guards: usize) -> (u64, usize) {
    let (_, [mode, count]) = generated_scout::omega_sample_plan([
        k as u64, (k % 2) as u64, guards as u64,
    ]);
    (mode, count as usize)
}

// None rejects the interval. A true flag requests the full-span random selector.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= mode <= 5,
    ensures r.is_some() == (lo <= hi),
        r.is_some() ==> lo <= r.unwrap().1 <= hi,
        r.is_some() ==> r.unwrap().0 == (mode == 5),
        r.is_some() && mode == 1 ==> r.unwrap().1 == lo,
        r.is_some() && mode == 2 ==> r.unwrap().1 == hi,
        lo < hi && mode == 3 ==> r.unwrap().1 == lo + 1,
        lo < hi && mode == 4 ==> r.unwrap().1 + 1 == hi,
))]
pub fn sample_pick(mode: u64, lo: u64, hi: u64) -> Option<(bool, u64)> {
    let (_, [action, point]) = generated_scout::omega_sample_pick([
        mode, lo, hi, lo.saturating_add(1), hi.saturating_sub(1),
    ]);
    if action == 0 { None } else { Some((action == 2, point)) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == match a { Atom::Param(_) => 1int, Atom::Temp(_) => 2, _ => 0 },
        r.1 == (!matches!(a, Atom::Temp(_)) && matches!(b, Atom::Param(_))),
))]
pub fn sample_path(a: Atom, b: Atom) -> (u64, bool) {
    let (_, [path, lower]) = generated_scout::omega_sample_path([key(a).0, key(b).0]);
    (path, lower == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires floor <= value,
    ensures raise ==> r == (if limit > value { limit } else { value }),
        !raise ==> r == (if limit < floor { floor } else if limit < value { limit } else { value }),
))]
pub fn sample_clip(value: u64, limit: u64, floor: u64, raise: bool) -> u64 {
    generated_scout::omega_sample_clip([value, limit, floor, raise as u64]).1[0]
}

// One in-place relaxation of a <= b. The two writes use the same snapshot,
// even when both operands name the same lane.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == (if matches!(a, Atom::Param(_)) && !matches!(b, Atom::Temp(_)) &&
            y.hi < x.hi { y.hi } else { x.hi }),
        r.1 == (if matches!(b, Atom::Param(_)) && !matches!(a, Atom::Temp(_)) &&
            y.lo < x.lo { x.lo } else { y.lo }),
        r.0 <= x.hi, r.1 >= y.lo,
        forall|read: spec_fn(Atom) -> u64|
            x.lo <= #[trigger] read(a) <= x.hi && y.lo <= read(b) <= y.hi &&
            read(a) <= read(b) ==> x.lo <= read(a) <= r.0 && r.1 <= read(b) <= y.hi,
))]
pub fn tighten(a: Atom, b: Atom, x: Interval, y: Interval) -> (u64, u64) {
    let (_, [cap, floor]) = generated_scout::omega_tighten([
        key(a).0, key(b).0, x.lo, x.hi, y.lo, y.hi,
    ]);
    (cap, floor)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 <= size, r.1 <= guards,
        r.1 == (if paired && !looped && prefix <= size { guards as int } else { 0 }),
        r.0 == (if r.1 > 0 { prefix } else { size }),
))]
pub fn input_scope(size: usize, prefix: usize, paired: bool, looped: bool, guards: usize)
    -> (usize, usize)
{
    let (_, [split, count]) = generated_scout::omega_input_scope([
        size as u64, prefix as u64, paired as u64, looped as u64, guards as u64,
    ]);
    (split as usize, count as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.lo <= r.hi,
        x.lo <= x.hi ==> r == x,
        x.lo > x.hi ==> r.lo == 0 && r.hi == u64::MAX,
))]
pub fn input_limit(x: Interval) -> Interval {
    let (_, [lo, hi]) = generated_scout::omega_input_limit([x.lo, x.hi]);
    Interval { lo, hi }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x <= top, bottom <= y,
    ensures x <= r.0 <= top, bottom <= r.1 <= y,
        y <= x ==> r.0 == x && r.1 == y,
        x < y ==> r.1 == (if x >= bottom { x } else { bottom })
            && r.0 == (if top < r.1 { top } else { r.1 }),
        (r.1 <= r.0) == (bottom <= top),
        r.2 == (r.0 == r.1),
))]
pub fn sample_word(x: u64, y: u64, top: u64, bottom: u64) -> (u64, u64, bool) {
    let (_, [left, right, next]) = generated_scout::omega_sample_word([x, y, top, bottom]);
    (left, right, next == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (r == 1) == valid, (r == 2) == (!valid && guards > 0),
        (r == 0) == (!valid && guards == 0),
))]
pub fn sample_result(valid: bool, guards: usize) -> u64 {
    generated_scout::omega_sample_result([valid as u64, guards as u64]).1[0]
}

pub struct Emission {
    pub args: [Atom; 4],
    pub statement: u64,
    pub mode: u64,
    pub check: bool,
    pub kind: u64,
}

#[derive(Clone, Copy)]
pub struct Statements {
    pub args: [Atom; 4],
    pub first: usize,
    pub end: usize,
    pub fields: usize,
    pub rows: [[u64; 3]; 3],
    pub sources: [u64; 7],
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Statements {
        pub open spec fn describes(self, node: Node, spec: bool) -> bool {
            match node {
                Node::Binary(op, a, b) =>
                    self.first == 1 && self.end == 2 && self.args[0] == a && self.args[1] == b &&
                    self.emits(1, (if spec { 28int } else { 24int }) + (op == Op::Sub) as int, seq![0u64,1,2]),
                Node::Select { left, right, yes, no } =>
                    self.first == 1 && self.end == 2 && self.args == [left, right, yes, no] &&
                    (if !spec && (left == Atom::Const(0) || right == Atom::Const(u64::MAX)) {
                        self.emits(1, 27, seq![0u64,3])
                    } else { self.emits(1, if spec { 30int } else { 26int }, seq![0u64,1,2,3,4]) }),
                Node::Limb { op, x, y, carry, high } => {
                    let variant = (if spec { 2int } else { 0int }) + (op == Op::Sub) as int;
                    self.args[0] == x && self.args[1] == y && self.args[2] == carry &&
                    (self.first == 0) == (!spec && carry != Atom::Const(0) && carry != Atom::Const(1)) &&
                    self.end == 3 && self.emits(0, 31, seq![3u64]) &&
                    self.emits(1, 32 + variant, seq![0u64,1,2,3]) &&
                    if high { self.emits(2, 39 + variant, seq![0u64,0]) }
                    else { self.emits(2, if spec { 35 + variant } else { 36int }, seq![0u64,0,0,0]) }
                },
            }
        }

        pub open spec fn ready(&self) -> bool {
            &&& self.first <= 1 && 2 <= self.end <= 3
            &&& self.fields <= 7
            &&& forall|j: int| 0 <= j < self.fields ==> #[trigger] self.sources[j] <= 4
            &&& forall|i: int| self.first <= i < self.end ==> {
                let r = #[trigger] self.rows[i];
                &&& 24 <= r[0] < 43
                &&& r[1] <= r[2] <= self.fields
                &&& r[2] - r[1] <= 5
            }
        }

        pub open spec fn emits(self, index: int, template: int, fields: Seq<u64>) -> bool {
            let row = self.rows[index];
            row[0] == template && row[1] <= row[2] <= self.fields &&
                ext_equal(self.sources@.subrange(row[1] as int, row[2] as int), fields)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Emission {
        pub open spec fn emits(self, n: Node, spec: bool) -> bool {
            let p = self;
            &&& p.kind <= 4 && p.statement <= 4 && p.mode <= 3
            &&& match n {
                Node::Binary(op, a, b) =>
                    p.statement == (if op == Op::Add { 0int } else { 1int })
                    && p.kind == p.statement && !p.check && p.args[0] == a && p.args[1] == b,
                Node::Select { left, right, yes, no } =>
                    p.statement == 2 && p.kind == 4 && !p.check
                    && p.args == [left, right, yes, no],
                Node::Limb { op, x, y, carry, high } =>
                    p.statement == (if high { 4int } else { 3int })
                    && p.kind == (if op == Op::Add { 2int } else { 3int })
                    && p.mode == (if spec { 2int } else { 0int }) + (if op == Op::Sub { 1int } else { 0int })
                    && p.check == (!spec && carry != Atom::Const(0) && carry != Atom::Const(1))
                    && p.args[0] == x && p.args[1] == y && p.args[2] == carry,
            }
        }
    }
}

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(p => ensures p.emits(self, spec)))]
    pub fn emission(self, spec: bool) -> Emission {
        let (tag, a, b, c, d) = self.ordered();
        let (origin, value) = key(c);
        let (_, [statement, mode, check, kind]) =
            generated_ssa::omega_emit_plan([tag, spec as u64, origin, value]);
        Emission { args: [a, b, c, d], statement, mode, check: check == 1, kind }
    }

    // Source zero is the current temporary number. The other sources
    // index the ordered operands, including the guard and both arms.
    #[cfg_attr(verus_keep_ghost, verus_spec(p =>
        ensures
            p.ready(), p.describes(self, spec),
    ))]
    pub fn statements(self, spec: bool) -> Statements {
        let p = self.emission(spec);
        let (left, right) = (key(p.args[0]), key(p.args[1]));
        let (_, [first, end, fields, c0,c1,c2, m0,m1,m2, r0,r1,r2, a,b,c,d,e,f,g]) =
            generated_rust::omega_statement_plan([
                p.statement, p.mode, p.check as u64, spec as u64, left.0, left.1, right.0, right.1,
            ]);
        Statements {
            args: p.args,
            first: first as usize,
            end: end as usize,
            fields: fields as usize,
            rows: [[c0,c1,c2], [m0,m1,m2], [r0,r1,r2]],
            sources: [a,b,c,d,e,f,g],
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn rust_key(a: Atom) -> (int, int) {
        match a {
            Atom::Param(i) => (0, i as int),
            Atom::Const(n) => (1, n as int),
            Atom::Temp(i) => (2, i as int),
        }
    }

    pub open spec fn field_key(args: [Atom; 4], id: usize, source: u64) -> (int, int)
        recommends source <= 4
    {
        if source == 0 { (3, id as int) } else { rust_key(args[source - 1]) }
    }

    // Read the decimal digits independently of the writer, excluding the
    // brackets, type suffix or temporary prefix for this exact source.
    pub open spec fn spells(s: Seq<u8>, key: (int, int)) -> bool {
        let (kind, value) = key;
        let prefix = if kind == 0 { seq![b'x', b'['] }
            else if kind == 2 { seq![b't'] } else { Seq::empty() };
        let suffix = if kind == 0 { seq![b']'] }
            else if kind == 1 { seq![b'u', b'6', b'4'] } else { Seq::empty() };
        let i = prefix.len() as int;
        let j = s.len() - suffix.len();
        &&& i < j
        &&& ext_equal(s.take(i), prefix)
        &&& ext_equal(s.skip(j), suffix)
        &&& (i + 1 < j ==> s[i] != b'0')
        &&& decimal_read(s.subrange(i, j), 0, value)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source <= 4, prior <= 5,
    ensures r.0 == (prior == source), r.1 <= 3, (r.1 as int, r.2 as int) == field_key(args, id, source),
))]
fn statement_field(args: [Atom; 4], id: usize, source: u64, prior: u64) -> (bool, u64, u64) {
    let (a, b, c, d) = (key(args[0]), key(args[1]), key(args[2]), key(args[3]));
    let (_, [reuse, kind, value]) = generated_rust::omega_field([
        source, prior, id as u64, a.0, a.1, b.0, b.1, c.0, c.1, d.0, d.1,
    ]);
    (reuse == 1, kind, value)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires kind <= 3,
    ensures final(out)@.take(old(out)@.len() as int) == old(out)@,
        old(out)@.len() < final(out)@.len(),
        spells(final(out)@.skip(old(out)@.len() as int), (kind as int, value as int)),
))]
fn write_field(out: &mut Vec<u8>, kind: u64, value: u64) {
    let (_, [p, a, b, q, c, d, e]) = generated_rust::omega_operand([kind]);
    let left = [a as u8, b as u8];
    let right = [c as u8, d as u8, e as u8];
    let (digits, at) = decimal(value as u128, false);
    out.extend_from_slice(&left[..p as usize]);
    out.extend_from_slice(&digits[at..]);
    out.extend_from_slice(&right[..q as usize]);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = out@.skip(old(out)@.len() as int);
        assert(ext_equal(out@.take(old(out)@.len() as int), old(out)@));
        assert(ext_equal(s.subrange(p as int, s.len() - q), digits@.skip(at as int)));
        assert(s[p as int] == digits[at as int]);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures spells(r@, rust_key(a)),
))]
pub fn rust_operand(a: Atom) -> Vec<u8> {
    let (kind, n) = key(a);
    let mut out = Vec::new();
    write_field(&mut out, kind, n);
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(out@.skip(0), out@)); }
    out
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Statements {
        pub open spec fn bound(&self, id: usize, j: int, text: Seq<u8>, span: (usize, usize)) -> bool {
            &&& span.0 < span.1 <= text.len()
            &&& spells(text.subrange(span.0 as int, span.1 as int),
                       field_key(self.args, id, self.sources[j]))
        }
    }
}

impl Statements {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i < 3,
        ensures r == self.rows[i as int],
    ))]
    fn row(&self, i: usize) -> [u64; 3] {
        let [a,b,c] = self.rows[0];
        let [e,f,g] = self.rows[1];
        let [j,k,l] = self.rows[2];
        generated_rust::omega_statement_row([i as u64, a,b,c, e,f,g, j,k,l]).1
    }

    // Adjacent fields may share a spelling only when the generated
    // plan identifies the same source. Sentinel 5 begins a fresh span.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            forall|j: int| 0 <= j < self.fields ==>
                self.bound(id, j, final(text)@, #[trigger] r[j]),
            forall|j: int| 0 < j < self.fields && self.sources[j] == self.sources[j-1]
                ==> #[trigger] r[j] == r[j-1],
    ))]
    pub fn bind(&self, id: usize, text: &mut Vec<u8>) -> [(usize, usize); 7] {
        text.clear();
        let mut spans = [(0usize, 0usize); 7];
        let mut prior = 5u64;
        let mut i = 0usize;
        while i < self.fields {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                verus_proof_expr!(i <= self.fields <= 7),
                verus_proof_expr!(prior == if i == 0 { 5u64 } else { self.sources[i-1] }),
                verus_proof_expr!(forall|j: int| 0 <= j < i ==>
                    self.bound(id, j, text@, #[trigger] spans[j])),
                verus_proof_expr!(forall|j: int| 0 < j < i && self.sources[j] == self.sources[j-1]
                    ==> #[trigger] spans[j] == spans[j-1]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.fields - i,));
            let source = self.sources[i];
            let (reuse, kind, value) = statement_field(self.args, id, source, prior);
            if reuse {
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.bound(id, i-1, text@, spans[i-1])); }
                spans[i] = spans[i-1];
            } else {
                let start = text.len();
                write_field(text, kind, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| 0 <= j < i implies
                        self.bound(id, j, text@, #[trigger] spans[j]) by {
                        let (a, b) = spans[j];
                        assert(ext_equal(text@.subrange(a as int, b as int), text@.take(start as int).subrange(a as int, b as int)));
                    }
                    assert(ext_equal(text@.subrange(start as int, text@.len() as int), text@.skip(start as int)));
                }
                spans[i] = (start, text.len());
            }
            prior = source;
            i += 1;
        }
        spans
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum TraceError {
    Predicate,
    Operand,
    Overflow,
    Carry,
}


#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn source_value(a: Atom, inputs: &[u64], temps: Seq<u64>) -> Option<u64> {
        match a {
            Atom::Const(v) => Some(v),
            Atom::Param(i) => if i < inputs.len() { Some(inputs@[i as int]) } else { None },
            Atom::Temp(i) => if i < temps.len() { Some(temps[i as int]) } else { None },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == source_value(a, inputs, temps@),
))]
pub fn concrete(a: Atom, inputs: &[u64], temps: &[u64]) -> Option<u64> {
    let (source,n) = operand_source(a,inputs.len(),temps.len());
    read_source(source,n,n,inputs,temps)
}

#[cfg(verus_keep_ghost)]
verus! {
    impl TraceStep {
        pub closed spec fn ready(&self) -> bool {
            &&& self.record <= 6
            &&& match self.record {
                0 | 1 => self.count == 2 && self.output == 0 && self.sub == (self.record == 1),
                2 | 3 | 5 => self.count == 3 && 2 <= self.output <= 3
                    && (self.record != 5 ==> self.sub == (self.record == 3)),
                4 => self.count == 4 && self.output == 1 && !self.sub,
                _ => true,
            }
        }

        pub closed spec fn plans(&self, n: Node, predicate: bool, seen: bool) -> bool {
            &&& self.ready()
            &&& (self.record == 6) == (predicate && !predicate_node(n))
            &&& self.record != 6 ==> match n {
                Node::Binary(op,x,y) => self.args[0] == x && self.args[1] == y
                    && self.record == (op == Op::Sub) as int,
                Node::Select { left,right,yes,no } => self.record == 4
                    && self.args == [left,right,yes,no],
                Node::Limb { op,x,y,carry,high } => self.args[0] == x && self.args[1] == y
                    && self.args[2] == carry && self.output == 2 + high as int
                    && self.sub == (op == Op::Sub)
                    && self.record == if seen && !predicate { 5int } else { 2 + (op == Op::Sub) as int },
            }
        }
    }
}

impl Emission {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.kind <= 4, self.statement <= 4,
        ensures r.ready(),
            forall|n:Node| #[trigger] self.emits(n,false) ==> r.plans(n,predicate,seen),
    ))]
    pub fn step(&self, predicate: bool, seen: bool) -> TraceStep {
        let (_, [record, count, output, sub]) = generated_word::omega_trace_kind([
            self.kind, self.statement, predicate as u64, seen as u64,
        ]);
        TraceStep { args: self.args, record, count, output, sub: sub == 1 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ({
        let exact = if sub { x - y } else { x + y };
        &&& r[0] + 18446744073709551616int * r[1] == 18446744073709551616int + exact
        &&& r[0] == exact % 18446744073709551616int
        &&& r[1] == (if exact < 0 { 0int } else if exact > u64::MAX { 2int } else { 1int })
    }),
))]
pub(crate) fn trace_word(sub: bool, x: u64, y: u64) -> [u64;2] {
    generated_word::omega_trace_word([sub as u64,x,1,y,0]).1
}

impl TraceStep {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i < 4,
        ensures r == if i < self.count { source_value(self.args[i as int],inputs,temps@) } else { Some(0u64) },
    ))]
    fn input(&self, i: usize, inputs: &[u64], temps: &[u64]) -> Option<u64> {
        if (i as u64) < self.count { concrete(self.args[i],inputs,temps) } else { Some(0) }
    }

    // The unused slots in ordered() need not denote valid inputs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures ({
            let x = source_value(self.args[0], inputs, old(temps)@);
            let y = source_value(self.args[1], inputs, old(temps)@);
            let a = source_value(self.args[2], inputs, old(temps)@);
            let b = source_value(self.args[3], inputs, old(temps)@);
            let valid = self.record != 6;
            let bound = x.is_some() && y.is_some() && (self.count == 2 || a.is_some())
                && (self.count != 4 || b.is_some());
            let op = if !self.sub { Op::Add } else { Op::Sub };
            let (l, h) = (x.unwrap(), y.unwrap());
            let exact = if op == Op::Add { l + h } else { l - h };
            let limb = self.count == 3;
            let bad = self.count == 2 && !(0 <= exact <= u64::MAX);
            let carry = limb && a.unwrap() > 1;
            &&& (r == Err(TraceError::Predicate)) == !valid
            &&& (r == Err(TraceError::Operand)) == (valid && !bound)
            &&& (r == Err(TraceError::Carry)) == (valid && bound && carry)
            &&& (r == Err(TraceError::Overflow)) == (valid && bound && bad)
            &&& r.is_ok() == (valid && bound && !bad && !carry)
            &&& r.is_err() ==> final(temps)@ == old(temps)@ && final(cells)@ == old(cells)@
            &&& r.is_ok() ==> {
                let write = final(temps)@.last();
                let k = old(cells)@.len() as int;
                let n = final(cells)@.len() - k;
                let pair = final(cells)@.skip(k);
                &&& final(temps)@ == old(temps)@.push(write)
                &&& final(cells)@.take(k) == old(cells)@
                &&& if self.count == 2 {
                    n == 1 && write == exact && pair[0] == (Cell { op, x: l, y: h })
                } else if self.count == 4 {
                    n == 2 && write == pair[1].x
                    && pair[0] == (Cell { op: Op::Sub, x: h, y: l })
                    && pair[1] == (Cell { op: Op::Add, x: if l <= h { a.unwrap() } else { b.unwrap() }, y: 0 })
                } else {
                    &&& write == word_output(op, Some(self.output == 3), l, h, a.unwrap())
                    &&& if self.record == 5 { n == 0 } else {
                        n == 2 && pair[0] == (Cell { op, x: l, y: h })
                        && pair[1].op == op && pair[1].y == a.unwrap()
                        && pair[1].x == (if op == Op::Add { l + h } else { l - h }) % 18446744073709551616int
                    }
                }
            }
        }),
    ))]
    pub(crate) fn trace(&self, inputs: &[u64], temps: &mut Vec<u64>,
                        cells: &mut Vec<Cell>) -> Result<(), TraceError>
    {
        if self.record == 6 { return Err(TraceError::Predicate); }
        let Some(x) = self.input(0,inputs,temps) else { return Err(TraceError::Operand) };
        let Some(y) = self.input(1,inputs,temps) else { return Err(TraceError::Operand) };
        let Some(a) = self.input(2,inputs,temps) else { return Err(TraceError::Operand) };
        let Some(b) = self.input(3,inputs,temps) else { return Err(TraceError::Operand) };
        let [base,first] = trace_word(self.sub,x,y);
        let [low,second] = trace_word(self.sub,base,a);
        let (_, [n, s, l, r, t, pick, q]) =
            generated_emit::omega_proof_cells([self.record, x, y, a, b, base]);
        let (_, [code, write]) = generated_word::omega_trace_value([
            self.output, first, low, second, a, pick,
        ]);
        match code {
            0 => (),
            1 => return Err(TraceError::Overflow),
            _ => return Err(TraceError::Carry),
        }
        if n > 0 { cells.push(Cell { op: if s == 0 { Op::Add } else { Op::Sub }, x: l, y: r }); }
        if n > 1 { cells.push(Cell { op: if t == 0 { Op::Add } else { Op::Sub }, x: pick, y: q }); }
        temps.push(write);
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn pin(id: u64, a: bool, b: bool, c: bool, d: bool, e: bool) -> bool {
        match id { 1 => a, 2 => b, 3 => c, 4 => d, _ => e }
    }

    pub open spec fn gate_value(l: u64, r: u64, a: bool, b: bool, c: bool, d: bool, e: bool) -> bool {
        let x = pin(l,a,b,c,d,e);
        let y = pin(r,a,b,c,d,e);
        if l == 0 { y } else if r == 0 { !x } else { !(x && y) }
    }

    pub open spec fn evaluate(p: [u64;8], a: bool, b: bool) -> bool {
        let c = gate_value(p[0],p[1],a,b,false,false,false);
        let d = gate_value(p[2],p[3],a,b,c,false,false);
        let e = gate_value(p[4],p[5],a,b,c,d,false);
        if p[2] == 0 && p[3] == 0 { c }
        else if p[4] == 0 && p[5] == 0 { d }
        else if p[6] == 0 && p[7] == 0 { e }
        else { gate_value(p[6],p[7],a,b,c,d,e) }
    }

    pub open spec fn correct(p: [u64;8], op: u8, a: u16, b: u16, x: bool, y: bool) -> bool {
        (a == 1 ==> !x) && (a == 2 ==> x) &&
        (b == 1 ==> !y) && (b == 2 ==> y) && (a == b ==> x == y)
        ==> evaluate(p,x,y) == match op {
            0 => !x, 1 => x && y, 2 => x || y, _ => x != y,
        }
    }
}

// Interpret a completed circuit at any fixed input. The host supplies the
// NAND table, its exact complements and storage for substitution records.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait GateTrace {
        spec fn levels(&self) -> Seq<bool>;
    }

    pub open spec fn levels_ok(t: Seq<bool>) -> bool {
        t.len() == 65536 && !t[1] && t[2]
    }

    pub open spec fn logic(op: u8, x: bool, y: bool) -> bool {
        match op { 0 => !x, 1 => x && y, 2 => x || y, _ => x != y }
    }

    proof fn extend_gate(p: [u64;8], s: [u16;7], n: int, t: Seq<bool>, z: u16,
        l: u64, r: u64, after: [u16;7])
        requires
            gate_prefix(p,s,n,t), 2 <= n < 6, l == p[(n-2)*2], r == p[(n-2)*2+1],
            l <= n, r <= n, l != 0 || r != 0,
            after@ == s@.update(n+1,z),
            t[z as int] == (if l == 0 { t[s[r as int] as int] }
                else if r == 0 { !t[s[l as int] as int] }
                else { !(t[s[l as int] as int] && t[s[r as int] as int]) }),
        ensures gate_prefix(p,after,n+1,t),
    {
        let x = t[s[1] as int];
        let y = t[s[2] as int];
        let c = if n >= 3 { t[s[3] as int] } else { false };
        let d = if n >= 4 { t[s[4] as int] } else { false };
        let e = if n >= 5 { t[s[5] as int] } else { false };
        assert(t[z as int] == gate_value(l,r,x,y,c,d,e));
        if n == 2 {} else if n == 3 {} else if n == 4 {} else {}
    }

    pub open spec fn gate_prefix(p: [u64;8], s: [u16;7], last: int, t: Seq<bool>) -> bool {
        let x = t[s[1] as int];
        let y = t[s[2] as int];
        let c = t[s[3] as int];
        let d = t[s[4] as int];
        let e = t[s[5] as int];
        &&& 2 <= last <= 6
        &&& last >= 3 ==> c == gate_value(p[0],p[1],x,y,false,false,false)
        &&& last >= 4 ==> (p[2] != 0 || p[3] != 0) && d == gate_value(p[2],p[3],x,y,c,false,false)
        &&& last >= 5 ==> (p[4] != 0 || p[5] != 0) && e == gate_value(p[4],p[5],x,y,c,d,false)
        &&& last >= 6 ==> (p[6] != 0 || p[7] != 0) && t[s[6] as int] == gate_value(p[6],p[7],x,y,c,d,e)
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait GateTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> GateTrace for T {}

pub(crate) trait GateHost: GateTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires levels_ok(old(self).levels()),
        ensures r.is_ok() ==> {
            let v = old(self).levels();
            &&& final(self).levels() == v
            &&& r.unwrap() != 0 && v[r.unwrap() as int] == !(v[a as int] && v[b as int])
        },
    ))]
    fn nand(&mut self, a: u16, b: u16) -> Result<u16,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires levels_ok(self.levels()),
        ensures r != 0 ==> self.levels()[r as int] != self.levels()[x as int],
    ))]
    fn complement(&self, x: u16) -> u16;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires site[0] == site[4], 2 < site[1] < site[2] < site[3] < site[4],
        ensures final(self).levels() == old(self).levels(),
    ))]
    fn save_site(&mut self, site: [u16;5]);
}

#[cfg_attr(verus_keep_ghost, verus_spec(z =>
    requires l <= 5, r <= 5, levels_ok(old(host).levels()),
    ensures z.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t
        &&& z.unwrap().is_none() == (l == 0 && r == 0)
        &&& z.unwrap().is_some() ==> {
            let a = t[x as int];
            let b = t[y as int];
            t[z.unwrap().unwrap() as int] == if l == 0 { b } else if r == 0 { !a } else { !(a && b) }
        }
    },
))]
#[inline]
fn gate_pair<H: GateHost>(host: &mut H, l: u64, r: u64, x: u16, y: u16)
    -> Result<Option<u16>,String>
{
    let (_, [action]) = generated::omega_gate_action([l,r]);
    let z = match action {
        0 => return Ok(None),
        1 => y,
        2 => match inverse(x,host.complement(x)) {
            Some(w) => w,
            None => host.nand(x,x)?,
        },
        _ => host.nand(x,y)?,
    };
    Ok(Some(z))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires op <= 3, levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t
        &&& t[r.unwrap() as int] == logic(op,t[a as int],t[b as int])
    },
))]
pub(crate) fn emit_gate<H: GateHost>(host: &mut H, op: u8, a: u16, b: u16) -> Result<u16,String> {
    let p = gate_plan(op,a,b);
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = host.levels();
        assert(correct(p,op,a,b,t[a as int],t[b as int]));
    }
    let mut slots = [0,a,b,0,0,0,0];
    let mut last: usize = 2;
    while last < 6 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(gate_prefix(p,slots,last as int,host.levels())),
            verus_proof_expr!(correct(p,op,a,b,host.levels()[a as int],host.levels()[b as int])),
            verus_proof_expr!(slots[1] == a && slots[2] == b),
            verus_proof_expr!(p[0] <= 2 && p[1] <= 2 && (p[0] != 0 || p[1] != 0)),
            verus_proof_expr!(p[2] <= 3 && p[3] <= 3 && p[4] <= 4 && p[5] <= 4 && p[6] <= 5 && p[7] <= 5),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((6-last,));
        let i = (last-2)*2;
        let l = p[i];
        let r = p[i+1];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(l <= last && r <= last) by {
                if last == 2 {} else if last == 3 {} else if last == 4 {} else {}
            }
        }
        let Some(z) = gate_pair(host,l,r,slots[l as usize],slots[r as usize])? else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = host.levels();
                assert(3 <= last <= 5);
                assert(t[slots[last as int] as int] == evaluate(p,t[a as int],t[b as int]));
            }
            return Ok(slots[last]);
        };
        #[cfg(verus_keep_ghost)]
        let before = slots;
        last += 1;
        slots[last] = z;
        #[cfg(verus_keep_ghost)]
        proof! {
            extend_gate(p,before,last-1,host.levels(),z,l,r,slots);
        }
    }
    let z = slots[last];
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = host.levels();
        assert(gate_prefix(p,slots,last as int,t));
        assert(last == 6);
        assert(t[z as int] == evaluate(p,t[a as int],t[b as int]));
        assert(correct(p,op,a,b,t[a as int],t[b as int]));
    }
    if let Some(site) = xor_site(op,last,a,b,slots[3],slots[4],z) {
        host.save_site(site);
    }
    Ok(z)
}

/// A pair may only read input slots or already produced wires.
#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    requires op <= 3,
    ensures
        p[0] <= 2 && p[1] <= 2 && (p[0] != 0 || p[1] != 0),
        p[2] <= 3 && p[3] <= 3 && p[4] <= 4 && p[5] <= 4 && p[6] <= 5 && p[7] <= 5,
        correct(p,op,a,b,false,false), correct(p,op,a,b,false,true),
        correct(p,op,a,b,true,false), correct(p,op,a,b,true,true),
        op == 3 && 2 < a && a == b ==> p == [1u64,2,1,3,2,3,4,5],
))]
pub fn gate_plan(op: u8, a: u16, b: u16) -> [u64; 8] {
    let (_, [route]) = generated::omega_gate_route([op as u64, a as u64, b as u64]);
    generated::omega_gate_plan([route]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn wire_at(b: Seq<u8>, i: int, v: u16) -> bool {
        0 <= i && i + 1 < b.len() && b[i] as int + 256 * (b[i+1] as int) == v as int
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == v / 256, r[1] == v % 256,
))]
fn parts(v: u16) -> [u64; 2] {
    [(v / 256) as u64, (v % 256) as u64]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures wire_at(r@, 0, w), r[0] == w % 256, r[1] == w / 256,
))]
pub fn wire_record(w: u16) -> [u8; 2] {
    let (_, [a,b]) = generated::omega_wire_record(parts(w));
    [a as u8, b as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures wire_at(r@, 0, a), wire_at(r@, 2, b),
))]
pub fn gate_record(a: u16, b: u16) -> [u8; 4] {
    let [ah, al] = parts(a);
    let [bh, bl] = parts(b);
    let (_, [w,x,y,z]) = generated::omega_gate_record([ah,al,bh,bl]);
    [w as u8, x as u8, y as u8, z as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == b'O', r[1] == b'C', r[2] == b'0', r[3] == b'1',
        wire_at(r@, 4, inputs), wire_at(r@, 6, gates),
        wire_at(r@, 8, filter), wire_at(r@, 10, bad),
))]
pub fn oc_header(inputs: u16, gates: u16, filter: u16, bad: u16) -> [u8; 12] {
    let [ih, il] = parts(inputs);
    let [gh, gl] = parts(gates);
    let [fh, fl] = parts(filter);
    let [bh, bl] = parts(bad);
    let (_, [a,b,c,d,e,f,g,h,i,j,k,l]) =
        generated::omega_oc_header([ih,il,gh,gl,fh,fl,bh,bl]);
    [a as u8,b as u8,c as u8,d as u8,e as u8,f as u8,
     g as u8,h as u8,i as u8,j as u8,k as u8,l as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == [b'O', b'S', b'0', b'1'],
))]
pub fn os_header() -> [u8; 4] {
    let (_, [a,b,c,d]) = generated::omega_magic([1]);
    [a as u8, b as u8, c as u8, d as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures wire_at(r@, 0, s[0]), wire_at(r@, 2, s[1]), wire_at(r@, 4, s[2]),
        wire_at(r@, 6, s[3]), wire_at(r@, 8, s[4]),
))]
pub fn site_record(s: [u16; 5]) -> [u8; 10] {
    let [ih, il] = parts(s[0]);
    let [xh, xl] = parts(s[1]);
    let [nh, nl] = parts(s[2]);
    let [th, tl] = parts(s[3]);
    let [zh, zl] = parts(s[4]);
    let (_, [a,b,c,d,e,f,g,h,i,j]) =
        generated::omega_site_record([ih,il,xh,xl,nh,nl,th,tl,zh,zl]);
    [a as u8,b as u8,c as u8,d as u8,e as u8,f as u8,g as u8,h as u8,i as u8,j as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures w == 256 * r.0 + r.1, r.1 < 256,
))]
fn split_byte(w: u64) -> (u64, u64) {
    (w / 256, w % 256)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn witness_at(b: Seq<u8>, i: int, w: u64) -> bool {
        let p = 8 * i;
        0 <= p && p + 7 < b.len() &&
        w == b[p] + b[p+1]*256 + b[p+2]*65536 + b[p+3]*16777216 +
            b[p+4]*4294967296 + b[p+5]*1099511627776 +
            b[p+6]*281474976710656 + b[p+7]*72057594037927936
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures witness_at(r@, 0, w),
))]
pub fn witness_record(w: u64) -> [u8; 8] {
    let (q, b0) = split_byte(w);
    let (q, b1) = split_byte(q);
    let (q, b2) = split_byte(q);
    let (q, b3) = split_byte(q);
    let (q, b4) = split_byte(q);
    let (q, b5) = split_byte(q);
    let (b7, b6) = split_byte(q);
    let (_, [a,b,c,d,e,f,g,h]) = generated::omega_witness_record([b7,b6,b5,b4,b3,b2,b1,b0]);
    [a as u8,b as u8,c as u8,d as u8,e as u8,f as u8,g as u8,h as u8]
}

/// OS01 header and bindings for rule wires 3 through 6 of a full XOR.
#[cfg_attr(verus_keep_ghost, verus_spec(s =>
    requires op <= 3, last <= 6,
    ensures
        s.is_some() == (op == 3 && last == 6 && a == b && 2 < a < neg < taut < out),
        s.is_some() ==> s.unwrap() == [out, b, neg, taut, out],
))]
pub fn xor_site(op: u8, last: usize, a: u16, b: u16, neg: u16, taut: u16, out: u16) -> Option<[u16; 5]> {
    let (_, [id, x, n, t, z]) = generated_rewrite::omega_xor_site([
        op as u64, last as u64, a as u64, b as u64, neg as u64, taut as u64, out as u64,
    ]);
    if id == 0 { None } else { Some([id as u16, x as u16, n as u16, t as u16, z as u16]) }
}

/// Take the largest pending OS01 site only at its own output gate.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires z > 0, remaining <= 65535,
    ensures
        r.is_none() == (remaining > 0 && (last == 0 || x == 0 || last > z)),
        r.is_some() ==> r.unwrap().0 <= remaining,
        r.is_some() && remaining > 0 && last == z ==>
            r.unwrap().0 + 1 == remaining && r.unwrap().1 == x,
        r.is_some() && (remaining == 0 || last < z) ==> r.unwrap() == (remaining, 0u16),
        r.is_some() ==> (r.unwrap().1 != 0) == (remaining > 0 && last == z),
))]
pub fn pull_site(z: u16, remaining: usize, last: u16, x: u16) -> Option<(usize, u16)> {
    let (_, [valid, next, input]) = generated_rewrite::omega_pull_site([
        z as u64, remaining as u64, last as u64, x as u64,
    ]);
    if valid == 0 { None } else { Some((next as usize, input as u16)) }
}

// Only unresolved gates use this marker. Their final image is zero
// (discarded), wire 1 (false), or the output of a rebuilt NAND.
pub const REBUILD: u16 = 2;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r[0] == REBUILD) == (site == 0 && live),
        (r[0] == 0) == (site == 0 && !live),
        (r[0] == 1) == (site != 0),
        site != 0 ==> r[1] == site && r[2] == 0,
        site == 0 && live ==> r[1] == a && r[2] == b,
        site == 0 && !live ==> r[1] == 0 && r[2] == 0,
        r[1] <= a || r[1] <= site, r[2] <= b,
))]
pub fn rewire(a: u16, b: u16, site: u16, live: bool) -> [u16; 3] {
    let (_, [mode, x, y]) = generated_rewrite::omega_rewire([a as u64, b as u64, site as u64, live as u64]);
    [mode as u16, x as u16, y as u16]
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn borrow_value(p: [u64; 10], x: bool, y: bool, bin: bool) -> bool {
        if p[0] == 0 { bin } else {
            let s = seq![false, x, y, bin];
            let s = s.push(!(s[p[0] as int] && s[p[1] as int]));
            let s = s.push(!(s[p[2] as int] && s[p[3] as int]));
            let s = s.push(!(s[p[4] as int] && s[p[5] as int]));
            let s = s.push(!(s[p[6] as int] && s[p[7] as int]));
            !(s[p[8] as int] && s[p[9] as int])
        }
    }
}

/// Wire 1 is false. Every pair reads only inputs or earlier NAND results.
#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    requires bin > 0,
    ensures
        p[0] <= 3 && 1 <= p[1] <= 3 && 1 <= p[2] <= 4 && 1 <= p[3] <= 4,
        1 <= p[4] <= 5 && 1 <= p[5] <= 5 && 1 <= p[6] <= 6 && 1 <= p[7] <= 6,
        1 <= p[8] <= 7 && 1 <= p[9] <= 7,
        forall|x: bool, y: bool, b: bool|
            (bin == 1 ==> !b) && (right == 1 ==> !y) && (left == right ==> x == y) ==>
            #[trigger] borrow_value(p, x, y, b) == ((x as int) < (y as int) + (b as int)),
))]
pub fn borrow_gates(left: u16, right: u16, bin: u16) -> [u64; 10] {
    generated::omega_borrow_gates([left as u64, right as u64, bin as u64]).1
}

// Wires 0..3 hold the filter, guard, negated guard and disjunction
// of violations. Lists 0..3 are requires, guard, post and otherwise.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn branch_faults(
        p: [u64;51], active: bool, failed: bool, local: bool, post: bool, otherwise: bool,
    ) -> Seq<bool> {
        let wires = seq![true, active, !active, failed];
        let mismatches = seq![false, false, post, otherwise];
        seq![
            wires[p[25] as int] && failed,
            wires[p[30] as int] && !wires[p[29] as int],
            p[38] != 0 && wires[p[40] as int] && local,
            wires[p[45] as int] && mismatches[p[44] as int],
            wires[p[50] as int] && mismatches[p[49] as int],
        ]
    }

    pub(crate) trait WireTrace {
        spec fn calls(&self) -> Seq<(u64,u64,u64,u64)>;
    }

    pub open spec fn expand_row(p: Seq<u64>, k: int, end: int) -> Seq<(u64,u64,u64,u64)>
        decreases end
    {
        if end <= p[k+1] { Seq::empty() }
        else { expand_row(p,k,end-1).push((p[k],(end-1) as u64,p[k+3],p[k+4])) }
    }

    pub open spec fn wire_calls(p: Seq<u64>, end: int) -> Seq<(u64,u64,u64,u64)>
        decreases end
    {
        if end < 5 { Seq::empty() }
        else { wire_calls(p,end-5) + expand_row(p,end-5,p[end-3] as int) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    ensures
        (p[0] != 0) == (1 <= inputs <= 1023 && prefix <= nodes),
        p[0] != 0 ==> p[0] == inputs && p[0] * 64 + 2 <= u16::MAX,
        p@.subrange(1,16) == seq![10u64,0,prefix as u64,1,0,
            1,0,sizes[0] as u64,0,0, 1,0,sizes[1] as u64,1,1],
        p@.subrange(16,31) == seq![8u64,0,1,1,2, 5,0,sizes[1] as u64,1,1, 9,0,1,3,2],
        p@.subrange(31,41) == seq![10u64,prefix as u64,nodes as u64,0,0, 6,0,checks as u64,0,1],
        p@.subrange(41,51) == seq![7u64,0,sizes[2] as u64,2,1, 7,0,sizes[3] as u64,3,2],
        forall|on:bool, failed:bool, local:bool, yes:bool, no:bool|
            #[trigger] branch_faults(p,on,failed,local,yes,no) == seq![
                on && failed, !on && !failed, on && checks > 0 && local, on && yes, !on && no,
            ],
))]
pub(crate) fn obligations(inputs: usize, prefix: usize, nodes: usize, checks: usize,
    sizes: [usize;4]) -> [u64;51]
{
    generated_wiring::omega_obligations([
        inputs as u64, prefix as u64, nodes as u64, checks as u64,
        sizes[0] as u64,sizes[1] as u64,sizes[2] as u64,sizes[3] as u64,
    ]).1
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait WireTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> WireTrace for T {}

pub(crate) trait WireHost: WireTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).calls() == old(self).calls().push((op,i,a,b)),
    ))]
    fn execute(&mut self, op: u64, i: u64, a: u64, b: u64) -> Result<(),String>;
}

// The table consists of complete five-field rows. No expanded list is allocated.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p.len() % 5 == 0,
    ensures r.is_ok() ==> final(host).calls() == old(host).calls() + wire_calls(p@,p.len() as int),
))]
pub(crate) fn run_wires<H: WireHost>(host: &mut H, p: &[u64]) -> Result<(),String> {
    let mut k: usize = 0;
    while k < p.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            k <= p.len(), k % 5 == 0, p.len() % 5 == 0,
            verus_proof_expr!(host.calls() == old(host).calls() + wire_calls(p@,k as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((p.len()-k,));
        let mut i = p[k+1];
        while i < p[k+2] {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(k+5 <= p.len()), k % 5 == 0, p.len() % 5 == 0,
                verus_proof_expr!(p[k as int+1] <= i && (i == p[k as int+1] || i <= p[k as int+2])),
                verus_proof_expr!(host.calls() == old(host).calls() +
                    wire_calls(p@,k as int) + expand_row(p@,k as int,i as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((u64::MAX-i,));
            host.execute(p[k],i,p[k+3],p[k+4])?;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(expand_row(p@,k as int,i as int) == expand_row(p@,k as int,p[k as int+2] as int));
            assert(ext_equal(host.calls(), old(host).calls() + wire_calls(p@,k+5)));
        }
        k += 5;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn available_wire(a: Atom, len: nat) -> bool {
        match a {
            Atom::Param(i) => i < 1023,
            Atom::Temp(i) => i < len,
            _ => true,
        }
    }

    pub open spec fn pin_vector(a: Atom, w: [u16;64]) -> bool {
        forall|j:int| 0 <= j < 64 ==> routed_pin(a,j,#[trigger] w[j])
    }

    pub open spec fn pins(a: Atom, table: Seq<[u16;64]>) -> [u16;64] {
        match a {
            Atom::Temp(i) => table[i as int],
            _ => choose|w:[u16;64]| pin_vector(a,w),
        }
    }

    pub open spec fn routed_pin(a: Atom, n: int, pin: u16) -> bool {
        match a {
            Atom::Param(i) => pin == 3 + 64 * i + n,
            Atom::Const(k) => pin == 1 + ((k >> n) & 1u64),
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match a {
        Atom::Param(i) => i < 1023,
        Atom::Temp(i) => i < table.len(),
        _ => true,
    },
    ensures r == pins(a,table@), match a {
        Atom::Temp(i) => r == table[i as int],
        _ => forall|j:int| 0 <= j < 64 ==> routed_pin(a,j,#[trigger] r[j]),
    },
))]
pub(crate) fn operand_wires(a: Atom, table: &[[u16;64]]) -> [u16;64] {
    // The caller already knows the operand exists. Keep the OC01 word cap.
    checked_wires(a,usize::MAX,table).unwrap()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == wire_arg(a,inputs,table.len() as nat),
        r.is_some() ==> r.unwrap() == pins(a,table@),
        r.is_some() ==> match a {
            Atom::Temp(i) => r.unwrap() == table[i as int],
            _ => pin_vector(a,r.unwrap()),
        },
))]
pub(crate) fn checked_wires(a: Atom, inputs: usize, table: &[[u16;64]]) -> Option<[u16;64]> {
    let (tag,n) = key(a);
    let (_, [source]) = generated_body::omega_wire_source([tag,n,inputs as u64,table.len() as u64]);
    let (_, [literal,offset,value]) = generated_word::omega_pin_location([source,n]);
    match source {
        0 => return None,
        3 => return Some(table[value as usize]),
        _ => (),
    }
    let mut out = [0u16;64];
    let mut i: usize = 0;
    while i < 64 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 64,
            verus_proof_expr!(offset <= 65408 && match a {
                Atom::Const(n) => literal == 1 && value == n,
                Atom::Param(n) => literal == 0 && offset == 64 * n,
                _ => false,
            }),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> routed_pin(a,j,#[trigger] out[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((64-i,));
        let bit = (value >> i) & 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(bit <= 1) by(bit_vector) requires bit == ((value >> i) & 1u64); }
        let (_, [wire]) = generated::omega_input_wire([literal,offset,i as u64,bit]);
        out[i] = wire as u16;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pin_vector(a,out));
        assert(exists|w:[u16;64]| pin_vector(a,w));
        let actual = pins(a,table@);
        assert forall|j:int| 0 <= j < 64 implies #[trigger] out[j] == actual[j] by {
            assert(routed_pin(a,j,actual[j]));
        }
        assert(ext_equal(out,actual));
    }
    Some(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r.1[0] == 3) == (predicate && !matches!(node,
            Node::Limb { op: Op::Sub, high: true, .. })),
        r.1[0] != 3 ==> match node {
            Node::Binary(op, x, y) => r.0[0] == x && r.0[1] == y &&
                ext_equal(r.1, [0u64, (op == Op::Sub) as u64, 0, 1, 0, 2, 0, 0, (op == Op::Sub && x == y) as u64]),
            Node::Limb { op, x, y, carry, high } =>
                r.0[0] == x && r.0[1] == y && r.0[2] == carry &&
                ext_equal(r.1, [1u64, (op == Op::Sub) as u64, high as u64, 0, 0, 3, 3, 0, 0]),
            Node::Select { left, right, yes, no } =>
                ext_equal(r.0, [left, right, yes, no]) &&
                ext_equal(r.1, [2u64, 0, 0, 0, (checks > 0) as u64, 4, 0, 1, 0]),
        },
))]
pub fn circuit_node(node: Node, predicate: bool, checks: usize) -> ([Atom; 4], [u64; 9]) {
    let (tag, a, b, c, d) = node.ordered();
    let (_, plan) = generated_ssa::omega_circuit_node([
        tag, predicate as u64, checks as u64, node.zero_source().is_some() as u64,
    ]);
    ([a, b, c, d], plan)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (r != 0) == (wire != 1),
        (r == 2) == (wire != 1 && same),
        (r == 3) == (wire != 1 && !same && choice),
        r <= 3,
))]
pub fn collect(wire: u16, same: bool, choice: bool) -> u64 {
    generated_wiring::omega_collect([wire as u64, same as u64, choice as u64]).1[0]
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn induction_checks(
        p: [u64; 49], x: u64, state: u64, guard: u64, step: u64, exit: u64, next: u64,
    ) -> Seq<bool> {
        let w = seq![x, state, p[1], guard, step, exit, next];
        let running = w[p[22] as int] <= w[p[23] as int];
        let branch = seq![false, running, !running, true];
        seq![
            w[p[12] as int] <= w[p[13] as int],
            branch[p[15] as int] && w[p[17] as int] > w[p[18] as int],
            branch[p[25] as int] && w[p[27] as int] < w[p[28] as int],
            branch[p[30] as int] && w[p[32] as int] <= w[p[33] as int],
            branch[p[35] as int] && w[p[37] as int] > w[p[38] as int],
            branch[p[45] as int] && w[p[47] as int] <= w[p[48] as int],
        ]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    ensures
        p[0] == 128 && p[1] == (if bound < invariant { bound } else { invariant }),
        p[2] == 6 && p[3] == 1,
        p@.subrange(4,19) == seq![1u64,0,pre as u64,0,0, 11,3,4,1,2, 14,3,4,0,2],
        p@.subrange(19,34) == seq![12u64,1,2,3,1, 15,1,2,1,4, 13,1,2,1,6],
        p@.subrange(34,49) == seq![14u64,1,2,6,2, 8,0,1,1,2, 13,2,3,5,1],
        forall|x:u64, s:u64, g:u64, d:u64, e:u64, n:u64|
            #[trigger] induction_checks(p,x,s,g,d,e,n) == seq![
                s <= bound && s <= invariant,
                x > bound || x > invariant,
                s >= g && s < d,
                s >= g && n >= s,
                s >= g && (n > bound || n > invariant),
                s < g && s >= e,
            ],
))]
pub fn induction(bound: u64, invariant: u64, pre: usize) -> [u64; 49] {
    generated_wiring::omega_induction([bound, invariant, pre as u64]).1
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn append_nand(w: Seq<bool>, i: int, a: int, b: int)
        requires 0 < i < w.len(), 0 < a < i, 0 < b < i, w[i] == !(w[a] && w[b]),
        ensures w.take(i+1) == w.take(i).push(!(w.take(i)[a] && w.take(i)[b])),
    {
        assert(ext_equal(w.take(i+1), w.take(i).push(w[i])));
    }

    proof fn close_nands(p: [u64; 10], w: Seq<bool>)
        requires w.len() == 9, !w[0], p[0] > 0,
            w.take(5) == w.take(4).push(!(w.take(4)[p[0] as int] && w.take(4)[p[1] as int])),
            w.take(6) == w.take(5).push(!(w.take(5)[p[2] as int] && w.take(5)[p[3] as int])),
            w.take(7) == w.take(6).push(!(w.take(6)[p[4] as int] && w.take(6)[p[5] as int])),
            w.take(8) == w.take(7).push(!(w.take(7)[p[6] as int] && w.take(7)[p[7] as int])),
            w.take(9) == w.take(8).push(!(w.take(8)[p[8] as int] && w.take(8)[p[9] as int])),
        ensures w[8] == borrow_value(p,w[1],w[2],w[3]),
    {
        assert(ext_equal(w.take(4), seq![false,w[1],w[2],w[3]]));
        assert(w.take(9)[8] == w[8]);
    }

    proof fn read_borrow(p: [u64; 10], s: [u16; 9], t: Seq<bool>)
        requires
            1 <= p[0] <= 3, 1 <= p[1] <= 3, 1 <= p[2] <= 4, 1 <= p[3] <= 4,
            1 <= p[4] <= 5, 1 <= p[5] <= 5, 1 <= p[6] <= 6, 1 <= p[7] <= 6,
            1 <= p[8] <= 7, 1 <= p[9] <= 7,
            forall|j:int| 4 <= j < 9 ==> {
                let k = 2*(j-4);
                t[#[trigger] s[j] as int] == !(t[s[p[k] as int] as int] && t[s[p[k+1] as int] as int])
            },
        ensures t[s[8] as int] == borrow_value(p,t[s[1] as int],t[s[2] as int],t[s[3] as int]),
    {
        hide(borrow_value);
        let w = Seq::new(9, |i:int| i != 0 && t[s[i] as int]);
        append_nand(w,4,p[0] as int,p[1] as int);
        append_nand(w,5,p[2] as int,p[3] as int);
        append_nand(w,6,p[4] as int,p[5] as int);
        append_nand(w,7,p[6] as int,p[7] as int);
        append_nand(w,8,p[8] as int,p[9] as int);
        close_nands(p,w);
    }
}

// The compact path emits raw NANDs, without the logical gate simplifications.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), input > 0,
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t && r.unwrap() > 0
        &&& t[r.unwrap() as int] ==
            ((t[x as int] as int) < (t[y as int] as int) + (t[input as int] as int))
    },
))]
pub(crate) fn emit_borrow<H: GateHost>(host: &mut H, x: u16, y: u16, input: u16)
    -> Result<u16,String>
{
    let p = borrow_gates(x,y,input);
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = host.levels();
        assert(borrow_value(p,t[x as int],t[y as int],t[input as int]) ==
            ((t[x as int] as int) < (t[y as int] as int) + (t[input as int] as int)));
    }
    if p[0] == 0 { return Ok(input); }
    let mut s = [0,x,y,input,0,0,0,0,0];
    let mut i: usize = 0;
    while i < 5 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 5,
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(s[1] == x && s[2] == y && s[3] == input),
            verus_proof_expr!(1 <= p[0] <= 3 && 1 <= p[1] <= 3 && 1 <= p[2] <= 4 && 1 <= p[3] <= 4),
            verus_proof_expr!(1 <= p[4] <= 5 && 1 <= p[5] <= 5 && 1 <= p[6] <= 6 && 1 <= p[7] <= 6),
            verus_proof_expr!(1 <= p[8] <= 7 && 1 <= p[9] <= 7),
            verus_proof_expr!(forall|j:int| 4 <= j < 4+i ==> {
                let k = 2*(j-4);
                &&& 0 < #[trigger] s[j]
                &&& host.levels()[s[j] as int] ==
                    !(host.levels()[s[p[k] as int] as int] && host.levels()[s[p[k+1] as int] as int])
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((5-i,));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(1 <= p[2*i] < 4+i && 1 <= p[2*i+1] < 4+i);
        }
        let z = host.nand(s[p[2*i] as usize],s[p[2*i+1] as usize])?;
        #[cfg(verus_keep_ghost)]
        let before = s;
        s[4+i] = z;
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = host.levels();
            assert forall|j:int| 4 <= j <= 4+i implies {
                let k = 2*(j-4);
                &&& 0 < #[trigger] s[j]
                &&& t[s[j] as int] == !(t[s[p[k] as int] as int] && t[s[p[k+1] as int] as int])
            } by {
                let k = 2*(j-4);
                assert(1 <= p[k] < j && 1 <= p[k+1] < j);
                if j < 4+i { assert(s[j] == before[j]); }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let t = host.levels();
        assert(s[4] > 0 && s[5] > 0 && s[6] > 0 && s[7] > 0 && s[8] > 0);
        read_borrow(p,s,t);
    }
    Ok(s[8])
}

pub type BitPlan = [u64; 23];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn filled(p: BitPlan, s: [u16;11], j: int, t: Seq<bool>) -> bool {
        let i = 2+3*(j-4);
        let l = p[i+1] as int;
        let r = p[i+2] as int;
        &&& p[i] <= 4 && l < j && r < j
        &&& t[s[j] as int] == (p[i] != 4 && logic(p[i] as u8,t[s[l] as int],t[s[r] as int]))
    }

    proof fn filled_bits(p: BitPlan, s: [u16;11], t: Seq<bool>)
        requires levels_ok(t), p[0] <= 10, p[1] <= 10, s[0] == 1,
            forall|j:int| 4 <= j < 11 ==> #[trigger] filled(p,s,j,t),
        ensures ordered_gates(p),
            (t[s[p[0] as int] as int], t[s[p[1] as int] as int]) ==
                bit_outputs(p,t[s[1] as int],t[s[2] as int],t[s[3] as int])
    {
        assert forall|i:int| 0 <= i < 7 implies
            #[trigger] p[2+3*i] <= 4 && p[3+3*i] < 4+i && p[4+3*i] < 4+i by {
            assert(filled(p,s,4+i,t));
        }
        let v = Seq::new(11, |i:int| t[s[i] as int]);
        assert(ext_equal(v.take(4),seq![false,t[s[1] as int],t[s[2] as int],t[s[3] as int]]));
        assert forall|end:int| 5 <= end <= 11 implies
            #[trigger] v.take(end) == v.take(end-1).push(bit_gate(p,2+3*(end-5),v.take(end-1))) by {
            let j = end-1;
            assert(filled(p,s,j,t));
            assert(v.take(j)[p[3+3*(j-4)] as int] == v[p[3+3*(j-4)] as int]);
            assert(v.take(j)[p[4+3*(j-4)] as int] == v[p[4+3*(j-4)] as int]);
            assert(v[j] == bit_gate(p,2+3*(j-4),v.take(j)));
            assert(ext_equal(v.take(j+1),v.take(j).push(v[j])));
        }
        assert(v.take(5) == v.take(4).push(bit_gate(p,2,v.take(4))));
        assert(v.take(6) == v.take(5).push(bit_gate(p,5,v.take(5))));
        assert(v.take(7) == v.take(6).push(bit_gate(p,8,v.take(6))));
        assert(v.take(8) == v.take(7).push(bit_gate(p,11,v.take(7))));
        assert(v.take(9) == v.take(8).push(bit_gate(p,14,v.take(8))));
        assert(v.take(10) == v.take(9).push(bit_gate(p,17,v.take(9))));
        assert(v.take(11) == v.take(10).push(bit_gate(p,20,v.take(10))));
        assert(ext_equal(v.take(11),v));
    }
}

// None denotes an invalid plan. A host failure instead propagates its original error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t
        &&& r.unwrap().is_some() == ordered_gates(*p)
        &&& r.unwrap().is_some() ==> {
            let z = r.unwrap().unwrap();
            (t[z.0 as int],t[z.1 as int]) == bit_outputs(*p,t[x as int],t[y as int],t[input as int])
        }
    },
))]
pub(crate) fn emit_bits<H: GateHost>(host: &mut H, p: &BitPlan, x: u16, y: u16, input: u16)
    -> Result<Option<(u16,u16)>,String>
{
    let mut slots = [1,x,y,input,1,1,1,1,1,1,1];
    let mut next: usize = 4;
    while next < 11 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            4 <= next, next <= 11,
            verus_proof_expr!(slots[0] == 1 && slots[1] == x && slots[2] == y && slots[3] == input),
            verus_proof_expr!(forall|j:int| 4 <= j < next ==>
                #[trigger] filled(*p,slots,j,host.levels())),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((11-next,));
        let i = 2+3*(next-4);
        let l = p[i+1];
        let r = p[i+2];
        let (_, [op]) = generated::omega_bit_action([p[i],l,r,(next-1) as u64]);
        if op == 5 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ordered_gates(*p) ==> p[i as int] <= 4 && l < next && r < next);
            }
            return Ok(None);
        }
        let left = slots[l as usize];
        let right = slots[r as usize];
        let out = if op == 4 { 1 } else { emit_gate(host,op as u8,left,right)? };
        #[cfg(verus_keep_ghost)]
        let before = slots;
        slots[next] = out;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 4 <= j < next+1 implies #[trigger] filled(*p,slots,j,host.levels()) by {
                if j < next { assert(filled(*p,before,j,host.levels())); }
            }
        }
        next += 1;
    }
    if generated::omega_bit_action([4,p[0],p[1],10]).1[0] == 5 { return Ok(None); }
    #[cfg(verus_keep_ghost)]
    proof! { filled_bits(*p,slots,host.levels()); }
    Ok(Some((slots[p[0] as usize],slots[p[1] as usize])))
}


#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn bit_gate(p: BitPlan, i: int, s: Seq<bool>) -> bool {
        let a = s[p[i+1] as int];
        let b = s[p[i+2] as int];
        match p[i] { 0 => !a, 1 => a && b, 2 => a || b, 3 => a != b, _ => false }
    }

    pub open spec fn bit_outputs(p: BitPlan, a: bool, b: bool, c: bool) -> (bool, bool) {
        let s = seq![false, a, b, c];
        let s = s.push(bit_gate(p, 2, s));
        let s = s.push(bit_gate(p, 5, s));
        let s = s.push(bit_gate(p, 8, s));
        let s = s.push(bit_gate(p, 11, s));
        let s = s.push(bit_gate(p, 14, s));
        let s = s.push(bit_gate(p, 17, s));
        let s = s.push(bit_gate(p, 20, s));
        (s[p[0] as int], s[p[1] as int])
    }

    pub open spec fn ordered_gates(p: BitPlan) -> bool {
        p[0] <= 10 && p[1] <= 10 && forall|i:int| 0 <= i < 7 ==>
            #[trigger] p[2+3*i] <= 4 && p[3+3*i] < 4+i && p[4+3*i] < 4+i
    }

    pub open spec fn lane_weight(n: int) -> int
        decreases n
    {
        if n <= 0 { 1 } else { 2 * lane_weight(n-1) }
    }

    // Low n positions of an actual little-endian wire vector.
    pub open spec fn lane_value(w: [u16;64], t: Seq<bool>, n: int) -> int
        decreases n
    {
        if n <= 0 { 0 } else {
            lane_value(w,t,n-1) + if t[w[n-1] as int] { lane_weight(n-1) } else { 0 }
        }
    }

    proof fn same_low(a: [u16;64], b: [u16;64], t: Seq<bool>, n: int)
        requires 0 <= n <= 64, forall|i:int| 0 <= i < n ==> #[trigger] a[i] == b[i],
        ensures lane_value(a,t,n) == lane_value(b,t,n),
        decreases n
    {
        if n > 0 {
            assert(a[n-1] == b[n-1]);
            same_low(a,b,t,n-1);
        }
    }

    pub open spec fn residue(a: [u16;64], b: [u16;64], input: u16,
        minus: bool, flag: u16, t: Seq<bool>, n: int) -> int
    {
        let y = lane_value(b,t,n) + (t[input as int] as int)
            - if t[flag as int] { lane_weight(n) } else { 0 };
        lane_value(a,t,n) + if minus { -y } else { y }
    }

    pub open spec fn ripple_ok(p: BitPlan, minus: bool, only: bool) -> bool {
        ordered_gates(p) && forall|x:bool,y:bool,c:bool| {
            let r = #[trigger] bit_outputs(p,x,y,c);
            let a = x as int;
            let b = y as int + c as int;
            (r.1 == (if minus { a < b } else { a+b >= 2 })) &&
            (if only { !r.0 } else if minus { r.0 as int - 2*(r.1 as int) == a-b }
                else { r.0 as int + 2*(r.1 as int) == a+b })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    ensures ripple_ok(p,sub,high),
        high ==> p[2] == 4 && p[5] == 4,
))]
pub fn ripple_plan(sub: bool, high: bool) -> BitPlan {
    let plan = generated_wiring::omega_ripple([sub as u64, high as u64]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ordered_gates(plan));
        assert forall|x:bool,y:bool,c:bool| {
            let r = #[trigger] bit_outputs(plan,x,y,c);
            let a = x as int;
            let b = y as int + c as int;
            (r.1 == (if sub { a < b } else { a+b >= 2 })) &&
            (if high { !r.0 } else if sub { r.0 as int - 2*(r.1 as int) == a-b }
                else { r.0 as int + 2*(r.1 as int) == a+b })
        } by {
            let r = bit_outputs(plan,x,y,c);
            if sub { assert(r.1 == ((x as int) < y as int + c as int)); }
            else { assert(r.1 == (x as int + y as int + c as int >= 2)); }
        }
    }
    plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), input > 0, compact ==> minus && only,
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        let (out,flag) = r.unwrap();
        let z = residue(*a,*b,input,minus,flag,t,64);
        &&& final(host).levels() == t
        &&& 0 <= z < 18446744073709551616int
        &&& !only ==> lane_value(out,t,64) == z
        &&& only ==> forall|j:int| 0 <= j < 64 ==> !t[#[trigger] out[j] as int]
    },
))]
fn emit_chain<H: GateHost>(host: &mut H, a: &[u16;64], b: &[u16;64], input: u16,
    minus: bool, only: bool, compact: bool) -> Result<([u16;64],u16),String>
{
    let mut flag = input;
    let mut out = [1u16;64];
    let plan = ripple_plan(minus,only);
    let mut i: usize = 0;
    while i < 64 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 64,
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(compact ==> flag > 0 && minus && only),
            verus_proof_expr!(ripple_ok(plan,minus,only)),
            verus_proof_expr!(0 <= residue(*a,*b,input,minus,flag,host.levels(),i as int) < lane_weight(i as int)),
            verus_proof_expr!(!only ==> lane_value(out,host.levels(),i as int) ==
                residue(*a,*b,input,minus,flag,host.levels(),i as int)),
            verus_proof_expr!(only ==> forall|j:int| 0 <= j < i ==> !host.levels()[#[trigger] out[j] as int]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((64-i,));
        let (bit,next) = if compact {
            (1,emit_borrow(host,a[i],b[i],flag)?)
        } else {
            emit_bits(host,&plan,a[i],b[i],flag)?.unwrap()
        };
        #[cfg(verus_keep_ghost)]
        let before = out;
        out[i] = bit;
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = host.levels();
            let x = t[a[i as int] as int];
            let y = t[b[i as int] as int];
            let c = t[flag as int];
            if !compact {
                assert(bit_outputs(plan,x,y,c) == (t[bit as int],t[next as int]));
            }
            let s = residue(*a,*b,input,minus,flag,t,i as int);
            let z = residue(*a,*b,input,minus,next,t,i+1);
            assert(lane_weight(i+1) == 2*lane_weight(i as int));
            assert(z == s || z == s+lane_weight(i as int));
            if !only {
                same_low(out,before,t,i as int);
                assert(z == s + if t[bit as int] { lane_weight(i as int) } else { 0 });
            }
        }
        flag = next;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(lane_weight(64) == 18446744073709551616int) by(compute); }
    Ok((out,flag))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), mode <= 3, input > 0,
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        let (out,flag) = r.unwrap();
        let x = lane_value(*left,t,64);
        let y = lane_value(*right,t,64);
        let c = (mode == 1 && t[input as int]) as int;
        let high_only = mode >= 2 || (mode == 1 && high);
        &&& final(host).levels() == t
        &&& t[flag as int] == (if mode == 2 { x <= y } else if mode == 3 { x > y }
            else if sub { x < y+c } else { x+y+c > u64::MAX })
        &&& high_only ==> out[0] == flag &&
            (forall|j:int| 1 <= j < 64 ==> !t[#[trigger] out[j] as int])
        &&& !high_only ==> lane_value(out,t,64) == residue(*left,*right,
            if mode == 1 { input } else { 1u16 },sub,flag,t,64)
    },
))]
pub(crate) fn emit_lane<H: GateHost>(host: &mut H, left: &[u16;64], right: &[u16;64],
    mode: u64, sub: bool, high: bool, input: u16, compact: bool) -> Result<([u16;64],u16),String>
{
    let (_, [l,r,seed,minus,only,invert,short]) = generated::omega_lane(
        [mode,sub as u64,high as u64,compact as u64,input as u64]);
    let words = [left,right];
    let (mut out, raw) = emit_chain(host,words[l as usize],words[r as usize],
        seed as u16,minus == 1,only == 1,short == 1)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lane_weight(64) == 18446744073709551616int) by(compute);
        let t = host.levels();
        let x = lane_value(*left,t,64);
        let y = lane_value(*right,t,64);
        let c = (mode == 1 && t[input as int]) as int;
        if mode >= 2 {
            assert(t[raw as int] == (x > y));
        } else if sub {
            assert(t[raw as int] == (x < y+c));
        } else {
            assert(t[raw as int] == (x+y+c > u64::MAX));
        }
    }
    let flag = if invert == 1 { emit_gate(host,0,raw,raw)? } else { raw };
    if only == 1 { out[0] = flag; }
    Ok((out,flag))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == if looped { seq![2u64,4,5,6] } else { seq![1u64,3,5,6] },
))]
pub(crate) fn circuit_path(looped: bool) -> [u64;4] {
    generated_wiring::omega_circuit_path([looped as u64]).1
}

// Consulted only on a failed lowering. The capacity diagnostic alone
// also covers invalid input dimensions and predicate prefixes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <==> layout == 1 && capacity && last == u16::MAX &&
        (exists|i:int| 0 <= i < nodes.len() && (#[trigger] nodes@[i]) is Select),
))]
pub(crate) fn retry_compact(layout: u64, capacity: bool, last: usize, nodes: &[Node]) -> bool {
    let mut i = 0;
    while i < nodes.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= nodes.len(),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> !(#[trigger] nodes@[k] is Select)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((nodes.len()-i,));
        if matches!(nodes[i], Node::Select { .. }) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(nodes@[i as int] is Select); }
            return generated_wiring::omega_retry([layout, capacity as u64, last as u64, 1]).1[0] != 0;
        }
        i += 1;
    }
    generated_wiring::omega_retry([layout, capacity as u64, last as u64, 0]).1[0] != 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ProofGroup {
    pub kind: u64,
    rows: usize,
    width: u8,
}

impl ProofGroup {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_some() <==> start + self.rows * self.width <= usize::MAX,
            r.is_some() ==> r.unwrap() == start + self.rows * self.width,
    ))]
    pub(crate) fn end(&self, start: usize) -> Option<usize> {
        let n = self.rows.checked_mul(self.width as usize)?;
        start.checked_add(n)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() <==> sites > 0,
        r.is_some() ==> forall|i:int| 0 <= i < 7 ==> {
            let g = #[trigger] r.unwrap()[i];
            &&& g.kind == if sizes[i] == 0 { 0 } else { i + 1 }
            &&& g.rows == sizes[i]
            &&& g.width == if i == 1 { 3u8 } else if i == 2 { 5 } else if i == 6 { 65 } else { 1 }
        },
))]
pub(crate) fn proof_ports(sites: usize, sizes: [usize;7]) -> Option<[ProofGroup;7]> {
    let (_, [replace,a,b,c,d,e,f,g,u,v,w,x,y,z,t]) = generated_wiring::omega_proof_ports([
        sites as u64, sizes[0] as u64, sizes[1] as u64, sizes[2] as u64, sizes[3] as u64,
        sizes[4] as u64, sizes[5] as u64, sizes[6] as u64,
    ]);
    if replace == 0 { return None; }
    Some([
        ProofGroup { kind: a, rows: sizes[0], width: u as u8 },
        ProofGroup { kind: b, rows: sizes[1], width: v as u8 },
        ProofGroup { kind: c, rows: sizes[2], width: w as u8 },
        ProofGroup { kind: d, rows: sizes[3], width: x as u8 },
        ProofGroup { kind: e, rows: sizes[4], width: y as u8 },
        ProofGroup { kind: f, rows: sizes[5], width: z as u8 },
        ProofGroup { kind: g, rows: sizes[6], width: t as u8 },
    ])
}

// Save a row in the demand list, or bind exactly that row after map_ports.
// Neither a short tail nor a changed public prefix can shift a later row.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok ==> *final(pos) == *old(pos) + old(row).len(),
        !ok ==> *final(pos) == *old(pos) && final(row)@ == old(row)@ && final(w)@ == old(w)@,
        bind ==> (ok <==> *old(pos) + old(row).len() <= old(w).len()
            && *old(pos) + old(row).len() <= limit),
        !bind ==> (ok <==> *old(pos) == old(w).len() && old(w).len() + old(row).len() <= limit),
        ok && bind ==> final(w)@ == old(w)@ &&
            final(row)@ == old(w)@.subrange(*old(pos) as int, *final(pos) as int),
        ok && !bind ==> final(row)@ == old(row)@ && final(w)@ == old(w)@ + old(row)@,
))]
pub(crate) fn proof_row(w: &mut Vec<u16>, pos: &mut usize, row: &mut [u16], bind: bool, limit: usize) -> bool {
    if *pos > limit || row.len() > limit - *pos { return false; }
    let end = *pos + row.len();
    if bind {
        if end > w.len() { return false; }
        let mut i = 0;
        while i < row.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= row.len(), row.len() == old(row).len(), end <= w.len(),
                verus_proof_expr!(end == *pos as int + row.len()),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] row@[j] == w@[*pos + j]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((row.len()-i,));
            row[i] = w[*pos+i];
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(row@, w@.subrange(*pos as int, end as int))); }
    } else {
        if *pos != w.len() { return false; }
        w.extend_from_slice(row);
    }
    *pos = end;
    true
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn source_ready(args: Seq<Atom>, table: Seq<[u16;64]>) -> bool {
        forall|i:int| 0 <= i < args.len() ==> available_wire(#[trigger] args[i],table.len())
    }

    pub open spec fn output_row(tag: u64, i: int, yes: Seq<Atom>, no: Seq<Atom>,
        table: Seq<[u16;64]>, state: Option<([u16;64],[u16;64])>) -> [u16;64] {
        match tag {
            1 => pins(yes[i],table),
            2 => pins(no[i],table),
            3 => state.unwrap().0,
            _ => state.unwrap().1,
        }
    }

    pub open spec fn rows_at(w: Seq<u16>, base: int, n: int, tag: u64,
        yes: Seq<Atom>, no: Seq<Atom>, table: Seq<[u16;64]>, state: Option<([u16;64],[u16;64])>) -> bool {
        forall|i:int,j:int| 0 <= i < n && 0 <= j < 64 ==>
            #[trigger] w[base + 64*i + j] == output_row(tag,i,yes,no,table,state)[j]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(out).len() + count*64 <= usize::MAX,
        match tag {
            1 => count == yes.len() && source_ready(yes@,table@),
            2 => count == no.len() && source_ready(no@,table@),
            _ => (tag == 3 || tag == 4) && count == 1 && state.is_some(),
        },
    ensures
        final(out).len() == old(out).len() + count*64,
        forall|i:int| 0 <= i < old(out).len() ==> #[trigger] final(out)@[i] == old(out)@[i],
        rows_at(final(out)@,old(out).len() as int,count as int,tag,yes@,no@,table@,state),
))]
fn append_ports(out: &mut Vec<u16>, tag: u64, count: usize, yes: &[Atom], no: &[Atom],
    table: &[[u16;64]], state: Option<([u16;64],[u16;64])>)
{
    let mut i = 0;
    while i < count {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= count,
            verus_proof_expr!(out.len() == old(out).len() + i*64),
            verus_proof_expr!(match tag {
                1 => count == yes.len() && source_ready(yes@,table@),
                2 => count == no.len() && source_ready(no@,table@),
                _ => (tag == 3 || tag == 4) && count == 1 && state.is_some(),
            }),
            verus_proof_expr!(forall|k:int| 0 <= k < old(out).len() ==> #[trigger] out@[k] == old(out)@[k]),
            verus_proof_expr!(rows_at(out@,old(out).len() as int,i as int,tag,yes@,no@,table@,state)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((count-i,));
        let row = match tag {
            1 => operand_wires(yes[i],table),
            2 => operand_wires(no[i],table),
            3 => state.unwrap().0,
            _ => state.unwrap().1,
        };
        out.extend_from_slice(&row);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k:int,j:int| 0 <= k <= i && 0 <= j < 64 implies
                #[trigger] out@[old(out).len() + 64*k + j] ==
                    output_row(tag,k,yes@,no@,table@,state)[j] by {
                if k == i { assert(row == output_row(tag,k,yes@,no@,table@,state)); }
            }
        }
        i += 1;
    }
}

// The same flat prefix supplies liveness, checked images and both reports.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        3 + (yes.len() + no.len())*64 <= usize::MAX,
        state.is_none() ==> source_ready(yes@,table@) && source_ready(no@,table@),
    ensures
        r.0@[0] == filter, r.0@[1] == bad, r.0@[2] == active,
        r.1 == 3 + 64*(if state.is_some() {1int} else {yes.len() as int}),
        r.0.len() == r.1 + 64*(if state.is_some() {1int} else {no.len() as int}),
        rows_at(r.0@,3,if state.is_some() {1int} else {yes.len() as int},
            if state.is_some() {3u64} else {1u64},yes@,no@,table@,state),
        rows_at(r.0@,r.1 as int,if state.is_some() {1int} else {no.len() as int},
            if state.is_some() {4u64} else {2u64},yes@,no@,table@,state),
))]
pub(crate) fn public_wires(filter: u16, bad: u16, active: u16, yes: &[Atom], no: &[Atom],
    table: &[[u16;64]], state: Option<([u16;64],[u16;64])>) -> (Vec<u16>,usize)
{
    let (_, [a,b,c,left,n,right,m]) = generated_wiring::omega_ports([
        state.is_some() as u64,yes.len() as u64,no.len() as u64,filter as u64,bad as u64,active as u64,
    ]);
    let mut out = Vec::with_capacity(3 + 64*(n as usize + m as usize));
    out.extend_from_slice(&[a as u16,b as u16,c as u16]);
    append_ports(&mut out,left,n as usize,yes,no,table,state);
    let split = out.len();
    append_ports(&mut out,right,m as usize,yes,no,table,state);
    (out,split)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires w.len() % 64 == 0,
    ensures r.len()*64 == w.len(),
        forall|i:int| 0 <= i < r.len() ==>
            (#[trigger] r@[i])@ == w@.subrange(64*i,64*i+64),
))]
fn output_rows(w: &[u16]) -> Vec<Vec<u16>> {
    let mut rows: Vec<Vec<u16>> = Vec::with_capacity(w.len()/64);
    let mut pos = 0;
    while pos < w.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= w.len(), pos % 64 == 0, w.len() % 64 == 0,
            verus_proof_expr!(pos == rows.len()*64),
            verus_proof_expr!(forall|i:int| 0 <= i < rows.len() ==>
                (#[trigger] rows@[i])@ == w@.subrange(64*i,64*i+64)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((w.len()-pos,));
        let mut row = Vec::with_capacity(64);
        row.extend_from_slice(&w[pos..pos+64]);
        rows.push(row);
        pos += 64;
    }
    rows
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 3 <= mid <= w.len(), (mid-3) % 64 == 0, (w.len()-mid) % 64 == 0,
    ensures r.0 == w[2], 3 + 64*r.1.len() == mid, mid + 64*r.2.len() == w.len(),
        forall|i:int| 0 <= i < r.1.len() ==>
            (#[trigger] r.1@[i])@ == w@.subrange(3+64*i,67+64*i),
        forall|i:int| 0 <= i < r.2.len() ==>
            (#[trigger] r.2@[i])@ == w@.subrange(mid+64*i,mid+64*i+64),
))]
pub(crate) fn report_ports(w: &[u16], mid: usize) -> (u16,Vec<Vec<u16>>,Vec<Vec<u16>>) {
    let success = output_rows(&w[3..mid]);
    let fallback = output_rows(&w[mid..]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int| 0 <= i < success.len() implies
            (#[trigger] success@[i])@ == w@.subrange(3+64*i,67+64*i) by {
            assert(ext_equal(w@.subrange(3,mid as int).subrange(64*i,64*i+64),w@.subrange(3+64*i,67+64*i)));
        }
        assert forall|i:int| 0 <= i < fallback.len() implies
            (#[trigger] fallback@[i])@ == w@.subrange(mid+64*i,mid+64*i+64) by {
            assert(ext_equal(w@.subrange(mid as int,w.len() as int).subrange(64*i,64*i+64),
                w@.subrange(mid+64*i,mid+64*i+64)));
        }
    }
    (w[2],success,fallback)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait ImageSpec {
        spec fn at(&self, wire: u16) -> Option<u16>;
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait ImageSpec {}
#[cfg(not(verus_keep_ghost))]
impl<T> ImageSpec for T {}

pub(crate) trait WireImages: ImageSpec {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.at(wire),))]
    fn lookup(&self, wire: u16) -> Option<u16>;
}

// Report the first absent image. A partial prefix is never published.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        final(w).len() == old(w).len(),
        r.is_ok() <==> (forall|i:int| 0 <= i < old(w).len() ==>
            #[trigger] map.at(old(w)@[i]).is_some()),
        r.is_ok() ==> forall|i:int| 0 <= i < old(w).len() ==>
            map.at(old(w)@[i]) == Some(#[trigger] final(w)@[i]),
        r.is_err() ==> exists|k:int| 0 <= k < old(w).len() &&
            r.unwrap_err() == old(w)@[k] && #[trigger] map.at(old(w)@[k]).is_none() &&
            forall|i:int| 0 <= i < k ==> #[trigger] map.at(old(w)@[i]).is_some(),
))]
pub(crate) fn map_ports<M: WireImages>(w: &mut [u16], map: &M) -> Result<(),u16> {
    let mut i = 0;
    while i < w.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= w.len(), w.len() == old(w).len(),
            verus_proof_expr!(forall|k:int| i <= k < w.len() ==> #[trigger] w@[k] == old(w)@[k]),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> map.at(old(w)@[k]) == Some(#[trigger] w@[k])),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] map.at(old(w)@[k]).is_some()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((w.len()-i,));
        let wire = w[i];
        let Some(image) = map.lookup(wire) else { return Err(wire); };
        w[i] = image;
        i += 1;
    }
    Ok(())
}

pub(crate) struct NodeWires {
    pub out: [u16;64],
    pub choice: Option<(u16,Atom,Atom)>,
    pub goal: u16,
    pub same: Option<(Atom,Atom)>,
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn word_range(w: [u16;64], t: Seq<bool>, n: int)
        requires levels_ok(t), 0 <= n <= 64,
        ensures 0 <= lane_value(w,t,n) < lane_weight(n),
        decreases n
    {
        if n > 0 { word_range(w,t,n-1); }
    }

    pub open spec fn wired_node(n: Node, rows: Seq<[u16;64]>) -> bool {
        let ok = |a:Atom| available_wire(a,rows.len());
        match n {
            Node::Binary(_,x,y) => ok(x) && ok(y),
            Node::Limb { x,y,carry,.. } => ok(x) && ok(y) && ok(carry) && pins(carry,rows)[0] != 0,
            Node::Select { left,right,yes,no } => ok(left) && ok(right) && ok(yes) && ok(no),
        }
    }

    spec fn node_output(n: Node, rows: Seq<[u16;64]>, t: Seq<bool>,
        active: bool, checks: usize, out: NodeWires) -> bool {
        let value = |a:Atom| lane_value(pins(a,rows),t,64);
        let bad = t[out.goal as int];
        &&& out.same == match n {
            Node::Binary(Op::Sub,a,b) if a == b => Some((a,b)),
            _ => None,
        }
        &&& match n {
            Node::Binary(op,a,b) => {
                let result = if op == Op::Add { value(a)+value(b) } else { value(a)-value(b) };
                let valid = 0 <= result <= u64::MAX;
                &&& out.choice.is_none()
                &&& bad == (active && !valid)
                &&& valid ==> lane_value(out.out,t,64) == result
            }
            Node::Limb { op,x,y,carry,high } => {
                let rhs = value(y) + t[pins(carry,rows)[0] as int] as int;
                let total = if op == Op::Add { value(x)+rhs } else { value(x)-rhs };
                let overflow = total < 0 || total > u64::MAX;
                &&& out.choice.is_none() && out.goal == 1
                &&& if high {
                    &&& t[out.out[0] as int] == overflow
                    &&& forall|j:int| 1 <= j < 64 ==> !t[#[trigger] out.out[j] as int]
                } else {
                    lane_value(out.out,t,64) == total +
                        if !overflow { 0int } else if op == Op::Add { -lane_weight(64) } else { lane_weight(64) }
                }
            }
            Node::Select { left,right,yes,no } => {
                let on = value(left) <= value(right);
                let selected = pins(if on { yes } else { no },rows);
                &&& out.goal == 1
                &&& match out.choice {
                    Some((flag,a,b)) => checks > 0 && t[flag as int] == on && a == yes && b == no,
                    None => checks == 0,
                }
                &&& forall|j:int| 0 <= j < 64 ==> t[#[trigger] out.out[j] as int] == t[selected[j] as int]
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn wire_arg(a: Atom, inputs: usize, rows: nat) -> bool {
        available_wire(a,rows) && match a { Atom::Param(i) => i < inputs, _ => true }
    }
}

// Resolve the entire requested prefix before allocating any gates.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires used <= 4,
    ensures r.is_some() <==> (forall|i:int| 0 <= i < used ==>
            wire_arg(#[trigger] args[i],inputs,table.len() as nat)),
        r.is_some() ==> forall|i:int| 0 <= i < used ==>
            #[trigger] r.unwrap()[i] == pins(args[i],table@),
))]
fn wire_inputs(args: [Atom;4], used: usize, inputs: usize, table: &[[u16;64]])
    -> Option<[[u16;64];4]>
{
    let mut out = [[1u16;64];4];
    let mut i = 0usize;
    while i < used {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= used, used <= 4,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                wire_arg(#[trigger] args[j],inputs,table.len() as nat)
                && out[j] == pins(args[j],table@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(used-i);
        let a = args[i];
        let Some(word) = checked_wires(a,inputs,table) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!wire_arg(args[i as int],inputs,table.len() as nat)); }
            return None;
        };
        out[i] = word;
        i += 1;
    }
    Some(out)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t
        &&& wired_node(node,table@)
        &&& !predicate || predicate_node(node)
        &&& node_output(node,table@,t,t[w[1] as int],checks,r.unwrap())
    },
))]
pub(crate) fn emit_node<H: GateHost>(host: &mut H, node: Node, predicate: bool, inputs: usize, checks: usize,
    w: &[u16;4], table: &[[u16;64]], compact: bool, gap: &str, invalid: &str) -> Result<NodeWires,String>
{
    let (args,[mode,sub,high,branch,save,used,carry,project,reflexive]) =
        circuit_node(node,predicate,checks);
    if mode == 3 { return Err(gap.to_string()); }
    let Some(pins_in) = wire_inputs(args,used as usize,inputs,table) else {
        return Err(invalid.to_string());
    };
    let input = if carry == 0 { 1 } else { pins_in[(carry-1) as usize][0] };
    if input == 0 { return Err(invalid.to_string()); }
    let (mut out,flag) = emit_lane(host,&pins_in[0],&pins_in[1],
        mode,sub == 1,high == 1,input,compact)?;
    let [a,b,c,d] = args;
    let choice = if save == 1 { Some((flag,c,d)) } else { None };
    if project == 1 {
        out = emit_branch(host,&pins_in[2],&pins_in[3],flag,false)?.0;
    }
    let goal = if branch == 0 { 1 } else { emit_gate(host,1,w[branch as usize],flag)? };
    let same = if reflexive == 1 { Some((a,b)) } else { None };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lane_weight(64) == 18446744073709551616int) by(compute);
        word_range(pins(a,table@),host.levels(),64);
        word_range(pins(b,table@),host.levels(),64);
    }
    Ok(NodeWires { out, choice, goal, same })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Visit {
    Bound(Edge),
    Local(Edge),
    Equality(Edge),
    Invert,
    Ssa(usize, Node, bool),
    State(usize, usize),
    Update(usize, usize, usize),
}

pub(crate) struct Connection {
    pub source: Visit,
    pub step: u64,
    prior: usize,
    pub enable: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    // Read the original request independently of the generated record layout.
    spec fn requested_wire(f: &BackendFunction, op: u64, i: u64, a: u64, b: u64,
        filled: usize, words: usize, next: usize) -> Option<Visit>
    {
        let table = if a == 0 { f.pre } else if a == 1 { f.guard }
            else if a == 2 { f.post } else { f.otherwise };
        if (if op >= 11 { i } else { b }) >= 4 { None }
        else if op == 1 || op == 5 || op == 7 {
            if a >= 4 || i >= table.len() { None }
            else if op == 7 { Some(Visit::Equality(table[i as int])) }
            else { Some(Visit::Bound(table[i as int])) }
        } else if op == 6 && i < f.checks.len() {
            Some(Visit::Local(f.checks[i as int].0))
        } else if (op == 8 || op == 9) && a < 4 { Some(Visit::Invert) }
        else if op == 10 && i == filled && i < f.nodes.len() && a <= 1 {
            Some(Visit::Ssa(filled, f.nodes[i as int], a == 1))
        } else if 11 <= op <= 14 && (op != 12 || i != 0) && a < words && b < words {
            Some(Visit::State(a as usize,b as usize))
        } else if op == 15 && a < words && b < words && next < words {
            Some(Visit::Update(a as usize,b as usize,next))
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == requested_wire(f,op,i,a,b,filled,words,next).is_some(),
        r.is_some() ==> {
            let row = r.unwrap();
            &&& Some(row.source) == requested_wire(f,op,i,a,b,filled,words,next)
            &&& row.prior < 4 && row.enable < 4
            &&& row.step == (if 11 <= op <= 14 { op - 10 } else { op as int })
            &&& row.enable == (if op >= 11 { i } else { b })
            &&& row.prior == (if op == 5 { 3 } else if op == 1 { b }
                else if op == 8 || op == 9 { a } else { 0 })
            &&& match row.source {
                Visit::Bound(_) => row.step == 1 || row.step == 5,
                Visit::Local(_) => row.step == 6,
                Visit::Equality(_) => row.step == 7,
                Visit::Invert => row.step == 8 || row.step == 9,
                Visit::Ssa(j,_,_) => j == filled && j < f.nodes.len(),
                Visit::State(x,y) => x < words && y < words && 1 <= row.step <= 4
                    && (row.step == 2 ==> row.enable != row.prior),
                Visit::Update(x,y,z) => x < words && y < words && z == next && z < words && row.step == 15,
            }
        },
))]
pub(crate) fn connection(op: u64, i: u64, a: u64, b: u64, f: &BackendFunction<'_>,
    filled: usize, words: usize, next: usize) -> Option<Connection>
{
    let (_, [kind, step, prior, enable, left, right, valid]) =
        generated_lrat::omega_connection([op,i,a,b]);
    if valid == 0 { return None; }
    let tables = [f.pre,f.guard,f.post,f.otherwise];
    let [action] = generated_ssa::omega_wire_access([
        kind,left,right,tables[0].len() as u64,tables[1].len() as u64,
        tables[2].len() as u64,tables[3].len() as u64,f.checks.len() as u64,
        f.nodes.len() as u64,filled as u64,words as u64,next as u64,
    ]).1;
    let (x,y) = (left as usize,right as usize);
    let source = match action {
        1 => Visit::Bound(tables[x][y]),
        2 => Visit::Local(f.checks[x].0),
        3 => Visit::Equality(tables[x][y]),
        4 => Visit::Invert,
        5 => Visit::Ssa(x,f.nodes[x],y == 1),
        6 => Visit::State(x,y),
        7 => Visit::Update(x,y,next),
        _ => return None,
    };
    Some(Connection { source, step, prior: prior as usize, enable: enable as usize })
}

impl Connection {
    // A premise can accumulate into the very slot it reads. A failed guard
    // accumulates separately, leaving the active branch intact.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires levels_ok(old(host).levels()), self.enable < 4, self.prior < 4,
            1 <= self.step <= 7, self.step == 2 ==> self.enable != self.prior,
        ensures r.is_ok() ==> {
            let t = old(host).levels();
            let le = lane_value(*left,t,64) <= lane_value(*right,t,64);
            let on = t[old(w)[self.enable as int] as int];
            let p = t[old(w)[self.prior as int] as int];
            &&& final(host).levels() == t
            &&& forall|j:int| 0 <= j < 4 ==> {
                let wire = #[trigger] final(w)[j];
                if j == self.prior && self.step == 1 { t[wire as int] == (p && le) }
                else if j == self.prior && self.step == 5 { t[wire as int] == (p || !le) }
                else if j == self.enable && self.step == 2 { t[wire as int] == le }
                else { wire == old(w)[j] }
            }
            &&& r.unwrap().1 == if self.step == 6 { edge } else { None }
            &&& if self.step <= 2 || self.step == 7 { r.unwrap().0 == 1 }
                else { t[r.unwrap().0 as int] == (on && (if self.step == 3 { le } else { !le })) }
        },
    ))]
    fn compare<H: WireSink>(&self, host: &mut H, w: &mut [u16;4],
        left: &[u16;64], right: &[u16;64], compact: bool, values: &[[u16;64]],
        edge: Option<Edge>) -> Result<(u16,Option<Edge>),String>
    {
        let [bits,local,write] = generated_wiring::omega_compare_target([self.step]).1;
        if bits != 0 {
            let (ab,ba) = emit_branch(host,left,right,w[self.enable],true)?;
            record_exits(host,bits as usize,&ab,&ba,values);
            return Ok((1,None));
        }
        let (acc, branch, fault) = emit_compare(host, self.step, left, right,
            w[self.prior], w[self.enable], compact)?;
        if write == 1 { w[self.prior] = acc; }
        if write == 2 { w[self.enable] = branch; }
        Ok((fault,if local == 1 { edge } else { None }))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires levels_ok(old(host).levels()), self.enable < 4, self.prior < 4,
            self.step == 8 || self.step == 9,
        ensures r.is_ok() ==> {
            let t = old(host).levels();
            let absent = !t[old(w)[self.prior as int] as int];
            &&& final(host).levels() == t
            &&& forall|j:int| 0 <= j < 4 ==> {
                let wire = #[trigger] final(w)[j];
                if j == self.enable && self.step == 8 { t[wire as int] == absent }
                else { wire == old(w)[j] }
            }
            &&& if self.step == 8 { r.unwrap() == 1 }
                else { t[r.unwrap() as int] == (t[old(w)[self.enable as int] as int] && absent) }
        },
    ))]
    pub(crate) fn invert<H: GateHost>(&self, host: &mut H, w: &mut [u16;4]) -> Result<u16,String> {
        let [invert,gate] = generated_ssa::omega_guard_route([self.step]).1;
        let x = w[self.prior];
        let absent = emit_gate(host,invert as u8,x,x)?;
        if gate == 0 {
            w[self.enable] = absent;
            Ok(1)
        } else {
            emit_gate(host,gate as u8,w[self.enable],absent)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires levels_ok(old(host).levels()), self.enable < 4, self.step == 15,
        ensures r.is_ok() ==> {
            let t = old(host).levels();
            let (out, fault) = r.unwrap();
            let x = lane_value(*left,t,64);
            let y = lane_value(*right,t,64);
            &&& final(host).levels() == t
            &&& t[fault as int] == (t[w[self.enable as int] as int] && x < y)
            &&& x >= y ==> lane_value(out,t,64) == x-y
        },
    ))]
    pub(crate) fn decrement<H: GateHost>(&self, host: &mut H, w: &[u16;4],
        left: &[u16;64], right: &[u16;64], compact: bool) -> Result<([u16;64],u16),String>
    {
        let (out, borrow) = emit_lane(host,left,right,0,true,false,1,compact)?;
        Ok((out, emit_gate(host,1,w[self.enable],borrow)?))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == 2, r[1] == 2, r[2] == 1, r[3] == if looped { 2u16 } else { 1u16 },
))]
pub(crate) fn initial_wires(looped: bool) -> [u16;4] {
    let [a,b,c,d] = generated_wiring::omega_initial_wires([looped as u64]).1;
    [a as u16,b as u16,c as u16,d as u16]
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn any_fault(t: Seq<bool>, faults: Seq<u16>, n: int) -> bool {
        exists|i:int| 0 <= i < n && t[#[trigger] faults[i] as int]
    }
}

// Fold the actual pins in the same order as the proof table.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        &&& final(host).levels() == t
        &&& t[r.unwrap() as int] == any_fault(t,faults@,faults.len() as int)
    },
))]
pub(crate) fn violation<H: GateHost>(host: &mut H, faults: &[u16]) -> Result<u16,String> {
    let mut i = 0usize;
    let mut prior = 0u16;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= faults.len(),
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(i > 0 ==> host.levels()[prior as int] == any_fault(host.levels(),faults@,i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((faults.len()-i,));
        let [op,acc,next] = generated_wiring::omega_fault_step([
            i as u64, faults.len() as u64, prior as u64,
        ]).1;
        let wire = acc as u16;
        if op == 0 { return Ok(wire); }
        #[cfg(verus_keep_ghost)]
        proof! {
            let t = host.levels();
            assert(t[wire as int] == any_fault(t,faults@,i as int));
            assert(any_fault(t,faults@,i+1) == (any_fault(t,faults@,i as int) || t[faults@[i as int] as int])) by {
                if any_fault(t,faults@,i+1) {
                    let j = choose|j:int| 0 <= j < i+1 && t[#[trigger] faults@[j] as int];
                    if j < i { assert(any_fault(t,faults@,i as int)); }
                }
            }
        }
        prior = emit_gate(host,op as u8,wire,faults[i])?;
        i = next as usize;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultSource {
    Plain,
    Reflexive(Atom),
    Choice(Atom),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if wire == 1 { None } else {
        Some(match edge {
            Some((a,b)) if a == b => FaultSource::Reflexive(a),
            Some((a,_)) if known => FaultSource::Choice(a),
            _ => FaultSource::Plain,
        })
    },
))]
pub(crate) fn fault_source(wire: u16, edge: Option<Edge>, known: bool) -> Option<FaultSource> {
    let Some((a,b)) = edge else {
        return if collect(wire,false,false) == 0 { None } else { Some(FaultSource::Plain) };
    };
    let (k,x) = key(a);
    let (l,y) = key(b);
    let same = generated_word::omega_same_key([k,x,l,y]).1[0] == 1;
    match collect(wire,same,known) {
        0 => None,
        2 => Some(FaultSource::Reflexive(a)),
        3 => Some(FaultSource::Choice(a)),
        _ => Some(FaultSource::Plain),
    }
}

// These callbacks store the supplied evidence. They must leave the gate
// interpretation intact, just like a successful NAND allocation.
pub(crate) trait WireSink: GateHost + FaultTrace {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).levels() == old(self).levels(),
    ))]
    fn remember(&mut self, index: usize, choice: (u16,Atom,Atom));

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(self).levels() == old(self).levels(),
            final(self).records() == old(self).records().push((wire,source)),
    ))]
    fn record(&mut self, wire: u16, source: FaultSource, values: &[[u16;64]]);

    fn has_choice(&self, atom: Atom) -> bool;
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(host).levels() == old(host).levels(),
))]
fn note_fault<H: WireSink>(host: &mut H, wire: u16, edge: Option<Edge>, values: &[[u16;64]]) {
    let known = match edge { Some((a,_)) => host.has_choice(a), None => false };
    if let Some(source) = fault_source(wire,edge,known) {
        host.record(wire,source,values);
    }
}

// This trace counts calls before the host coalesces duplicate fault wires.
#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait FaultTrace {
        spec fn records(&self) -> Seq<(u16,FaultSource)>;
    }

    pub closed spec fn exit_records(start: Seq<(u16,FaultSource)>, ab: [u16;64], ba: [u16;64],
        end: int) -> Seq<(u16,FaultSource)>
        decreases end
    {
        if end <= 0 { start } else {
            let prev = exit_records(start,ab,ba,end-1);
            let a = ab[end-1];
            let b = ba[end-1];
            let first = if a == 1 { prev } else { prev.push((a,FaultSource::Plain)) };
            if b == 1 { first } else { first.push((b,FaultSource::Plain)) }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait FaultTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> FaultTrace for T {}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires bits == 64,
    ensures final(host).levels() == old(host).levels(),
        final(host).records() == exit_records(old(host).records(),*ab,*ba,64),
))]
fn record_exits<H: WireSink>(host: &mut H, bits: usize, ab: &[u16;64], ba: &[u16;64],
    values: &[[u16;64]])
{
    let mut j = 0usize;
    while j < bits {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            bits == 64, j <= bits,
            verus_proof_expr!(host.levels() == old(host).levels()),
            verus_proof_expr!(host.records() == exit_records(old(host).records(),*ab,*ba,j as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bits-j,));
        let [next,count,first,second] = generated_wiring::omega_exit_pair([
            j as u64,ab[j] as u64,ba[j] as u64,
        ]).1;
        if count >= 1 { host.record(first as u16,FaultSource::Plain,values); }
        if count == 2 { host.record(second as u16,FaultSource::Plain,values); }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(host.records() == exit_records(old(host).records(),*ab,*ba,j+1));
        }
        j = next as usize;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        let request = requested_wire(f,op,i,a,b,old(values).len(),old(words).len(),next);
        &&& request.is_some()
        &&& final(host).levels() == t
        &&& match request.unwrap() {
            Visit::Ssa(j,node,_) => {
                &&& final(words)@ == old(words)@
                &&& *final(w) == *old(w)
                &&& j == old(values).len()
                &&& exists|result:NodeWires|
                    #[trigger] node_output(node,old(values)@,t,t[old(w)[1] as int],f.checks.len(),result)
                    && final(values)@ == old(values)@.push(result.out)
            }
            Visit::Update(x,y,z) => {
                let left = lane_value(old(words)[x as int],t,64);
                let right = lane_value(old(words)[y as int],t,64);
                &&& *final(w) == *old(w)
                &&& final(values)@ == old(values)@
                &&& z == next && z < old(words).len()
                &&& final(words)@ == old(words)@.update(z as int,final(words)[z as int])
                &&& left >= right ==> lane_value(final(words)[z as int],t,64) == left-right
            }
            _ => {
                &&& final(words)@ == old(words)@
                &&& final(values)@ == old(values)@
                &&& forall|j:int| 0 <= j < 4 && !(op == 1 && j == b || op == 5 && j == 3
                    || op == 8 && j == b || op == 11 && j == 0 || op == 12 && j == i)
                    ==> #[trigger] final(w)[j] == old(w)[j]
            }
        }
    },
))]
pub(crate) fn execute_wire<H: WireSink>(host: &mut H, f: &BackendFunction<'_>,
    values: &mut Vec<[u16;64]>, words: &mut [[u16;64]], next: usize, w: &mut [u16;4],
    op: u64, i: u64, a: u64, b: u64, compact: bool, gap: &str, invalid: &str) -> Result<(),String>
{
    let Some(row) = connection(op,i,a,b,f,values.len(),words.len(),next)
        else { return Err(invalid.to_string()); };
    let (goal,source) = match row.source {
        Visit::Invert => (row.invert(host,w)?,None),
        Visit::Bound((x,y)) | Visit::Local((x,y)) | Visit::Equality((x,y)) => {
            let Some(left) = checked_wires(x,f.inputs,values) else { return Err(invalid.to_string()); };
            let Some(right) = checked_wires(y,f.inputs,values) else { return Err(invalid.to_string()); };
            row.compare(host,w,&left,&right,compact,values,Some((x,y)))?
        }
        Visit::State(x,y) => row.compare(host,w,&words[x],&words[y],compact,values,None)?,
        Visit::Update(x,y,z) => {
            let (out,fault) = row.decrement(host,w,&words[x],&words[y],compact)?;
            words[z] = out;
            (fault,None)
        }
        Visit::Ssa(index,node,pred) => {
            let result = emit_node(host,node,pred,f.inputs,f.checks.len(),w,values,compact,gap,invalid)?;
            if let Some(choice) = result.choice { host.remember(index,choice); }
            note_fault(host,result.goal,result.same,values);
            values.push(result.out);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(requested_wire(f,op,i,a,b,old(values).len(),old(words).len(),next)
                    == Some(Visit::Ssa(index,node,pred)));
                assert(node_output(node,old(values)@,old(host).levels(),
                    old(host).levels()[old(w)[1] as int],f.checks.len(),result));
                assert(values@ == old(values)@.push(result.out));
            }
            return Ok(());
        }
    };
    note_fault(host,goal,source,values);
    Ok(())
}

// One comparison updates the running condition, a branch wire, and a
// fault. Unused outputs retain their original wires or the false wire.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), 1 <= step <= 6,
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        let (acc,branch,bad) = r.unwrap();
        let le = lane_value(*a,t,64) <= lane_value(*b,t,64);
        let on = t[enable as int];
        &&& final(host).levels() == t
        &&& (if step == 1 { t[acc as int] == (t[prior as int] && le) }
            else if step == 5 { t[acc as int] == (t[prior as int] || !le) }
            else { acc == prior })
        &&& (if step == 2 { t[branch as int] == le } else { branch == enable })
        &&& (if step <= 2 { bad == 1 }
            else { t[bad as int] == (on && (if step == 3 { le } else { !le })) })
    },
))]
pub(crate) fn emit_compare<H: GateHost>(host: &mut H, step: u64, a: &[u16;64], b: &[u16;64],
    prior: u16, enable: u16, compact: bool) -> Result<(u16,u16,u16),String>
{
    let (_, [mode,fold,route]) = generated::omega_compare_step([step]);
    let (_,test) = emit_lane(host,a,b,mode,false,false,1,compact)?;
    let acc = if fold == 0 { prior } else { emit_gate(host,fold as u8,prior,test)? };
    let branch = if route == 1 { test } else { enable };
    let bad = if route >= 2 {
        let violation = if route == 3 { emit_gate(host,0,test,test)? } else { test };
        emit_gate(host,1,enable,violation)?
    } else { 1 };
    Ok((acc,branch,bad))
}

// Prefix induction on the actual ripple plans. If the incoming borrow
// is bounded by the carry, subtracting a summand preserves that order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        ripple_ok(r.0,false,false), ripple_ok(r.1,true,true),
        forall|x:bool,y:bool,c:bool,b:bool| (b ==> c) ==> {
            let add = bit_outputs(r.0,x,y,c);
            (#[trigger] bit_outputs(r.1,bit_outputs(r.0,x,y,c).0,y,b)).1 ==> add.1
        },
))]
pub fn debit_plans() -> (BitPlan, BitPlan) {
    (ripple_plan(false, false), ripple_plan(true, true))
}

// Three output flags followed by three local split pins. Debit rows
// reserve the third flag and use the low sum as the next left input.
type ProofPins = [u16;6];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn chain_safe(t: Seq<bool>, debit: bool, row: ProofPins) -> bool {
        let a = t[row[0] as int];
        let b = t[row[1] as int];
        let c = t[row[2] as int];
        if debit { b ==> a } else { c ==> a || b }
    }

    #[verifier::opaque]
    pub open spec fn chain_link(t: Seq<bool>, debit: bool, w: [u16;3], prev: ProofPins, row: ProofPins) -> bool {
        let a = t[w[0] as int] as int;
        let b = t[w[1] as int] as int;
        let c = t[w[2] as int] as int;
        let x = t[prev[0] as int] as int;
        let y = t[prev[1] as int] as int;
        let z = t[prev[2] as int] as int;
        &&& row[3] == w[0] && row[4] == w[1]
        &&& chain_safe(t,debit,row)
        &&& if debit {
            let total = a+b+x;
            &&& row[5] == prev[0] && row[2] == 1
            &&& t[row[0] as int] == (total >= 2)
            &&& t[row[1] as int] == (total - (if total >= 2 { 2int } else { 0int }) < b+y)
        } else {
            &&& row[5] == w[2]
            &&& t[row[0] as int] == (b < a+x)
            &&& t[row[1] as int] == (c < b+y)
            &&& t[row[2] as int] == (c < a+z)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), i < 64,
        ripple_ok(*add,false,false), ripple_ok(*sub,true,true),
        i == 0 ==> prior == [1u16,1,1,1,1,1], chain_safe(old(host).levels(),debit,prior),
    ensures r.is_ok() ==> {
        &&& final(host).levels() == old(host).levels()
        &&& r.unwrap().0 == i+1
        &&& chain_safe(old(host).levels(),debit,r.unwrap().1)
        &&& chain_link(old(host).levels(),debit,w,prior,r.unwrap().1)
    },
))]
fn chain_bit<H: GateHost>(host: &mut H, i: usize, debit: bool, w: [u16;3],
    prior: ProofPins, add: &BitPlan, sub: &BitPlan) -> Result<(usize,ProofPins),String>
{
    #[cfg(verus_keep_ghost)]
    proof! { reveal(chain_link); }
    let (_, [next,mode,l,r,x,m,n,y,p,q,z,a,b,c]) = generated::omega_chain([
        i as u64,debit as u64,w[0] as u64,w[1] as u64,w[2] as u64,
        prior[0] as u64,prior[1] as u64,prior[2] as u64,
    ]);
    let first = if mode == 1 { add } else { sub };
    let (low,h) = emit_bits(host,first,l as u16,r as u16,x as u16)?.unwrap();
    let left = if mode == 1 { low } else { m as u16 };
    let k = emit_bits(host,sub,left,n as u16,y as u16)?.unwrap().1;
    let last = if mode == 1 { 1 } else {
        emit_bits(host,sub,p as u16,q as u16,z as u16)?.unwrap().1
    };
    Ok((next as usize,[h,k,last,a as u16,b as u16,c as u16]))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let rows = r.unwrap();
        &&& final(host).levels() == old(host).levels()
        &&& forall|i:int| 0 <= i < 64 ==> chain_link(old(host).levels(),debit,
            [a[i],b[i],c[i]],if i == 0 { [1u16,1,1,1,1,1] } else { rows[i-1] },#[trigger] rows[i])
    },
))]
pub(crate) fn proof_chain<H: GateHost>(host: &mut H, debit: bool, a: &[u16;64],
    b: &[u16;64], c: &[u16;64]) -> Result<[ProofPins;64],String>
{
    let (add,sub) = debit_plans();
    let mut rows = [[1u16,1,1,1,1,1];64];
    let mut prior = [1u16,1,1,1,1,1];
    let mut i = 0usize;
    while i < 64 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 64,
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(ripple_ok(add,false,false) && ripple_ok(sub,true,true)),
            verus_proof_expr!(prior == if i == 0 { [1u16,1,1,1,1,1] } else { rows[i-1] }),
            verus_proof_expr!(chain_safe(host.levels(),debit,prior)),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> chain_link(host.levels(),debit,
                [a[j],b[j],c[j]],if j == 0 { [1u16,1,1,1,1,1] } else { rows[j-1] },#[trigger] rows[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((64-i,));
        let (next,row) = chain_bit(host,i,debit,[a[i],b[i],c[i]],prior,&add,&sub)?;
        rows[i] = row;
        prior = row;
        i = next;
    }
    Ok(rows)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires carry > 0, borrow > 0,
    ensures r == (if carry == borrow || carry == 2 || borrow == 1 {
        None
    } else { Some([(-(carry as int)) as i32, borrow as i32]) }),
))]
pub fn debit_assumptions(carry: u16, borrow: u16) -> Option<[i32; 2]> {
    let (_, [off, on]) = generated_lrat::omega_debit([carry as u64, borrow as u64]);
    if off == 0 { None } else { Some([-(off as i32), on as i32]) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    ensures ordered_gates(p),
        forall|x:bool,y:bool,on:bool| #[trigger] bit_outputs(p,x,y,on) ==
            (if post { (on && x && !y, on && y && !x) } else { (if on { x } else { y }, false) }),
))]
pub fn branch_plan(post: bool) -> BitPlan {
    generated_wiring::omega_branch_bits([post as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()),
    ensures r.is_ok() ==> {
        let t = old(host).levels();
        let (first,second) = r.unwrap();
        let on = t[branch as int];
        &&& final(host).levels() == t
        &&& forall|j:int| 0 <= j < 64 ==> {
            let x = t[left[j] as int];
            let y = t[right[j] as int];
            (t[#[trigger] first[j] as int],t[second[j] as int]) ==
                (if post { (on && x && !y,on && !x && y) } else { (if on { x } else { y },false) })
        }
    },
))]
pub(crate) fn emit_branch<H: GateHost>(host: &mut H, left: &[u16;64], right: &[u16;64],
    branch: u16, post: bool) -> Result<([u16;64],[u16;64]),String>
{
    let plan = branch_plan(post);
    let mut first = [1u16;64];
    let mut second = [1u16;64];
    let mut i: usize = 0;
    while i < 64 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 64,
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(ordered_gates(plan)),
            verus_proof_expr!(forall|x:bool,y:bool,on:bool| #[trigger] bit_outputs(plan,x,y,on) ==
                (if post { (on && x && !y, on && y && !x) } else { (if on { x } else { y }, false) })),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> {
                (host.levels()[#[trigger] first[j] as int],host.levels()[second[j] as int]) ==
                    bit_outputs(plan,host.levels()[left[j] as int],host.levels()[right[j] as int],
                        host.levels()[branch as int])
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((64-i,));
        let (a,b) = emit_bits(host,&plan,left[i],right[i],branch)?.unwrap();
        first[i] = a;
        second[i] = b;
        i += 1;
    }
    Ok((first,second))
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn literal_true(lit: i32, read: spec_fn(int) -> bool) -> bool {
        if lit < 0 { !read(-lit) } else { lit > 0 && read(lit as int) }
    }

    pub open spec fn clause_true(row: [i32;3], read: spec_fn(int) -> bool) -> bool {
        literal_true(row[0], read) || literal_true(row[1], read) || literal_true(row[2], read)
    }

    pub open spec fn nand_cnf(p: [[i32;3];3], read: spec_fn(int) -> bool) -> bool {
        clause_true(p[0],read) && clause_true(p[1],read) && clause_true(p[2],read)
    }
}

// Indices are local to the propagation table. The proof can also
// contain unindexed children, so only displaced IDs need a map entry.
pub(crate) struct Cnf {
    pub(crate) clauses: Vec<[i32;3]>,
    pub(crate) incident: Vec<[Vec<u32>;2]>,
    pub(crate) units: Vec<u32>,
    learned: std::collections::BTreeMap<usize,usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn cnf_hits(list: Seq<u32>, row: [i32;3], n: int, id: u32, w: int, b: int) -> Seq<u32>
        decreases n
    {
        if n <= 0 { list } else {
            let prefix = cnf_hits(list,row,n-1,id,w,b);
            let lit = row[n-1];
            if lit != 0 && lrat_var(lit) == w && occurrence_slot(lit) == b { prefix.push(id) }
            else { prefix }
        }
    }

    // Wire zero is padding and never has an occurrence. Use that key
    // in the specification only to describe the initial unit queue.
    pub closed spec fn cnf_ids(rows: Seq<[i32;3]>, w: int, b: int) -> Seq<u32>
        decreases rows.len()
    {
        if rows.len() == 0 { Seq::empty() } else {
            let prior = cnf_ids(rows.drop_last(),w,b);
            let id = (rows.len()-1) as u32;
            if w == 0 {
                if rows.last()[1] == 0 { prior.push(id) } else { prior }
            } else { cnf_hits(prior,rows.last(),3,id,w,b) }
        }
    }

    impl Cnf {
        pub closed spec fn indexed(&self) -> bool {
            &&& lrat_bounds(self.clauses@,self.incident.len())
            &&& lrat_queue(self.units@,self.clauses.len())
            &&& lrat_index(self.incident@,self.clauses.len())
            &&& self.units@ == cnf_ids(self.clauses@,0,0)
            &&& forall|w:int,b:int| 0 <= w < self.incident.len() && 0 <= b < 2 ==>
                #[trigger] self.incident@[w][b]@ == if w == 0 { Seq::empty() } else { cnf_ids(self.clauses@,w,b) }
            &&& vstd::std_specs::btree::btree_map_inv(&self.learned)
            &&& forall|k:usize| #[trigger] self.learned@.contains_key(k) ==> k < self.clauses.len()
        }
    }
    pub closed spec fn cnf_row(row: [i32;3], n: int) -> bool {
        &&& row[0] != 0 && (row[1] == 0 ==> row[2] == 0)
        &&& forall|i:int| 0 <= i < 3 ==> lrat_var(#[trigger] row[i]) < n
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires id < 262144, cnf_row(row,old(rows).len() as int), lrat_index(old(rows)@,id as usize),
        width == (if row[1]==0 {1int} else if row[2]==0 {2} else {3}),
    ensures final(rows).len() == old(rows).len(),
        lrat_index(final(rows)@,(id+1) as usize),
        forall|w:int,b:int| 0 <= w < old(rows).len() && 0 <= b < 2 ==>
            #[trigger] final(rows)@[w][b]@ == cnf_hits(old(rows)@[w][b]@,row,3,id,w,b),
))]
fn cnf_insert(rows: &mut Vec<[Vec<u32>;2]>, row: [i32;3], id: u32, width: usize) {
    let mut k = 0;
    while k < width {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            id < 262144, k <= width, width <= 3,
            verus_proof_expr!(width == (if row[1]==0 {1int} else if row[2]==0 {2} else {3})),
            rows.len() == old(rows).len(),
            verus_proof_expr!(cnf_row(row,rows.len() as int)),
            verus_proof_expr!(lrat_index(rows@,(id+1) as usize)),
            verus_proof_expr!(forall|w:int,b:int| 0 <= w < rows.len() && 0 <= b < 2 ==>
                #[trigger] rows@[w][b]@ == cnf_hits(old(rows)@[w][b]@,row,k as int,id,w,b)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((width-k,));
        let lit = row[k];
        let var = lrat_variable(lit);
        let side = occurrence(lit);
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<[Vec<u32>;2]>> = verus_exec_expr!(Ghost(rows@));
        rows[var][side].push(id);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(lit != 0);
            assert forall|w:int,b:int| 0 <= w < rows.len() && 0 <= b < 2 implies
                #[trigger] rows@[w][b]@ == cnf_hits(old(rows)@[w][b]@,row,k+1,id,w,b) &&
                lrat_queue(rows@[w][b]@,(id+1) as usize) by {
                if w == var && b == side {
                    assert(rows@[w][b]@ == before@[w][b]@.push(id));
                } else { assert(rows@[w][b]@ == before@[w][b]@); }
                assert(lrat_queue(before@[w][b]@,(id+1) as usize));
            }
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(cnf_hits,4); }
}

impl Cnf {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), old(self).clauses.len() < 262144,
            cnf_row(row,old(self).incident.len() as int),
        ensures final(self).indexed(), final(self).incident.len() == old(self).incident.len(),
            final(self).clauses@ == old(self).clauses@.push(row),
            final(self).learned@ == old(self).learned@,
    ))]
    fn cnf_push(&mut self, row: [i32;3]) {
        let id = self.clauses.len() as u32;
        let (unit, width) = clause_arity(row[1],row[2]);
        if unit { self.units.push(id); }
        cnf_insert(&mut self.incident,row,id,width);
        self.clauses.push(row);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.clauses@.drop_last(),old(self).clauses@));
            reveal_with_fuel(cnf_hits,4);
        }
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 0 < count <= 65536,
    ensures r.indexed(), r.clauses.len() == 0, r.incident.len() == count, r.learned@ == Map::empty(),
))]
fn cnf_empty(count: usize) -> Cnf {
    let mut incident: Vec<[Vec<u32>;2]> = Vec::with_capacity(count);
    while incident.len() < count {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            incident.len() <= count,
            verus_proof_expr!(forall|i:int,j:int| 0 <= i < incident.len() && 0 <= j < 2 ==>
                (#[trigger] incident@[i][j]@).len() == 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((count-incident.len(),));
        incident.push([Vec::new(),Vec::new()]);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int,j:int| 0 <= i < incident.len() && 0 <= j < 2 implies
            #[trigger] incident@[i][j]@ == Seq::<u32>::empty() by {
            assert(ext_equal(incident@[i][j]@,Seq::<u32>::empty()));
        }
    }
    Cnf { clauses: Vec::new(), incident, units: Vec::new(), learned: std::collections::BTreeMap::new() }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn cnf_gate(rows: Seq<[i32;3]>, i: int, inputs: int, gate: (u16,u16)) -> bool {
        let (x,y) = gate;
        let z = 3+inputs+i;
        let k = 2+3*i;
        &&& rows[k] == [x as i32,z as i32,0]
        &&& rows[k+1] == [y as i32,z as i32,0]
        &&& rows[k+2] == if x == y { [(-(x as int)) as i32,(-(z as int)) as i32,0] }
            else { [(-(x as int)) as i32,(-(y as int)) as i32,(-(z as int)) as i32] }
    }

    pub closed spec fn cnf_wires(inputs: u16, gates: Seq<(u16,u16)>) -> bool {
        &&& inputs+gates.len() <= 65533
        &&& forall|i:int| 0 <= i < gates.len() ==> {
            let pair = #[trigger] gates[i];
            0 < pair.0 < 3+inputs+i && 0 < pair.1 < 3+inputs+i
        }
    }

    pub closed spec fn cnf_prefix(rows: Seq<[i32;3]>, inputs: u16, gates: Seq<(u16,u16)>,
        filter: u16, bad: u16, at: int) -> bool {
        let k = if at < 2 { 0int } else if at < 2+gates.len() { at-2 } else { gates.len() as int };
        &&& rows.len() == at+2*k
        &&& at >= 1 ==> rows[0] == [(-1) as i32,0,0]
        &&& at >= 2 ==> rows[1] == [2,0,0]
        &&& forall|i:int| 0 <= i < k ==>
            #[trigger] cnf_gate(rows,i,inputs as int,gates[i])
        &&& at >= 3+gates.len() ==> rows[2+3*k] == [filter as i32,0,0]
        &&& at >= 4+gates.len() ==> rows[3+3*k] == [bad as i32,0,0]
    }
}

impl Cnf {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), old(self).clauses.len()+3 <= 262144,
            0 < a < z, 0 < b < z, z < old(self).incident.len(),
        ensures final(self).indexed(), final(self).incident.len() == old(self).incident.len(),
            final(self).learned@ == old(self).learned@,
            final(self).clauses@.take(old(self).clauses.len() as int) == old(self).clauses@,
            final(self).clauses.len() == old(self).clauses.len()+3,
            forall|i:int,n:int| 2+3*i == old(self).clauses.len() && n+3+i == z ==>
                #[trigger] cnf_gate(final(self).clauses@,i,n,(a,b)),
    ))]
    fn cnf_nand(&mut self, a: u16, b: u16, z: u16) {
        let [first,second,third] = nand_clauses(a,b,z);
        self.cnf_push(first);
        self.cnf_push(second);
        self.cnf_push(third);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(self.clauses@.take(old(self).clauses.len() as int),old(self).clauses@));
            assert(ext_equal(first,[a as i32,z as i32,0]));
            assert(ext_equal(second,[b as i32,z as i32,0]));
            if a == b {
                assert(ext_equal(third,[(-(a as int)) as i32,(-(z as int)) as i32,0]));
            } else {
                assert(ext_equal(third,[(-(a as int)) as i32,(-(b as int)) as i32,(-(z as int)) as i32]));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), old(self).clauses.len() < 262144, id > 0,
            1 <= assumed.len() <= 3,
            forall|i:int| 0 <= i < assumed.len() ==>
                0 < lrat_var(#[trigger] assumed@[i]) < old(self).incident.len(),
        ensures final(self).indexed(), final(self).incident.len() == old(self).incident.len(),
            final(self).clauses.len() == old(self).clauses.len()+1,
            final(self).clauses@.drop_last() == old(self).clauses@,
            forall|i:int| 0 <= i < 3 ==> #[trigger] final(self).clauses@.last()[i]
                == if i < assumed.len() { -(assumed@[i] as int) } else { 0int },
            lrat_id(final(self).learned@,old(self).clauses.len()) == id,
            forall|k:usize| k < old(self).clauses.len() ==>
                #[trigger] lrat_id(final(self).learned@,k) == lrat_id(old(self).learned@,k),
    ))]
    pub(crate) fn index_lemma(&mut self, assumed: &[i32], id: usize) {
        let index = self.clauses.len();
        let mut row = [0;3];
        let mut i = 0;
        while i < assumed.len() {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= assumed.len(), assumed.len() <= 3,
                verus_proof_expr!(forall|j:int| 0 <= j < 3 ==>
                    #[trigger] row[j] == if j < i { -(assumed@[j] as int) } else { 0int }),
                verus_proof_expr!(forall|j:int| 0 <= j < assumed.len() ==>
                    0 < lrat_var(#[trigger] assumed@[j]) < self.incident.len() <= 65536),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((assumed.len()-i,));
            row[i] = learned_literal(assumed[i]);
            i += 1;
        }
        self.cnf_push(row);
        if displaced(index,id) { self.learned.insert(index,id); }
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(self.clauses@.drop_last(),old(self).clauses@)); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.indexed(),
            forall|i:int| 0 <= i < assumed.len() ==> 0 < lrat_var(#[trigger] assumed@[i]) < self.incident.len(),
        ensures match r {
            Err(v) => v.len() == self.incident.len() && lrat_states(v@)
                && lrat_final(assumed@,v@,assumed.len() as int),
            Ok(hints) => hints.len() > 0,
        },
    ))]
    pub(crate) fn propagate(&self, assumed: &[i32]) -> Result<Vec<usize>, Vec<[u8;2]>> {
        lrat_propagate(&self.clauses,&self.incident,&self.units,&self.learned,assumed)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires cnf_wires(inputs,gates@),
        0 < filter < 3+inputs+gates.len(), 0 < bad < 3+inputs+gates.len(),
    ensures r.indexed(), r.incident.len() == 3+inputs+gates.len(), r.learned@ == Map::empty(),
        cnf_prefix(r.clauses@,inputs,gates@,filter,bad,gates.len()+4),
        r.clauses.len() == 3*gates.len()+4,
))]
pub(crate) fn circuit_cnf(inputs: u16, gates: &[(u16,u16)], filter: u16, bad: u16) -> Cnf {
    let mut table = cnf_empty(3+inputs as usize+gates.len());
    let units = cnf_units(filter,bad);
    let mut at: usize = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at <= gates.len()+4,
            verus_proof_expr!(cnf_wires(inputs,gates@)),
            verus_proof_expr!(0 < filter < 3+inputs+gates.len() && 0 < bad < 3+inputs+gates.len()),
            verus_proof_expr!(units == [(-1) as i32,2,filter as i32,bad as i32]),
            verus_proof_expr!(table.indexed() && table.learned@ == Map::empty()),
            verus_proof_expr!(table.incident.len() == 3+inputs+gates.len()),
            verus_proof_expr!(cnf_prefix(table.clauses@,inputs,gates@,filter,bad,at as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((gates.len()+4-at,));
        let (_, [action,next,z]) = generated_lrat::omega_cnf_step([inputs as u64,gates.len() as u64,at as u64]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<[i32;3]>> = verus_exec_expr!(Ghost(table.clauses@));
        match action {
            5 => return table,
            4 => {
                let (a,b) = gates[at-2];
                table.cnf_nand(a,b,z as u16);
                #[cfg(verus_keep_ghost)]
                proof! { assert(cnf_gate(table.clauses@,at-2,inputs as int,gates@[at-2])); }
            }
            _ => table.cnf_push([units[action as usize],0,0]),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let k = if at < 2 {0int} else if at < gates.len()+2 {at-2} else {gates.len() as int};
            assert forall|i:int| 0 <= i < k implies
                #[trigger] cnf_gate(table.clauses@,i,inputs as int,gates@[i]) by {
                assert(cnf_gate(prior@,i,inputs as int,gates@[i]));
            }
        }
        at = next as usize;
    }
}

// Both the final fault set and a comparison path use the same open inputs.
#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn cone_seed(roots: Seq<u16>, n: nat, count: int) -> Seq<bool>
        decreases count
    {
        if count <= 0 { Seq::new(n, |_: int| false) }
        else { cone_seed(roots,n,count-1).update(roots[count-1] as int,true) }
    }

    pub closed spec fn cone_marks(first: int, gates: Seq<(u16,u16)>, seed: Seq<bool>, left: int)
        -> Seq<bool>
        decreases gates.len()-left
    {
        if left >= gates.len() { seed }
        else {
            let live = cone_marks(first,gates,seed,left+1);
            if live[first+left] {
                live.update(gates[left].0 as int,true).update(gates[left].1 as int,true)
            } else { live }
        }
    }

    pub closed spec fn cone_list(live: Seq<bool>, states: Seq<[u8;2]>, end: int) -> Seq<u16>
        decreases end
    {
        if end <= 3 { Seq::empty() }
        else {
            let s = cone_list(live,states,end-1);
            if live[end-1] && states[end-1][0] == 1 { s.push((end-1) as u16) } else { s }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires cnf_wires(inputs,gates@), states.len() == 3+inputs+gates.len(),
        lrat_states(states@),
        forall|i:int| 0 <= i < roots.len() ==> 0 < #[trigger] roots@[i] < states.len(),
    ensures r.1 == 3+inputs,
        r.0@ == cone_list(cone_marks(3+inputs,gates@,
            cone_seed(roots@,states@.len(),roots.len() as int),0),states@,3+inputs),
        forall|j:int| 0 <= j < r.0.len() ==>
            3 <= #[trigger] r.0@[j] < r.1 && states@[r.0@[j] as int][0] == 1,
        forall|j:int,k:int| 0 <= j < k < r.0.len() ==> #[trigger] r.0@[j] < #[trigger] r.0@[k],
))]
pub(crate) fn cone_inputs(inputs: u16, gates: &[(u16,u16)], states: &[[u8;2]], roots: &[u16])
    -> (Vec<u16>,usize) {
    let first = 3+inputs as usize;
    let mut live = vec![false; states.len()];
    let mut at = 0usize;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(live@,Seq::new(states@.len(),|_:int| false))); }
    while at < roots.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at <= roots.len(), live.len() == states.len(),
            verus_proof_expr!(forall|j:int| 0 <= j < roots.len() ==> 0 < #[trigger] roots@[j] < states.len()),
            verus_proof_expr!(live@ == cone_seed(roots@,states@.len(),at as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((roots.len()-at,));
        live[roots[at] as usize] = true;
        at += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(live@ == cone_seed(roots@,states@.len(),at as int)); }
    }

    #[cfg(verus_keep_ghost)]
    let seed: Ghost<Seq<bool>> = verus_exec_expr!(Ghost(live@));
    let mut left = gates.len();
    while left != 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            left <= gates.len(), live.len() == states.len(),
            verus_proof_expr!(first == 3+inputs && states.len() == first+gates.len()),
            verus_proof_expr!(cnf_wires(inputs,gates@)),
            verus_proof_expr!(live@ == cone_marks(first as int,gates@,seed@,left as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left,));
        left = lrat_previous(left);
        let (a,b) = gates[left];
        let [mode,x,y] = rewire(a,b,0,live[first+left]);
        if mode == REBUILD {
            live[x as usize] = true;
            live[y as usize] = true;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(live@ == cone_marks(first as int,gates@,seed@,left as int)); }
    }

    let mut out = Vec::new();
    let mut i = 3usize;
    while i < first {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            3 <= i, i <= first, first <= 65536, first <= live.len(), live.len() == states.len(),
            verus_proof_expr!(lrat_states(states@)),
            verus_proof_expr!(out@ == cone_list(live@,states@,i as int)),
            verus_proof_expr!(forall|j:int| 0 <= j < out.len() ==>
                3 <= #[trigger] out@[j] < i && states@[out@[j] as int][0] == 1),
            verus_proof_expr!(forall|j:int,k:int| 0 <= j < k < out.len() ==>
                #[trigger] out@[j] < #[trigger] out@[k]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((first-i,));
        if focus(false,live[i],states[i][0]) {
            out.push(i as u16);
        }
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(out@ == cone_list(live@,states@,i as int)); }
    }
    (out,first)
}

// Carry the exact i32 bit pattern through the unsigned Omega interface.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r as i32 == lit,
))]
fn literal_word(lit: i32) -> u64 {
    #[cfg(verus_keep_ghost)]
    proof! { assert(lit as u32 as u64 as i32 == lit) by(bit_vector); }
    lit as u32 as u64
}

#[cfg_attr(verus_keep_ghost, verus_spec(p =>
    requires a > 0, b > 0, z > 0,
    ensures p[0][0] == a && p[0][1] == z && p[0][2] == 0,
        p[1][0] == b && p[1][1] == z && p[1][2] == 0,
        p[2][0] == -(a as int),
        p[2][1] == (if a == b { -(z as int) } else { -(b as int) }),
        p[2][2] == (if a == b { 0int } else { -(z as int) }),
        forall|read: spec_fn(int) -> bool| #[trigger] nand_cnf(p,read) ==
            (read(z as int) == !(read(a as int) && read(b as int))),
))]
pub fn nand_clauses(a: u16, b: u16, z: u16) -> [[i32; 3]; 3] {
    let (_, [p,q,r,s,t,u,v,w,x]) = generated_lrat::omega_nand([
        a as u64, b as u64, z as u64,
        literal_word(-(a as i32)), literal_word(-(b as i32)), literal_word(-(z as i32)),
    ]);
    [[p as i32, q as i32, r as i32], [s as i32, t as i32, u as i32],
        [v as i32, w as i32, x as i32]]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == -1, r[1] == 2, r[2] == filter, r[3] == bad,
))]
pub fn cnf_units(filter: u16, bad: u16) -> [i32; 4] {
    let (_, [f, t, a, b, sign]) = generated_lrat::omega_units([filter as u64, bad as u64]);
    [[f as i32, -(f as i32)][sign as usize], t as i32, a as i32, b as i32]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (second == 0),
        r.1 == (if second == 0 { 1int } else if third == 0 { 2 } else { 3 }),
))]
pub fn clause_arity(second: i32, third: i32) -> (bool, usize) {
    let (_, [unit, count]) = generated_lrat::omega_arity([(second != 0) as u64, (third != 0) as u64]);
    (unit == 1, count as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if n < 0 { 2int } else if n > 0 { 1 } else { 0 }),
))]
fn polarity(n: i32) -> u64 {
    if n < 0 { 2 } else if n > 0 { 1 } else { 0 }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn occurrence_slot(lit: i32) -> int {
        if lit < 0 { 1 } else { 0 }
    }

    pub open spec fn literal_state(lit: i32, value: i32) -> int {
        if lit == 0 { 0 }
        else if value == 0 { 1 }
        else if (lit > 0) == (value > 0) { 2 }
        else { 0 }
    }
}

/// Cache both polarities once per assignment. Slot zero is padding.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == (if padding || value < 0 { 0int } else if value == 0 { 1 } else { 2 }),
        r[1] == (if padding || value > 0 { 0int } else if value == 0 { 1 } else { 2 }),
        forall|lit: i32| (lit == 0) == padding ==>
            r[occurrence_slot(lit)] == #[trigger] literal_state(lit, value),
))]
pub fn assigned(padding: bool, value: i32) -> [u8; 2] {
    let (_, [pos, neg]) = generated_lrat::omega_assigned([padding as u64, polarity(value)]);
    [pos as u8, neg as u8]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == occurrence_slot(lit), r < 2,
))]
pub fn occurrence(lit: i32) -> usize {
    generated_lrat::omega_bucket([polarity(lit)]).1[0] as usize
}

// In a bucket for this variable, every nonzero literal left out of the
// queue is true. Its clause cannot be a unit or a conflict.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires positive == 0 || positive == 2,
    ensures r < 2, (r == 1) == (positive == 2),
        forall|lit: i32| lit != 0 ==>
            (#[trigger] occurrence_slot(lit) != r) == ((lit > 0) == (positive == 2)),
))]
pub fn wake(positive: u8) -> usize {
    generated_lrat::omega_bucket([positive as u64]).1[0] as usize
}

/// Two open literals cannot be a reason, even if the third is false.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires states[0] <= 2, states[1] <= 2, states[2] <= 2,
    ensures r.0 <= 4,
        (r.0 == 0) == (states[0] == 0 && states[1] == 0 && states[2] == 0),
        (r.0 == 1) == (states[0] == 1 && states[1] == 0 && states[2] == 0),
        (r.0 == 2) == (states[0] == 0 && states[1] == 1 && states[2] == 0),
        (r.0 == 3) == (states[0] == 0 && states[1] == 0 && states[2] == 1),
        (r.0 == 4) == (states[0] == 2 || states[1] == 2 || states[2] == 2 ||
            (states[0] == 1 && states[1] == 1) || (states[0] == 1 && states[2] == 1) ||
            (states[1] == 1 && states[2] == 1)),
        r.1 == (if 1 <= r.0 <= 3 { ids[r.0 - 1] as int } else { 0int }),
))]
pub fn propagation(ids: [i32; 3], states: [u64; 3]) -> (u64, i32) {
    let (_, [pos, unit]) = generated_lrat::omega_propagate([
        states[0], states[1], states[2],
        literal_word(ids[0]), literal_word(ids[1]), literal_word(ids[2]),
    ]);
    (pos, unit as i32)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires index <= 262144,
    ensures r == (if !needed { 0int } else if learned != 0 { learned as int } else { index+1 }),
))]
pub fn reason(needed: bool, index: usize, learned: usize) -> usize {
    generated_lrat::omega_reason([needed as u64, index as u64, learned as u64]).1[0] as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires index <= 262144,
    ensures r == (id != index+1),
))]
pub fn displaced(index: usize, id: usize) -> bool {
    generated_lrat::omega_displaced([index as u64, id as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left > 0,
    ensures r + 1 == left,
))]
fn lrat_previous(left: usize) -> usize {
    generated_lrat::omega_trace([left as u64]).1[0] as usize
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn lrat_var(x: i32) -> int { if x < 0 { -(x as int) } else { x as int } }

    pub open spec fn lrat_bounds(c: Seq<[i32;3]>, n: usize) -> bool {
        &&& 0 < n <= 65536 && c.len() <= 262144
        &&& forall|i:int, j:int| 0 <= i < c.len() && 0 <= j < 3 ==>
            lrat_var(#[trigger] c[i][j]) < n
    }

    pub open spec fn lrat_trail(t: Seq<(usize,usize)>, n: usize, m: usize) -> bool {
        forall|i:int| 0 <= i < t.len() ==> (#[trigger] t[i]).0 < n && t[i].1 < m
    }

    pub open spec fn lrat_id(ids: Map<usize,usize>, id: usize) -> usize {
        if ids.contains_key(id) && ids[id] != 0 { ids[id] } else { (id+1) as usize }
    }

    // Follow dependencies from the final conflict back through its causes.
    pub closed spec fn lrat_suffix(c: Seq<[i32;3]>, ids: Map<usize,usize>,
                                  n: usize, t: Seq<(usize,usize)>, i: int)
        -> (Seq<bool>,Seq<usize>)
        decreases t.len() - i,
    {
        if i >= t.len() { (Seq::new(n as nat, |k:int| k == 0), Seq::empty()) }
        else {
            let (need, out) = lrat_suffix(c, ids, n, t, i+1);
            let (v,id) = t[i];
            let row = c[id as int];
            let hint = lrat_id(ids,id);
            if need[v as int] {
                (need.update(lrat_var(row[0]),true).update(lrat_var(row[1]),true)
                    .update(lrat_var(row[2]),true),out.push(hint))
            } else { (need,out) }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == lrat_var(x),
))]
fn lrat_variable(x: i32) -> usize {
    if x < 0 { (-(x as i64)) as usize } else { x as usize }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(out).len() == old(out).len(),
        forall|i:int| 0 <= i < old(out).len() ==>
            #[trigger] final(out)@[i] == old(out)@[old(out).len()-1-i],
))]
fn lrat_restore(out: &mut Vec<usize>) {
    let mut left = 0;
    let mut right = out.len();
    while left < right {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(out.len() == old(out).len() && left + right == out.len()),
            verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] ==
                if left <= i < right { old(out)@[i] } else { old(out)@[out.len()-1-i] }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((right,));
        right = lrat_previous(right);
        let x = out[left];
        out[left] = out[right];
        out[right] = x;
        left += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lrat_bounds(clauses@,wires), lrat_trail(trail@,wires,clauses.len()),
        vstd::std_specs::btree::btree_map_inv(learned),
    ensures ({
        let rev = lrat_suffix(clauses@,learned@,wires,trail@,0).1;
        &&& trail.len() > 0 && trail@.last().0 == 0 ==>
            r.len() > 0 && r@.last() == lrat_id(learned@,trail@.last().1)
        &&& r.len() == rev.len()
        &&& forall|i:int| 0 <= i < r.len() ==> #[trigger] r@[i] == rev[r.len()-1-i]
    }),
))]
pub(crate) fn lrat_hints(clauses: &[[i32;3]], learned: &std::collections::BTreeMap<usize,usize>,
                        wires: usize, trail: &[(usize,usize)]) -> Vec<usize> {
    let mut needed = vec![false; wires];
    needed[0] = true;
    let mut hints = Vec::new();
    let mut left = trail.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(needed@, Seq::new(wires as nat, |k:int| k == 0)));
        reveal(lrat_suffix);
    }
    while left != 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            left <= trail.len(), needed.len() == wires,
            verus_proof_expr!(left == trail.len() ==> needed@[0] && hints.len() == 0),
            verus_proof_expr!(left < trail.len() && trail@.last().0 == 0 ==>
                hints.len() > 0 && hints@[0] == lrat_id(learned@,trail@.last().1)),
            verus_proof_expr!(vstd::std_specs::btree::btree_map_inv(learned)),
            verus_proof_expr!(lrat_bounds(clauses@,wires) && lrat_trail(trail@,wires,clauses.len())),
            verus_proof_expr!((needed@, hints@) == lrat_suffix(clauses@,learned@,wires,trail@,left as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left,));
        left = lrat_previous(left);
        let (variable, id) = trail[left];
        let entry = learned.get(&id);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(learned, &id, entry);
        }
        let prior = match entry { Some(&x) => x, None => 0 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((needed@, hints@) == lrat_suffix(clauses@,learned@,wires,trail@,left+1));
            assert(prior == if learned@.contains_key(id) { learned@[id] } else { 0usize });
            reveal_with_fuel(lrat_suffix, 1);
        }
        let hint = reason(needed[variable], id, prior);
        if hint != 0 {
            hints.push(hint);
            let [a,b,c] = clauses[id];
            needed[lrat_variable(a)] = true;
            needed[lrat_variable(b)] = true;
            needed[lrat_variable(c)] = true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(needed@ == lrat_suffix(clauses@,learned@,wires,trail@,left as int).0);
            assert(hints@ == lrat_suffix(clauses@,learned@,wires,trail@,left as int).1);
        }
    }
    lrat_restore(&mut hints);
    hints
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn lrat_queue(q: Seq<u32>, m: usize) -> bool {
        forall|i:int| 0 <= i < q.len() ==> #[trigger] q[i] < m
    }

    pub open spec fn lrat_index(rows: Seq<[Vec<u32>;2]>, m: usize) -> bool {
        forall|i:int, j:int| 0 <= i < rows.len() && 0 <= j < 2 ==>
            lrat_queue(#[trigger] rows[i][j]@, m)
    }

    pub open spec fn lrat_states(s: Seq<[u8;2]>) -> bool {
        &&& 0 < s.len() && s[0][0] == 0 && s[0][1] == 0
        &&& forall|i:int| 0 < i < s.len() ==> (#[trigger] s[i])[0] + s[i][1] == 2
    }

    pub open spec fn lrat_conflict(s: Seq<[u8;2]>, row: [i32;3]) -> bool {
        forall|j:int| 0 <= j < 3 ==>
            s[lrat_var(#[trigger] row[j])][occurrence_slot(row[j])] == 0
    }

    pub open spec fn lrat_final(a: Seq<i32>, s: Seq<[u8;2]>, end: int) -> bool {
        forall|i:int| 0 <= i < end &&
            (forall|j:int| i < j < end ==> lrat_var(a[i]) != lrat_var(#[trigger] a[j]))
            ==> s[lrat_var(#[trigger] a[i])][0] == (if a[i] > 0 { 2int } else { 0int })
    }

    pub closed spec fn lrat_free(s: Seq<[u8;2]>) -> nat
        decreases s.len()
    {
        if s.len() == 0 { 0 }
        else { lrat_free(s.drop_last()) + if s.last()[0] == 1 { 1nat } else { 0nat } }
    }

    proof fn lrat_fewer(s: Seq<[u8;2]>, i: int, v: [u8;2])
        requires 0 <= i < s.len(), s[i][0] == 1, v[0] != 1,
        ensures lrat_free(s.update(i,v)) < lrat_free(s),
        decreases s.len()
    {
        if i == s.len()-1 {
            assert(ext_equal(s.update(i,v).drop_last(), s.drop_last()));
        } else {
            assert(ext_equal(s.update(i,v).drop_last(), s.drop_last().update(i,v)));
            lrat_fewer(s.drop_last(),i,v);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2, at <= end,
    ensures at == end ==> r.0 == phase+1 && r.1 == 0,
        at < end ==> r.0 == phase && r.1 == at+1,
))]
fn lrat_advance(phase: u64, at: usize, end: usize) -> (u64,usize) {
    let (_, [next,left]) = generated_lrat::omega_queue([phase, (end-at) as u64]);
    (next, if next == phase { end-left as usize } else { 0 })
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < rows.len(), positive == 0 || positive == 2,
    ensures final(q)@ == old(q)@ + rows@[i as int][if positive == 2 { 1int } else { 0 }]@,
))]
fn lrat_wake(q: &mut Vec<u32>, rows: &[[Vec<u32>;2]], i: usize, positive: u8) {
    q.extend_from_slice(&rows[i][wake(positive)]);
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lrat_states(values@), lrat_var(lit) < values.len(),
    ensures r <= 2, r == values@[lrat_var(lit)][occurrence_slot(lit)],
        r == 1 ==> lit != 0 && values@[lrat_var(lit)][0] == 1,
))]
fn lrat_state(values: &[[u8;2]], lit: i32) -> u64 {
    values[lrat_variable(lit)][occurrence(lit)] as u64
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires lrat_bounds(clauses@,rows.len()), lrat_index(rows@,clauses.len()),
        lrat_queue(units@,clauses.len()), vstd::std_specs::btree::btree_map_inv(learned),
        forall|i:int| 0 <= i < assumed.len() ==> 0 < lrat_var(#[trigger] assumed@[i]) < rows.len(),
    ensures match r {
        Err(v) => v.len() == rows.len() && lrat_states(v@) && lrat_final(assumed@,v@,assumed.len() as int),
        Ok(hints) => hints.len() > 0 && exists|id:usize,s:Seq<[u8;2]>|
            id < clauses.len() && lrat_states(s) && s.len() == rows.len() &&
            lrat_final(assumed@,s,assumed.len() as int) &&
            #[trigger] lrat_conflict(s,clauses@[id as int]) && hints@.last() == lrat_id(learned@,id),
    },
))]
pub(crate) fn lrat_propagate(clauses: &[[i32;3]], rows: &[[Vec<u32>;2]], units: &[u32],
    learned: &std::collections::BTreeMap<usize,usize>, assumed: &[i32])
    -> Result<Vec<usize>, Vec<[u8;2]>>
{
    let mut values = vec![assigned(false,0); rows.len()];
    values[0] = assigned(true,0);
    let mut q = Vec::new();
    q.extend_from_slice(units);
    let (mut phase, mut cursor) = (0,0);
    while phase < 2 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2, cursor <= assumed.len(), phase != 2 || cursor == 0,
            verus_proof_expr!(lrat_final(assumed@,values@,if phase == 0 {cursor as int} else {assumed.len() as int})),
            values.len() == rows.len(),
            verus_proof_expr!(lrat_states(values@) && lrat_queue(q@,clauses.len())),
            verus_proof_expr!(lrat_index(rows@,clauses.len())),
            verus_proof_expr!(forall|i:int| 0 <= i < assumed.len() ==>
                0 < lrat_var(#[trigger] assumed@[i]) < rows.len()),
            verus_proof_expr!(forall|i:int| 0 <= i < assumed.len() && (phase > 0 || i < cursor) ==>
                values@[lrat_var(#[trigger] assumed@[i])][0] != 1),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((2-phase,assumed.len()-cursor));
        let (next,at) = lrat_advance(phase,cursor,assumed.len());
        if next == phase {
            let lit = assumed[cursor];
            let i = lrat_variable(lit);
            if phase == 0 { values[i] = assigned(false,lit); }
            else { lrat_wake(&mut q,rows,i,values[i][0]); }
        }
        phase = next;
        cursor = at;
    }
    let mut trail = Vec::new();
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            cursor <= q.len(), values.len() == rows.len(),
            verus_proof_expr!(lrat_states(values@) && lrat_queue(q@,clauses.len())),
            verus_proof_expr!(lrat_index(rows@,clauses.len()) && lrat_bounds(clauses@,rows.len())),
            verus_proof_expr!(lrat_trail(trail@,rows.len(),clauses.len())),
            verus_proof_expr!(lrat_final(assumed@,values@,assumed.len() as int)),
            verus_proof_expr!(vstd::std_specs::btree::btree_map_inv(learned)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((verus_proof_expr!(lrat_free(values@)),q.len()-cursor));
        let (next,at) = lrat_advance(2,cursor,q.len());
        if next == 3 { return Err(values); }
        let id = q[cursor] as usize;
        cursor = at;
        let row = clauses[id];
        let states = [lrat_state(&values,row[0]),lrat_state(&values,row[1]),lrat_state(&values,row[2])];
        let (pos,lit) = propagation(row,states);
        if pos == 4 { continue; }
        let i = lrat_variable(lit);
        trail.push((i,id));
        if pos == 0 {
            let hints = lrat_hints(clauses,learned,values.len(),&trail);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(trail@.last().0 == 0);
                assert(lrat_conflict(values@,clauses@[id as int]));
                assert(hints@.last() == lrat_id(learned@,id));
            }
            return Ok(hints);
        }
        let pair = assigned(false,lit);
        #[cfg(verus_keep_ghost)]
        proof! {
            lrat_fewer(values@,i as int,pair);
        }
        values[i] = pair;
        lrat_wake(&mut q,rows,i,pair[0]);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (if conflict { 1int } else if !available { if choice { 6 } else { 0 } } else if yes { 2 }
        else if no { 3 } else if width >= 128 { 5 } else { 4 }),
        r.0 == 4 ==> width + 1 <= 128 && !yes && !no,
        r.1[0] == wire, r.1[1] == -(wire as int),
))]
pub fn rup_split(conflict: bool, available: bool, choice: bool, yes: bool, no: bool, width: usize, wire: u16)
    -> (u64, [i32; 2])
{
    let (_, [action, a, b]) = generated_lrat::omega_split([
        conflict as u64, available as u64, choice as u64, yes as u64, no as u64, width as u64,
    ]);
    let signs = [wire as i32, -(wire as i32)];
    (action, [signs[a as usize], signs[b as usize]])
}

#[derive(Debug, PartialEq)]
pub enum Probe {
    Empty,
    Choice,
    Listed(usize),
    Comparison(usize),
    Sweep(usize, usize),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2,
    ensures match r {
        Probe::Choice => kind == 0,
        Probe::Listed(i) => kind == 1 && i + 1 == left,
        Probe::Comparison(i) => kind == 2 && i + 1 == left,
        Probe::Sweep(start, stop) => kind > 0 && left == 0 && start == 3 && start < stop == end,
        Probe::Empty => kind > 0 && left == 0 && end <= 3,
    },
))]
pub fn probe(kind: u64, left: usize, end: usize) -> Probe {
    let [action, last, start] = generated_lrat::omega_probe([kind, left as u64, end as u64]).1;
    match action {
        1 => Probe::Choice,
        2 => Probe::Listed(last as usize),
        3 => Probe::Comparison(last as usize),
        4 => Probe::Sweep(start as usize, end),
        _ => Probe::Empty,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn eligible_input(lists: Seq<[Vec<u32>; 2]>, values: Seq<[u8; 2]>, i: int) -> bool {
        values[i][0] == 1 && (lists[i][0]@.len() > 0 || lists[i][1]@.len() > 0)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= end <= 65536, end <= lists.len(), end <= values.len(),
        forall|i: int| start <= i < end ==> (#[trigger] values@[i])[0] <= 2,
    ensures match r {
        Some(w) => start <= w < end && eligible_input(lists@,values@,w as int)
            && forall|i: int| w < i < end ==> !#[trigger] eligible_input(lists@,values@,i),
        None => forall|i: int| start <= i < end ==> !#[trigger] eligible_input(lists@,values@,i),
    },
))]
pub fn open_input(lists: &[[Vec<u32>; 2]], values: &[[u8; 2]], start: usize, end: usize) -> Option<u16> {
    let mut i = end;
    while start < i {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            start <= i, i <= end, end <= 65536, end <= lists.len(), end <= values.len(),
            verus_proof_expr!(forall|k: int| start <= k < end ==> (#[trigger] values@[k])[0] <= 2),
            verus_proof_expr!(forall|k: int| i <= k < end ==> !#[trigger] eligible_input(lists@,values@,k)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        i -= 1;
        let live = !lists[i][0].is_empty() || !lists[i][1].is_empty();
        if focus(false, live, values[i][0]) {
            return Some(i as u16);
        }
    }
    None
}

#[derive(Debug, PartialEq)]
pub enum Resume {
    Invalid,
    Done(usize),
    Negative(usize),
    Merge([usize; 2]),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Resume::Invalid => depth > 128 || prior >= child || (depth == 0 && prior != 0),
        Resume::Done(id) => depth == 0 && prior == 0 && id == child && child > 0,
        Resume::Negative(id) => 1 <= depth <= 128 && prior == 0 && id == child && child > 0,
        Resume::Merge(ids) => 1 <= depth <= 128 && ids[0] == prior && ids[1] == child
            && 0 < prior < child,
    },
))]
pub fn resume(depth: usize, prior: usize, child: usize) -> Resume {
    let (_, [action, first, second]) = generated_lrat::omega_resume([
        depth as u64, prior as u64, child as u64,
    ]);
    match action {
        1 => Resume::Done(first as usize),
        2 => Resume::Negative(first as usize),
        3 => Resume::Merge([first as usize, second as usize]),
        _ => Resume::Invalid,
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum LratSource {
    Choice(Atom),
    Bits(bool, usize, usize),
}

pub(crate) trait LratHost {
    fn propagate(&self, assumed: &[i32]) -> Result<Vec<usize>,Vec<[u8;2]>>;
    fn choice(&self, atom: Atom) -> Option<(u16,Atom,Atom)>;
    fn inputs(&self, states: &[[u8;2]], roots: &[u16]) -> (Vec<u16>,usize);
    fn open(&self, states: &[[u8;2]], start: usize, end: usize) -> Option<u16>;
    fn record(&mut self, assumed: &[i32], hints: Vec<usize>) -> Result<usize,String>;
}

#[derive(Debug, PartialEq)]
pub(crate) enum LratError {
    Conflict, Width, Reason, Record(String),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match parent {
        Atom::Temp(i) => match child { Atom::Temp(j) => j < i, _ => true },
        _ => false,
    },
))]
fn lrat_edge(parent: Atom, child: Atom) -> bool {
    let (p,c) = (key(parent),key(child));
    generated_lrat::omega_choice_edge([p.0,p.1,c.0,c.1]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    pub closed spec fn lrat_phase(s: LratSource) -> int {
        match s {
            LratSource::Choice(Atom::Temp(_)) => 2,
            LratSource::Choice(_) => 1,
            LratSource::Bits(..) => 0,
        }
    }
    pub closed spec fn lrat_left(s: LratSource) -> int {
        match s {
            LratSource::Choice(Atom::Temp(i)) => i as int,
            LratSource::Choice(_) => 0,
            LratSource::Bits(_,n,_) => n as int,
        }
    }
    pub closed spec fn lrat_end(s: LratSource) -> int {
        match s { LratSource::Choice(_) => 0, LratSource::Bits(_,_,end) => end as int }
    }
}

// Follow known values without a second propagation. Keep every encountered
// comparison, including tests whose values follow from the assumptions.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(stack).frames.len() <= old(stack).assumed.len(),
    ensures r.is_ok() ==> final(stack).frames.len() == old(stack).frames.len()+1
        && final(stack).assumed.len() == old(stack).assumed.len()+1
        && final(stack).assumed.len() <= 128
        && final(stack).assumed@.drop_last() == old(stack).assumed@
        && final(stack).frames@.last().lit as int == -(final(stack).assumed@.last() as int)
        && final(stack).frames@.last().seen == final(stack).comparisons.len(),
))]
fn lrat_next<H: LratHost>(host: &H, stack: &mut LratStack<LratSource>,
    mut source: LratSource, bits: &[u16], priority: &mut Vec<u16>, states: &[[u8;2]])
    -> Result<LratSource,LratError>
{
    use LratSource::*;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(stack.frames@ == old(stack).frames@),
            verus_proof_expr!(stack.assumed@ == old(stack).assumed@),
            stack.frames.len() <= stack.assumed.len(),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((verus_proof_expr!(lrat_phase(source)),
            verus_proof_expr!(lrat_left(source)),verus_proof_expr!(lrat_end(source))));
        let request = match source {
            Choice(_) => probe(0,0,0),
            Bits(comp,n,end) => probe(if comp { 2 } else { 1 },n,end),
        };
        let item = match (request,source) {
            (Probe::Choice,Choice(atom)) => match host.choice(atom) {
                Some((bit,yes,no)) => {
                    if !lrat_edge(atom,yes) || !lrat_edge(atom,no) { return Err(LratError::Reason); }
                    stack.comparisons.push(bit);
                    Some((bit,Choice(yes),Choice(no)))
                }
                None => None,
            },
            (Probe::Listed(i),Bits(false,_,end)) if i < bits.len() =>
                Some((bits[i],Bits(false,i,end),Bits(false,i,end))),
            (Probe::Comparison(i),Bits(true,_,end)) if i < priority.len() =>
                Some((priority[i],Bits(true,i,end),Bits(true,i,end))),
            (Probe::Sweep(start,end),_) => match host.open(states,start,end) {
                Some(i) if start <= i as usize && (i as usize) < end =>
                    Some((i,Bits(false,0,i as usize),Bits(false,0,i as usize))),
                Some(_) => return Err(LratError::Reason),
                None => None,
            },
            (Probe::Empty,_) => None,
            _ => return Err(LratError::Reason),
        };
        let (bit,yes,no) = item.unwrap_or((0,source,source));
        let value = if item.is_none() { 1u8 } else if (bit as usize) < states.len() {
            states[bit as usize][0]
        } else { return Err(LratError::Reason); };
        let (action,signs) = rup_split(false,item.is_some(),matches!(source,Choice(_)),
            value == 2,value == 0,stack.assumed.len(),bit);
        match action {
            0 => return Err(LratError::Conflict),
            2 => source = yes,
            3 => source = no,
            4 => {
                stack.lrat_fork(no,signs);
                return Ok(yes);
            }
            6 => {
                let (live,end) = host.inputs(states,&stack.comparisons);
                *priority = live;
                source = Bits(true,priority.len(),end);
            }
            _ => return Err(LratError::Width),
        }
    }
}

// Each fresh branch consumes one of the 128 assumption slots. Visiting
// a sibling requires a newly recorded proof row with a strictly larger ID.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap() > 0,
))]
pub(crate) fn lrat_search<H: LratHost>(host: &mut H, prefix: &[i32],
    mut source: LratSource, bits: &[u16]) -> Result<usize,LratError>
{
    if prefix.len() > 128 { return Err(LratError::Width); }
    let mut stack = lrat_start(prefix);
    let mut priority = Vec::new();
    let mut last = 0usize;
    let mut pending = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            stack.assumed.len() <= 128,
            verus_proof_expr!(stack.assumed.len() == prefix.len() + stack.frames.len()),
            verus_proof_expr!(stack.assumed@.take(prefix.len() as int) == prefix@),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((usize::MAX-last,128-stack.assumed.len()));
        let hints = match pending {
            Some(hints) => hints,
            None => match host.propagate(&stack.assumed) {
                Ok(conflict) => conflict,
                Err(states) => {
                    match lrat_next(host,&mut stack,source,bits,&mut priority,&states) {
                        Ok(next) => source = next,
                        Err(err) => return Err(err),
                    }
                    continue;
                }
            },
        };
        let id = match host.record(&stack.assumed,hints) {
            Ok(id) if id > last => id,
            Ok(_) => return Err(LratError::Reason),
            Err(err) => return Err(LratError::Record(err)),
        };
        last = id;
        pending = match stack.lrat_return(id) {
            LratReturn::Root(root) => return Ok(root),
            LratReturn::Sibling(next) => {
                source = next;
                None
            }
            LratReturn::Parent(pair) => {
                let mut hints = Vec::with_capacity(2);
                hints.push(pair[0]);
                hints.push(pair[1]);
                Some(hints)
            }
            LratReturn::Invalid => return Err(LratError::Reason),
        };
    }
}

#[derive(Clone, Copy)]
struct LratFrame<T> {
    negative: T,
    lit: i32,
    first: usize,
    seen: usize,
}

pub(crate) struct LratStack<T> {
    pub(crate) assumed: Vec<i32>,
    pub(crate) comparisons: Vec<u16>,
    frames: Vec<LratFrame<T>>,
}

#[derive(Debug, PartialEq)]
pub(crate) enum LratReturn<T> {
    Invalid,
    Root(usize),
    Sibling(T),
    Parent([usize;2]),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.assumed@ == prefix@, r.comparisons.len() == 0, r.frames.len() == 0,
))]
pub(crate) fn lrat_start<T: Copy>(prefix: &[i32]) -> LratStack<T> {
    let mut assumed = Vec::new();
    assumed.extend_from_slice(prefix);
    LratStack { assumed, comparisons: Vec::new(), frames: Vec::new() }
}

impl<T: Copy> LratStack<T> {

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).assumed.len() < 128, old(self).frames.len() <= old(self).assumed.len(),
            signs[1] as int == -(signs[0] as int),
        ensures final(self).assumed@ == old(self).assumed@.push(signs[0]),
            final(self).comparisons@ == old(self).comparisons@,
            final(self).frames@ == old(self).frames@.push(LratFrame {
                negative, lit: signs[1], first: 0, seen: old(self).comparisons.len(),
            }),
    ))]
    pub(crate) fn lrat_fork(&mut self, negative: T, signs: [i32;2]) {
        self.frames.push(LratFrame {
            negative, lit: signs[1], first: 0, seen: self.comparisons.len(),
        });
        self.assumed.push(signs[0]);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match r {
            LratReturn::Invalid => *final(self) == *old(self),
            LratReturn::Root(id) => *final(self) == *old(self)
                && old(self).frames.len() == 0 && id == child && id > 0,
            LratReturn::Sibling(next) => {
                let f = old(self).frames@.last();
                &&& old(self).frames.len() > 0 && old(self).assumed.len() > 0
                &&& f.first == 0 && child > 0 && next == f.negative
                &&& final(self).frames@ == old(self).frames@.drop_last().push(LratFrame { first: child, ..f })
                &&& final(self).assumed@ == old(self).assumed@.drop_last().push(f.lit)
                &&& f.seen <= old(self).comparisons.len()
                &&& final(self).comparisons@ == old(self).comparisons@.take(f.seen as int)
            },
            LratReturn::Parent(ids) => {
                &&& old(self).frames.len() > 0 && old(self).assumed.len() > 0
                &&& ids[0] == old(self).frames@.last().first && 0 < ids[0] < ids[1] == child
                &&& final(self).frames@ == old(self).frames@.drop_last()
                &&& final(self).assumed@ == old(self).assumed@.drop_last()
                &&& final(self).comparisons@ == old(self).comparisons@
            },
        },
    ))]
    pub(crate) fn lrat_return(&mut self, child: usize) -> LratReturn<T> {
        let depth = self.frames.len();
        let (prior,saved) = if depth > 0 {
            let frame = self.frames[depth-1];
            (frame.first,frame.seen)
        } else { (0,0) };
        let result = resume(depth,prior,child);
        let action = match result {
            Resume::Invalid => 0, Resume::Done(_) => 1,
            Resume::Negative(_) => 2, Resume::Merge(_) => 3,
        };
        let [step,width,keep] = generated_lrat::omega_restore([
            action,self.assumed.len() as u64,saved as u64,self.comparisons.len() as u64,
        ]).1;
        match (step,result) {
            (1,Resume::Done(id)) => LratReturn::Root(id),
            (2,Resume::Negative(first)) => {
                let frame = self.frames[depth-1];
                self.frames[depth-1] = LratFrame { first, ..frame };
                self.comparisons.truncate(keep as usize);
                self.assumed[width as usize] = frame.lit;
                LratReturn::Sibling(frame.negative)
            }
            (3,Resume::Merge(hints)) => {
                self.frames.pop();
                self.assumed.truncate(width as usize);
                LratReturn::Parent(hints)
            }
            _ => LratReturn::Invalid,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == (if bits == 0 {orders as int} else {0}),
        r[1] == (if bits == 0 {debits as int} else {0}),
        r[2] == (if bits == 0 {faults as int} else {0}),
        r[3] == (if bits == 0 {reflexive as int} else {0}),
        r[4] == (if bits == 0 {5int} else {6}),
))]
pub fn proof_passes(bits: usize, orders: usize, debits: usize, faults: usize, reflexive: usize)
    -> [u64; 5]
{
    generated_lrat::omega_passes([
        bits as u64, orders as u64, debits as u64, faults as u64, reflexive as u64,
    ]).1
}

pub(crate) struct OrderBit {
    pub(crate) borrow: [u16;3],
    pub(crate) inputs: [u16;3],
}

pub(crate) trait LratTarget: LratHost {
    fn retain(&mut self, assumed: &[i32], id: usize);
    fn call_goal(&self, wire: u16) -> Option<Atom>;
    fn comparison(&mut self) -> Option<(u16,[u16;64])>;
    fn complement(&self, x: u16) -> Option<u16>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r[0] == -(b[0] as int), r[1] == -(b[1] as int), r[2] == b[2],
))]
fn lrat_order(b: [u16;3]) -> [i32;3] {
    let (_, [ab,bc,ac]) = generated_lrat::omega_order_row([b[0] as u64,b[1] as u64,b[2] as u64]);
    [(ab as i64 - 4294967296) as i32,(bc as i64 - 4294967296) as i32,ac as i32]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Ok(id) => id > 0,
        Err(LratError::Reason) | Err(LratError::Record(_)) => true,
        _ => false,
    },
))]
fn lrat_record<H:LratHost>(host: &mut H, assumed: &[i32], hints: Vec<usize>) -> Result<usize,LratError> {
    match host.record(assumed,hints) {
        Ok(0) => Err(LratError::Reason),
        Ok(id) => Ok(id),
        Err(err) => Err(LratError::Record(err)),
    }
}

// A fault without a derivation stays in the violation circuit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures direct || choice.is_none() ==> match r {
        Err(LratError::Conflict) | Err(LratError::Width) => false,
        _ => true,
    },
))]
fn lrat_unit<H:LratTarget>(host: &mut H, lit: i32, choice: Option<Atom>, direct: bool)
    -> Result<(),LratError>
{
    let hints = host.propagate(&[lit]);
    let id = match learn(if direct {3} else {1},hints.is_ok(),choice.is_some()) {
        1 => lrat_record(host,&[lit],hints.unwrap())?,
        2 => lrat_search(host,&[lit],LratSource::Choice(choice.unwrap()),&[])?,
        _ => return Ok(()),
    };
    host.retain(&[lit],id);
    Ok(())
}

// Consume the first live word from its high end before other inputs.
// The fallback still covers the whole input range.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == bits.len(),
        exists|k:int| 0 <= k <= bits.len() &&
            r@ == bits@.skip(k) + bits@.take(k),
))]
fn lrat_rotate(bits: &[u16], stop: usize) -> Vec<u16> {
    let mut count = 0;
    while count < bits.len() && (bits[count] as usize) < stop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([count <= bits.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bits.len()-count,));
        count += 1;
    }
    let mut result = Vec::with_capacity(bits.len());
    result.extend_from_slice(&bits[count..]);
    result.extend_from_slice(&bits[..count]);
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|i:int| 0 <= i < debit.len() ==> (#[trigger] debit@[i])[0] > 0 && debit@[i][1] > 0,
    ensures r.is_ok() ==> r.unwrap() > 0,
))]
pub(crate) fn lrat_proof<H:LratTarget>(host: &mut H, bits: &[u16], order: &[OrderBit],
    debit: &[[u16;5]], faults: &[u16], reflexive: usize, inputs: u16) -> Result<usize,LratError>
{
    use LratSource::Bits;
    let [edges,pairs,goals,words,last] = proof_passes(bits.len(),order.len(),debit.len(),faults.len(),reflexive);
    if last == 6 {
        return lrat_search(host,&[],Bits(false,bits.len(),0),bits);
    }
    let mut i = 0usize;
    while i < edges as usize {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([edges as usize == order.len(), i <= order.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((order.len()-i,));
        let row = lrat_order(order[i].borrow);
        let id = lrat_search(host,&row,Bits(false,3,0),&order[i].inputs)?;
        host.retain(&row,id);
        i += 1;
    }
    let mut j = 0usize;
    while j < pairs as usize {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pairs as usize == debit.len(), j <= debit.len(),
            verus_proof_expr!(forall|k:int| 0 <= k < debit.len() ==> (#[trigger] debit@[k])[0] > 0 && debit@[k][1] > 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((debit.len()-j,));
        let [carry,borrow,x,y,prior] = debit[j];
        if let Some(row) = debit_assumptions(carry,borrow) {
            let id = lrat_search(host,&row,Bits(false,3,0),&[x,y,prior])?;
            host.retain(&row,id);
        }
        j += 1;
    }
    let mut g = 0usize;
    while g < goals as usize {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([goals as usize == faults.len(), g <= faults.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((faults.len()-g,));
        let wire = faults[g];
        let choice = host.call_goal(wire);
        lrat_unit(host,wire as i32,choice,false)?;
        g += 1;
    }
    let mut left = words;
    while left != 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left,));
        let Some((goal,word)) = host.comparison() else { return Err(LratError::Reason) };
        left -= 1;
        if learn(2,host.propagate(&[goal as i32]).is_ok(),false) != 3 { continue; }
        let mut bit = 0;
        while bit < 64 {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([bit <= 64]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((64-bit,));
            if let Some(wire) = host.complement(word[bit]) {
                lrat_unit(host,-(wire as i32),None,true)?;
            }
            bit += 1;
        }
    }
    let states = match host.propagate(&[]) {
        Ok(hints) => return lrat_record(host,&[],hints),
        Err(states) => states,
    };
    let mut roots = Vec::new();
    let mut k = 0usize;
    while k < faults.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([k <= faults.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((faults.len()-k,));
        let w = faults[k];
        if w as usize >= states.len() || states[w as usize][0] > 2 { return Err(LratError::Reason); }
        if focus(true,false,states[w as usize][0]) { roots.push(w); }
        k += 1;
    }
    let (live,_) = host.inputs(&states,&roots);
    let first = if live.is_empty() { 3 } else { live[0] };
    if first < 3 { return Err(LratError::Reason); }
    let (stop,end) = root_limits(first,inputs);
    let priority = lrat_rotate(&live,stop);
    lrat_search(host,&[],Bits(false,priority.len(),end),&priority)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first >= 3,
    ensures r.0 == 3 + 64 * ((first - 3) / 64 + 1),
        first < r.0 <= first + 64, r.1 == inputs + 3,
))]
pub fn root_limits(first: u16, inputs: u16) -> (usize, usize) {
    let n = first as u64 - 3;
    let (_, [stop, end]) = generated_lrat::omega_root([first as u64, n % 64, inputs as u64]);
    #[cfg(verus_keep_ghost)]
    proof! { assert(n == 64 * (n / 64) + n % 64); }
    (stop as usize, end as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= mode <= 3,
    ensures r == (if mode == 2 { if conflict { 0int } else { 3 } }
        else if conflict { 1 } else if mode == 1 && choice { 2 } else { 0 }),
))]
pub fn learn(mode: u64, conflict: bool, choice: bool) -> u64 {
    generated_lrat::omega_learn([mode, conflict as u64, choice as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= 262144, last <= 524288,
    ensures r[0] == (if last >= base+16384 { 0int } else if width > 128 { 2 }
        else if hints == 0 { 3 } else { 1 }),
        r[1] == last+1,
))]
pub fn lrat_line(base: usize, last: usize, width: usize, hints: usize) -> [u64; 2] {
    generated_lrat::omega_line([base as u64, last as u64, width as u64, hints as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (0 < hint <= last), r.1 == (bytes <= 16*1024*1024),
))]
pub fn lrat_check(hint: usize, last: usize, bytes: usize) -> (bool, bool) {
    let (_, [valid, fits]) = generated_lrat::omega_check([hint as u64, last as u64, bytes as u64]);
    (valid == 1, fits == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 2,
    ensures r == (if fault { state != 0 } else { live && state == 1 }),
))]
pub fn focus(fault: bool, live: bool, state: u8) -> bool {
    generated_lrat::omega_focus([fault as u64, live as u64, state as u64]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ext_equal(r, [if left == 0 { if reasons {4u64} else {3} }
        else if reasons {2u64} else {1},32,48,10,1]),
))]
fn lrat_layout(reasons: bool, left: usize) -> [u64; 5] {
    generated_lrat::omega_layout([reasons as u64,left as u64]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires -65535 <= lit <= 65535,
    ensures r == -(lit as int),
))]
pub fn learned_literal(lit: i32) -> i32 {
    [lit, -lit][lrat_layout(false,1)[4] as usize]
}

#[derive(Debug, PartialEq)]
pub(crate) enum LratWrite { Clauses, Width, Missing, Invalid, Bytes }

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn lrat_integer(s: Seq<u8>, n: int) -> bool {
        if n < 0 { s.len() > 1 && s[0] == 45 && digits(s.drop_first(),-n) }
        else { digits(s,n) }
    }

    // Each step consumes one space and a signed decimal, from the right.
    pub closed spec fn lrat_fields(start: Seq<u8>, text: Seq<u8>, args: Seq<i32>,
                                   ids: Seq<usize>, reasons: bool, n: int) -> bool
        decreases n,
    {
        if n <= 0 { start == text }
        else {
            let value = if reasons { ids[n-1] as int } else { -(args[n-1] as int) };
            exists|i:int| 0 <= i < text.len() && text[i] == 32 &&
                lrat_integer(text.skip(i+1),value) &&
                lrat_fields(start,#[trigger] text.take(i),args,ids,reasons,n-1)
        }
    }

    proof fn lrat_extend(start: Seq<u8>, text: Seq<u8>, args: Seq<i32>, ids: Seq<usize>,
                         reasons: bool, n: int, split: int)
        requires n >= 0, 0 <= split < text.len(), text[split] == 32,
            lrat_fields(start,text.take(split),args,ids,reasons,n),
            lrat_integer(text.skip(split+1),if reasons { ids[n] as int } else { -(args[n] as int) }),
        ensures lrat_fields(start,text,args,ids,reasons,n+1),
    {
        assert(exists|i:int| 0 <= i < text.len() && text[i] == 32 &&
            lrat_integer(text.skip(i+1),if reasons { ids[n] as int } else { -(args[n] as int) }) &&
            lrat_fields(start,#[trigger] text.take(i),args,ids,reasons,n));
    }

    pub closed spec fn lrat_row(old_text: Seq<u8>, text: Seq<u8>, id: int,
                                args: Seq<i32>, ids: Seq<usize>) -> bool {
        exists|start:Seq<u8>, end:Seq<u8>|
            preserves(old_text,start) && lrat_integer(start.skip(old_text.len() as int),id)
            && #[trigger] lrat_fields(start,end,args,ids,false,args.len() as int)
            && text.len() >= 3 && text.skip(text.len()-3) == seq![32u8,48u8,10u8]
            && lrat_fields(end + seq![32u8,48u8],text.take(text.len()-3),args,ids,true,ids.len() as int)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures preserves(old(out)@,final(out)@),
        lrat_integer(final(out)@.skip(old(out).len() as int), value as int),
))]
fn lrat_integer_bytes(out: &mut Vec<u8>, value: i64) {
    let magnitude = if value < 0 { (-(value as i128)) as u128 } else { value as u128 };
    let (word,at) = decimal(magnitude,value < 0);
    out.extend_from_slice(&word[at..]);
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = out@.skip(old(out).len() as int);
        assert(ext_equal(out@.take(old(out).len() as int),old(out)@));
        assert(ext_equal(s,word@.skip(at as int)));
        if value < 0 {
            assert(ext_equal(s.drop_first(),word@.subrange(at+1,40)));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires last <= 524288,
        forall|i:int| 0 <= i < args.len() ==> -65535 <= #[trigger] args@[i] <= 65535,
    ensures preserves(old(out)@,final(out)@),
        ok == (!reasons || forall|i:int| 0 <= i < ids.len() ==> 0 < #[trigger] ids@[i] <= last),
        ok ==> lrat_fields(old(out)@,final(out)@,args@,ids@,reasons,
            if reasons { ids.len() as int } else { args.len() as int }),
))]
fn lrat_list(out: &mut Vec<u8>, args: &[i32], ids: &[usize], last: usize, reasons: bool) -> bool {
    let len = if reasons { ids.len() } else { args.len() };
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= len, last <= 524288,
            len == if reasons { ids.len() } else { args.len() },
            verus_proof_expr!(preserves(old(out)@,out@)),
            verus_proof_expr!(forall|k:int| 0 <= k < args.len() ==> -65535 <= #[trigger] args@[k] <= 65535),
            verus_proof_expr!(reasons ==> forall|k:int| 0 <= k < i ==> 0 < #[trigger] ids@[k] <= last),
            verus_proof_expr!(lrat_fields(old(out)@,out@,args@,ids@,reasons,i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((len-i,));
        let [kind,space,_,_,_] = lrat_layout(reasons,len-i);
        let value = match kind {
            1 => learned_literal(args[i]) as i64,
            2 => {
                let id = ids[i];
                if !lrat_check(id,last,0).0 { return false; }
                id as i64
            }
            _ => return true,
        };
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        out.push(space as u8);
        lrat_integer_bytes(out,value);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = before@.len() as int;
            assert(ext_equal(out@.take(n),before@));
            still_present(old(out)@,before@,out@);
            assert(lrat_fields(old(out)@,out@.take(n),args@,ids@,reasons,i as int));
            assert(out@.take(n+1) == before@.push(32u8));
            assert(out@.take(n+1)[n] == before@.push(32u8)[n]);
            lrat_extend(old(out)@,out@,args@,ids@,reasons,i as int,n);
        }
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= 262144, last <= 524288,
        forall|i:int| 0 <= i < args.len() ==> -65535 <= #[trigger] args@[i] <= 65535,
    ensures match r {
        Ok(id) => id == last+1 && id <= base+16384 && args.len() <= 128 &&
            ids.len() > 0 && final(out).len() <= 16777216 && preserves(old(out)@,final(out)@) &&
            (forall|i:int| 0 <= i < ids.len() ==> 0 < #[trigger] ids@[i] <= last) &&
            lrat_row(old(out)@,final(out)@,id as int,args@,ids@),
        Err(_) => final(out)@ == old(out)@,
    },
))]
pub(crate) fn lrat_append(out: &mut Vec<u8>, base: usize, last: usize, args: &[i32], ids: &[usize])
    -> Result<usize,LratWrite>
{
    use LratWrite::*;
    let [status,number] = lrat_line(base,last,args.len(),ids.len());
    match status {
        0 => return Err(Clauses),
        2 => return Err(Width),
        3 => return Err(Missing),
        _ => {}
    }
    let start = out.len();
    let [_,space,zero,lf,_] = lrat_layout(false,0);
    lrat_integer_bytes(out,number as i64);
    #[cfg(verus_keep_ghost)]
    let header: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
    lrat_list(out,args,ids,last,false);
    #[cfg(verus_keep_ghost)]
    let literals: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
    out.extend_from_slice(&[space as u8,zero as u8]);
    #[cfg(verus_keep_ghost)]
    proof! {
        still_present(old(out)@,header@,literals@);
        assert(out@ == literals@ + seq![32u8,48u8]);
        assert(preserves(literals@,out@));
        still_present(old(out)@,literals@,out@);
    }
    let valid = lrat_list(out,args,ids,last,true);
    #[cfg(verus_keep_ghost)]
    proof! { still_present(old(out)@,literals@ + seq![32u8,48u8],out@); }
    if !valid {
        out.truncate(start);
        return Err(Invalid);
    }
    #[cfg(verus_keep_ghost)]
    let fields: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
    out.extend_from_slice(&[space as u8,zero as u8,lf as u8]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(out@.take(out.len()-3),fields@));
        assert(ext_equal(out@.skip(out.len()-3),seq![32u8,48u8,10u8]));
        still_present(old(out)@,fields@,out@);
        reveal(lrat_row);
        assert(lrat_row(old(out)@,out@,number as int,args@,ids@));
    }
    if !lrat_check(0,last,out.len()).1 {
        out.truncate(start);
        return Err(Bytes);
    }
    Ok(number as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 <= r.1,
        (r.0 == a && r.1 == b) || (r.0 == b && r.1 == a),
))]
pub fn wire_key(a: u16, b: u16) -> (u16, u16) {
    let (_, [lo, hi]) = generated::omega_wire_key([a as u64, b as u64]);
    (lo as u16, hi as u16)
}

// L0 checks the final four NANDs as an ordered comparator with false.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == 2, r.1 == 10, r.2 == 3,
        ext_equal(r.3, [(3u16,3u16),(3,4),(5,5),(6,1),(6,7),(1,7),(8,9)]),
))]
pub(crate) fn xor_rule() -> (u16, u16, u16, [(u16,u16); 7]) {
    let (_, [filter,bad,bit,a,b,c,d,e,f,g,h,i,j,k,l,m,n]) = generated_lrat::omega_xor_rule([1,2]);
    (filter as u16, bad as u16, bit as u16, [
        (a as u16,b as u16), (c as u16,d as u16), (e as u16,f as u16), (g as u16,h as u16),
        (i as u16,j as u16), (k as u16,l as u16), (m as u16,n as u16),
    ])
}

/// The lookup supplies zero on a miss. A full table can still serve a hit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (0 < key.0 <= key.1 <= inputs + used + 2 <= u16::MAX &&
            if cached == 0 { inputs + used + 3 <= u16::MAX }
            else { inputs + 2 < cached && key.1 < cached <= inputs + used + 2 }),
        r.is_some() ==> key.1 < r.unwrap().0,
        r.is_some() && cached == 0 ==> r.unwrap().0 == inputs + used + 3,
        r.is_some() && cached != 0 ==> r.unwrap().0 == cached,
        r.is_some() ==> r.unwrap().1 == if cached != 0 { 0int } else if key.0 == key.1 { 2int } else { 1int },
))]
pub fn wire_slot(inputs: u16, used: usize, key: (u16, u16), cached: u16) -> Option<(u16, u64)> {
    if used > u16::MAX as usize { return None; }
    let (_, [id, action]) = generated::omega_wire_slot([
        inputs as u64, used as u64, key.0 as u64, key.1 as u64, cached as u64,
    ]);
    if id == 0 { None } else { Some((id as u16, action)) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_none() == (x != 1 && x != 2 && cached == 0),
        r.is_some() ==> r.unwrap() == if x == 1 { 2int } else if x == 2 { 1int }
            else { cached as int },
))]
pub fn inverse(x: u16, cached: u16) -> Option<u16> {
    let (_, [id]) = generated::omega_inverse([x as u64, cached as u64]);
    if id == 0 { None } else { Some(id as u16) }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn gate_at(bytes: Seq<u8>, i: int, gate: (u16, u16)) -> bool {
        wire_at(bytes, 12 + 4 * i, gate.0) && wire_at(bytes, 14 + 4 * i, gate.1)
    }

    pub open spec fn oc_prefix(bytes: Seq<u8>, inputs: u16, gates: Seq<(u16, u16)>,
        filter: u16, bad: u16, done: int) -> bool {
        0 <= done <= gates.len() && bytes.len() == 12 + 4 * done
        && bytes[0] == 79 && bytes[1] == 67 && bytes[2] == 48 && bytes[3] == 49
        && wire_at(bytes, 4, inputs) && wire_at(bytes, 6, gates.len() as u16)
        && wire_at(bytes, 8, filter) && wire_at(bytes, 10, bad)
        && forall|i: int| 0 <= i < done ==> gate_at(bytes, i, #[trigger] gates[i])
    }
}

/// Write each NAND exactly once in its original wire order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires gates.len() <= u16::MAX,
    ensures oc_prefix(r@, inputs, gates@, filter, bad, gates.len() as int),
))]
pub fn circuit_bytes(inputs: u16, gates: &[(u16, u16)], filter: u16, bad: u16) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(12 + 4 * gates.len());
    bytes.extend_from_slice(&oc_header(inputs, gates.len() as u16, filter, bad));
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(oc_prefix(bytes@, inputs, gates@, filter, bad, i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((gates.len() - i,));
        if i == gates.len() { return bytes; }
        let (a, b) = gates[i];
        bytes.extend_from_slice(&gate_record(a, b));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j <= i implies
                gate_at(bytes@, j, #[trigger] gates@[j]) by {
                if j == i { assert(gates@[j] == (a, b)); }
            }
        }
        i += 1;
    }
}

/// A countdown starts its independent state at the same input.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.len() <= usize::MAX / 16,
    ensures
        r.len() == words.len() * (if countdown { 16int } else { 8int }),
        forall|j: int| 0 <= j < words.len() ==> witness_at(r@, j, #[trigger] words@[j]),
        countdown ==> forall|j: int| 0 <= j < words.len() ==>
            witness_at(r@, j + words.len(), #[trigger] words@[j]),
))]
pub fn witness_bytes(words: &[u64], countdown: bool) -> Vec<u8> {
    let n = words.len();
    let end = if countdown { 2 * n } else { n };
    let mut bytes = Vec::with_capacity(8 * end);
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            n == words.len(), i <= end,
            verus_proof_expr!(end == (if countdown { 2 * n } else { n as int })),
            verus_proof_expr!(bytes.len() == 8 * i),
            verus_proof_expr!(forall|j: int| 0 <= j < n && j < i ==>
                witness_at(bytes@, j, #[trigger] words@[j])),
            verus_proof_expr!(forall|j: int| 0 <= j < n && j + n < i ==>
                witness_at(bytes@, j + n, #[trigger] words@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((end - i,));
        if i == end { return bytes; }
        let slot = if i < n { i } else { i - n };
        bytes.extend_from_slice(&witness_record(words[slot]));
        i += 1;
    }
}

pub enum ScanError {
    Source,
    Tokens(usize),
    Span(usize),
    Depth(usize),
    Symbol(usize, u32),
    Text(usize),
    Zero(usize),
    Full(usize),
}

/// The standalone entry may be outside the source limit or past EOF.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase == 2 || phase == 3,
    ensures match r {
        Ok((end, bytes)) => start + 2 <= end <= src.len() && src[start as int] == 34
            && src[end - 1] == 34 && bytes.len() <= 128,
        Err(ScanError::Text(at)) | Err(ScanError::Zero(at)) | Err(ScanError::Full(at)) => at == start,
        _ => false,
    },
))]
pub fn read_quote(src: &[u8], start: usize, phase: u64) -> Result<(usize, Vec<u8>), ScanError> {
    if start >= src.len() { return Err(ScanError::Text(start)); }
    let mut pos = start;
    let mut bytes = Vec::new();
    let (mut state, mut high, mut unit) = (8, 0, 0);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            start <= pos, pos <= src.len(), bytes.len() <= 128, phase == 2 || phase == 3,
            verus_proof_expr!(pos == start ==> state == 8),
            verus_proof_expr!(pos > start ==> src[start as int] == 34),
            state <= 8, high <= 65535, unit <= 4095,
            state != 2 || unit == 0, state != 3 || unit <= 15, state != 4 || unit <= 255,
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((src.len() - pos,));
        let c = if pos < src.len() { src[pos] } else { 0 };
        let ([action, end, decoder, pending, prefix, count], buf) =
            quote_step(state, high, unit, c, bytes.len(), phase, pos, src.len());
        match action {
            1 | 7 => return Ok((end as usize, bytes)),
            2 => {
                let mut i = 0;
                loop {
                    #[cfg(verus_keep_ghost)]
                    verus_builtin::invariant([i <= count as usize, count <= 4,
                        verus_proof_expr!(bytes.len() + count - i <= 128)]);
                    #[cfg(verus_keep_ghost)]
                    verus_builtin::decreases((count as usize - i,));
                    if i == count as usize { break; }
                    bytes.push(buf[i]);
                    i += 1;
                }
                pos = end as usize;
                state = decoder;
                high = pending;
                unit = prefix;
            }
            5 => return Err(ScanError::Zero(start)),
            6 => return Err(ScanError::Full(start)),
            _ => return Err(ScanError::Text(start)),
        }
    }
}

pub struct Lexeme {
    pub start: usize,
    pub end: usize,
    pub depth: u64,
    pub decoded: Option<Vec<u8>>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= src.len() <= 65535, offset <= 3,
    ensures r == (if pos + offset < src.len() { src[pos + offset] } else { 0u8 }),
))]
fn look_byte(src: &[u8], pos: usize, offset: usize) -> u8 {
    if pos + offset < src.len() { src[pos + offset] } else { 0 }
}

/// Return one complete token. A pending word ends before its delimiter,
/// so the caller can re-enter at exactly the byte following that word.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires from <= src.len(), used <= 4096, depth <= 64,
    ensures match r {
        Ok(Some(t)) => from <= t.start < t.end <= src.len() <= 65535
            && used < 4096 && t.depth <= 64
            && (t.decoded.is_some() ==> t.start + 2 <= t.end && t.decoded.unwrap().len() <= 128
                && src[t.start as int] == 34 && src[t.end - 1] == 34 && t.depth == depth),
        Ok(None) => src.len() <= 65535,
        Err(ScanError::Source) => src.len() > 65535,
        Err(ScanError::Tokens(_)) => used == 4096,
        Err(ScanError::Depth(_)) => depth == 64,
        _ => true,
    },
))]
pub fn next_token(src: &[u8], from: usize, used: usize, depth: u64)
    -> Result<Option<Lexeme>, ScanError>
{
    let size = src.len();
    if cursor(size, from, 0) == 0 { return Err(ScanError::Source); }
    let (mut pos, mut start) = (from, from);
    let (mut mode, mut phase) = (0, 0);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            size == src.len(), size <= 65535, used <= 4096, depth <= 64,
            from <= start, start <= pos, pos <= size, mode <= 2, phase <= 1,
            mode != 1 || (start < pos && used < 4096),
            verus_proof_expr!(phase == 1 ==> pos+8 <= size),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size - pos, verus_proof_expr!(scan_rank(mode, phase))));
        let mut scalar = 0;
        let [after, end, origin, action, next, level] = if phase == 1 {
            let block = [src[pos], src[pos+1], src[pos+2], src[pos+3],
                src[pos+4], src[pos+5], src[pos+6], src[pos+7]];
            scanner_block(size, pos, start, mode, block, depth)
        } else {
            let window = [look_byte(src, pos, 0), look_byte(src, pos, 1),
                look_byte(src, pos, 2), look_byte(src, pos, 3)];
            let (code, width) = source_scalar(window);
            scalar = code;
            scanner_step(size, [
                mode, window[0] as u64, window[1] as u64, window[2] as u64,
                code as u64, width, pos as u64, start as u64, used as u64,
            ], depth)
        };
        start = origin as usize;
        match action {
            1 => {
                mode = after;
                pos = end as usize;
                phase = next;
            }
            2 => return Ok(Some(Lexeme { start, end: end as usize, depth: level, decoded: None })),
            3 => return match read_quote(src, start, next) {
                Ok((end, bytes)) => Ok(Some(Lexeme { start, end, depth, decoded: Some(bytes) })),
                Err(e) => Err(e),
            },
            4 => return Err(ScanError::Tokens(start)),
            5 => return Err(ScanError::Span(start)),
            6 => return Err(ScanError::Depth(start)),
            7 => return Ok(None),
            _ => return Err(ScanError::Symbol(pos, scalar)),
        }
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn token_at(t: Token<'_>, src: Seq<u8>, start: int, end: int, words: &Vocabulary) -> bool {
        let raw = t.raw.spec_bytes();
        let m = words.marks(raw);
        &&& 0 <= start < end <= src.len()
        &&& raw == src.subrange(start, end)
        &&& raw.len() > 0
        &&& t.operand == m[0] <= 20 && t.body == m[1] <= 33
        &&& looks_like(t.look, m[0], m[2])
        &&& t.kind <= 5
        &&& (t.kind == 1) == (65 <= raw[0] <= 90 || 97 <= raw[0] <= 122)
        &&& (t.kind == 2) == (48 <= raw[0] <= 57)
        &&& t.decoded.is_some() ==> raw.len() >= 2 && raw[0] == 34 && raw.last() == 34
            && t.decoded.unwrap().len() <= 128
    }

    pub open spec fn in_order(ts: Seq<Token<'_>>, src: Seq<u8>, pos: int, words: &Vocabulary) -> bool
        decreases ts.len(),
    {
        ts.len() == 0 || exists|a: int, b: int|
            b <= pos && #[trigger] token_at(ts.last(), src, a, b, words)
            && in_order(ts.drop_last(), src, a, words)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires token_at(item, src.spec_bytes(), start as int, end as int, words),
        in_order(old(tokens)@, src.spec_bytes(), start as int, words),
    ensures final(tokens)@ == old(tokens)@.push(item),
        in_order(final(tokens)@, src.spec_bytes(), end as int, words),
))]
fn push_token<'a>(tokens: &mut Vec<Token<'a>>, item: Token<'a>, src: &str, start: usize, end: usize,
                  words: &Vocabulary) {
    let _ = (src, start, end, words);
    tokens.push(item);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(tokens@.drop_last(), old(tokens)@);
        assert(token_at(tokens@.last(), src.spec_bytes(), start as int, end as int, words));
        reveal_with_fuel(in_order, 2);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.valid(),
    ensures match r {
        Ok(ts) => src.spec_bytes().len() <= 65535 && ts.len() <= 4096
            && in_order(ts@, src.spec_bytes(), src.spec_bytes().len() as int, words),
        Err(ScanError::Source) => src.spec_bytes().len() > 65535,
        _ => true,
    },
))]
pub fn lex<'a>(src: &'a str, words: &Vocabulary) -> Result<Vec<Token<'a>>, ScanError> {
    let mut tokens = Vec::new();
    let (mut pos, mut depth) = (0usize, 0u64);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= src.len(), depth <= 64, tokens.len() <= 4096,
            verus_proof_expr!(words.valid()),
            verus_proof_expr!(in_order(tokens@, src.spec_bytes(), pos as int, words)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((src.len() - pos,));
        let t = match next_token(src.as_bytes(), pos, tokens.len(), depth) {
            Err(e) => return Err(e),
            Ok(None) => {
                #[cfg(verus_keep_ghost)]
                proof! { reveal_with_fuel(in_order, 2); }
                return Ok(tokens);
            }
            Ok(Some(t)) => t,
        };
        if !src.is_char_boundary(t.end) { return Err(ScanError::Span(t.start)); }
        let (prefix, _) = src.split_at(t.end);
        if !prefix.is_char_boundary(t.start) { return Err(ScanError::Span(t.start)); }
        let (_, raw) = prefix.split_at(t.start);
        let bytes = raw.as_bytes();
        let ([operand, body, _], look) = words.recognize(bytes);
        let kind = omega_kind([bytes[0] as u64]).1[0];
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(bytes@, src.spec_bytes().subrange(t.start as int,t.end as int));
            reveal_with_fuel(in_order, 2);
            assert(in_order(tokens@, src.spec_bytes(), t.start as int, words));
        }
        let item = Token { raw, decoded: t.decoded, operand, body, kind, look };
        push_token(&mut tokens, item, src, t.start, t.end, words);
        pos = t.end;
        depth = t.depth;
    }
}

// Each Omega producer returns one column for a contiguous set of rows.
// Transpose once so that rendering reads each row in order.
pub type RustTemplates = [[u64; 129]; 43];

struct RustColumn {
    heading: [u64; 4],
    input: [u64; 2],
    dispatch: [u64; 2],
    contract: [u64; 8],
    body: [u64; 8],
    statement: [u64; 7],
    wide: [u64; 5],
    low: [u64; 3],
    flag: [u64; 4],
}

#[cfg(verus_keep_ghost)]
verus! {
    pub type Templates = Seq<[u64; 129]>;
    impl RustColumn {
        pub closed spec fn at(&self, k: int) -> u64 {
            if k < 4 { self.heading[k] }
            else if k < 6 { self.input[k - 4] }
            else if k < 8 { self.dispatch[k - 6] }
            else if k < 16 { self.contract[k - 8] }
            else if k < 24 { self.body[k - 16] }
            else if k < 31 { self.statement[k - 24] }
            else if k < 36 { self.wide[k - 31] }
            else if k < 39 { self.low[k - 36] }
            else { self.flag[k - 39] }
        }

        #[verifier::prophetic]
        pub closed spec fn generated(&self, i: int) -> bool {
            let args = ([i as u64],);
            &&& generated_program::omega_heading_rows.ensures(args, (true, self.heading))
            &&& generated_program::omega_input_rows.ensures(args, (true, self.input))
            &&& generated_program::omega_dispatch_rows.ensures(args, (true, self.dispatch))
            &&& generated_rust::omega_contract_rows.ensures(args, (true, self.contract))
            &&& generated_rust::omega_body_rows.ensures(args, (true, self.body))
            &&& generated_rust::omega_statement_rows.ensures(args, (true, self.statement))
            &&& generated_word::omega_wide_rows.ensures(args, (true, self.wide))
            &&& generated_word::omega_low_rows.ensures(args, (true, self.low))
            &&& generated_word::omega_flag_rows.ensures(args, (true, self.flag))
        }
    }

    #[verifier::prophetic]
    pub closed spec fn generated_at(t: Templates, i: int) -> bool {
        exists|c: RustColumn| #[trigger] c.generated(i)
            && forall|k:int| 0 <= k < 43 ==> #[trigger] t[k][i] == c.at(k)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= 128,
    ensures r.generated(i as int),
))]
fn read_column(i: u64) -> RustColumn {
    RustColumn {
        heading: generated_program::omega_heading_rows([i]).1,
        input: generated_program::omega_input_rows([i]).1,
        dispatch: generated_program::omega_dispatch_rows([i]).1,
        contract: generated_rust::omega_contract_rows([i]).1,
        body: generated_rust::omega_body_rows([i]).1,
        statement: generated_rust::omega_statement_rows([i]).1,
        wide: generated_word::omega_wide_rows([i]).1,
        low: generated_word::omega_low_rows([i]).1,
        flag: generated_word::omega_flag_rows([i]).1,
    }
}

impl RustColumn {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires k < 43,
        ensures r == self.at(k as int),
    ))]
    fn value(&self, k: usize) -> u64 {
        let [h0, h1, h2, h3] = self.heading;
        let [i4, i5] = self.input;
        let [d6, d7] = self.dispatch;
        let [c8, c9, c10, c11, c12, c13, c14, c15] = self.contract;
        let [b16, b17, b18, b19, b20, b21, b22, b23] = self.body;
        let [s24, s25, s26, s27, s28, s29, s30] = self.statement;
        let [w31, w32, w33, w34, w35] = self.wide;
        let [l36, l37, l38] = self.low;
        let [f39, f40, f41, f42] = self.flag;
        generated_program::omega_rust_cell([
            k as u64,
            h0, h1, h2, h3,
            i4, i5,
            d6, d7,
            c8, c9, c10, c11, c12, c13, c14, c15,
            b16, b17, b18, b19, b20, b21, b22, b23,
            s24, s25, s26, s27, s28, s29, s30,
            w31, w32, w33, w34, w35,
            l36, l37, l38,
            f39, f40, f41, f42,
        ]).1[0]
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < 129,
    ensures forall|k:int, j:int| 0 <= k < 43 && 0 <= j < 129 ==>
        #[trigger] final(t)[k][j] == (if j == i { col.at(k) } else { old(t)[k][j] }),
))]
fn set_column(t: &mut RustTemplates, i: usize, col: &RustColumn) {
    let mut k = 0;
    while k < 43 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            k <= 43, i < 129,
            verus_proof_expr!(forall|r:int, j:int| 0 <= r < 43 && 0 <= j < 129 ==>
                #[trigger] t[r][j] == (if r < k && j == i { col.at(r) } else { old(t)[r][j] })),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((43-k,));
        t[k][i] = col.value(k);
        k += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    ensures forall|i:int| 0 <= i < 129 ==> #[trigger] generated_at(t@, i),
))]
pub fn rust_templates() -> RustTemplates {
    let mut t = [[0u64; 129]; 43];
    let mut i = 0;
    while i < 129 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 129,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] generated_at(t@, j)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((129-i,));
        let col = read_column(i as u64);
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Templates> = verus_exec_expr!(Ghost(t@));
        set_column(&mut t, i, &col);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0 <= j < i implies #[trigger] generated_at(t@, j) by {
                assert(generated_at(prev@, j));
                let old_col = choose|c: RustColumn| #[trigger] c.generated(j)
                    && forall|k:int| 0 <= k < 43 ==> #[trigger] prev@[k][j] == c.at(k);
                assert forall|k:int| 0 <= k < 43 implies #[trigger] t[k][j] == old_col.at(k) by {
                    assert(prev@[k][j] == old_col.at(k));
                }
            }
            assert(col.generated(i as int));
            assert(generated_at(t@, i as int));
        }
        i += 1;
    }
    t
}

#[cfg(verus_keep_ghost)]
verus! {

    // Every placeholder must receive the complete spelling of the
    // corresponding source, including repeated temporary numbers.
    #[verifier::opaque]
    pub open spec fn statement_output(p: Statements, id: usize, row: int, t: Templates,
                                before: Seq<u8>, after: Seq<u8>, args: Seq<Seq<u8>>) -> bool {
        let r = p.rows[row];
        let template = t[r[0] as int]@;
        &&& args.len() == r[2] - r[1]
        &&& forall|j: int| 0 <= j < args.len() ==> spells(#[trigger] args[j],
                field_key(p.args, id, p.sources[r[1] + j]))
        &&& exists|n: int| 0 <= n <= 128 && template[n] == 0
            && #[trigger] rendered(template, args, n).is_some()
            && rendered(template, args, n).unwrap().0 == args.len()
            && after == before + rendered(template, args, n).unwrap().1
    }

    // Ghost records store the prefix immediately before each write.
    pub open spec fn row_prefix(p: Statements, id: usize, end: int, t: Templates,
                                 before: Seq<u8>, after: Seq<u8>, log: Seq<(Seq<u8>, Seq<Seq<u8>>)>) -> bool {
        log.len() == end - p.first &&
            (if log.len() == 0 { before == after } else { log[0].0 == before }) &&
            (forall|k: int| 0 <= k < log.len() ==> statement_output(p, id, p.first + k, t,
                (#[trigger] log[k]).0, if k+1 == log.len() { after } else { log[k+1].0 }, log[k].1))
    }

    #[verifier::opaque]
    pub open spec fn rows_output(p: Statements, id: usize, end: int, t: Templates,
                                 before: Seq<u8>, after: Seq<u8>) -> bool {
        exists|l| row_prefix(p, id, end, t, before, after, l)
    }

    proof fn empty_rows(p: Statements, id: usize, t: Templates, b: Seq<u8>)
        ensures rows_output(p, id, p.first as int, t, b, b),
    {
        reveal(rows_output);
        assert(row_prefix(p, id, p.first as int, t, b, b, Seq::empty()));
    }

    proof fn append_row(p: Statements, id: usize, i: int, t: Templates,
                        start: Seq<u8>, middle: Seq<u8>, end: Seq<u8>, args: Seq<Seq<u8>>)
        requires p.first <= i, rows_output(p, id, i, t, start, middle),
            statement_output(p, id, i, t, middle, end, args),
        ensures rows_output(p, id, i + 1, t, start, end),
    {
        reveal(rows_output);
        let prev = choose|l| row_prefix(p, id, i, t, start, middle, l);
        let log = prev.push((middle, args));
        assert(log.len() == i + 1 - p.first);
        assert(log[0].0 == start);
        assert forall|k: int| 0 <= k < log.len() implies statement_output(p, id, p.first + k, t,
                (#[trigger] log[k]).0, if k+1 == log.len() { end } else { log[k+1].0 }, log[k].1) by {
            if k < prev.len() {
                assert(prev[k] == log[k]);
                if k+1 < prev.len() {
                    assert(prev[k+1] == log[k+1]);
                } else {
                    assert(log[k+1].0 == middle);
                }
            } else {
                assert(p.first + k == i);
                assert(log[k] == (middle, args));
            }
        }
        assert(row_prefix(p, id, i + 1, t, start, end, log));
    }

    pub open spec fn node_prefix(nodes: Seq<Node>, base: usize, spec: bool, end: int, t: Templates,
                                  before: Seq<u8>, after: Seq<u8>, log: Seq<(Seq<u8>, Statements)>) -> bool {
        log.len() == end &&
            (if end == 0 { before == after } else { log[0].0 == before }) &&
            (forall|k: int| 0 <= k < end ==> {
                let (b, p) = #[trigger] log[k];
                p.ready() && p.describes(nodes[k], spec) &&
                rows_output(p, (base+k) as usize, p.end as int, t, b,
                    if k+1 == end { after } else { log[k+1].0 })
            })
    }

    #[verifier::opaque]
    pub open spec fn nodes_output(nodes: Seq<Node>, base: usize, spec: bool, end: int, t: Templates,
                                  before: Seq<u8>, after: Seq<u8>) -> bool {
        exists|l| node_prefix(nodes, base, spec, end, t, before, after, l)
    }

    proof fn empty_nodes(nodes: Seq<Node>, base: usize, spec: bool, t: Templates, b: Seq<u8>)
        ensures nodes_output(nodes, base, spec, 0, t, b, b),
    {
        reveal(nodes_output);
        assert(node_prefix(nodes, base, spec, 0, t, b, b, Seq::empty()));
    }

    proof fn append_node(nodes: Seq<Node>, base: usize, spec: bool, i: int, t: Templates,
                         start: Seq<u8>, middle: Seq<u8>, end: Seq<u8>, p: Statements)
        requires 0 <= i < nodes.len(), base + i <= usize::MAX,
            p.ready(), p.describes(nodes[i], spec),
            nodes_output(nodes, base, spec, i, t, start, middle),
            rows_output(p, (base + i) as usize, p.end as int, t, middle, end),
        ensures nodes_output(nodes, base, spec, i + 1, t, start, end),
    {
        reveal(nodes_output);
        let prev = choose|l| node_prefix(nodes, base, spec, i, t, start, middle, l);
        let log = prev.push((middle, p));
        assert(log.len() == i+1 && log[0].0 == start);
        assert forall|k: int| 0 <= k < i+1 implies {
            let (b, q) = #[trigger] log[k];
            q.ready() && q.describes(nodes[k], spec) &&
            rows_output(q, (base+k) as usize, q.end as int, t, b,
                if k+1 == i+1 { end } else { log[k+1].0 })
        } by {
            if k < i { assert(prev[k] == log[k]); }
        }
        assert(node_prefix(nodes, base, spec, i + 1, t, start, end, log));
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires p.ready(),
        forall|j: int| 0 <= j < p.fields ==> p.bound(id, j, text@, #[trigger] spans[j]),
    ensures result.is_ok() ==> rows_output(*p, id, p.end as int, layouts@, old(out)@, final(out)@),
))]
fn write_rows(
    out: &mut Vec<u8>, layouts: &RustTemplates, p: &Statements, id: usize,
    text: &[u8], spans: &[(usize, usize); 7],
) -> Result<(), (usize, usize, bool)> {
    let mut i = p.first;
    #[cfg(verus_keep_ghost)]
    proof! { empty_rows(*p, id, layouts@, out@); }
    while i < p.end {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(p.ready() && p.first <= i <= p.end),
            verus_proof_expr!(forall|j: int| 0 <= j < p.fields ==>
                p.bound(id, j, text@, #[trigger] spans[j])),
            verus_proof_expr!(rows_output(*p, id, i as int, layouts@, old(out)@, out@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((3 - i,));
        let [k, a, z] = p.row(i);
        let fields = Fields::Bound(text, &spans[a as usize..z as usize]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j < z - a implies
                p.bound(id, a + j, text@, #[trigger] spans[a + j]) by {}
            assert(fields.valid());
            assert forall|j: int| 0 <= j < fields.values().len() implies
                spells(#[trigger] fields.values()[j], field_key(p.args, id, p.sources[a + j])) by {
                assert(p.bound(id, a + j, text@, spans[a + j]));
            }
        }
        match render_row(out, &layouts[k as usize], fields) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(statement_output);
            assert(statement_output(*p, id, i as int, layouts@, prior@, out@, fields.values()));
            append_row(*p, id, i as int, layouts@, old(out)@, prior@, out@, fields.values());
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires base + nodes.len() <= usize::MAX,
    ensures result.is_ok() ==> nodes_output(nodes@, base, spec, nodes.len() as int, layouts@, old(out)@, final(out)@),
))]
pub fn write_statements(
    out: &mut Vec<u8>, nodes: &[Node], base: usize, spec: bool, layouts: &RustTemplates,
) -> Result<(), (usize, usize, bool)> {
    let mut text = Vec::new();
    let mut pos = base;
    let end = base + nodes.len();
    #[cfg(verus_keep_ghost)]
    proof! { empty_nodes(nodes@, base, spec, layouts@, out@); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(base <= pos <= end && end == base + nodes.len()),
            verus_proof_expr!(nodes_output(nodes@, base, spec, pos - base, layouts@, old(out)@, out@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((end - pos,));
        let Some((i,id,_,next)) = node_step(base,pos,end,0) else { return Ok(()); };
        let p = nodes[i].statements(spec);
        let spans = p.bind(id, &mut text);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        match write_rows(out, layouts, &p, id, &text, &spans) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows_output(p, id, p.end as int, layouts@, prior@, out@));
            append_node(nodes@, base, spec, i as int, layouts@, old(out)@, prior@, out@, p);
        }
        pos = next;
    }
}

type LayoutResult = Result<(), (usize, usize, bool)>;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn row_args(row: int, name: Seq<u8>, first: Seq<u8>, second: Seq<u8>)
        -> Seq<Seq<u8>>
    {
        if row == 6 { seq![first, name] }
        else if row == 16 { seq![name, first, second] }
        else if row == 9 || 20 <= row <= 22 { seq![first, second] }
        else if row <= 7 || row == 11 || row == 15 || row == 18 { Seq::empty() }
        else { seq![first] }
    }

    #[verifier::opaque]
    pub open spec fn row_text(t: Templates, row: int, fields: Seq<Seq<u8>>,
                              before: Seq<u8>, after: Seq<u8>) -> bool {
        let template = t[row]@;
        exists|n: int| 0 <= n <= 128 && template[n] == 0
            && #[trigger] rendered(template, fields, n).is_some()
            && rendered(template, fields, n).unwrap().0 == fields.len()
            && after == before + rendered(template, fields, n).unwrap().1
    }
}

// The row selects both the length and the order, even for empty arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 24,
    ensures r.is_ok() ==> row_text(t@, row as int,
        row_args(row as int, name.spec_bytes(), first@, second@), old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_frame(out: &mut Vec<u8>, t: &RustTemplates, row: usize,
               name: &str, first: &[u8], second: &[u8]) -> LayoutResult {
    let [n,a,b,c] = generated_rust::omega_arguments([row as u64]).1;
    let sources = [name.as_bytes(), first, second];
    let ordered = [sources[a as usize], sources[b as usize], sources[c as usize]];
    let args = Fields::Parts(&ordered[..n as usize]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(args.values(),row_args(row as int,name.spec_bytes(),first@,second@)));
        reveal(row_text);
    }
    render_row(out, &t[row], args)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn numbers(row: int, name: Seq<u8>, a: int, b: int, args: Seq<Seq<u8>>) -> bool {
        if row == 6 {
            args.len() == 2 && spells(args[0], (3,a)) && args[1] == name
        } else if row == 16 {
            args.len() == 3 && args[0] == name && spells(args[1], (3,a)) && spells(args[2], (3,b))
        } else if row == 20 {
            args.len() == 2 && spells(args[0], (3,a)) && spells(args[1], (3,b))
        } else {
            args.len() == 1 && spells(args[0], (3,a))
        }
    }

    pub open spec fn numeric_row(t: Templates, row: int, name: Seq<u8>, a: int, b: int,
                                 before: Seq<u8>, after: Seq<u8>) -> bool {
        exists|fields| numbers(row, name, a, b, fields)
            && #[trigger] row_text(t, row, fields, before, after)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row == 6 || row == 10 || row == 16 || row == 19 || row == 20,
        second_number.is_some() == (row == 16 || row == 20),
    ensures r.is_ok() ==> numeric_row(t@, row as int, name.spec_bytes(), a as int, (if second_number.is_some() { second_number.unwrap() as int } else { 0 }),
                                      old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_numbers(out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                 name: &str, a: u64, second_number: Option<u64>) -> LayoutResult {
    let (x,i) = decimal(a as u128, false);
    let (y,j) = match second_number {
        Some(b) => decimal(b as u128, false),
        None => ([0u8;40],40usize),
    };
    let first = &x[i..];
    let second = &y[j..];
    #[cfg(verus_keep_ghost)]
    proof! {
        let b = if second_number.is_some() { second_number.unwrap() } else { 0u64 };
        assert(ext_equal(first@.subrange(0,first@.len() as int), x@.subrange(i as int,40)));
        assert(first@[0] == x[i as int]);
        assert(spells(first@, (3,a as int)));
        if row == 16 || row == 20 {
            assert(ext_equal(second@.subrange(0,second@.len() as int), y@.subrange(j as int,40)));
            assert(second@[0] == y[j as int]);
            assert(spells(second@, (3,b as int)));
        }
        assert(numbers(row as int, name.spec_bytes(), a as int, b as int,
            row_args(row as int, name.spec_bytes(), first@, second@)));
    }
    write_frame(out, t, row, name, first, second)
}

// A borrowed projection of the same definition used by the inliner.
pub struct BackendFunction<'a> {
    pub source: &'a Compiled,
    pub inputs: usize,
    pub nodes: &'a [Node],
    pub predicate_len: usize,
    pub pre: &'a [(Atom, Atom)],
    pub guard: &'a [(Atom, Atom)],
    pub result: &'a [Atom],
    pub fallback: &'a [Atom],
    pub countdown: Option<Countdown>,
    pub checks: &'a [Check],
    pub witness: &'a [u64],
    pub post: &'a [Edge],
    pub otherwise: &'a [Edge],
}

#[cfg(verus_keep_ghost)]
verus! {
    impl BackendFunction<'_> {
        pub closed spec fn from_definition(&self, f: &Compiled) -> bool {
            &&& self.source == f && self.inputs == f.inputs
            &&& self.nodes@ == f.nodes@ && self.predicate_len == f.predicate_len
            &&& self.pre@ == f.requires@ && self.guard@ == f.guard@
            &&& self.result@ == f.result@ && self.fallback@ == f.fallback@
            &&& self.countdown == f.countdown && self.checks@ == f.checks@
            &&& self.witness@ == f.witness@ && self.post@ == f.post@
            &&& self.otherwise@ == f.otherwise@
        }
    }
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.from_definition(self),))]
    pub(crate) fn backend(&self) -> BackendFunction<'_> {
        BackendFunction {
            source: self, inputs: self.inputs, nodes: &self.nodes, predicate_len: self.predicate_len,
            pre: &self.requires, guard: &self.guard, result: &self.result, fallback: &self.fallback,
            countdown: self.countdown, witness: &self.witness, post: &self.post, otherwise: &self.otherwise,
            checks: &self.checks,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == fs.len(), forall|i:int| 0 <= i < fs.len() ==>
        #[trigger] r@[i].from_definition(&fs[i]),
))]
pub(crate) fn backend_functions(fs: &[Compiled]) -> Vec<BackendFunction<'_>> {
    let mut units: Vec<BackendFunction<'_>> = Vec::with_capacity(fs.len());
    let mut at = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            units.len() <= fs.len(),
            at == units.len(),
            verus_proof_expr!(forall|i:int| 0 <= i < units.len() ==>
                #[trigger] units@[i].from_definition(&fs[i])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(fs.len()-units.len());
        let Some(id) = next_function(&mut at, fs.len()) else { return units; };
        let unit = fs[id].backend();
        units.push(unit);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn one_value(t: Templates, row: int, value: Seq<u8>,
                               before: Seq<u8>, after: Seq<u8>) -> bool {
        row_text(t, row, seq![value], before, after)
    }

    pub open spec fn local_text(t: Templates, check: (Atom, Atom), before: Seq<u8>, after: Seq<u8>) -> bool {
        if check.0 == Atom::Const(0) || check.1 == Atom::Const(u64::MAX) { after == before }
        else { exists|left,right| #[trigger] spells(left, rust_key(check.0)) && #[trigger] spells(right, rust_key(check.1))
                && row_text(t, 22, seq![left,right], before, after) }
    }

    impl<'a> BackendFunction<'a> {
        pub open spec fn list_ok(&self, id: u64, native: bool, list: Option<Vec<u8>>) -> bool {
            list_result(id, native, if id <= 11 { self.pre@ } else { self.guard@ },
                        if id == 14 || id == 16 { self.result@ } else { self.fallback@ }, list)
        }

        pub open spec fn list_output(&self, t: Templates, row: int, field: u64, prefix: Seq<u8>,
                                     before: Seq<u8>, after: Seq<u8>) -> bool {
            exists|text: Vec<u8>, value: Seq<u8>| {
                &&& #[trigger] self.list_ok(field, false, Some(text))
                &&& (if field == 11 || field == 13 {
                    row_text(t, 9, seq![prefix, text@], Seq::empty(), value)
                } else { value == text@ })
                &&& #[trigger] one_value(t, row, value, before, after)
            }
        }

        pub open spec fn condition_output(&self, t: Templates, row: int, field: u64,
                                         before: Seq<u8>, after: Seq<u8>) -> bool {
            (self.list_ok(field, true, None) && before == after) ||
                exists|cond: Vec<u8>| #[trigger] self.list_ok(field, true, Some(cond)) &&
                    (if field == 10 { row_text(t, row, seq![cond@], before, after) }
                     else { exists|fallback: Vec<u8>| #[trigger] self.list_ok(17, false, Some(fallback))
                         && row_text(t, row, seq![cond@,fallback@], before, after) })
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row == 22,
    ensures r.is_ok() ==> local_text(t@, check, old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_check(out: &mut Vec<u8>, t: &RustTemplates, row: usize, check: (Atom, Atom)) -> LayoutResult {
    let (a,b) = check;
    if always_le(true,a,b) { return Ok(()); }
    let left = rust_operand(a);
    let right = rust_operand(b);
    write_frame(out, t, row, "", &left, &right)
}

impl<'a> BackendFunction<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 10 <= field <= 16, row == 8 || row == 12 || row == 13 || row == 14 || row == 23,
        ensures r.is_ok() ==> self.list_output(t@, row as int, field, prefix@, old(out)@, final(out)@),
            r.is_err() ==> final(out)@ == old(out)@,
    ))]
    fn write_list_row(&self, out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                      field: u64, prefix: &[u8]) -> LayoutResult {
        let (text, wrapper) = list_text(field, false, self.pre, self.guard, self.result, self.fallback).unwrap();
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.list_ok(field, false, Some(text))); }
        match wrapper {
            Some(k) => {
                let mut wrapped = Vec::new();
                write_frame(&mut wrapped, t, k, "", prefix, &text)?;
                write_frame(out, t, row, "", &wrapped, &[])?;
                #[cfg(verus_keep_ghost)]
                proof! { assert(one_value(t@, row as int, wrapped@, old(out)@, out@)); }
            }
            None => {
                write_frame(out, t, row, "", &text, &[])?;
                #[cfg(verus_keep_ghost)]
                proof! { assert(one_value(t@, row as int, text@, old(out)@, out@)); }
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires (row == 17 && field == 10 && fallback.is_none()) ||
                 (row == 21 && field == 12 && fallback == Some(17u64)),
        ensures r.is_ok() ==> self.condition_output(t@, row as int, field, old(out)@, final(out)@),
            r.is_err() ==> final(out)@ == old(out)@,
    ))]
    fn write_condition(&self, out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                       field: u64, fallback: Option<u64>) -> LayoutResult {
        let Some((cond, _)) = list_text(field, true, self.pre, self.guard, self.result, self.fallback)
            else { return Ok(()) };
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.list_ok(field, true, Some(cond))); }
        if let Some(id) = fallback {
            let (other, _) = list_text(id, false, self.pre, self.guard, self.result, self.fallback).unwrap();
            #[cfg(verus_keep_ghost)]
            proof! { assert(self.list_ok(17, false, Some(other))); }
            write_frame(out, t, row, "", &cond, &other)
        } else {
            write_frame(out, t, row, "", &cond, &[])
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> BackendFunction<'a> {
        pub open spec fn valid(&self) -> bool {
            self.predicate_len <= self.nodes.len()
        }

        pub open spec fn accepts(&self, action: u64, item: usize) -> bool {
            &&& 1 <= action <= 20
            &&& action == 3 || action == 15 || action == 16 ==> self.countdown.is_some()
            &&& action == 19 ==> item < self.checks.len()
        }

        pub open spec fn action_text(&self, t: Templates, a: u64, i: usize, prefix: Seq<u8>,
                                    before: Seq<u8>, after: Seq<u8>) -> bool {
            let end = self.nodes.len() as int;
            let p = self.predicate_len as int;
            match a {
                1 | 2 => self.list_output(t, 8, (a+9) as u64, prefix, before, after),
                3 => numeric_row(t, 10, Seq::empty(), self.countdown.unwrap().exit as int, 0, before, after),
                4 => row_text(t, 11, Seq::empty(), before, after),
                5 | 6 => self.list_output(t, 12, (a+7) as u64, prefix, before, after),
                7 => nodes_output(self.nodes@, 0, true, end, t, before, after),
                8 | 9 => self.list_output(t, a+5, (a+6) as u64, prefix, before, after),
                10 => row_text(t, 15, Seq::empty(), before, after),
                11 => numeric_row(t, 16, vstd::utf8::encode_utf8(self.source.name@), self.inputs as int,
                                  self.result.len() as int, before, after),
                12 => nodes_output(self.nodes@.take(p), 0, false, p, t, before, after),
                13 => self.condition_output(t, 17, 10, before, after),
                14 => row_text(t, 18, Seq::empty(), before, after),
                15 => numeric_row(t, 19, Seq::empty(), self.countdown.unwrap().invariant as int, 0, before, after),
                16 => numeric_row(t, 20, Seq::empty(), self.countdown.unwrap().guard as int,
                                  self.countdown.unwrap().step as int, before, after),
                17 => self.condition_output(t, 21, 12, before, after),
                18 => nodes_output(self.nodes@.skip(p), self.predicate_len, false, end-p, t, before, after),
                19 => local_text(t, self.checks@[i as int].0, before, after),
                _ => self.list_output(t, 23, 16, prefix, before, after),
            }
        }
    }
}

impl<'a> BackendFunction<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.accepts(action, i),
        ensures r.is_ok() ==> self.action_text(t@, action, i, prefix@, old(out)@, final(out)@),
    ))]
    fn write_action(&self, out: &mut Vec<u8>, t: &RustTemplates, action: u64,
                    i: usize, prefix: &[u8]) -> LayoutResult {
        let (row, fields) = function_fields(action, self.source.name.as_str(), self.inputs, self.result.len(),
                                            self.nodes, self.predicate_len, self.countdown);
        match fields {
            FunctionFields::Fixed => write_frame(out, t, row, "", &[], &[]),
            FunctionFields::Signature(name, x, y) => write_numbers(out, t, row, name, x, Some(y)),
            FunctionFields::Number(x) => write_numbers(out, t, row, "", x, None),
            FunctionFields::Pair(x,y) => write_numbers(out, t, row, "", x, Some(y)),
            FunctionFields::List(field) => self.write_list_row(out, t, row, field, prefix),
            FunctionFields::Checks => write_check(out, t, row, self.checks[i].0),
            FunctionFields::Statements(spec, start, nodes) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let p = self.predicate_len as int;
                    if action == 7 { assert(ext_equal(nodes@, self.nodes@)); }
                    if action == 12 { assert(ext_equal(nodes@, self.nodes@.take(p))); }
                    if action == 18 { assert(ext_equal(nodes@, self.nodes@.skip(p))); }
                }
                write_statements(out, nodes, start, spec, t)
            }
            FunctionFields::Condition(field, fallback) => self.write_condition(out, t, row, field, fallback),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> BackendFunction<'a> {
        pub open spec fn valid_plan(&self, plan: Seq<u64>) -> bool {
            forall|p:int| 0 <= p < plan.len() && #[trigger] plan[p] != 0 ==>
                1 <= plan[p] <= 20 && (plan[p] == 3 || plan[p] == 15 || plan[p] == 16
                                       ==> self.countdown.is_some())
        }
    }
}

impl<'a> BackendFunction<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_ok() ==> self.definition_text(module,t@,old(out)@,final(out)@),
    ))]
    fn definition(&self, out: &mut Vec<u8>, t: &RustTemplates, module: bool) -> LayoutResult {
        let (plan,end) = function_plan(module, self.countdown.is_some(), !self.guard.is_empty(), self.predicate_len);
        let mut prefix = Vec::new();
        if end != 0 {
            write_statements(&mut prefix, &self.nodes[..end], 0, true, t)?;
        }
        let mut rows = visits(&plan, false, self.checks.len());
        #[cfg(verus_keep_ghost)]
        let effect: Ghost<Effect> = verus_exec_expr!(Ghost(self.actions(t@,prefix@)));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.valid_plan(plan@));
            assert(ext_equal(plan@,self.plan(module)));
            assert(self.prefix_text(module,t@,prefix@));
            begin_walk(rows,effect@,out@);
        }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.valid_plan(plan@)),
                verus_proof_expr!(plan@ == self.plan(module) && self.prefix_text(module,t@,prefix@)),
                verus_proof_expr!(effect@ == self.actions(t@,prefix@)),
                verus_proof_expr!(rows.written(effect@,old(out)@,out@)),
                verus_proof_expr!(rows.valid() && !rows.file && rows.plan@ == plan@ &&
                    rows.count == self.checks.len() && rows.item <= rows.count),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((plan.len() - rows.pos, rows.count - rows.item));
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<(Visits,Seq<u8>)> = verus_exec_expr!(Ghost((rows,out@)));
            let Some((action, i)) = rows.next() else {
                #[cfg(verus_keep_ghost)]
                proof! { finish_walk(prior@.0, rows, effect@, old(out)@, out@); }
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = if rows.item == 0 { rows.pos - 1 } else { rows.pos as int };
                assert(plan@[p] == action && action != 0);
            }
            self.write_action(out, t, action, i, &prefix)?;
            #[cfg(verus_keep_ghost)]
            proof! { extend_walk(prior@.0, rows, action, i, effect@, old(out)@, prior@.1, out@); }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn valid_functions(fs: &[BackendFunction]) -> bool {
        forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].valid()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid_functions(fs), 1 <= action <= 9,
        action == 4 || action == 8 ==> i < fs.len(),
    ensures r.is_ok() && action == 4 ==> fs[i as int].definition_text(mode == RustFile::Module,t@,old(out)@,final(out)@),
        r.is_ok() && action == 8 ==> numeric_row(t@, 6, vstd::utf8::encode_utf8(fs[i as int].source.name@),
        i as int, 0, old(out)@, final(out)@),
        r.is_ok() && action != 4 && action != 8 ==> row_text(t@,
            if action <= 3 { action - 1 } else { action - 2 }, Seq::empty(), old(out)@, final(out)@),
))]
fn file_action(out: &mut Vec<u8>, t: &RustTemplates, fs: &[BackendFunction<'_>],
               mode: RustFile, action: u64, i: usize) -> LayoutResult {
    let (row, fields) = file_fields(action, mode, i, fs);
    match fields {
        FileFields::Fixed => write_frame(out, t, row, "", &[], &[]),
        FileFields::Define(module, f) => f.definition(out, t, module),
        FileFields::Dispatch(number, f) => write_numbers(out, t, row, f.source.name.as_str(), number as u64, None),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == file_order(fs,mode),
))]
fn header_plan(fs: &[BackendFunction<'_>], mode: RustFile) -> [u64; 8] {
    let code = file_mode(mode);
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= fs.len(),
            verus_proof_expr!(code == match mode { RustFile::Program => 0u64, RustFile::Module => 1, RustFile::Driver => 2 }),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] fs[k].countdown.is_none()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((fs.len() - i,));
        let present = i < fs.len() && fs[i].countdown.is_some();
        let action = generated_program::omega_feature_scan([
            code, i as u64, fs.len() as u64, present as u64,
        ]).1[0];
        if action != 2 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if code == 1 {
                    if i < fs.len() {
                        assert(fs[i as int].countdown.is_some());
                    } else {
                        assert forall|k:int| 0 <= k < fs.len() implies !(#[trigger] fs[k].countdown.is_some()) by {
                            assert(fs[k].countdown.is_none());
                        }
                    }
                    assert((action == 1) == (exists|k:int| 0 <= k < fs.len() && #[trigger] fs[k].countdown.is_some()));
                }
            }
            return file_plan(mode, action == 1);
        }
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid_functions(fs),
    ensures r.is_ok() ==> finished(file_order(fs,mode),true,fs.len(),file_effect(fs,mode,t@),old(out)@,final(out)@),
))]
pub fn write_file(out: &mut Vec<u8>, t: &RustTemplates, fs: &[BackendFunction<'_>], mode: RustFile) -> LayoutResult {
    let plan = header_plan(fs,mode);
    let mut rows = visits(&plan, true, fs.len());
    #[cfg(verus_keep_ghost)]
    let effect: Ghost<Effect> = verus_exec_expr!(Ghost(file_effect(fs,mode,t@)));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(plan@,file_order(fs,mode)));
        begin_walk(rows,effect@,out@);
    }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(valid_functions(fs)),
            verus_proof_expr!(plan@ == file_order(fs,mode) && effect@ == file_effect(fs,mode,t@)),
            verus_proof_expr!(rows.written(effect@,old(out)@,out@)),
            verus_proof_expr!(forall|k:int| 0 <= k < plan.len() ==> #[trigger] plan[k] <= 9),
            verus_proof_expr!(rows.valid() && rows.file && rows.plan@ == plan@ &&
                rows.count == fs.len() && rows.item <= rows.count),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((plan.len() - rows.pos, rows.count - rows.item));
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<(Visits,Seq<u8>)> = verus_exec_expr!(Ghost((rows,out@)));
        let Some((action, item)) = rows.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { finish_walk(prior@.0, rows, effect@, old(out)@, out@); }
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = if rows.item == 0 { rows.pos - 1 } else { rows.pos as int };
            assert(plan@[p] == action && action != 0);
        }
        file_action(out, t, fs, mode, action, item)?;
        #[cfg(verus_keep_ghost)]
        proof! { extend_walk(prior@.0, rows, action, item, effect@, old(out)@, prior@.1, out@); }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    type Effect = spec_fn(u64, usize, Seq<u8>, Seq<u8>) -> bool;

    // Each step explains exactly the bytes between successive visits.
    // Empty and disabled rows can be crossed only by the visit relation.
    impl<'a> Visits<'a> {
        pub closed spec fn cursor(&self) -> (int,int) { (self.pos as int,self.item as int) }

        #[verifier::opaque]
        pub closed spec fn written(&self, effect: Effect, start: Seq<u8>, end: Seq<u8>) -> bool
            decreases self.cursor().0, self.cursor().1,
        {
            (self.pos == 0 && self.item == 0 && start == end) ||
            exists|prev: Visits<'a>, a: u64, i: usize, middle: Seq<u8>| {
                &&& prev.valid()
                &&& #[trigger] prev.progress(self, Some((a,i)))
                &&& #[trigger] effect(a,i,middle,end)
                &&& prev.written(effect,start,middle)
            }
        }
    }

    pub closed spec fn finished(plan: Seq<u64>, file: bool, count: usize,
                                effect: Effect, start: Seq<u8>, end: Seq<u8>) -> bool {
        exists|v: Visits| v.valid() && v.plan@ == plan && v.file == file && v.count == count
            && #[trigger] v.written(effect,start,end)
            && forall|k:int| v.pos <= k < plan.len() ==> #[trigger] v.width(k) == 0
    }

    proof fn begin_walk(v: Visits, effect: Effect, start: Seq<u8>)
        requires v.pos == 0, v.item == 0,
        ensures v.written(effect,start,start),
    { reveal(Visits::written); }

    proof fn extend_walk(v: Visits, next: Visits, a: u64, i: usize,
                         effect: Effect, start: Seq<u8>, middle: Seq<u8>, end: Seq<u8>)
        requires v.valid(), v.progress(&next, Some((a,i))), v.written(effect,start,middle),
                 effect(a,i,middle,end),
        ensures next.written(effect,start,end),
    { reveal(Visits::written); }

    proof fn finish_walk(v: Visits, next: Visits, effect: Effect, start: Seq<u8>, end: Seq<u8>)
        requires v.valid(), v.progress(&next,None), v.written(effect,start,end),
        ensures finished(v.plan@,v.file,v.count,effect,start,end),
    {
        assert forall|k:int| v.pos <= k < v.plan.len() implies #[trigger] v.width(k) == 0 by {}
    }

    impl<'a> BackendFunction<'a> {
        pub closed spec fn actions(&self, t: Templates, prefix: Seq<u8>) -> Effect {
            |a,i,b,c| self.action_text(t,a,i,prefix,b,c)
        }

        pub closed spec fn plan(&self, module: bool) -> Seq<u64> {
            function_order(module,self.countdown.is_some(),self.guard.len() != 0,self.predicate_len != 0)
        }

        pub closed spec fn prefix_text(&self, module: bool, t: Templates, text: Seq<u8>) -> bool {
            if module && self.predicate_len > 0 {
                let p = self.predicate_len as int;
                nodes_output(self.nodes@.take(p), 0, true, p, t, Seq::empty(), text)
            } else { text.len() == 0 }
        }

        pub closed spec fn definition_text(&self, module: bool, t: Templates,
                                           start: Seq<u8>, end: Seq<u8>) -> bool {
            exists|prefix| #[trigger] self.prefix_text(module,t,prefix)
                && finished(self.plan(module),false,self.checks.len(),self.actions(t,prefix),start,end)
        }
    }

    pub closed spec fn file_effect(fs: &[BackendFunction], mode: RustFile, t: Templates) -> Effect {
        |a:u64,i:usize,b:Seq<u8>,c:Seq<u8>| match a {
            4 => i < fs.len() && fs[i as int].definition_text(mode == RustFile::Module,t,b,c),
            8 => i < fs.len() && numeric_row(t,6,vstd::utf8::encode_utf8(fs[i as int].source.name@),i as int,0,b,c),
            _ => row_text(t,if a <= 3 { a-1 } else { a-2 },Seq::empty(),b,c),
        }
    }

    pub closed spec fn file_order(fs: &[BackendFunction], mode: RustFile) -> Seq<u64> {
        let loops = exists|k:int| 0 <= k < fs.len() && #[trigger] fs[k].countdown.is_some();
        file_sequence(mode,loops)
    }
}

// Statements use a shared buffer. Other rows borrow fields directly.
#[derive(Clone, Copy)]
pub enum Fields<'a> {
    Text(&'a [&'a str]),
    Parts(&'a [&'a [u8]]),
    Bound(&'a [u8], &'a [(usize, usize)]),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> Fields<'a> {
        pub open spec fn valid(self) -> bool {
            match self {
                Fields::Text(_) | Fields::Parts(_) => true,
                Fields::Bound(b, spans) => forall|j: int| 0 <= j < spans.len() ==>
                    (#[trigger] spans[j]).0 <= spans[j].1 <= b.len(),
            }
        }

        pub open spec fn values(self) -> Seq<Seq<u8>> {
            match self {
                Fields::Text(t) => Seq::new(t@.len(), |j: int| t[j].spec_bytes()),
                Fields::Parts(p) => Seq::new(p@.len(), |j: int| p[j]@),
                Fields::Bound(b, spans) => Seq::new(spans@.len(), |j: int|
                    b@.subrange(spans[j].0 as int, spans[j].1 as int)),
            }
        }
    }
}

impl<'a> Fields<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.values().len(),
    ))]
    fn len(&self) -> usize {
        match self {
            Fields::Text(t) => t.len(),
            Fields::Parts(p) => p.len(),
            Fields::Bound(_, spans) => spans.len(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), slot < self.values().len(),
        ensures r@ == self.values()[slot as int],
    ))]
    fn get(&self, slot: usize) -> &'a [u8] {
        match self {
            Fields::Text(t) => t[slot].as_bytes(),
            Fields::Parts(p) => p[slot],
            Fields::Bound(b, spans) => {
                let (a, z) = spans[slot];
                &b[a..z]
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // A prefix stops before the terminating zero. Only a template byte
    // consumes a field, so a literal '@' in the inserted bytes is opaque.
    pub open spec fn rendered(t: Seq<u64>, args: Seq<Seq<u8>>, n: int) -> Option<(int, Seq<u8>)>
        decreases n,
    {
        if n <= 0 { Some((0, Seq::empty())) }
        else {
            match rendered(t, args, n - 1) {
                None => None,
                Some((slot, bytes)) => {
                    let b = t[n - 1];
                    if b == 0 || b > 255 { None }
                    else if b != 64 { Some((slot, bytes.push(b as u8))) }
                    else if slot >= args.len() { None }
                    else { Some((slot + 1, bytes + args[slot])) }
                },
            }
        }
    }

    #[verifier::prophetic]
    pub open spec fn supplies<F: Fn([u64; 2]) -> (bool, [u64; 1])>(
        layout: F, kind: u64, t: Seq<u64>
    ) -> bool {
        t.len() == 129
        && (forall|x: [u64; 2]| x[0] == kind && x[1] <= 128 ==> #[trigger] layout.requires((x,)))
        && (forall|x: [u64; 2], v: (bool, [u64; 1])| x[0] == kind && x[1] <= 128
            && #[trigger] layout.ensures((x,), v) ==> v.1[0] == t[x[1] as int])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires args.valid(),
    ensures match r {
        Ok(()) => args.values().len() <= 128 && exists|n: int| 0 <= n <= 128 && row@[n] == 0
            && #[trigger] rendered(row@, args.values(), n).is_some()
            && rendered(row@, args.values(), n).unwrap().0 == args.values().len()
            && final(out)@ == old(out)@ + rendered(row@, args.values(), n).unwrap().1,
        Err((pos, slot, nonbyte)) => final(out)@ == old(out)@ && pos <= 128 && slot <= args.values().len()
            && rendered(row@, args.values(), pos as int).is_some()
            && rendered(row@, args.values(), pos as int).unwrap().0 == slot
            && nonbyte == (row@[pos as int] > 255)
            && (nonbyte || args.values().len() > 128
                || (row@[pos as int] == 0 && slot != args.values().len())
                || (row@[pos as int] != 0 && pos == 128)
                || (row@[pos as int] == 64 && slot == args.values().len())),
    },
))]
pub fn render_row(out: &mut Vec<u8>, row: &[u64; 129], args: Fields<'_>)
    -> Result<(), (usize, usize, bool)>
{
    let read = |x: [u64; 2]| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|r: (bool, [u64; 1])| [
            verus_proof_expr!(x[1] <= 128 ==> r.1[0] == row[x[1] as int])
        ]);
        (true, [if x[1] < 129 { row[x[1] as usize] } else { 0 }])
    };
    render(out, read, 0, args, #[cfg(verus_keep_ghost)] verus_exec_expr!(Ghost(row@)))
}

/// Read only the requested layout positions. The host supplies the
/// selected layout and the ordered fields and checks final UTF-8.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires supplies(layout, kind, template@), args.valid(),
    ensures match r {
        Ok(()) => args.values().len() <= 128 && exists|n: int| 0 <= n <= 128 && template@[n] == 0
            && #[trigger] rendered(template@, args.values(), n).is_some()
            && rendered(template@, args.values(), n).unwrap().0 == args.values().len()
            && final(out)@ == old(out)@ + rendered(template@, args.values(), n).unwrap().1,
        Err((pos, slot, nonbyte)) => final(out)@ == old(out)@ && pos <= 128 && slot <= args.values().len()
            && rendered(template@, args.values(), pos as int).is_some()
            && rendered(template@, args.values(), pos as int).unwrap().0 == slot
            && nonbyte == (template@[pos as int] > 255)
            && (nonbyte || args.values().len() > 128
                || (template@[pos as int] == 0 && slot != args.values().len())
                || (template@[pos as int] != 0 && pos == 128)
                || (template@[pos as int] == 64 && slot == args.values().len())),
    },
))]
pub fn render<F: Fn([u64; 2]) -> (bool, [u64; 1]) + Copy>(
    out: &mut Vec<u8>, layout: F, kind: u64, args: Fields<'_>,
    #[cfg(verus_keep_ghost)] template: Ghost<Seq<u64>>,
) -> Result<(), (usize, usize, bool)> {
    let count = args.len();
    let start = out.len();
    let (mut pos, mut slot) = (0usize, 0usize);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(supplies(layout, kind, template@)),
            verus_proof_expr!(args.valid() && count == args.values().len()),
            pos <= 128, slot <= pos, slot <= count,
            verus_proof_expr!(start == old(out)@.len()),
            verus_proof_expr!(rendered(template@, args.values(), pos as int).is_some()),
            verus_proof_expr!(rendered(template@, args.values(), pos as int).unwrap().0 == slot),
            verus_proof_expr!(out@ == old(out)@ + rendered(template@, args.values(), pos as int).unwrap().1),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((128 - pos,));
        let (_, [raw]) = layout([kind, pos as u64]);
        let (event, next, field) = render_step(pos, slot, count, raw);
        match event {
            1 => out.push(raw as u8),
            2 => out.extend_from_slice(args.get(slot)),
            3 => return Ok(()),
            _ => {
                out.truncate(start);
                return Err((pos, slot, event == 4));
            }
        }
        pos = next;
        slot = field;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn site_at(b: Seq<u8>, offset: int, s: [u16; 5]) -> bool {
        wire_at(b, offset, s[0]) && wire_at(b, offset + 2, s[1])
        && wire_at(b, offset + 4, s[2]) && wire_at(b, offset + 6, s[3])
        && wire_at(b, offset + 8, s[4])
    }

    pub open spec fn os_prefix(b: Seq<u8>, map: Seq<u16>, n: int) -> bool {
        0 <= n <= map.len() && 4 + 2 * n <= b.len()
        && b[0] == 79 && b[1] == 83 && b[2] == 48 && b[3] == 49
        && forall|i: int| 0 <= i < n ==> wire_at(b, 4 + 2 * i, #[trigger] map[i])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires map.len() <= 65535, count <= 65535,
    ensures r.len() == 4 + 2 * map.len(), os_prefix(r@, map@, map.len() as int),
))]
fn image_bytes(map: &[u16], count: usize) -> Vec<u8> {
    let mut b = Vec::with_capacity(4 + 2 * map.len() + 10 * count);
    b.extend_from_slice(&os_header());
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            map.len() <= 65535,
            verus_proof_expr!(b.len() == 4 + 2 * i),
            verus_proof_expr!(os_prefix(b@, map@, i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((map.len() - i,));
        if i == map.len() { return b; }
        b.extend_from_slice(&wire_record(map[i]));
        i += 1;
    }
}

/// Only gate images appear on disk. Input and constant wires are implicit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires map.len() <= 65535, sites.len() <= 65535,
    ensures r.len() == 4 + 2 * map.len() + 10 * sites.len(),
        os_prefix(r@, map@, map.len() as int),
        forall|j: int| 0 <= j < sites.len() ==>
            site_at(r@, 4 + 2 * map.len() + 10 * j, #[trigger] sites@[j]),
))]
pub fn substitution_bytes(map: &[u16], sites: &[[u16; 5]]) -> Vec<u8> {
    let mut b = image_bytes(map, sites.len());
    let mut j = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            map.len() <= 65535, sites.len() <= 65535, j <= sites.len(),
            verus_proof_expr!(b.len() == 4 + 2 * map.len() + 10 * j),
            verus_proof_expr!(os_prefix(b@, map@, map.len() as int)),
            verus_proof_expr!(forall|k: int| 0 <= k < j ==>
                site_at(b@, 4 + 2 * map.len() + 10 * k, #[trigger] sites@[k])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((sites.len() - j,));
        if j == sites.len() { return b; }
        b.extend_from_slice(&site_record(sites[j]));
        j += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn ordered_sites(s: Seq<[u16; 5]>, first: int, end: int) -> bool {
        (forall|j: int| 0 <= j < s.len() ==> first <= #[trigger] s[j][0] < end
            && 0 < s[j][1] < s[j][0])
        && (forall|j: int| 0 < j < s.len() ==> s[j-1][0] < #[trigger] s[j][0])
    }

    pub open spec fn replaced(s: Seq<[u16; 5]>, z: int) -> bool {
        exists|i: int| 0 <= i < s.len() && #[trigger] s[i][0] == z
    }

    proof fn site_boundary(s: Seq<[u16; 5]>, first: int, end: int,
        z: int, pending: int, next: int, found: bool)
        requires
            ordered_sites(s,first,end), 0 <= pending <= s.len(),
            forall|j:int| 0 <= j < s.len() ==> (j < pending) == (#[trigger] s[j][0] <= z),
            found == (pending > 0 && s[pending-1][0] == z),
            next == if found { pending-1 } else { pending },
        ensures
            forall|j:int| 0 <= j < s.len() ==> (j < next) == (#[trigger] s[j][0] < z),
            found == replaced(s,z),
    {
        assert forall|j:int| 0 <= j < s.len() implies (j < next) == (#[trigger] s[j][0] < z) by {
            if j < pending - 1 { assert(s[j][0] < s[j+1][0] <= z); }
        }
        if found { assert(s[next][0] == z); }
        else { assert forall|j:int| 0 <= j < s.len() implies #[trigger] s[j][0] != z by {} }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn rebuilt(g: Seq<(u16,u16)>, first: int, mode: Seq<u16>,
        m: Seq<u16>, t: Seq<bool>, z: int) -> bool
    {
        if z < first { m[z] == z }
        else if mode[z] <= 1 { m[z] == mode[z] }
        else {
            let (a,b) = g[z-first];
            let x = m[a as int];
            let y = m[b as int];
            mode[z] == REBUILD && x != 0 && y != 0 && m[z] != 0
                && t[m[z] as int] == !(t[x as int] && t[y as int])
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires levels_ok(old(host).levels()), 3 <= first, first + gates.len() == modes.len() <= 65536,
        forall|i:int| 0 <= i < gates.len() ==> #[trigger] gates@[i].0 < first + i
            && gates@[i].1 < first + i,
    ensures r.is_ok() ==> {
        &&& final(host).levels() == old(host).levels()
        &&& r.unwrap().len() == modes.len()
        &&& forall|z:int| 0 <= z < modes.len() ==>
            #[trigger] rebuilt(gates@,first as int,modes@,r.unwrap()@,old(host).levels(),z)
    },
))]
pub(crate) fn rebuild_images<H: GateHost>(host: &mut H, first: usize, gates: &[(u16,u16)],
    modes: Vec<u16>, gap: &str) -> Result<Vec<u16>,String>
{
    #[cfg(verus_keep_ghost)]
    let plan: Ghost<Seq<u16>> = verus_exec_expr!(Ghost(modes@));
    let mut images = modes;
    let mut z = 0;
    while z < images.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(3 <= first && first + gates.len() == plan@.len() <= 65536),
            verus_proof_expr!(z <= images.len() == plan@.len()),
            verus_proof_expr!(forall|i:int| 0 <= i < gates.len() ==>
                #[trigger] gates@[i].0 < first + i && gates@[i].1 < first + i),
            verus_proof_expr!(forall|i:int| z <= i < plan@.len() ==> #[trigger] images@[i] == plan@[i]),
            verus_proof_expr!(forall|i:int| 0 <= i < z ==>
                #[trigger] rebuilt(gates@,first as int,plan@,images@,host.levels(),i)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((images.len() - z,));
        let image = if z < first {
            z as u16
        } else {
            let (a,b) = gates[z-first];
            let x = images[a as usize];
            let y = images[b as usize];
            let action = generated_rewrite::omega_rebuild([images[z] as u64,x as u64,y as u64]).1[0];
            match action {
                0 | 1 => action as u16,
                2 => host.nand(x,y)?,
                _ => return Err(gap.to_string()),
            }
        };
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<u16>> = verus_exec_expr!(Ghost(images@));
        images[z] = image;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i:int| 0 <= i <= z implies
                #[trigger] rebuilt(gates@,first as int,plan@,images@,host.levels(),i) by {
                if i < z {
                    assert(rebuilt(gates@,first as int,plan@,prev@,host.levels(),i));
                    if i >= first { assert(gates@[i-first].0 < i && gates@[i-first].1 < i); }
                }
            }
        }
        z += 1;
    }
    Ok(images)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn internal(s: Seq<[u16;5]>, z: int) -> bool {
        exists|i:int| 0 <= i < s.len() && (#[trigger] s[i][2] == z || s[i][3] == z)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 3 <= first <= end <= 65536,
    ensures r.is_some() ==> {
        let m = r.unwrap()@;
        &&& m.len() == end
        &&& forall|z:int| 0 <= z < end ==> #[trigger] m[z] == REBUILD || (m[z] == 0 && internal(sites@,z))
        &&& forall|j:int| 0 <= j < roots.len() ==> 0 < #[trigger] roots@[j] < end
            && m[roots@[j] as int] == REBUILD
    },
))]
pub(crate) fn replacement_demand(first: usize, end: usize, sites: &[[u16;5]], roots: &[u16])
    -> Option<Vec<u16>>
{
    let mut m = vec![REBUILD; end];
    let mut i = 0;
    while i < sites.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            first >= 3, first <= end, end <= 65536, i <= sites.len(), m.len() == end,
            verus_proof_expr!(forall|z:int| 0 <= z < end && #[trigger] m@[z] != REBUILD ==>
                m@[z] == 0 && internal(sites@,z)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((sites.len()-i,));
        let s = sites[i];
        let (_, [a,b]) = generated_rewrite::omega_private_pair([first as u64, end as u64,
            s[0] as u64,s[1] as u64,s[2] as u64,s[3] as u64,s[4] as u64]);
        if a == 0 { return None; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(sites@[i as int][2] == a && sites@[i as int][3] == b);
            assert(internal(sites@,a as int));
            assert(internal(sites@,b as int));
        }
        m[a as usize] = 0;
        m[b as usize] = 0;
        i += 1;
    }
    let mut j = 0;
    while j < roots.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            m.len() == end, j <= roots.len(),
            verus_proof_expr!(forall|z:int| 0 <= z < end && #[trigger] m@[z] != REBUILD ==>
                m@[z] == 0 && internal(sites@,z)),
            verus_proof_expr!(forall|k:int| 0 <= k < j ==> 0 < #[trigger] roots@[k] < end
                && m@[roots@[k] as int] == REBUILD),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((roots.len()-j,));
        let z = roots[j] as usize;
        if z == 0 || z >= end { return None; }
        m[z] = REBUILD;
        j += 1;
    }
    Some(m)
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn wake_inputs(a: Seq<u16>, b: Seq<u16>, z: int, mode: u16, x: int, y: int)
        requires
            0 <= x < z < a.len(), 0 <= y < z,
            b == a.update(z,mode).update(x,REBUILD).update(y,REBUILD),
            a[z] != 0 ==> mode != 0,
        ensures
            b.len() == a.len(), b[z] == mode, b[x] == REBUILD, b[y] == REBUILD,
            forall|i:int| 0 <= i < a.len() && a[i] != 0 ==> #[trigger] b[i] != 0,
            forall|i:int| z < i < a.len() ==> #[trigger] b[i] == a[i],
            forall|i:int| 0 <= i < z && #[trigger] b[i] != REBUILD ==> b[i] == a[i],
    {}
}

/// Merge two descending sequences. Waking an input can only modify
/// a lower wire, so no processed output changes again.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first >= 3, first + gates.len() == initial.len() <= 65536,
        sites.len() <= 65535, ordered_sites(sites@, first as int, initial.len() as int),
        forall|z:int| 0 <= z < initial.len() ==> #[trigger] initial@[z] == 0 || initial@[z] == REBUILD,
        forall|i: int| 0 <= i < gates.len() ==> #[trigger] gates@[i].0 < first + i
            && gates@[i].1 < first + i,
    ensures r.is_some(), r.unwrap().len() == first + gates.len(),
        forall|z: int| first <= z < first + gates.len() ==>
            (#[trigger] r.unwrap()@[z] == 1) == replaced(sites@, z),
        forall|z: int| 0 <= z < initial.len() && initial@[z] == REBUILD ==>
            #[trigger] r.unwrap()@[z] != 0,
        forall|k: int| 0 <= k < gates.len() && #[trigger] r.unwrap()@[first+k] == REBUILD ==>
            r.unwrap()@[gates@[k].0 as int] != 0 && r.unwrap()@[gates@[k].1 as int] != 0,
))]
pub fn replacement_modes(first: usize, gates: &[(u16, u16)], sites: &[[u16; 5]],
                         initial: Vec<u16>) -> Option<Vec<u16>> {
    #[cfg(verus_keep_ghost)]
    let demand: Ghost<Seq<u16>> = verus_exec_expr!(Ghost(initial@));
    let mut images = initial;
    let mut remaining = sites.len();
    let mut i = gates.len();
    while i > 0 {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            first >= 3, i <= gates.len(), images.len() <= 65536,
            verus_proof_expr!(first + gates.len() == images.len()),
            verus_proof_expr!(forall|k: int| 0 <= k < gates.len() ==>
                #[trigger] gates@[k].0 < first + k && gates@[k].1 < first + k),
            remaining <= sites.len(), sites.len() <= 65535,
            verus_proof_expr!(ordered_sites(sites@, first as int, images.len() as int)),
            verus_proof_expr!(forall|j: int| 0 <= j < sites.len() ==>
                (j < remaining) == (#[trigger] sites@[j][0] < first + i)),
            verus_proof_expr!(forall|z: int| first + i <= z < images.len() ==>
                (#[trigger] images@[z] == 1) == replaced(sites@, z)),
            verus_proof_expr!(images.len() == demand@.len()),
            verus_proof_expr!(forall|z:int| 0 <= z < demand@.len() && demand@[z] == REBUILD ==>
                #[trigger] images@[z] != 0),
            verus_proof_expr!(forall|k:int| i <= k < gates.len() && images@[first+k] == REBUILD ==>
                images@[#[trigger] gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0),
            verus_proof_expr!(forall|z:int| 0 <= z < first + i && #[trigger] images@[z] != 0 ==>
                images@[z] == REBUILD),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        i -= 1;
        let z = first + i;
        let (a, b) = gates[i];
        let (last, input) = if remaining == 0 { (0, 0) } else {
            let s = sites[remaining - 1];
            (s[0], s[1])
        };
        let (next, site) = match pull_site(z as u16, remaining, last, input) {
            Some(pair) => pair,
            None => return None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            site_boundary(sites@, first as int, images.len() as int, z as int,
                remaining as int, next as int, site != 0);
        }
        remaining = next;
        let [mode, x, y] = rewire(a, b, site, images[z] == REBUILD);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(a < z && b < z && site < z);
            assert(x < z && y < z);
            assert((mode == 1) == replaced(sites@, z as int));
        }
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<u16>> = verus_exec_expr!(Ghost(images@));
        images[z] = mode;
        images[x as usize] = REBUILD;
        images[y as usize] = REBUILD;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prev@[z as int] != 0 ==> prev@[z as int] == REBUILD);
            wake_inputs(prev@, images@, z as int, mode, x as int, y as int);
            assert forall|k:int| z <= k < images.len() implies
                (#[trigger] images@[k] == 1) == replaced(sites@,k) by {
                if k == z { assert(images@[k] == mode); }
                else { assert(images@[k] == prev@[k]); }
            }
            assert forall|k:int| i <= k < gates.len() && images@[first+k] == REBUILD implies
                images@[#[trigger] gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0 by {
                if k == i { assert(mode == REBUILD && x == a && y == b); }
                else { assert(prev@[first+k] == REBUILD); }
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if remaining > 0 { assert(sites@[0][0] >= first); }
        assert forall|z:int| 0 <= z < demand@.len() && demand@[z] == REBUILD implies
            #[trigger] images@[z] != 0 by {}
        assert forall|k:int| 0 <= k < gates.len() && #[trigger] images@[first+k] == REBUILD implies
            images@[gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0 by {}
    }
    if remaining == 0 { Some(images) } else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn decimal_lower_bound(s: Seq<u8>, acc: int, value: int)
        requires acc >= 0, decimal_read(s, acc, value),
        ensures acc <= value,
        decreases s.len(),
    {
        if s.len() > 0 {
            decimal_lower_bound(s.drop_first(), 10 * acc + s[0] - 48, value);
        }
    }
}

/// Read one nonempty token. Leading zeroes are legal in source literals.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|v: u64| (r == Some(v)) ==
        (s.len() > 0 && #[trigger] decimal_read(s@, 0, v as int)),
))]
pub fn read_decimal(s: &[u8]) -> Option<u64> {
    if s.is_empty() { return None; }
    let mut i = 0;
    let mut acc = 0u64;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(s@.subrange(0, s@.len() as int), s@); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            0 < s.len(), i <= s.len(),
            verus_proof_expr!(forall|v: u64| #[trigger] decimal_read(s@, 0, v as int)
                == decimal_read(s@.subrange(i as int, s@.len() as int), acc as int, v as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((s.len() - i,));
        if i == s.len() { return Some(acc); }
        let byte = s[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = s@.subrange(i as int, s@.len() as int);
            assert(rest[0] == byte);
            vstd::assert_seqs_equal!(rest.drop_first(), s@.subrange(i + 1, s@.len() as int));
        }
        acc = match decimal_step(acc, byte) {
            Some(n) => n,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|v: u64| #[trigger] decimal_read(s@, 0, v as int) implies false by {
                        let rest = s@.subrange(i as int, s@.len() as int);
                        decimal_lower_bound(rest.drop_first(), 10 * acc + byte - 48, v as int);
                    }
                }
                return None;
            }
        };
        i += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn names_width(s: Seq<u8>, binding: Option<(&[u8], u64)>) -> bool {
        binding.is_some() && s == binding.unwrap().0@
    }

    pub open spec fn argument_value(s: Seq<u8>, binding: Option<(&[u8], u64)>) -> Option<u64> {
        if names_width(s, binding) { Some(binding.unwrap().1) }
        else if s.len() > 0 && (exists|v: u64| #[trigger] decimal_read(s, 0, v as int)) {
            Some(choose|v: u64| #[trigger] decimal_read(s, 0, v as int))
        } else { None }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == argument_value(s@, binding),
        r.1 == (used || (width && names_width(s@, binding))),
))]
pub fn number_argument(s: &[u8], binding: Option<(&[u8], u64)>, width: bool, used: bool)
    -> (Option<u64>, bool)
{
    if let Some((name, n)) = binding {
        let (action, seen) = parameter(name_order(s, name) == 0, if width { 2 } else { 1 }, used);
        if action == 2 { return (Some(n), seen); }
    }
    let number = read_decimal(s);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(n) = number { assert(decimal_read(s@, 0, n as int)); }
    }
    (number, used)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeError { Eof, Malformed, Identifier, Shadow, Literal, Extent }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeUse<'a> { Alias(&'a str), Builtin(Type) }

#[derive(Debug)]
pub(crate) enum SignatureError<'a> {
    Witness(&'a str, InputError),
    Mark(u64, &'a str),
    Identifier(&'a str),
    Shadow(&'a str),
    Type(TypeError),
    Unknown,
    Duplicate,
    Continuation,
}

pub(crate) struct Opening<'a> {
    pub name: &'a str,
    pub input: Inputs<'a>,
    pub open: u64,
    pub same: bool,
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> {
            let h = r.unwrap();
            let s = h.input.sig;
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& old(self).tokens.len() > 0 && well_named(old(self).tokens[0],binding)
            &&& h.name == old(self).tokens[0].raw && h.open == 12
            &&& 1 <= s.params.len() == s.names.len() && h.input.symbols.valid()
            &&& input_type(s.output)
            &&& h.same == (s.params.len() == 1 && s.params[0] == s.output)
            &&& exists|from: Cursor<'a>, to: Cursor<'a>| {
                &&& suffix_of(*old(self),from) && from.position == old(self).position + 1
                &&& #[trigger] h.input.complete(from,to,binding,*types,initial)
                &&& to.tokens.len() > 0 && to.tokens[0].body == 33
                &&& suffix_of(to,*final(self)) && final(self).position == to.position + 1
            }
        },
    ))]
    pub(crate) fn opening(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>,
        initial: bool) -> Result<Opening<'a>,HeaderError<'a>>
    {
        let name = match self.binder(binding) {
            Ok(n) => n,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        #[cfg(verus_keep_ghost)]
        let from = *self;
        let input = match self.read_inputs(types,binding,initial) {
            Ok(i) => i,
            Err(e) => return Err(HeaderError::Signature(e)),
        };
        let s = &input.sig;
        let first = s.params[0];
        let out = s.output;
        let [mark,open,_,_] = body_frame(0);
        let (_, [same]) = generated_body::omega_opening([
            s.params.len() as u64,first.reg as u64,first.slots as u64,first.bits as u64,
            out.reg as u64,out.slots as u64,out.bits as u64,
        ]);
        #[cfg(verus_keep_ghost)]
        let to = *self;
        if self.take(1,Slot::Body(mark)).is_err() { return Err(HeaderError::Body(mark)); }
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(self),from,to);
            type_suffix(*old(self),to,*self);
            assert(input.complete(from,to,binding,*types,initial));
            assert((same == 1) == (s.params.len() == 1 && first == out));
            assert(to.tokens.len() > 0 && to.tokens[0].body == 33);
            assert(exists|a: Cursor<'a>, b: Cursor<'a>| {
                &&& suffix_of(*old(self),a) && a.position == old(self).position + 1
                &&& #[trigger] input.complete(a,b,binding,*types,initial)
                &&& b.tokens.len() > 0 && b.tokens[0].body == 33
                &&& suffix_of(b,*self) && self.position == b.position + 1
            }) by {
                assert(suffix_of(*old(self),from) && suffix_of(to,*self));
            }
        }
        let header = Opening { name, input, open, same: same == 1 };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(header.input.complete(from,to,binding,*types,initial));
            assert(header.open == 12 && header.name == old(self).tokens[0].raw);
            assert(header.input.symbols.valid());
            assert(input_type(header.input.sig.output));
            assert(suffix_of(*old(self),*self) && marked_types(*self));
        }
        Ok(header)
    }
}

pub(crate) struct Inputs<'a> {
    pub sig: Signature<'a>,
    pub symbols: Symbols<Value>,
    pub count: usize,
    pub witness: Vec<u64>,
    pub implicit: Vec<(usize,u8)>,
}

pub(crate) struct Signature<'a> {
    pub names: Vec<&'a str>,
    pub params: Vec<Type>,
    pub output: Type,
    pub pair: bool,
    pub given: bool,
    pub used: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

    pub open spec fn marked_types(c: Cursor<'_>) -> bool {
        &&& c.position + c.tokens.len() <= 4096
        &&& forall|i:int| 0 <= i < c.tokens.len() ==> #[trigger] c.tokens[i].operand <= 20
    }

    proof fn type_suffix(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>)
        requires marked_types(a), suffix_of(a,b), suffix_of(b,c),
        ensures suffix_of(a,c), marked_types(c),
    {
        assert(ext_equal(c.tokens@, a.tokens@.skip(c.position - a.position)));
        assert forall|i:int| 0 <= i < c.tokens.len() implies
            #[trigger] c.tokens[i].operand <= 20 by {
            assert(c.tokens[i] == a.tokens[i + c.position - a.position]);
        }
    }

    pub open spec fn field_start(ts: Seq<Token<'_>>, binding: Option<(&[u8],u64)>,
        prior: u64, name: &str) -> bool {
        let i = if prior == 0 { 1int } else { 0int };
        &&& prior <= 1 && ts.len() >= i+2
        &&& prior == 0 ==> ts[0].operand == 1
        &&& well_named(ts[i], binding) && ts[i].raw == name && ts[i+1].operand == 18
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Symbols<Type> {
        pub closed spec fn checked_types(&self) -> bool {
            self.valid() && forall|i:int| 0 <= i < self.values.len() ==> input_type(#[trigger] self.values@[i])
        }

        pub closed spec fn defines(&self, name: Seq<u8>, ty: Type) -> bool {
            exists|i:int| 0 <= i < self.keys.len() && #[trigger] self.keys@[i]@ == name
                && self.values@[i] == ty
        }
    }

    pub open spec fn reads(a: Cursor<'_>, b: Cursor<'_>, binding: Option<(&[u8],u64)>,
        aliases: Symbols<Type>, used: bool, ty: Type, seen: bool) -> bool
    {
        let ts = a.tokens@;
        let n = b.position - a.position;
        &&& suffix_of(a,b) && n > 0 && input_type(ty)
        &&& type_read(ts,binding,used,n,Ok((TypeUse::Builtin(ty),seen)))
            || (ts.len() > 0 && aliases.defines(ts[0].raw.spec_bytes(),ty)
                && type_read(ts,binding,used,n,Ok((TypeUse::Alias(ts[0].raw),seen))))
    }

    pub open spec fn follows(a: Cursor<'_>, b: Cursor<'_>, op: u64) -> bool {
        &&& 1 <= op <= 3 && parameter_action(a.tokens@,true) == op
        &&& suffix_of(a,b) && b.position - a.position == if op == 3 { 5int } else { op as int }
    }

    pub open spec fn field_edge(a: Cursor<'_>, b: Cursor<'_>, c: Cursor<'_>,
        binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, count: nat, name: &str,
        used: bool, ty: Type, seen: bool) -> bool
    {
        let prior = if count == 1 { 0u64 } else { 1u64 };
        &&& field_start(a.tokens@,binding,prior,name)
        &&& suffix_of(a,b) && b.position - a.position == if prior == 0 { 3int } else { 2 }
        &&& reads(b,c,binding,aliases,used,ty,seen)
    }

    // Read backwards through the actual field boundaries to the opening '('.
    #[verifier::opaque]
    pub open spec fn signature_prefix<'a>(start: Cursor<'a>, end: Cursor<'a>,
        binding: Option<(&[u8],u64)>, aliases: &Symbols<Type>,
        initial: bool, seen: bool, names: Seq<&'a str>, params: Seq<Type>, action: u64) -> bool
        decreases params.len()
    {
        if params.len() == 0 {
            names.len() == 0 && action == 0 && start == end && initial == seen
        } else {
            names.len() == params.len() && exists|a:Cursor<'a>,b:Cursor<'a>,c:Cursor<'a>,used:bool| {
                let prior = if params.len() == 1 { 0u64 } else { 1u64 };
                &&& signature_prefix(start,a,binding,aliases,initial,used,
                    names.drop_last(),params.drop_last(),prior)
                &&& #[trigger] field_edge(a,b,c,binding,*aliases,params.len(),names.last(),used,params.last(),seen)
                &&& follows(c,end,action)
            }
        }
    }

    proof fn extend_signature<'a>(start: Cursor<'a>, a: Cursor<'a>, b: Cursor<'a>, c: Cursor<'a>,
        end: Cursor<'a>, binding: Option<(&[u8],u64)>, aliases: Symbols<Type>,
        initial: bool, used: bool, seen: bool, names: Seq<&'a str>, params: Seq<Type>,
        name: &'a str, ty: Type, prior: u64, action: u64)
        requires
            names.len() == params.len(), prior == (if names.len() == 0 { 0int } else { 1 }),
            signature_prefix(start,a,binding,&aliases,initial,used,names,params,prior),
            field_start(a.tokens@,binding,prior,name),
            suffix_of(a,b), b.position - a.position == (if prior == 0 { 3int } else { 2 }),
            reads(b,c,binding,aliases,used,ty,seen), follows(c,end,action),
        ensures signature_prefix(start,end,binding,&aliases,initial,seen,
            names.push(name),params.push(ty),action),
    {
        reveal(signature_prefix);
        assert(ext_equal(names.push(name).drop_last(),names));
        assert(ext_equal(params.push(ty).drop_last(),params));
        assert(field_edge(a,b,c,binding,aliases,params.push(ty).len(),names.push(name).last(),used,params.push(ty).last(),seen));
        reveal_with_fuel(signature_prefix, 2);
    }

    impl<'a> Inputs<'a> {
        spec fn complete(&self, start: Cursor<'a>, end: Cursor<'a>,
            binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, initial: bool) -> bool
        {
            let s = self.sig;
            let t = self.symbols;
            &&& suffix_of(start,end) && marked_types(end) && input_type(s.output)
            &&& exists|split:Cursor<'a>| {
                &&& #[trigger] s.complete(start,split,binding,aliases,initial)
                &&& input_list(split,end,s.names@,s.params@,s.given,binding,self.witness@,self.implicit@)
                &&& !s.given ==> split.position == end.position && split.tokens@ == end.tokens@
            }
            &&& 1 <= s.names.len() == s.params.len() == t.values.len() <= 4096
            &&& t.valid() && self.count == parameter_base(s.params@,s.params.len() as int)
            &&& self.witness.len() == if s.given { self.count as int } else { 0int }
            &&& t.formal_rows(s.names@,s.params@,true)
        }
    }

    impl Symbols<Value> {
        proof fn append_formal(&self, prior: Symbols<Value>, names: Seq<&str>, params: Seq<Type>,
            name: &str, ty: Type)
            requires
                prior.formal_rows(names,params,false), input_type(ty),
                names.len() == params.len() == prior.values.len() == prior.keys.len(),
                self.keys@.drop_last() == prior.keys@, self.values@.drop_last() == prior.values@,
                self.keys.len() == self.values.len() == params.len()+1,
                self.keys@.last()@ == name.spec_bytes(),
                self.values@.last().reg == ty.reg, self.values@.last().bits == ty.bits,
                self.values@.last().lanes.len() == 0,
            ensures self.formal_rows(names.push(name),params.push(ty),false),
        {
            let ps = params.push(ty);
            let ns = names.push(name);
            assert forall|i:int| 0 <= i < ps.len() implies {
                &&& input_type(#[trigger] ps[i])
                &&& self.keys@[i]@ == ns[i].spec_bytes()
                &&& input_row(ps,i,self.values@[i],false)
            } by {
                if i < params.len() {
                    assert(ps[i] == params[i]);
                    assert(ns[i] == names[i]);
                    assert(self.keys@[i] == prior.keys@[i]);
                    assert(self.values@[i] == prior.values@[i]);
                    assert(input_row(params,i,prior.values@[i],false));
                } else {
                    assert(i == params.len());
                    assert(self.keys@[i]@ == name.spec_bytes());
                    assert(self.values@[i].lanes.len() == 0);
                }
            }
        }

        pub closed spec fn formal_rows(&self, names: Seq<&str>, params: Seq<Type>, ready: bool) -> bool {
            forall|i:int| 0 <= i < params.len() ==> input_type(#[trigger] params[i])
                && self.keys@[i]@ == names[i].spec_bytes()
                && input_row(params,i,self.values@[i],ready)
        }
    }


    proof fn finish_signature<'a>(s: Signature<'a>, start: Cursor<'a>, a: Cursor<'a>,
        b: Cursor<'a>, end: Cursor<'a>, binding: Option<(&[u8],u64)>, aliases: Symbols<Type>,
        initial: bool, used: bool)
        requires signature_prefix(start,a,binding,&aliases,initial,used,s.names@,s.params@,
                if s.pair { 3u64 } else { 2u64 }),
            reads(a,b,binding,aliases,used,s.output,s.used),
            witness_entry(b.tokens@,s.pair) == Ok(s.given),
            suffix_of(b,end), end.position - b.position == s.pair as int + 2 * s.given as int,
        ensures s.complete(start,end,binding,aliases,initial),
    {
        reveal(Signature::complete);
    }

    impl<'a> Signature<'a> {
        spec fn aligned(&self, table: Symbols<Value>) -> bool {
            &&& 1 <= self.names.len() == self.params.len() == table.values.len() <= 4096
            &&& table.valid()
            &&& table.formal_rows(self.names@,self.params@,false)
        }

        #[verifier::opaque]
        spec fn complete(&self, start: Cursor<'a>, end: Cursor<'a>,
            binding: Option<(&[u8],u64)>, aliases: Symbols<Type>, initial: bool) -> bool
        {
            exists|a:Cursor<'a>,b:Cursor<'a>,used:bool| {
                &&& signature_prefix(start,a,binding,&aliases,initial,used,self.names@,self.params@,
                    if self.pair { 3u64 } else { 2u64 })
                &&& #[trigger] reads(a,b,binding,aliases,used,self.output,self.used)
                &&& witness_entry(b.tokens@,self.pair) == Ok(self.given)
                &&& suffix_of(b,end) && end.position - b.position == self.pair as int + 2 * self.given as int
            }
        }
    }
}

impl Symbols<Value> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), input_type(ty), old(names).len() == old(params).len() == old(self).values.len(),
            old(self).formal_rows(old(names)@,old(params)@,false),
        ensures
            r ==> final(self).valid(),
            r ==> final(names)@ == old(names)@.push(name),
            r ==> final(params)@ == old(params)@.push(ty),
            r ==> final(names)@.drop_last() == old(names)@,
            r ==> final(params)@.drop_last() == old(params)@,
            r ==> final(self).values.len() == final(params).len(),
            r ==> final(self).formal_rows(final(names)@,final(params)@,false),
    ))]
    fn formal<'a>(&mut self, names: &mut Vec<&'a str>, params: &mut Vec<Type>, name: &'a str, ty: Type) -> bool {
        let mut key = Vec::new();
        key.extend_from_slice(name.as_bytes());
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(key@,name.spec_bytes())); }
        let value = Value { reg: ty.reg, bits: ty.bits, lanes: Vec::with_capacity(ty.slots) };
        if self.bind(key, value).is_none() { return false; }
        params.push(ty);
        names.push(name);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(names@.drop_last(),old(names)@));
            assert(ext_equal(params@.drop_last(),old(params)@));
            assert(ext_equal(self.keys@.drop_last(),old(self).keys@));
            assert(ext_equal(self.values@.drop_last(),old(self).values@));
            self.append_formal(*old(self),old(names)@,old(params)@,name,ty);
        }
        true
    }
}

impl Symbols<Type> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.checked_types(),
        ensures r.is_some() == self.contains(name.spec_bytes()),
            r.is_some() ==> input_type(r.unwrap()) && self.defines(name.spec_bytes(),r.unwrap()),
    ))]
    fn alias(&self, name: &str) -> Option<Type> {
        let ty = self.get(name)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = name.spec_bytes();
            let i = choose|i:int| 0 <= i < self.keys.len() && self.keys@[i]@ == s;
            assert(*ty == self.values@[i]);
        }
        Some(*ty)
    }
}

enum Field<'a> { Parameter(&'a str), Output(usize,usize) }

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), prior <= 3,
        ensures
            r.is_err() ==> *old(self) == *final(self),
            r.is_ok() ==> suffix_of(*old(self), *final(self)) && marked_types(*final(self)),
            match r {
                Ok(Field::Parameter(name)) => field_start(old(self).tokens@,binding,prior,name)
                    && final(self).position == old(self).position + (if prior == 0 { 3int } else { 2 }),
                Ok(Field::Output(i,j)) => prior >= 2 && i == prior - 2 && j == i+1
                    && *old(self) == *final(self),
                _ => prior <= 1,
            },
    ))]
    fn field(&mut self, prior: u64, binding: Option<(&[u8],u64)>)
        -> Result<Field<'a>,SignatureError<'a>>
    {
        let ts = self.tokens;
        let [offset,second,span] = generated_decl::omega_window([prior]).1;
        let (i,j) = (offset as usize,second as usize);
        if span == 0 { return Ok(Field::Output(i,j)); }
        let marks = layout(0);
        let first = if ts.is_empty() { "" } else { ts[0].raw };
        let open = !ts.is_empty() && ts[0].operand == marks[0];
        let name = if i < ts.len() { ts[i].raw } else { "" };
        let id = if i < ts.len() {
            identifier(ts[i].kind, ts[i].operand, bound_spelling(name, binding))
        } else { 0 };
        let colon = j < ts.len() && ts[j].operand == marks[1];
        let (_, [op]) = generated_decl::omega_field([offset,open as u64,
            (i < ts.len()) as u64,id,colon as u64]);
        match op {
            0 => Err(SignatureError::Mark(marks[0], first)),
            1 => Err(SignatureError::Type(TypeError::Eof)),
            2 => Err(SignatureError::Shadow(name)),
            3 => Err(SignatureError::Identifier(name)),
            4 => Err(SignatureError::Mark(marks[1], if j < ts.len() { ts[j].raw } else { "" })),
            5 => {
                self.take(span as usize, Slot::Span).unwrap();
                #[cfg(verus_keep_ghost)]
                proof! { type_suffix(*old(self), *old(self), *self); }
                Ok(Field::Parameter(name))
            }
            _ => unreachable!(),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn type_result(form: TypeForm, a: Seq<u8>, b: Seq<u8>,
        binding: Option<(&[u8], u64)>, used: bool, r: Result<(usize, Type, bool), TypeError>) -> bool
    {
        let reg = matches!(form, TypeForm::Register | TypeForm::SizedRegister);
        let length = if reg { argument_value(a, binding) } else { Some(1u64) };
        let bits = match form {
            TypeForm::Natural => argument_value(a, binding),
            TypeForm::SizedRegister => argument_value(b, binding),
            _ => Some(64u64),
        };
        let seen = used || (form == TypeForm::Natural && names_width(a, binding))
            || (form == TypeForm::SizedRegister && names_width(b, binding));
        if length.is_none() || bits.is_none() { r == Err(TypeError::Literal) }
        else {
            let n = length.unwrap() as int;
            let w = bits.unwrap() as int;
            if n < 1 || n > 64 || w < 1 || w > (if reg { 64int } else { 4096int }) {
                r == Err(TypeError::Extent)
            } else {
                let t = r.unwrap().1;
                r.is_ok() && r.unwrap().2 == seen && t.reg == reg && t.bits == w
                    && r.unwrap().0 == (if form == TypeForm::U64 { 1int }
                        else if form == TypeForm::SizedRegister { 6 } else { 4 })
                    && (if reg { t.slots == n } else { 64 * (t.slots - 1) < w <= 64 * t.slots })
            }
        }
    }
}

/// The cursor supplies the original token slice. The generated offsets
/// distinguish a slot count from a lane width even when both use a binder.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !matches!(form, TypeForm::Alias | TypeForm::Invalid),
        ts.len() >= (if form == TypeForm::U64 { 1int } else if form == TypeForm::SizedRegister { 6 } else { 4 }),
    ensures type_result(form, type_arg(ts@, 2), type_arg(ts@, 4), binding, used, r),
))]
fn builtin_type(form: TypeForm, ts: &[Token<'_>], binding: Option<(&[u8], u64)>, used: bool)
    -> Result<(usize, Type, bool), TypeError>
{
    let [tag, span, len_at, width_at] = builtin(form);
    let reg = tag == 1;
    let length = if len_at == 0 { Some(1) } else {
        number_argument(ts[len_at as usize].raw.as_bytes(), binding, false, used).0
    };
    let (width, seen) = if width_at == 0 { (Some(64), used) } else {
        number_argument(ts[width_at as usize].raw.as_bytes(), binding, true, used)
    };
    let (Some(n), Some(w)) = (length, width) else { return Err(TypeError::Literal); };
    match storage(reg, n, w) {
        Some((slots, bits)) => Ok((span as usize, Type { reg, slots, bits }, seen)),
        None => Err(TypeError::Extent),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn type_arg(ts: Seq<Token<'_>>, i: int) -> Seq<u8> {
        if 0 <= i < ts.len() { ts[i].raw.spec_bytes() } else { Seq::empty() }
    }

    pub open spec fn source_form(ts: Seq<Token<'_>>) -> TypeForm {
        parsed_form(type_arg(ts, 0), false,
            if ts.len() > 1 { ts[1].look.sep } else { 0 },
            if ts.len() > 3 { ts[3].look.sep } else { 0 },
            if ts.len() > 5 { ts[5].look.sep } else { 0 })
    }

    pub open spec fn type_read(ts: Seq<Token<'_>>, binding: Option<(&[u8], u64)>,
        used: bool, span: int, r: Result<(TypeUse<'_>, bool), TypeError>) -> bool {
        let form = source_form(ts);
        if ts.len() == 0 { r == Err(TypeError::Eof) }
        else if form == TypeForm::Invalid { r == Err(TypeError::Malformed) }
        else if form == TypeForm::Alias {
            if names_width(ts[0].raw.spec_bytes(), binding) { r == Err(TypeError::Shadow) }
            else if ts[0].kind != 1 || ts[0].operand == 14 { r == Err(TypeError::Identifier) }
            else { span == 1 && r == Ok((TypeUse::Alias(ts[0].raw), used)) }
        } else {
            let a = type_arg(ts, 2);
            let b = type_arg(ts, 4);
            match r {
                Ok((TypeUse::Builtin(t), seen)) =>
                    type_result(form, a, b, binding, used, Ok((span as usize, t, seen))),
                Err(e) => type_result(form, a, b, binding, used, Err(e)),
                _ => false,
            }
        }
    }
}

impl<'a> Cursor<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).position + old(self).tokens.len() <= 4096,
            old(self).tokens.len() > 0 ==> old(self).tokens[0].operand <= 20,
        ensures
            type_read(old(self).tokens@, binding, used, final(self).position - old(self).position, r),
            r.is_err() ==> *final(self) == *old(self),
            r.is_ok() ==> {
                let n = final(self).position - old(self).position;
                &&& 1 <= n <= old(self).tokens.len()
                &&& final(self).tokens@ == old(self).tokens@.skip(n)
            },
    ))]
    pub fn read_type(&mut self, binding: Option<(&[u8], u64)>, used: bool)
        -> Result<(TypeUse<'a>, bool), TypeError>
    {
        let ts = self.tokens;
        if ts.is_empty() { return Err(TypeError::Eof); }
        let word = ts[0].raw;
        let form = type_form(word.as_bytes(), false,
            if ts.len() > 1 { ts[1].look.sep } else { 0 },
            if ts.len() > 3 { ts[3].look.sep } else { 0 },
            if ts.len() > 5 { ts[5].look.sep } else { 0 });
        let (span, item, seen) = match form {
            TypeForm::Invalid => return Err(TypeError::Malformed),
            TypeForm::Alias => {
                let same = match binding {
                    Some((key, _)) => name_order(word.as_bytes(), key) == 0,
                    None => false,
                };
                let shadow = parameter(same, 0, used).0 == 1;
                match identifier(ts[0].kind, ts[0].operand, shadow) {
                    1 => (1, TypeUse::Alias(word), used),
                    2 => return Err(TypeError::Shadow),
                    _ => return Err(TypeError::Identifier),
                }
            }
            _ => {
                let (span, ty, seen) = builtin_type(form, ts, binding, used)?;
                (span, TypeUse::Builtin(ty), seen)
            }
        };
        self.take(span, Slot::Span).unwrap();
        Ok((item, seen))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> marked_types(*final(self))
            && reads(*old(self),*final(self),binding,*types,used,r.unwrap().0,r.unwrap().1),
    ))]
    pub(crate) fn resolved_type(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>, used: bool)
        -> Result<(Type,bool),SignatureError<'a>>
    {
        let (item,seen) = match self.read_type(binding,used) {
            Ok(pair) => pair,
            Err(e) => return Err(SignatureError::Type(e)),
        };
        let ty = match item {
            TypeUse::Builtin(ty) => ty,
            TypeUse::Alias(name) => types.alias(name).ok_or(SignatureError::Unknown)?,
        };
        #[cfg(verus_keep_ghost)]
        proof! { type_suffix(*old(self), *old(self), *self); }
        Ok((ty,seen))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
            old(table).valid(), old(table).values.len() == 0,
        ensures r.is_ok() ==> {
            let s = r.unwrap();
            &&& suffix_of(*old(self),*final(self)) && marked_types(*final(self))
            &&& s.complete(*old(self), *final(self), binding, *types, initial)
            &&& s.aligned(*final(table)) && input_type(s.output)
        },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn read_signature(&mut self, types: &Symbols<Type>, table: &mut Symbols<Value>,
        binding: Option<(&[u8],u64)>, initial: bool) -> Result<Signature<'a>,SignatureError<'a>>
    {
        let mut names: Vec<&str> = Vec::new();
        let mut params: Vec<Type> = Vec::new();
        let mut used = initial;
        let mut prior = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(signature_prefix(*self,*self,binding,types,initial,initial,names@,params@,0)) by {
                reveal(signature_prefix);
            }
        }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(marked_types(*old(self)) && marked_types(*self) && suffix_of(*old(self),*self)),
                verus_proof_expr!(names.len() == params.len() == table.values.len() <= self.position),
                verus_proof_expr!(types.checked_types() && table.valid()),
                verus_proof_expr!((names.len() == 0 && prior == 0) || (names.len() > 0 && 1 <= prior <= 3)),
                verus_proof_expr!(signature_prefix(*old(self),*self,binding,types,initial,used,names@,params@,prior)),
                verus_proof_expr!(table.formal_rows(names@,params@,false)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(self.tokens.len());
            #[cfg(verus_keep_ghost)]
            let before = *self;
            let field = self.field(prior,binding)?;
            #[cfg(verus_keep_ghost)]
            let start = *self;
            let (ty,seen) = self.resolved_type(types,binding,used)?;
            #[cfg(verus_keep_ghost)]
            let tail = *self;
            #[cfg(verus_keep_ghost)]
            proof! {
                type_suffix(*old(self),before,start);
                type_suffix(*old(self),start,tail);
            }
            match field {
                Field::Parameter(name) => {
                    let fresh = table.formal(&mut names,&mut params,name,ty);
                    let action = self.after_parameter(fresh);
                    if action == 4 { return Err(SignatureError::Duplicate); }
                    if action == 0 { return Err(SignatureError::Continuation); }
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        type_suffix(*old(self),tail,*self);
                        assert(signature_prefix(*old(self),*self,binding,types,initial,seen,names@,params@,action)) by {
                            extend_signature(*old(self),before,start,tail,*self,binding,*types,
                                initial,used,seen,names@.drop_last(),params@.drop_last(),name,ty,prior,action);
                            assert(ext_equal(names@,names@.drop_last().push(name)));
                            assert(ext_equal(params@,params@.drop_last().push(ty)));
                        }
                    }
                    used = seen;
                    prior = action;
                }
                Field::Output(at,open) => {
                    let pair = at != 0;
                    let given = match self.after_result(at,open) {
                        Ok(given) => given,
                        Err((mark,i)) => return Err(SignatureError::Mark(mark,
                            if i < self.tokens.len() { self.tokens[i].raw } else { "" })),
                    };
                    #[cfg(verus_keep_ghost)]
                    proof! { type_suffix(*old(self),tail,*self); }
                    let sig = Signature { names, params, output: ty, pair, given, used: seen };
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        finish_signature(sig,*old(self),before,tail,*self,binding,*types,initial,used);
                        assert(table.valid());
                        assert(1 <= sig.names.len() == sig.params.len() == table.values.len() <= 4096);
                        assert(table.formal_rows(sig.names@,sig.params@,false));
                        assert(sig.aligned(*table));
                        assert(suffix_of(*old(self),*self));
                        assert(marked_types(*self));
                    }
                    return Ok(sig);
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires marked_types(*old(self)), types.checked_types(),
        ensures r.is_ok() ==> r.unwrap().complete(*old(self),*final(self),binding,*types,initial),
    ))]
    pub(crate) fn read_inputs(&mut self, types: &Symbols<Type>, binding: Option<(&[u8],u64)>, initial: bool)
        -> Result<Inputs<'a>,SignatureError<'a>>
    {
        let mut symbols = symbols();
        let sig = self.read_signature(types,&mut symbols,binding,initial)?;
        #[cfg(verus_keep_ghost)]
        let split = *self;
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Symbols<Value>> = verus_exec_expr!(Ghost(symbols));
        let mut witness = Vec::new();
        let mut implicit = Vec::new();
        let count = match self.bind_inputs(&sig.params,&sig.names,sig.given,binding,
            &mut symbols.values,&mut witness,&mut implicit) {
            Ok(n) => n,
            Err((i,e)) => {
                let name = if i < sig.names.len() { sig.names[i] } else { "" };
                return Err(SignatureError::Witness(name,e));
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            type_suffix(*old(self),split,*self);
            assert(sig.complete(*old(self),split,binding,*types,initial));
            symbols.same_index(prior@);
            assert forall|i:int| 0 <= i < sig.params@.len() implies input_type(#[trigger] sig.params@[i])
                && symbols.keys@[i]@ == sig.names@[i].spec_bytes()
                && input_row(sig.params@,i,symbols.values@[i],true) by {
                assert(input_row(sig.params@,i,symbols.values@[i],true));
            }
            assert(symbols.formal_rows(sig.names@,sig.params@,true));
            assert(input_type(sig.output));
            assert(input_list(split,*self,sig.names@,sig.params@,sig.given,binding,witness@,implicit@));
        }
        let inputs = Inputs { sig, symbols, count, witness, implicit };
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = inputs.sig;
            assert(s.complete(*old(self),split,binding,*types,initial));
            assert(input_list(split,*self,s.names@,s.params@,s.given,binding,inputs.witness@,inputs.implicit@));
            assert(!s.given ==> split.position == self.position && split.tokens@ == self.tokens@);
            assert(inputs.complete(*old(self),*self,binding,*types,initial));
        }
        Ok(inputs)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn checked_borrow(prefix: Seq<Node>, bounds: Seq<(Atom, Atom)>,
        read: spec_fn(Atom) -> u64) -> bool {
        read(Atom::Const(0)) == 0
        && (forall|i: int| 0 <= i < bounds.len() ==>
            read(#[trigger] bounds[i].0) <= read(bounds[i].1))
        && (forall|j: usize| j < prefix.len() ==> match #[trigger] prefix[j as int] {
            Node::Limb { op: Op::Sub, x, y, carry, high: true } =>
                read(Atom::Temp(j)) == word_output(Op::Sub, Some(true), read(x), read(y), read(carry)),
            _ => true,
        })
    }
}

/// A comparison can discharge a limb bound only for the same subtraction,
/// including its incoming borrow. The caller supplies the active premises.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (exists|i: int, j: usize| 0 <= i < bounds.len() && j < prefix.len()
        && #[trigger] bounds@[i] == (Atom::Temp(j), Atom::Const(0))
        && #[trigger] prefix@[j as int] == (Node::Limb { op: Op::Sub, x, y, carry, high: true })),
        r ==> forall|read: spec_fn(Atom) -> u64| #[trigger] checked_borrow(prefix@, bounds@, read)
            ==> read(x) >= read(y) + read(carry)
                && word_output(Op::Sub, Some(false), read(x), read(y), read(carry)) <= read(x),
))]
pub fn cleared_borrow(prefix: &[Node], bounds: &[(Atom, Atom)], x: Atom, y: Atom, carry: Atom) -> bool {
    let mut i = 0;
    while i < bounds.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= bounds.len(),
            verus_proof_expr!(forall|k: int, j: usize| 0 <= k < i && j < prefix.len()
                && #[trigger] bounds@[k] == (Atom::Temp(j), Atom::Const(0))
                ==> #[trigger] prefix@[j as int] != (Node::Limb { op: Op::Sub, x, y, carry, high: true })),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bounds.len() - i,));
        let (a, ceiling) = bounds[i];
        if let Atom::Temp(j) = a {
            if j < prefix.len() && prefix[j].input_borrow() {
                let (_, left, right, c, _) = prefix[j].ordered();
                if same_bound((left, right), (x, y)) && same_bound((c, ceiling), (carry, Atom::Const(0))) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|read: spec_fn(Atom) -> u64| #[trigger] checked_borrow(prefix@, bounds@, read)
                            implies read(x) >= read(y) + read(carry)
                                && word_output(Op::Sub, Some(false), read(x), read(y), read(carry)) <= read(x) by {
                            assert(read(bounds@[i as int].0) == 0);
                            assert(read(Atom::Temp(j)) == word_output(Op::Sub, Some(true), read(x), read(y), read(carry)));
                        }
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn endpoint(a: Atom, rs: Seq<Interval>) -> Interval {
        match a {
            Atom::Const(n) => Interval { lo: n, hi: n },
            Atom::Param(i) if i < rs.len() => rs[i as int],
            _ => Interval { lo: 0, hi: u64::MAX },
        }
    }

    pub open spec fn in_ranges(xs: Seq<u64>, rs: Seq<Interval>) -> bool {
        xs.len() == rs.len() && forall|i: int| 0 <= i < xs.len() ==>
            rs[i].lo <= #[trigger] xs[i] <= rs[i].hi
    }

    pub open spec fn input_value(a: Atom, xs: Seq<u64>) -> Option<u64> {
        match a {
            Atom::Const(n) => Some(n),
            Atom::Param(i) if i < xs.len() => Some(xs[i as int]),
            _ => None,
        }
    }

    pub open spec fn allowed_input(b: (Atom, Atom), xs: Seq<u64>) -> bool {
        match (input_value(b.0, xs), input_value(b.1, xs)) {
            (Some(x), Some(y)) => x <= y,
            _ => true,
        }
    }

    pub open spec fn meets(bounds: Seq<(Atom, Atom)>, xs: Seq<u64>) -> bool {
        forall|k: int| 0 <= k < bounds.len() ==> allowed_input(#[trigger] bounds[k], xs)
    }

    pub open spec fn retains(before: Seq<Interval>, after: Seq<Interval>, edges: Seq<(Atom, Atom)>) -> bool {
        forall|xs: Seq<u64>| #[trigger] in_ranges(xs, before) && meets(edges, xs)
            ==> in_ranges(xs, after)
    }

    // Mathematical effect at each index, including a comparison with itself.
    pub open spec fn restricted(b: (Atom, Atom), rs: Seq<Interval>, i: int) -> Interval {
        let left = endpoint(b.0, rs);
        let right = endpoint(b.1, rs);
        Interval {
            lo: if b.1 == Atom::Param(i as usize) && left.lo > rs[i].lo { left.lo } else { rs[i].lo },
            hi: if b.0 == Atom::Param(i as usize) && right.hi < rs[i].hi { right.hi } else { rs[i].hi },
        }
    }

    pub open spec fn sweep_prefix(bounds: Seq<(Atom, Atom)>, rs: Seq<Interval>, n: int) -> Seq<Interval>
        decreases n,
    {
        if n <= 0 { rs } else {
            let last = sweep_prefix(bounds, rs, n - 1);
            Seq::new(rs.len(), |i: int| restricted(bounds[n - 1], last, i))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == endpoint(a, rs@),
))]
pub(crate) fn input_range(a: Atom, rs: &[Interval]) -> Interval {
    let (tag, value) = key(a);
    let (_, [read, lo, hi]) = generated_validation::omega_interval_source([tag, value, rs.len() as u64]);
    if read == 1 { rs[value as usize] } else { Interval { lo, hi } }
}

// Begin with an as yet unbound parameter. Sampling must also cover failed guards.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == n,
        r@ == passes(pre@, seq![], Seq::new(n as nat, |i:int| Interval { lo:0, hi:u64::MAX }), n as int),
        forall|xs: Seq<u64>| xs.len() == n && #[trigger] meets(pre@, xs) ==> in_ranges(xs, r@),
))]
pub(crate) fn premise_ranges(n: usize, pre: &[Edge]) -> Vec<Interval> {
    let mut rs = vec![input_range(Atom::Param(0), &[]); n];
    #[cfg(verus_keep_ghost)]
    let before: Ghost<Seq<Interval>> = verus_exec_expr!(Ghost(rs@));
    let guards: &[Edge] = &[];
    propagate(pre, guards, &mut rs);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(guards@, seq![]));
        assert(ext_equal(before@, Seq::new(n as nat, |i:int| Interval { lo:0, hi:u64::MAX })));
        assert(rs@ == passes(pre@, seq![], before@, n as int));
        assert forall|xs: Seq<u64>| xs.len() == n && #[trigger] meets(pre@, xs) implies in_ranges(xs, rs@) by {
            assert(in_ranges(xs, before@));
            assert(meets(seq![], xs));
        }
    }
    rs
}

#[cfg_attr(verus_keep_ghost, verus_spec(changed =>
    ensures final(rs).len() == old(rs).len(),
        !changed ==> final(rs)@ == old(rs)@,
        forall|i: int| 0 <= i < final(rs).len() ==> #[trigger] final(rs)@[i] ==
            restricted(edge, old(rs)@, i),
        forall|xs: Seq<u64>| #[trigger] in_ranges(xs, old(rs)@) && allowed_input(edge, xs)
            ==> in_ranges(xs, final(rs)@),
))]
fn relax_input(edge: (Atom, Atom), rs: &mut [Interval]) -> bool {
    let (a, b) = edge;
    let x = input_range(a, rs);
    let y = input_range(b, rs);
    let (hi, lo) = tighten(a, b, x, y);
    let mut changed = false;
    if let Atom::Param(i) = a {
        if i < rs.len() && hi != x.hi {
            rs[i] = Interval { lo: x.lo, hi };
            changed = true;
        }
    }
    if let Atom::Param(j) = b {
        if j < rs.len() && lo != y.lo {
            rs[j] = Interval { lo, hi: y.hi };
            changed = true;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|xs: Seq<u64>| #[trigger] in_ranges(xs, old(rs)@) && allowed_input(edge, xs)
            implies in_ranges(xs, rs@) by {
            if let Atom::Param(i) = a { if i < rs.len() { assert(x.lo <= xs[i as int] <= x.hi); } }
            if let Atom::Param(j) = b { if j < rs.len() { assert(y.lo <= xs[j as int] <= y.hi); } }
            assert forall|i: int| 0 <= i < xs.len() implies
                rs@[i].lo <= #[trigger] xs[i] <= rs@[i].hi by {}
        }
    }
    changed
}

#[cfg_attr(verus_keep_ghost, verus_spec(changed =>
    ensures final(rs).len() == old(rs).len(),
        !changed ==> final(rs)@ == old(rs)@,
        final(rs)@ == sweep_prefix(edges@, old(rs)@, edges.len() as int),
        retains(old(rs)@, final(rs)@, edges@),
))]
fn relax_list(edges: &[(Atom, Atom)], rs: &mut [Interval]) -> bool {
    let mut changed = false;
    let mut i = 0;
    while i < edges.len() {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= edges.len(),
            verus_proof_expr!(rs.len() == old(rs).len()),
            verus_proof_expr!(!changed ==> rs@ == old(rs)@),
            verus_proof_expr!(rs@ == sweep_prefix(edges@, old(rs)@, i as int)),
            verus_proof_expr!(retains(old(rs)@, rs@, edges@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((edges.len() - i,));
        changed |= relax_input(edges[i], rs);
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(rs@, sweep_prefix(edges@, old(rs)@, i as int))); }
    }
    changed
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn pass(pre: Seq<(Atom, Atom)>, guards: Seq<(Atom, Atom)>, rs: Seq<Interval>)
        -> Seq<Interval>
    {
        sweep_prefix(guards, sweep_prefix(pre, rs, pre.len() as int), guards.len() as int)
    }

    pub open spec fn passes(pre: Seq<(Atom, Atom)>, guards: Seq<(Atom, Atom)>, rs: Seq<Interval>, n: int)
        -> Seq<Interval>
        decreases n,
    {
        if n <= 0 { rs } else { passes(pre, guards, pass(pre, guards, rs), n - 1) }
    }

    proof fn stable_pass(pre: Seq<(Atom, Atom)>, guards: Seq<(Atom, Atom)>, rs: Seq<Interval>, n: int)
        requires pass(pre, guards, rs) == rs,
        ensures passes(pre, guards, rs, n) == rs,
        decreases n,
    {
        if n > 0 { stable_pass(pre, guards, rs, n - 1); }
    }

    pub open spec fn retains_both(before: Seq<Interval>, after: Seq<Interval>,
        pre: Seq<(Atom, Atom)>, guards: Seq<(Atom, Atom)>) -> bool
    {
        forall|xs: Seq<u64>| #[trigger] in_ranges(xs, before) && meets(pre, xs) && meets(guards, xs)
            ==> in_ranges(xs, after)
    }
}

// One dispatch per nonempty list, never one dispatch per comparison.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(rs).len() == old(rs).len(),
        final(rs)@ == passes(pre@, guards@, old(rs)@, old(rs).len() as int),
        retains_both(old(rs)@, final(rs)@, pre@, guards@),
))]
pub(crate) fn propagate(pre: &[(Atom, Atom)], guards: &[(Atom, Atom)], rs: &mut [Interval]) {
    let mut left = rs.len();
    let mut p = pre.len();
    let mut g = guards.len();
    let mut changed = false;
    #[cfg(verus_keep_ghost)]
    let mut start: Ghost<Seq<Interval>> = verus_exec_expr!(Ghost(rs@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            p == 0 || p == pre.len(),
            g == 0 || g == guards.len(),
            p == 0 || g == guards.len(),
            verus_proof_expr!(rs.len() == old(rs).len() && start@.len() == rs.len()),
            verus_proof_expr!(retains_both(old(rs)@, rs@, pre@, guards@)),
            verus_proof_expr!(!changed ==> rs@ == start@),
            verus_proof_expr!(rs@ == sweep_prefix(guards@, sweep_prefix(pre@, start@,
                pre.len() - p), guards.len() - g)),
            verus_proof_expr!(passes(pre@, guards@, start@, left as int) ==
                passes(pre@, guards@, old(rs)@, old(rs).len() as int)),
            verus_proof_expr!(left == 0 ==> rs@ == start@),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left, p, g));
        match generated_scout::omega_sweep([left as u64, p as u64, g as u64, changed as u64]).1[0] {
            1 => {
                changed |= relax_list(pre, rs);
                p = 0;
            }
            2 => {
                changed |= relax_list(guards, rs);
                g = 0;
            }
            3 => {
                #[cfg(verus_keep_ghost)]
                { start = verus_exec_expr!(Ghost(rs@)); }
                p = pre.len();
                g = guards.len();
                changed = false;
                left -= 1;
            }
            _ => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if left > 1 { stable_pass(pre@, guards@, start@, left as int); }
                    if left == 1 { reveal_with_fuel(passes, 2); }
                }
                return;
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn limb_sources(n: Node) -> Option<(Op, Atom, Atom, Atom)> {
        match n {
            Node::Limb { op, x, y, carry, .. } => Some((op,x,y,carry)),
            _ => None,
        }
    }

    pub open spec fn repeated_word(ns: Seq<Node>, prefix: usize, i: int) -> bool {
        limb_sources(ns[i]).is_some() && exists|j:int| prefix <= j < i &&
            #[trigger] limb_sources(ns[j]) == limb_sources(ns[i])
    }

    #[verifier::opaque]
    spec fn record_key(n: Node) -> NodeKey {
        let (op,x,y,c) = limb_sources(n).unwrap();
        let (a,b,d) = (rust_key(x),rust_key(y),rust_key(c));
        [if op == Op::Add { 2u64 } else { 3u64 }, a.0 as u64, a.1 as u64,
         b.0 as u64, b.1 as u64, d.0 as u64, d.1 as u64, 0, 0]
    }

    proof fn same_record(a: Node, b: Node)
        requires limb_sources(a).is_some(), limb_sources(b).is_some(),
        ensures (record_key(a) == record_key(b)) == (limb_sources(a) == limb_sources(b)),
    { reveal(record_key); }

    spec fn is_trace_limb(ns: Seq<Node>, j: int) -> bool {
        limb_sources(ns[j]).is_some()
    }

    pub closed spec fn history_ok(ns: Seq<Node>, prefix: usize, i: int, rows: Seq<(NodeKey,usize)>) -> bool {
        &&& rows.len() <= i
        &&& forall|r:int| 0 <= r < rows.len() ==> {
            let j = (#[trigger] rows[r]).1 as int;
            prefix <= j < i && limb_sources(ns[j]).is_some() && rows[r].0 == record_key(ns[j])
        }
        &&& forall|j:int| prefix <= j < i && #[trigger] is_trace_limb(ns,j) ==>
            exists|r:int| 0 <= r < rows.len() && (#[trigger] rows[r]).0 == record_key(ns[j])
    }

    proof fn history_step(ns: Seq<Node>, prefix: usize, i: usize, k: NodeKey,
                          before: Seq<(NodeKey,usize)>, after: Seq<(NodeKey,usize)>, seen: bool)
        requires
            i < ns.len(), history_ok(ns, prefix, i as int, before),
            (k[0] != 0) == (prefix <= i && limb_sources(ns[i as int]).is_some()),
            k[0] != 0 ==> k == record_key(ns[i as int]),
            if k[0] == 0 { !seen && after == before }
            else if exists|r:int| 0 <= r < before.len() && before[r].0 == k {
                seen && after == before
            } else { !seen && after == before.push((k,i)) },
        ensures seen == repeated_word(ns, prefix, i as int),
            history_ok(ns, prefix, i+1, after),
    {
        assert(seen == repeated_word(ns, prefix, i as int)) by {
            if seen {
                let r = choose|r:int| 0 <= r < before.len() && before[r].0 == k;
                let j = before[r].1 as int;
                same_record(ns[j], ns[i as int]);
                assert(limb_sources(ns[j]) == limb_sources(ns[i as int]));
            }
            if repeated_word(ns, prefix, i as int) {
                let j = choose|j:int| prefix <= j < i && limb_sources(ns[j]) == limb_sources(ns[i as int]);
                assert(is_trace_limb(ns,j));
                same_record(ns[j], ns[i as int]);
                assert(exists|r:int| 0 <= r < before.len() && before[r].0 == k);
                assert(seen);
            }
        }
        assert forall|r:int| 0 <= r < after.len() implies {
            let j = (#[trigger] after[r]).1 as int;
            prefix <= j < i+1 && limb_sources(ns[j]).is_some() && after[r].0 == record_key(ns[j])
        } by {
            if r < before.len() { assert(after[r] == before[r]); }
            else { assert(after[r] == (k,i)); }
        }
        assert forall|j:int| prefix <= j < i+1 && #[trigger] is_trace_limb(ns,j)
            implies exists|r:int| 0 <= r < after.len() && (#[trigger] after[r]).0 == record_key(ns[j]) by {
            if j < i {
                assert(is_trace_limb(ns,j));
                let r = choose|r:int| 0 <= r < before.len() && before[r].0 == record_key(ns[j]);
                assert(after[r] == before[r]);
            } else if seen {
                let r = choose|r:int| 0 <= r < before.len() && before[r].0 == k;
                assert(after[r].0 == k);
            } else {
                assert(after[before.len() as int].0 == k);
            }
        }
        assert(history_ok(ns, prefix, i+1, after));
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0.emits(n, false), (r.1[0] != 0) == (prefix <= i && limb_sources(n).is_some()),
        r.1[0] != 0 ==> r.1 == record_key(n),
))]
fn trace_entry(n: Node, i: usize, prefix: usize) -> (Emission, NodeKey) {
    let p = n.emission(false);
    let ((a,x),(b,y),(d,bit)) = (key(p.args[0]),key(p.args[1]),key(p.args[2]));
    let k = generated_word::omega_trace_key([p.kind, i as u64, prefix as u64, a,x,b,y,d,bit]).1;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(record_key); if k[0] != 0 { assert(ext_equal(k, record_key(n))); } }
    (p,k)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (nodes.len() <= 4096),
        r.is_some() ==> r.unwrap().len() == nodes.len(),
        r.is_some() ==> forall|j:int| 0 <= j < nodes.len() ==> {
            let row = #[trigger] r.unwrap()@[j];
            row.plans(nodes[j], j < prefix, repeated_word(nodes@, prefix, j))
        },
))]
pub fn trace_nodes(nodes: &[Node], prefix: usize) -> Option<Vec<TraceStep>> {
    if nodes.len() > 4096 { return None; }
    let mut words = node_index();
    let mut out: Vec<TraceStep> = Vec::with_capacity(nodes.len());
    let mut i = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            nodes.len() <= 4096, out.len() == i, i <= nodes.len(),
            verus_proof_expr!(words.valid() && history_ok(nodes@, prefix, i as int, words.entries())),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> {
                let row = #[trigger] out@[j];
                row.plans(nodes[j], j < prefix, repeated_word(nodes@, prefix, j))
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((nodes.len() - i,));
        let Some((index,id,predicate,next)) = node_step(0,i,nodes.len(),prefix) else {
            return Some(out);
        };
        let (plan, k) = trace_entry(nodes[index], id, prefix);
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<(NodeKey,usize)>> = verus_exec_expr!(Ghost(words.entries()));
        let seen = if k[0] == 0 { false } else {
            let slot = words.first(k, id);
            #[cfg(verus_keep_ghost)]
            proof! {
                if exists|r:int| 0 <= r < before@.len() && before@[r].0 == k {
                    let r = choose|r:int| 0 <= r < before@.len() && before@[r] == (k, slot);
                    assert(slot < i);
                }
            }
            slot != i
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            history_step(nodes@, prefix, i, k, before@, words.entries(), seen);
        }
        out.push(plan.step(predicate, seen));
        i = next;
    }
}
