//! Composition is specified independently of the generated arithmetic.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[path = "generated.rs"]
mod generated;
#[path = "generated_emit.rs"]
pub mod generated_emit;
use super::ir::*;
use super::delivery::{countdown_row,generated_delivery,proof_result,proof_row_plan,replay_cursor};
#[path = "generated_interval.rs"]
pub mod generated_interval;
use super::generated_program;
use super::generated_control;
#[path = "generated_rust.rs"]
pub mod generated_rust;
#[path = "generated_lrat.rs"]
mod generated_lrat;
#[path = "generated_scout.rs"]
pub mod generated_scout;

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
    arity: usize,
    pub(crate) output: u64,
    pub(crate) sub: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub enum PairStep {
    // Name frame and source cell.
    Write(u64, usize),
    Done,
    Invalid,
    Withdraw,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PairReply {
    Start,
    Written,
    Failed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == {
        let at = i + (if reply == PairReply::Written { 1int } else { 0int });
        if reply == PairReply::Failed { PairStep::Withdraw }
        else if count > 4072 || count < 2 || at > count { PairStep::Invalid }
        else if at == count { PairStep::Done }
        else { PairStep::Write(if at == 0 { 3 } else if at + 1 == count { 5 } else { 4 }, at as usize) }
    },
))]
pub fn proof_slot(i: usize, count: usize, reply: PairReply) -> PairStep {
    let [slot, source] = generated_emit::omega_proof_slot([i as u64,count as u64,reply as u64]).1;
    match slot {
        6 => PairStep::Done,
        7 => PairStep::Invalid,
        8 => PairStep::Withdraw,
        _ => PairStep::Write(slot, source as usize),
    }
}

// Intervals are half open. Only phases 1 and 5 visit SSA nodes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires state <= 7, prefix <= nodes,
    ensures state < r.0 <= 8,
        r.0 == match state {
            0 => 1int,
            1 => 2,
            2 => if loops { 3 } else { 4 },
            3 => 4,
            4 => 5,
            5 => 6,
            6 => if !loops && nodes == 0 && cells == 1 { 7 } else { 8 },
            _ => 8,
        },
        r.0 == 1 ==> r.1 == 0,
        r.0 == 5 ==> r.1 == prefix,
        r.0 == 2 ==> r.1 == 0,
        r.0 == 4 ==> r.1 == 1,
        r.0 == 6 ==> r.1 == 2,
        r.0 == 7 ==> r.1 == 3,
        r.2 == (if r.0 == 5 { nodes as int } else if r.0 == 1 { prefix as int } else { 0 }),
        r.3 == match r.0 {
            1 | 5 => 1int,
            3 => if guard == 0 || width == 0 { 0 } else { 3 },
            8 => 4,
            _ => 2,
        },
))]
fn row_phase(state: u64, loops: bool,
             cells: usize, nodes: usize, prefix: usize, guard: u64, width: usize)
    -> (u64, usize, usize, u64)
{
    let (_, [next, first, end, action]) = generated_emit::omega_row([
        state, loops as u64, cells as u64,
        nodes as u64, prefix as u64, guard, width as u64,
    ]);
    (next, first as usize, end as usize, action)
}

pub struct TraceProgram<'a> {
    pub name: &'a [u8],
    pub witness: &'a [u64],
    pub prefix: usize,
    pub nodes: Vec<TraceStep>,
    pub countdown: Option<Countdown>,
    pub premises: &'a [(Atom, Atom)],
    pub guards: &'a [(Atom, Atom)],
    pub checks: &'a [Check],
    pub post: &'a [(Atom, Atom)],
}

enum ProofInput<'a> {
    Witness,
    Replay(usize, &'a [u64]),
}

#[derive(Debug)]
enum RecordError {
    Label(PairError),
    Row(RowError),
}

#[derive(Debug, PartialEq, Eq)]
pub enum RowError {
    Shape,
    Arity,
    Node(TraceError),
    Bound(BoundError),
    Loop(CountdownError),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= phase <= 7,
    ensures r == match result {
        Ok(true) => Ok(Some(phase)),
        Ok(false) => if phase == 4 { Ok(None) } else { Err(RowError::Shape) },
        Err(e) => Err(e),
    },
))]
fn row_reply(phase: u64, result: Result<bool, RowError>) -> Result<Option<u64>, RowError> {
    let status = match &result {
        Ok(true) => 0,
        Ok(false) => 1,
        Err(_) => 2,
    };
    let [action, next] = generated_emit::omega_row_reply([phase, status]).1;
    match action {
        1 => Ok(Some(next)),
        2 => Ok(None),
        3 => Err(result.unwrap_err()),
        _ => Err(RowError::Shape),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl TraceProgram<'_> {
        pub open spec fn ready(&self) -> bool {
            forall|j:int| 0 <= j < self.nodes.len() ==> (#[trigger] self.nodes@[j]).ready()
        }

        // A completed node adds one word even when its limb conversions
        // were recorded earlier. Peel off one word, not one conversion.
        #[verifier::opaque]
        pub closed spec fn executed(&self, input: &[u64], start: Seq<u64>, initial: Seq<Cell>,
            words: Seq<u64>, cells: Seq<Cell>) -> bool
            decreases words.len(),
        {
            if words.len() == start.len() {
                words == start && cells == initial
            } else {
                &&& start.len() < words.len() <= self.nodes.len()
                &&& exists|before: Seq<Cell>|
                    #[trigger] self.nodes@[words.len()-1].effect(
                        input, words.drop_last(), before, words, cells, Ok(()))
                    && self.executed(input, start, initial, words.drop_last(), before)
            }
        }

        proof fn extend_execution(&self, input: &[u64], start: Seq<u64>, initial: Seq<Cell>,
            prior: Seq<u64>, before: Seq<Cell>, words: Seq<u64>, cells: Seq<Cell>)
            requires
                start.len() <= prior.len() < self.nodes.len(),
                self.executed(input, start, initial, prior, before),
                self.nodes@[prior.len() as int].effect(input, prior, before, words, cells, Ok(())),
            ensures self.executed(input, start, initial, words, cells),
        {
            assert(ext_equal(words.drop_last(),prior));
            reveal(TraceProgram::executed);
        }

        // This specification uses the original tables, independent of the
        // index supplied by the generated step. A guard records its first
        // failure as well as every successful comparison before it.
        spec fn section(&self, input: &[u64], phase: u64, prior: Seq<u64>, before: Seq<Cell>,
                        words: Seq<u64>, cells: Seq<Cell>, active: bool) -> bool {
            if phase == 1 || phase == 5 {
                &&& active
                &&& prior.len() == (if phase == 1 { 0int } else { self.prefix as int })
                &&& words.len() == (if phase == 1 { self.prefix as int } else { self.nodes.len() as int })
                &&& self.executed(input,prior,before,words,cells)
            } else if phase == 3 {
                &&& active && prior == words
                &&& self.countdown.is_some() && input.len() > 0
                &&& self.countdown.unwrap().guard > 0
                &&& counted(self.countdown.unwrap(),input[0],before,cells)
            } else {
                let bounds = match phase {
                    2 => self.premises@,
                    4 => self.guards@,
                    6 => Bounds::Local(self.checks).edges(),
                    _ => self.post@,
                };
                let n = cells.len() - before.len() - (if active { 0int } else { 1 });
                &&& prior == words
                &&& phase == 2 || phase == 4 || phase == 6 || phase == 7
                &&& phase == 7 ==> self.countdown.is_none() && self.nodes.len() == 0 && before.len() == 1
                &&& tested(phase,bounds,input,words,before,cells,n)
                &&& if active { n == bounds.len() } else {
                    &&& phase == 4 && n < bounds.len()
                    &&& recorded_comparison(4,bounds[n],input,words,cells.last(),false)
                }
            }
        }

        // Only a completed, active prefix can have a successor. Without a
        // countdown, the guards follow the premises directly.
        #[verifier::opaque]
        pub closed spec fn history(&self, input: &[u64], phase: u64, words: Seq<u64>,
                              cells: Seq<Cell>, active: bool) -> bool
            decreases phase,
        {
            if phase == 0 {
                active && words.len() == 0 && cells.len() == 0
            } else {
                let prev = if phase == 4 && self.countdown.is_none() { 2u64 } else { (phase-1) as u64 };
                exists|prior:Seq<u64>, before:Seq<Cell>|
                    #[trigger] self.section(input,phase,prior,before,words,cells,active)
                    && self.history(input,prev,prior,before,true)
            }
        }

        proof fn advance(&self, input: &[u64], prev: u64, phase: u64,
                         prior: Seq<u64>, before: Seq<Cell>, words: Seq<u64>, cells: Seq<Cell>, active: bool)
            requires
                1 <= phase <= 7,
                prev == if phase == 4 && self.countdown.is_none() { 2int } else { phase-1 },
                self.history(input,prev,prior,before,true),
                self.section(input,phase,prior,before,words,cells,active),
            ensures self.history(input,phase,words,cells,active),
        {
            reveal(TraceProgram::history);
        }

        pub closed spec fn complete_row(&self, input: &[u64], words: Seq<u64>, cells: Seq<Cell>,
                                        active: bool) -> bool {
            &&& input.len() == self.witness.len()
            &&& if !active {
                self.history(input,4,words,cells,false)
            } else {
                self.history(input,7,words,cells,true)
                || (self.history(input,6,words,cells,true)
                    && (self.countdown.is_some() || self.nodes.len() != 0 || cells.len() != 1))
            }
        }

        // The text writer only needs the cells. Retain their exact input
        // and the existence of one complete execution producing them.
        pub open spec fn row_for(&self, input: Seq<u64>, cells: Seq<Cell>) -> bool {
            exists|xs: &[u64], words: Seq<u64>, active: bool|
                #[trigger] self.complete_row(xs,words,cells,active) && xs@ == input
        }
    }
}

impl TraceProgram<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(), first <= end <= self.nodes.len(), old(temps).len() == first,
        ensures r != Err(RowError::Arity),
            self.executed(witness, old(temps)@, old(cells)@, final(temps)@, final(cells)@),
            r.is_err() ==> final(temps).len() < end && match r {
                Err(RowError::Node(e)) => self.nodes@[final(temps).len() as int].effect(
                    witness, final(temps)@, final(cells)@, final(temps)@, final(cells)@, Err(e)),
                _ => false,
            },
            r.is_ok() ==> final(temps).len() == end,
            first <= final(temps).len() <= end,
            forall|j:int| 0 <= j < first ==> #[trigger] final(temps)@[j] == old(temps)@[j],
            old(cells).len() <= final(cells).len(),
            forall|j:int| 0 <= j < old(cells).len() ==> #[trigger] final(cells)@[j] == old(cells)@[j],
    ))]
    fn visit(&self, first: usize, end: usize, witness: &[u64],
             temps: &mut Vec<u64>, cells: &mut Vec<Cell>) -> Result<(), RowError> {
        let mut i = first;
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.executed(witness,temps@,cells@,temps@,cells@)) by { reveal(TraceProgram::executed); } }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                first <= i, i <= end, end <= self.nodes.len(), temps.len() == i,
                verus_proof_expr!(old(temps).len() == first),
                verus_proof_expr!(self.executed(witness,old(temps)@,old(cells)@,temps@,cells@)),
                verus_proof_expr!(forall|j:int| 0 <= j < first ==> #[trigger] temps@[j] == old(temps)@[j]),
                verus_proof_expr!(old(cells).len() <= cells.len()),
                verus_proof_expr!(forall|j:int| 0 <= j < old(cells).len() ==> #[trigger] cells@[j] == old(cells)@[j]),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((end - i,));
            let Some((index,_,_,next)) = node_step(0,i,end,self.prefix) else { return Ok(()); };
            let plan = &self.nodes[index];
            #[cfg(verus_keep_ghost)]
            let words: Ghost<Seq<u64>> = verus_exec_expr!(Ghost(temps@));
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Cell>> = verus_exec_expr!(Ghost(cells@));
            if let Err(e) = plan.trace(witness, temps, cells) {
                return Err(RowError::Node(e));
            }
            #[cfg(verus_keep_ghost)]
            verus_exec_expr!(proof {
                self.extend_execution(witness,old(temps)@,old(cells)@,words@,prior@,temps@,cells@);
                assert forall|j:int| 0 <= j < prior@.len() implies #[trigger] cells@[j] == prior@[j] by {
                    assert(cells@.take(prior@.len() as int)[j] == cells@[j]);
                }
            });
            i = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures match source {
            ProofInput::Witness => {
                &&& !(r is Err && r.unwrap_err() is Label)
                &&& match r { Err(RecordError::Row(e)) => e != RowError::Arity, _ => true }
                &&& final(name)@ == self.name@
                &&& r.is_ok() ==> self.prefix <= self.nodes.len()
                    && self.row_for(self.witness@,final(cells)@)
            },
            ProofInput::Replay(index,row) => {
                &&& !(r is Err && r.unwrap_err() is Label) ==>
                    replay_label(t@,index as int,final(name)@)
                &&& old(cells).len() > 0 ==> final(cells)@ == old(cells)@
                &&& old(cells).len() == 0 && r.is_ok() ==> self.prefix <= self.nodes.len()
                    && self.row_for(row@,final(cells)@)
                &&& !(r is Err && r.unwrap_err() is Label) ==> (
                    (match r { Err(RecordError::Row(e)) => e == RowError::Arity, _ => false })
                    == (old(cells).len() == 0 && self.prefix <= self.nodes.len()
                        && row.len() != self.witness.len()))
            },
        },
    ))]
    fn record(&self, t: &ProofTemplates, source: ProofInput<'_>,
              name: &mut Vec<u8>, temps: &mut Vec<u64>, cells: &mut Vec<Cell>)
        -> Result<(), RecordError>
    {
        let (replay,index,row): (bool,usize,&[u64]) = match source {
            ProofInput::Witness => (false,0,&[]),
            ProofInput::Replay(index,row) => (true,index,row),
        };
        let (replay_label,label,action) = proof_row_plan(replay,index,cells.len(),
            self.prefix,self.nodes.len(),[self.witness.len(),row.len()]);
        if replay_label {
            if let Err(e) = replay_name(t,label,name) { return Err(RecordError::Label(e)); }
        } else {
            name.clear();
            name.extend_from_slice(self.name);
        }
        let inputs = [self.witness,row];
        let input = match action {
            0 => return Ok(()),
            1 => return Err(RecordError::Row(RowError::Shape)),
            2 => return Err(RecordError::Row(RowError::Arity)),
            3 | 4 => inputs[(action - 3) as usize],
            _ => unreachable!(),
        };
        temps.clear();
        cells.clear();
        match self.collect(input, temps, cells) {
            Ok(_) => Ok(()),
            Err(e) => Err(RecordError::Row(e)),
        }
    }

    // No previous row supplies a temporary or a comparison.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(), old(temps).len() == 0, old(cells).len() == 0,
            self.prefix <= self.nodes.len(), witness.len() == self.witness.len(),
        ensures r != Err(RowError::Arity),
            r.is_ok() ==> self.complete_row(witness,final(temps)@,final(cells)@,r.unwrap()),
            r.is_ok() ==> self.row_for(witness@,final(cells)@),
            r == Ok(true) ==> final(temps).len() == self.nodes.len(),
            r == Ok(false) ==> {
                &&& final(temps).len() == self.prefix
                &&& final(cells).len() > 0
                &&& exists|k:int| 0 <= k < self.guards.len() &&
                    recorded_comparison(4, #[trigger] self.guards@[k],
                        witness, final(temps)@, final(cells)@.last(), false)
            },
    ))]
    fn collect(&self, witness: &[u64], temps: &mut Vec<u64>, cells: &mut Vec<Cell>)
        -> Result<bool, RowError>
    {
        let n = self.nodes.len();
        let mut state = 0;
        let guard = match self.countdown { Some(c) => c.guard, None => 0 };
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.history(witness,0,temps@,cells@,true)) by { reveal(TraceProgram::history); } }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                n == self.nodes.len(), self.prefix <= n, state <= 7,
                verus_proof_expr!(self.history(witness,state,temps@,cells@,true)),
                witness.len() == self.witness.len(),
                verus_proof_expr!(self.countdown.is_some() ==> guard == self.countdown.unwrap().guard),
                state != 3 || self.countdown.is_some(),
                verus_proof_expr!(temps.len() == if state == 0 { 0int }
                    else if state <= 4 { self.prefix as int } else { n as int }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((8 - state,));
            let (phase, first, end, action) = row_phase(state, self.countdown.is_some(),
                cells.len(), n, self.prefix, guard, witness.len());
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<u64>,Seq<Cell>)> = verus_exec_expr!(Ghost((temps@,cells@)));
            let result = match action {
                0 => Err(RowError::Shape),
                1 => match self.visit(first, end, witness, temps, cells) {
                    Ok(()) => Ok(true),
                    Err(e) => Err(e),
                },
                2 => {
                    let sources = [
                        Bounds::Plain(self.premises),
                        Bounds::Plain(self.guards),
                        Bounds::Local(self.checks),
                        Bounds::Plain(self.post),
                    ];
                    let bounds = sources[first];
                    match record_bounds(phase, bounds, witness, temps, cells) {
                        Ok(pass) => Ok(pass),
                        Err(e) => Err(RowError::Bound(e)),
                    }
                }
                3 => {
                    let c = self.countdown.unwrap();
                    match record_countdown(c, witness[0], cells) {
                        Ok(()) => Ok(true),
                        Err(e) => Err(RowError::Loop(e)),
                    }
                }
                _ => {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(self.complete_row(witness,temps@,cells@,true)); }
                    return Ok(true);
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Ok(pass) = result {
                    self.advance(witness,state,phase,prev@.0,prev@.1,temps@,cells@,pass);
                    if !pass {
                        assert(phase == 4);
                        assert(self.complete_row(witness,temps@,cells@,false));
                        let k = cells.len() - prev@.1.len() - 1;
                        assert(recorded_comparison(4,self.guards@[k],witness,temps@,cells@.last(),false));
                    }
                }
            }
            match row_reply(phase, result)? {
                Some(next) => state = next,
                None => return Ok(false),
            }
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

    pub open spec fn tested(phase: u64, bs: Seq<(Atom,Atom)>, inputs: &[u64], temps: Seq<u64>,
                            before: Seq<Cell>, after: Seq<Cell>, n: int) -> bool {
        &&& 0 <= n <= bs.len()
        &&& before.len() + n <= after.len()
        &&& forall|j: int| 0 <= j < before.len() ==> #[trigger] after[j] == before[j]
        &&& forall|j: int| 0 <= j < n ==>
            recorded_comparison(phase, bs[j], inputs, temps, #[trigger] after[before.len()+j], true)
    }
}

#[derive(Clone, Copy)]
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
        &&& tested(phase, bounds.edges(), inputs, temps@, old(cells)@, final(cells)@, k)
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase == 2 || phase == 4 || phase == 6 || phase == 7,
            i <= count,
            verus_proof_expr!(count == bounds.edges().len()),
            verus_proof_expr!(cells@.len() == old(cells)@.len() + i),
            verus_proof_expr!(tested(phase,bounds.edges(),inputs,temps@,old(cells)@,cells@,i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((count-i,));
        let Some((index,_,_,next)) = node_step(0,i,count,0) else { return Ok(true); };
        let (a,b) = match bounds {
            Bounds::Plain(rows) => rows[index],
            Bounds::Local(rows) => rows[index].0,
        };
        let Some([left,right,_,_]) = concrete_operands([a,b,Atom::Const(0),Atom::Const(0)],2,inputs,temps)
            else { return Err(BoundError::Operand); };
        let row = generated_emit::omega_row_test([phase,left,right]).1;
        let (action, _) = append_conversions(cells, row);
        match action {
            0 => return Err(BoundError::Premise(left, right)),
            2 => return Ok(false),
            3 => return Err(BoundError::Local),
            _ => (),
        }
        i = next;
    }
}

// Independent reading of the count and the ordered (operation, left, right)
// triples after the action and the value slot.
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decoded_conversion(row: Seq<u64>, at: int) -> Cell {
        Cell { op: if row[at] == 0 { Op::Add } else { Op::Sub }, x: row[at+1], y: row[at+2] }
    }

    pub open spec fn conversions(before: Seq<Cell>, row: Seq<u64>, n: int) -> Seq<Cell> {
        if n == 0 { before }
        else if n == 1 { before.push(decoded_conversion(row,1)) }
        else { before.push(decoded_conversion(row,1)).push(decoded_conversion(row,4)) }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row[2] <= 2, row[3] <= 1, row[6] <= 1,
    ensures r == (row[0],row[1]),
        final(cells)@ == conversions(old(cells)@, row@.skip(2), row[2] as int),
))]
fn append_conversions(cells: &mut Vec<Cell>, row: [u64; 9]) -> (u64, u64) {
    let records = proof_result(row);
    append_records(cells, records);
    #[cfg(verus_keep_ghost)]
    proof! {
        if row[2] > 0 {
            assert(decoded_conversion(records@,3) == decoded_conversion(row@.skip(2),1));
        }
        if row[2] == 2 {
            assert(decoded_conversion(records@,7) == decoded_conversion(row@.skip(2),4));
        }
    }
    (records[0], records[1])
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires records[2] <= 1, records[6] <= records[2], records[3] <= 1, records[7] <= 1,
    ensures final(cells)@ == if records[2] == 0 { old(cells)@ }
        else if records[6] == 0 { old(cells)@.push(decoded_conversion(records@,3)) }
        else { old(cells)@.push(decoded_conversion(records@,3)).push(decoded_conversion(records@,7)) },
))]
fn append_records(cells: &mut Vec<Cell>, records: [u64; 10]) {
    let [_, _, first, a, x, y, second, b, u, v] = records;
    let ops = [Op::Add, Op::Sub];
    if first == 1 { cells.push(Cell { op: ops[a as usize], x, y }); }
    if second == 1 { cells.push(Cell { op: ops[b as usize], x: u, y: v }); }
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

    // All outcomes stop just after a guard. A rejected step must not
    // append the subtraction it would have performed.
    pub open spec fn reached_guard(c: Countdown, start: u64, before: Seq<Cell>, cs: Seq<Cell>) -> bool {
        let n = (cs.len() - before.len() - 1) / 2;
        let x = start - n * c.step;
        &&& cs.len() == before.len() + 2*n + 1
        &&& loop_prefix(c,start,before,cs,n)
        &&& n > 0 ==> 0 < c.step <= c.guard
        &&& cs.last().op == Op::Sub && cs.last().x == x && cs.last().y == c.guard
    }

    pub open spec fn counted(c: Countdown, start: u64, before: Seq<Cell>, cs: Seq<Cell>) -> bool {
        let x = cs.last().x;
        &&& reached_guard(c,start,before,cs)
        &&& x <= c.invariant && x < c.guard && x < c.exit
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires c.guard > 0,
    ensures
        start <= c.invariant && 0 < c.step <= c.guard <= c.exit ==> r.is_ok(),
        reached_guard(c,start,old(cells)@,final(cells)@),
        ({
            let x = final(cells)@.last().x;
            match r {
                Ok(()) => counted(c,start,old(cells)@,final(cells)@),
                Err(CountdownError::Step) => c.guard <= x
                    && !(x <= c.invariant && 0 < c.step <= c.guard),
                Err(CountdownError::Exit) => x < c.guard
                    && !(x <= c.invariant && x < c.exit),
            }
        }),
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
        let row = countdown_row(c.guard,x,c.step,c.invariant,c.exit);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Cell>> = verus_exec_expr!(Ghost(cells@));
        let (action, next) = append_conversions(cells, row);
        match action {
            0 => return Err(CountdownError::Exit),
            1 => return Ok(()),
            2 => (),
            _ => return Err(CountdownError::Step),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = (prior@.len() - old(cells)@.len()) / 2;
            assert((n + 1) * c.step == n * c.step + c.step) by(nonlinear_arith);
        }
        x = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= kind <= 2,
    ensures r == if kind == 1 {
        if used + count <= 8388608 { 1int } else { 3 }
    } else {
        if used + count + 3 <= 8388608 { 1int } else { 4 }
    },
))]
pub fn byte_space(kind: u64, used: usize, count: usize) -> u64 {
    generated_emit::omega_byte_space([kind, used as u64, count as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires used <= 4072,
    ensures r.0 == if count < 2 { 0int } else if used + count <= 4072 { 1 }
                   else if replay && count <= 4072 { 5 } else { 2 },
        r.1 == if r.0 == 1 { used + count } else { used as int },
        r.2 == 4072 - used,
        r.0 == 5 ==> replay && used > 0 && 2 <= count <= 4072 && used + count > 4072,
))]
pub fn row_space(replay: bool, used: usize, count: usize) -> (u64, usize, usize) {
    let [action, next, room] = generated_emit::omega_row_space(
        [replay as u64, used as u64, count as u64]).1;
    (action, next as usize, room as usize)
}

#[derive(Clone, Copy)]
struct ProofPart {
    file: u64,
    template: usize,
    first: usize,
    end: usize,
    next: usize,
    decimals: bool,
}

enum ProofRequest {
    Name(usize),
    Terms(usize),
    Line(ProofPart),
    Done,
    Capacity(u64),
}

struct ProofOutput {
    value: [u64;2],
    words: [u64;24],
    numbers: [u128;3],
    carry: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn absolute(n: int) -> int { if n < 0 { -n } else { n } }

    pub open spec fn signed_words(words: [u64;2]) -> i128 {
        ((words[1] as i128) << 64) | words[0] as i128
    }

    pub open spec fn row_value(w: [u64;24], i: int) -> int {
        w[18+2*i] + w[19+2*i] * 18446744073709551616
    }

    pub open spec fn ordered_pair(w: [u64;24], n: i128) -> bool {
        &&& w[0] == 0
        &&& w[2] == 0 && w[3] == 5 && w[4] == 1 && w[5] == 3
        &&& w[6] == 3 && w[7] == 4 && w[8] == 5
        &&& w[9] == 1 && w[10] == (if n < 0 { 3int } else { 6 }) && w[11] == 2 && w[12] == 5
        &&& w[13] == 3 && w[14] == 6 && w[15] == 0 && w[16] == 1 && w[17] == 2
    }
}

// All three numbers in the generated row are little-endian word pairs.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == low + high * 18446744073709551616,
))]
fn row_number(low: u64, high: u64) -> u128 {
    low as u128 + high as u128 * 18446744073709551616u128
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ordered_pair(r.words,signed_words(r.value)),
        r.carry == 0,
        signed_words(r.value) == conversion(c.op,c.x as int,c.y as int,0),
        forall|j:int| 0 <= j < 3 ==> #[trigger] r.numbers[j] == row_value(r.words,j),
        r.numbers[0] == c.x, r.numbers[1] == c.y,
        r.numbers[2] == absolute(signed_words(r.value) as int),
))]
fn row_output(c: Cell) -> ProofOutput {
    let (_, input) = generated_proof_bits::omega_row_input([
        matches!(c.op, Op::Sub) as u64, c.x, c.y,
    ]);
    let words = generated_proof_bits::omega_row_output(input).1;
    let [x,hx,y,hy,z,hz,negative,carry] =
        generated_proof_bits::omega_proof_read(words).1;
    let value = generated_proof_bits::omega_proof_value([z,hz,negative]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        let signed = signed_words(value);
        let lo = value[0];
        let hi = value[1];
        if negative == 1 {
            assert(hz == 0);
            assert(signed == -(z as i128)) by(bit_vector)
                requires signed == ((hi as i128) << 64) | lo as i128,
                    lo == if z == 0 { 0u64 } else { (u64::MAX - (z - 1)) as u64 },
                    hi == if z == 0 { 0u64 } else { u64::MAX };
        } else {
            assert(signed == z as i128 + (if hz == 1 { 18446744073709551616i128 } else { 0 })) by(bit_vector)
                requires signed == ((hi as i128) << 64) | lo as i128,
                    lo == z, hi == hz, hz <= 1;
        }
    }
    let magnitude = row_number(z,hz);
    ProofOutput {
        value,
        numbers: [row_number(x,hx),row_number(y,hy),magnitude],
        carry,
        words,
    }
}

pub type ProofTemplates = [[u64; 129]; 9];

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn proof_at(t: Templates, i: int) -> [u64; 9] {
        [t[0][i], t[1][i], t[2][i], t[3][i], t[4][i], t[5][i], t[6][i], t[7][i], t[8][i]]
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
    let mut t = [[0; 129]; 9];
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 129,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] proof_column(t@,j)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((129-i,));
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Templates> = verus_exec_expr!(Ghost(t@));
        let Some((slot,_,_,next)) = node_step(0,i,129,0) else { return t };
        let col = generated_emit::omega_proof_rows([slot as u64]).1;
        set_column(&mut t,0,slot,&col);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ext_equal(proof_at(t@, i as int),col));
            assert(proof_column(t@,i as int));
            assert forall|j:int| 0 <= j < i implies #[trigger] proof_column(t@,j) by {
                assert(proof_column(prev@,j));
                assert(ext_equal(proof_at(prev@,j),proof_at(t@,j)));
            }
        }
        i = next;
    }
}

#[derive(Debug)]
pub enum PairError {
    Slot,
    Plan,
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

    #[verifier::opaque]
    pub open spec fn theorem_name(t: Templates, slot: int, i: int,
                                 label: Seq<u8>, name: Seq<u8>) -> bool {
        if slot == 1 {
            exists|index: Seq<u8>| {
                &&& #[trigger] digits(index, i)
                &&& row_text(t,slot,seq![label,index],seq![],name)
            }
        } else {
            row_text(t,slot,seq![label],seq![],name)
        }
    }
}

const PROLOGUE: u64 = 0;
const EPILOGUE: u64 = 1;
const REPLAY_LABEL: u64 = 2;

// Return the raw MM0 prefix and render the selected proof or name frame.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires form <= 5, form >= 2 ==> old(out)@ == seq![],
    ensures preserves(old(out)@,final(out)@),
        r.is_err() ==> r.unwrap_err() is Layout,
        r.is_ok() ==> match form {
            0 => r.unwrap()@ == text@ &&
                row_text(t@,7,seq![text@,tactic@],old(out)@,final(out)@),
            1 => r.unwrap()@ == seq![] && row_text(t@,8,seq![],old(out)@,final(out)@),
            2 => r.unwrap()@ == seq![] && replay_label(t@,index as int,final(out)@),
            _ => r.unwrap()@ == seq![] && theorem_name(t@,form - 3,index as int,text@,final(out)@),
        },
))]
fn proof_frame<'a>(out: &mut Vec<u8>, t: &ProofTemplates, form: u64,
                   text: &'a [u8], tactic: &[u8], index: usize)
    -> Result<&'a [u8], PairError>
{
    let frame = generated_emit::omega_proof_frame([form]).1;
    let (decimal_bytes, at) = if frame[5] == 1 {
        decimal(index as u128, false)
    } else {
        ([0u8;40],40)
    };
    let suffix = &decimal_bytes[at..];
    let sources = [text,tactic,suffix,&[]];
    let fields = Fields::Parts(&sources,&frame[3..frame[2] as usize]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(fields.values(), match form {
            0 => seq![text@,tactic@], 1 => seq![], 2 => seq![suffix@],
            4 => seq![text@,suffix@], _ => seq![text@],
        }));
    }
    proof_line(out, t, frame[1] as usize, fields)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(theorem_name);
        if form == 2 || form == 4 { assert(digits(suffix@, index as int)); }
        if form == 2 { assert(replay_label(t@, index as int, out@)); }
        if form >= 3 { assert(theorem_name(t@,form - 3,index as int,text@,out@)); }
    }
    let raw: [&[u8]; 4] = [text,&[],&[],&[]];
    Ok(raw[frame[0] as usize])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 9, fields.valid(),
    ensures preserves(old(out)@,final(out)@),
        r.is_err() ==> r.unwrap_err() is Layout,
        r.is_ok() ==> row_text(t@, row as int, fields.values(),
                                    old(out)@, final(out)@),
))]
fn proof_line(out: &mut Vec<u8>, t: &ProofTemplates, row: usize, fields: Fields<'_>)
    -> Result<(), PairError>
{
    #[cfg(verus_keep_ghost)]
    proof! { reveal(row_text); }
    match render_row(out, &t[row], fields) {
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
        let k = conversion(c.op,c.x as int,c.y as int,0);
        exists|x: Seq<u8>, y: Seq<u8>, z: Seq<u8>| {
            &&& #[trigger] digits(x,c.x as int)
            &&& #[trigger] digits(y,c.y as int)
            &&& #[trigger] digits(z,absolute(k))
            &&& row_text(t,if k < 0 { 3int } else { 6 },seq![name, seq![op], x,y,z], a,b)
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
    requires pos <= 4, ordered_pair(*words,value@),
    ensures r == if pos == 0 { ProofRequest::Name(1) }
        else if pos == 1 { ProofRequest::Terms(2) }
        else if pos == 2 { ProofRequest::Line(ProofPart {
            file: 0, template: 5, first: 6, end: 9, next: 3, decimals: false,
        }) } else if pos == 4 {
            if total <= 8388605 { ProofRequest::Done } else { ProofRequest::Capacity(1) }
        } else if total > 8388608 { ProofRequest::Capacity(0) } else { ProofRequest::Line(ProofPart {
            file: 1, template: if value@ < 0 { 3 } else { 6 },
            first: 13, end: 18, next: 4, decimals: true,
        }) },
))]
fn proof_request(words: &[u64;24], pos: usize, total: usize, #[cfg(verus_keep_ghost)] value: Ghost<i128>)
    -> ProofRequest
{
    let [action,next,file,template,first,end,decimals] = generated_emit::omega_proof_part([
        pos as u64,total as u64,
        words[0],words[1],words[2],words[3],words[4],words[5],words[6],
        words[7],words[8],words[9],words[10],words[11],words[12],words[13],
        words[14],words[15],words[16],words[17],words[18],words[19],words[20],
        words[21],words[22],words[23],
    ]).1;
    match action {
        0 => ProofRequest::Done,
        1 => ProofRequest::Line(ProofPart {
            file, template: template as usize, first: first as usize, end: end as usize,
            next: next as usize, decimals: decimals == 1,
        }),
        2 => ProofRequest::Capacity(file),
        3 => ProofRequest::Name(next as usize),
        _ => ProofRequest::Terms(next as usize),
    }
}

// Return the new length of the destination as the reply to the generated request.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires fields.valid(), part.file <= 1, part.template < 9,
    ensures preserves(old(target)@,final(target)@), preserves(old(proof)@,final(proof)@),
        part.file == 0 ==> final(proof)@ == old(proof)@,
        part.file == 1 ==> final(target)@ == old(target)@,
        r.is_err() ==> r.unwrap_err() is Layout,
        r.is_ok() ==> row_text(t@,part.template as int,fields.values(),
            if part.file == 0 { old(target)@ } else { old(proof)@ },
            if part.file == 0 { final(target)@ } else { final(proof)@ }),
        r.is_ok() ==>
            r.unwrap() == if part.file == 0 { final(target).len() } else { final(proof).len() },
))]
fn write_part(t: &ProofTemplates, part: ProofPart, fields: Fields<'_>,
              target: &mut Vec<u8>, proof: &mut Vec<u8>) -> Result<usize, PairError> {
    let out = if part.file == 0 { target } else { proof };
    proof_line(out,t,part.template,fields)?;
    Ok(out.len())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < _len, 2 <= _len <= 4072,
        form == if i == 0 { 3int } else if i + 1 == _len { 5 } else { 4 },
    ensures preserves(old(target)@,final(target)@), preserves(old(proof)@,final(proof)@),
        r.is_err() ==> (r.unwrap_err() is Layout || r.unwrap_err() is Capacity),
        r.is_ok() ==> paired(t@,c,label@,i as int,_len as int,
            old(target)@,final(target)@,old(proof)@,final(proof)@),
))]
fn write_pair(t: &ProofTemplates, label: &[u8], c: Cell, i: usize, _len: usize, form: u64,
              target: &mut Vec<u8>, proof: &mut Vec<u8>,
              expected: &mut Vec<u8>, actual: &mut Vec<u8>) -> Result<(), PairError> {
    let plan = row_output(c);
    let mut name = Vec::new();
    let n = plan.value;
    let words = &plan.words;
    let [left,right,magnitude] = plan.numbers;
    let mut tag = [0u8];
    let mut pos = 0usize;
    let mut total = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= 4, 3 <= form, form <= 5, plan.carry == 0,
            total == if pos <= 2 { 0 } else if pos == 3 { target.len() } else { proof.len() },
            verus_proof_expr!(ordered_pair(*words,signed_words(n))),
            verus_proof_expr!(signed_words(n) == conversion(c.op,c.x as int,c.y as int,0)),
            verus_proof_expr!(left == c.x && right == c.y && magnitude == absolute(signed_words(n) as int)),
            verus_proof_expr!(pos == 0 ==> name@ == seq![]),
            verus_proof_expr!(pos >= 1 ==> theorem_name(t@,form - 3,i as int,label@,name@)),
            verus_proof_expr!(pos >= 2 ==> {
                &&& ext_equal(tag@,seq![if c.op == Op::Sub { b's' } else { b'a' }])
                &&& expected@ == mm0_term(c.op,left as int,right as int,0,true)
                &&& actual@ == mm0_term(c.op,left as int,right as int,0,false)
            }),
            verus_proof_expr!(preserves(old(target)@,target@) && preserves(old(proof)@,proof@)),
            verus_proof_expr!(pos <= 2 ==> target@ == old(target)@),
            verus_proof_expr!(pos <= 3 ==> proof@ == old(proof)@),
            verus_proof_expr!(pos >= 3 ==>
                row_text(t@,5,seq![name@,expected@,actual@],old(target)@,target@)),
            verus_proof_expr!(pos == 4 ==> target.len() <= 8388608 &&
                mm1_line(t@,c,name@,old(proof)@,proof@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            verus_proof_expr!(preserves(old(target)@,target@) && preserves(old(proof)@,proof@)),
            verus_proof_expr!(target.len() <= 8388608 && proof.len()+3 <= 8388608),
            verus_proof_expr!(row_text(t@,5,seq![name@,expected@,actual@],old(target)@,target@)),
            verus_proof_expr!(mm1_line(t@,c,name@,old(proof)@,proof@)),
            verus_proof_expr!(theorem_name(t@,form - 3,i as int,label@,name@)),
            verus_proof_expr!(expected@ == mm0_term(c.op,c.x as int,c.y as int,0,true)),
            verus_proof_expr!(actual@ == mm0_term(c.op,c.x as int,c.y as int,0,false)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4-pos,));
        let part = match proof_request(words,pos,total,
            #[cfg(verus_keep_ghost)] verus_exec_expr!(Ghost(signed_words(n)))) {
            ProofRequest::Name(next) => {
                proof_frame(&mut name,t,form,label,&[],i)?;
                pos = next;
                continue;
            }
            ProofRequest::Terms(next) => {
                expected.clear();
                actual.clear();
                tag = [match write_terms(c.op,left as u64,right as u64,plan.carry,n,expected,actual) {
                    Ok(tag) => tag,
                    Err(e) => return Err(PairError::Term(e)),
                }];
                pos = next;
                continue;
            }
            ProofRequest::Line(part) => part,
            ProofRequest::Done => break,
            ProofRequest::Capacity(file) => return Err(PairError::Capacity(file,name)),
        };
        let [(x,ix),(y,iy),(z,iz)] = if part.decimals {
            [decimal(left,false),decimal(right,false),decimal(magnitude,false)]
        } else {
            [([0u8;40],40usize);3]
        };
        let sources: [&[u8]; 7] = [&x[ix..],&y[iy..],&z[iz..],&name,expected,actual,&tag];
        let fields = Fields::Parts(&sources,&words[part.first..part.end]);
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(Seq<u8>,Seq<u8>)> = verus_exec_expr!(Ghost((target@,proof@)));
        let written = write_part(t,part,fields,target,proof);
        #[cfg(verus_keep_ghost)]
        proof! {
            still_present(old(target)@,prev@.0,target@);
            still_present(old(proof)@,prev@.1,proof@);
            assert(ext_equal(fields.values(),if pos == 2 { seq![name@,expected@,actual@] }
                else { seq![name@,tag@,sources[0]@,sources[1]@,sources[2]@] }));
        }
        total = written?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if pos == 3 {
                let k = conversion(c.op,c.x as int,c.y as int,0);
                let sign = if c.op == Op::Sub { b's' } else { b'a' };
                let (u,v,w) = (sources[0]@,sources[1]@,sources[2]@);
                assert(k == signed_words(n));
                assert(ext_equal(tag@,seq![sign]));
                assert(digits(u,c.x as int));
                assert(digits(v,c.y as int));
                assert(digits(w,absolute(k)));
                assert(ext_equal(seq![name@,tag@,u,v,w],seq![name@,seq![sign],u,v,w]));
                reveal(mm1_line);
                assert(mm1_line(t@,c,name@,old(proof)@,proof@));
            }
        }
        pos = part.next;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(mm0_line(t@,c,name@,old(target)@,target@));
        assert(theorem_name(t@,form - 3,i as int,label@,name@));
        assert(target.len() <= 8388608 && proof.len()+3 <= 8388608);
        assert(form - 3 == if i == 0 { 0int } else if i+1 == _len { 2 } else { 1 });
        reveal(paired);
        assert(paired(t@,c,label@,i as int,_len as int,old(target)@,target@,old(proof)@,proof@));
    }
    Ok(())
}

// Both files commit the entire conversion sequence, or neither does.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_err() ==> !(r.unwrap_err() is Term),
        r.is_ok() ==> 2 <= cells.len() <= 4072 && pairs(t@,cells@,label@,cells.len() as int,
            old(target)@,final(target)@,old(proof)@,final(proof)@),
        r.is_err() ==> final(target)@ == old(target)@ && final(proof)@ == old(proof)@,
))]
pub fn write_trace(t: &ProofTemplates, label: &[u8], cells: &[Cell],
                   target: &mut Vec<u8>, proof: &mut Vec<u8>) -> Result<(), PairError> {
    let (a,p) = (target.len(),proof.len());
    // At most 64 binary frames plus a nine-byte terminal per conversion.
    let mut expected = Vec::with_capacity(64 * 7 + 9);
    let mut actual = Vec::with_capacity(64 * 14 + 9);
    let mut i = 0;
    let mut reply = None;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(pairs); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(match &reply {
                None => i == 0,
                Some(Ok(())) => i < cells.len() && 2 <= cells.len() <= 4072,
                Some(Err(_)) => i < cells.len() && 2 <= cells.len() <= 4072,
            }),
            verus_proof_expr!(!matches!(&reply,Some(Err(PairError::Term(_))))),
            verus_proof_expr!(a == old(target)@.len() && p == old(proof)@.len()),
            verus_proof_expr!(preserves(old(target)@,target@) && preserves(old(proof)@,proof@)),
            verus_proof_expr!(match &reply {
                None => pairs(t@,cells@,label@,0,old(target)@,target@,old(proof)@,proof@),
                Some(Ok(())) => pairs(t@,cells@,label@,i+1,old(target)@,target@,old(proof)@,proof@),
                Some(Err(_)) => true,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((cells.len()-i,reply.is_none() as u8));
        let response = match &reply {
            None => PairReply::Start,
            Some(Ok(())) => PairReply::Written,
            Some(Err(_)) => PairReply::Failed,
        };
        let (form, source) = match proof_slot(i, cells.len(), response) {
            PairStep::Invalid => {
                #[cfg(verus_keep_ghost)]
                proof! { reveal(pairs); }
                return Err(PairError::Slot);
            }
            PairStep::Done => return Ok(()),
            PairStep::Withdraw => {
                target.truncate(a);
                proof.truncate(p);
                return Err(reply.unwrap().unwrap_err());
            }
            PairStep::Write(form, source) => (form, source),
        };
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(Seq<u8>,Seq<u8>)> = verus_exec_expr!(Ghost((target@,proof@)));
        let r = write_pair(t,label,cells[source],source,cells.len(),form,target,proof,&mut expected,&mut actual);
        #[cfg(verus_keep_ghost)]
        proof! {
            still_present(old(target)@,prev@.0,target@);
            still_present(old(proof)@,prev@.1,proof@);
            if r.is_ok() {
                more_pairs(t@,cells@,label@,source as int,old(target)@,prev@.0,target@,old(proof)@,prev@.1,proof@);
            }
        }
        reply = Some(r);
        i = source;
    }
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
    let mut script = Vec::new();
    let prefix = proof_frame(&mut script, t, PROLOGUE, genesis, tactic, 0)?;
    target.extend_from_slice(prefix);
    Ok(ProofBlock { target, script, used: 0 })
}

impl ProofBlock {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_ok() ==> r.unwrap().0@ == self.target@
            && row_text(t@, 8, seq![], self.script@, r.unwrap().1@),
    ))]
    pub fn finish(self, t: &ProofTemplates) -> Result<(Vec<u8>, Vec<u8>), PairError> {
        let mut target = self.target;
        let mut script = self.script;
        let suffix = proof_frame(&mut script, t, EPILOGUE, &[], &[], 0)?;
        target.extend_from_slice(suffix);
        Ok((target, script))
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
        let (action, next, room) = row_space(replay, self.used, cells.len());
        match action {
            0 => Err(BlockError::Missing),
            1 => match write_trace(t, label, cells, &mut self.target, &mut self.script) {
                Ok(()) => { self.used = next; Ok(true) }
                Err(e) => Err(BlockError::Pair(e)),
            },
            5 => Ok(false),
            _ => Err(BlockError::Capacity(room)),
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
        exists|ds: Seq<u8>| #[trigger] digits(ds,index) && row_text(t,4,seq![ds],seq![],name)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> replay_label(t@, index as int, final(name)@),
))]
fn replay_name(t: &ProofTemplates, index: usize, name: &mut Vec<u8>) -> Result<(), PairError> {
    name.clear();
    proof_frame(name, t, REPLAY_LABEL, &[], &[], index)?;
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
    // Capture the actual replies before the file writer can forward them.
    // The position in the sequence is the ordinal in the input table.
    pub struct UnitReply {
        result: Result<(),UnitError>,
        phases: Seq<Reply>,
    }

    pub closed spec fn units_written(fs: &[Compiled], log: Seq<UnitReply>) -> bool {
        &&& log.len() <= fs.len()
        &&& forall|j:int| 0 <= j < log.len() ==> {
            &&& (#[trigger] log[j]).result.is_ok()
            &&& fs[j].valid()
            &&& fs[j].reported(log[j].phases,Ok(()))
        }
    }

    pub(crate) closed spec fn stopped(fs: &[Compiled], log: Seq<UnitReply>,
        i: usize, error: UnitError) -> bool {
        &&& i < fs.len()
        &&& log.len() == i + 1
        &&& units_written(fs,log.drop_last())
        &&& log.last().result == Err(error)
        &&& fs[i as int].reported(log.last().phases,match error {
            UnitError::Invalid(_,e) => Err(e),
            _ => Ok(()),
        })
    }

    impl Compiled {
        pub open spec fn prepared(&self, p: &TraceProgram) -> bool {
            &&& p.name@ == vstd::utf8::encode_utf8(self.name@)
            &&& p.witness@ == self.witness@ && p.witness.len() == self.inputs
            &&& p.prefix == self.predicate_len
            &&& p.countdown == self.countdown
            &&& p.premises@ == self.requires@ && p.guards@ == self.guard@ && p.post@ == self.post@
            &&& p.checks@ == self.checks@
            &&& p.ready() && p.nodes.len() == self.nodes.len()
            &&& forall|i:int| 0 <= i < self.nodes.len() ==> {
                let row = #[trigger] p.nodes@[i];
                row.plans(self.nodes[i], i < self.predicate_len, repeated_word(self.nodes@, self.predicate_len, i))
            }
        }

        pub open spec fn witnessed(&self, cells: Seq<Cell>) -> bool {
            exists|p: &TraceProgram| #[trigger] self.prepared(p) && p.row_for(self.witness@,cells)
        }
    }

    #[verifier::opaque]
    pub open spec fn definitions(t: Templates, fs: &[Compiled], end: int,
        used: int, genesis: Seq<u8>, tactic: Seq<u8>, target: Seq<u8>, script: Seq<u8>) -> bool
        decreases end
    {
        if end <= 0 {
            end == 0 && used == 0 && target == genesis &&
                row_text(t,7,seq![genesis,tactic],seq![],script)
        } else {
            exists|cs: Seq<Cell>, a: Seq<u8>, b: Seq<u8>| {
                &&& 2 <= cs.len() <= used
                &&& fs[end-1].witnessed(cs)
                &&& #[trigger] pairs(t,cs,vstd::utf8::encode_utf8(fs[end-1].name@),cs.len() as int,a,target,b,script)
                &&& definitions(t,fs,end-1,used-cs.len(),genesis,tactic,a,b)
            }
        }
    }

    #[verifier::opaque]
    pub open spec fn complete_proofs(t: Templates, fs: &[Compiled], genesis: Seq<u8>,
        tactic: Seq<u8>, target: Seq<u8>, script: Seq<u8>) -> bool {
        exists|body: Seq<u8>, used:int| {
            &&& 0 <= used <= 4072
            &&& #[trigger] definitions(t,fs,fs.len() as int,used,genesis,tactic,target,body)
            &&& row_text(t,8,seq![],body,script)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.layout(seq![10u64,0,4,11,0,0,0,0], true),
))]
pub(crate) fn proof_plan() -> VisitPlan<8> {
    file_rows(generated_program::omega_file_plan([3,0]).1)
}

// The row has access to one definition. Only replay supplies a separate input.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(block).used <= 4072, old(log)@.len() == 0,
    ensures f.reported(final(log)@, match r {
        Err(UnitError::Invalid(_,e)) => Err(e),
        _ => Ok(()),
    }), match r {
        Ok(()) => {
            &&& 2 <= final(cells).len()
            &&& f.valid()
            &&& f.witnessed(final(cells)@)
            &&& final(block).used == old(block).used + final(cells).len()
            &&& final(block).used <= 4072
            &&& pairs(t@,final(cells)@,vstd::utf8::encode_utf8(f.name@),final(cells).len() as int,
                old(block).target@,final(block).target@,old(block).script@,final(block).script@)
        },
        Err(UnitError::Pair(_)) => false,
        Err(UnitError::Invalid(j,_)) => i == j,
        Err(UnitError::Row(j,_)) => i == j,
        Err(UnitError::Block(j,_)) => i == j,
    },
))]
fn proof_definition(t: &ProofTemplates, block: &mut ProofBlock, i: usize, f: &Compiled,
    name: &mut Vec<u8>, temps: &mut Vec<u64>, cells: &mut Vec<Cell>,
    #[cfg(verus_keep_ghost)] log: &mut Ghost<Seq<Reply>>,
) -> Result<(),UnitError>
{
    let mut loaded: Option<TraceProgram> = None;
    let mut recorded = false;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(block.used == old(block).used &&
                block.target@ == old(block).target@ && block.script@ == old(block).script@),
            block.used <= 4072,
            !recorded || loaded.is_some(),
            verus_proof_expr!(if loaded.is_some() { f.reported(log@,Ok(())) } else { log@.len() == 0 }),
            verus_proof_expr!(recorded ==> f.valid() && f.witnessed(cells@)),
            verus_proof_expr!(recorded ==> name@ == vstd::utf8::encode_utf8(f.name@)),
            verus_proof_expr!(match &loaded {
                Some(p) => f.prepared(p),
                None => true,
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((loaded.is_none() as u8, (!recorded) as u8,));
        let step = generated_emit::omega_proof_step([loaded.is_some() as u64, recorded as u64]).1[0];
        match step {
            1 => match f.trace(#[cfg(verus_keep_ghost)] log) {
                Ok(p) => loaded = Some(p),
                Err(e) => return Err(UnitError::Invalid(i,e)),
            },
            2 => {
                let program = loaded.as_ref().unwrap();
                match program.record(t, ProofInput::Witness, name, temps, cells) {
                    Ok(_) => {}
                    Err(RecordError::Row(e)) => return Err(UnitError::Row(i,e)),
                    Err(RecordError::Label(e)) => return Err(UnitError::Pair(e)),
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(f.valid());
                    assert(f.witnessed(cells@));
                }
                recorded = true;
            }
            _ => return match block.witness(t, name, cells) {
                Ok(()) => Ok(()),
                Err(e) => Err(UnitError::Block(i,e)),
            },
        }
    }
}

// Action 4 visits each definition in the same order as the Rust writer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(replies)@.len() == 0,
    ensures match r {
        Ok(pair) => units_written(fs,final(replies)@) && final(replies)@.len() == fs.len()
            && valid_functions(fs)
            && complete_proofs(t@,fs,genesis@,tactic@,pair.0@,pair.1@),
        Err(UnitError::Pair(_)) => units_written(fs,final(replies)@)
            && (final(replies)@.len() == 0 || final(replies)@.len() == fs.len()),
        Err(UnitError::Invalid(j,_)) | Err(UnitError::Row(j,_)) | Err(UnitError::Block(j,_)) =>
            stopped(fs,final(replies)@,j,r.unwrap_err()),
    },
))]
pub(crate) fn write_proofs(t: &ProofTemplates, genesis: &[u8], tactic: &[u8],
    fs: &[Compiled],
    #[cfg(verus_keep_ghost)] replies: &mut Ghost<Seq<UnitReply>>,
) -> Result<(Vec<u8>,Vec<u8>),UnitError>
{
    write_proofs_plan(proof_plan(),t,genesis,tactic,fs,#[cfg(verus_keep_ghost)] replies)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(replies)@.len() == 0,
        plan.layout(seq![10u64,0,4,11,0,0,0,0],true),
    ensures match r {
        Ok(pair) => units_written(fs,final(replies)@) && final(replies)@.len() == fs.len()
            && valid_functions(fs)
            && complete_proofs(t@,fs,genesis@,tactic@,pair.0@,pair.1@),
        Err(UnitError::Pair(_)) => units_written(fs,final(replies)@)
            && (final(replies)@.len() == 0 || final(replies)@.len() == fs.len()),
        Err(UnitError::Invalid(j,_)) | Err(UnitError::Row(j,_)) | Err(UnitError::Block(j,_)) =>
            stopped(fs,final(replies)@,j,r.unwrap_err()),
    },
))]
pub(crate) fn write_proofs_plan(plan: VisitPlan<8>, t: &ProofTemplates, genesis: &[u8], tactic: &[u8],
    fs: &[Compiled],
    #[cfg(verus_keep_ghost)] replies: &mut Ghost<Seq<UnitReply>>,
) -> Result<(Vec<u8>,Vec<u8>),UnitError>
{
    let mut open: Option<ProofBlock> = None;
    let mut name = Vec::new();
    let mut cells = Vec::new();
    let mut temps = Vec::new();
    let mut rows = plan.visits(fs.len());
    #[cfg(verus_keep_ghost)]
    proof! { reveal(definitions); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(rows.valid() && rows.file && rows.count == fs.len()
                && rows.plan@ == seq![10u64,0,4,11,0,0,0,0] && rows.pos <= 3),
            verus_proof_expr!(units_written(fs,replies@) &&
                replies@.len() == if rows.pos == 3 { fs.len() as int } else { rows.item as int }),
            verus_proof_expr!(match &open {
                None => rows.pos == 0,
                Some(b) => rows.pos > 0 && b.used <= 4072 &&
                    definitions(t@,fs,if rows.pos == 3 { fs.len() as int } else { rows.item as int },
                        b.used as int,genesis@,tactic@,b.target@,b.script@),
            }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((plan.actions.len() - rows.pos, rows.count - rows.item,));
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Visits> = verus_exec_expr!(Ghost(rows));
        let request = rows.request();
        let event = request.event;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prior@.width(0) == 1);
            assert(prior@.width(1) == 0);
            assert(prior@.width(2) == fs.len());
            assert(prior@.width(3) == 1);
        }
        let (action,i) = event.unwrap();
        if action == 10 {
            let b = match proof_block(t,genesis,tactic) {
                Ok(b) => b,
                Err(e) => return Err(UnitError::Pair(e)),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(definitions);
                assert(definitions(t@,fs,0,b.used as int,genesis@,tactic@,b.target@,b.script@));
            }
            if !rows.accept(request,Some((10,0)),true) { unreachable!(); }
            open = Some(b);
            continue;
        }
        let mut block = open.unwrap();
        if action == 11 {
            #[cfg(verus_keep_ghost)]
            proof! {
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
                        assert forall|k:int| 0 <= k < fs.len() implies #[trigger] fs[k].valid() by {
                            assert(replies@[k].result.is_ok());
                        }
                    }
                    if !rows.accept(request,Some((11,0)),true) { unreachable!(); }
                    let end = rows.request();
                    if end.event.is_some() || !rows.accept(end,None,true) {
                        return Err(UnitError::Pair(PairError::Plan));
                    }
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(rows.pos == plan.actions.len() && rows.item == 0); }
                    Ok(pair)
                }
                Err(e) => Err(UnitError::Pair(e)),
            };
        }
        #[cfg(verus_keep_ghost)]
        let old_block: Ghost<ProofBlock> = verus_exec_expr!(Ghost(block));
        #[cfg(verus_keep_ghost)]
        let mut log = verus_exec_expr!(Ghost(Seq::empty()));
        let reply = proof_definition(t, &mut block, i, &fs[i], &mut name, &mut temps, &mut cells,
            #[cfg(verus_keep_ghost)] &mut log);
        #[cfg(verus_keep_ghost)]
        {
            let prior: Ghost<Seq<UnitReply>> = verus_exec_expr!(Ghost(replies@));
            *replies = verus_exec_expr!(Ghost(prior@.push(UnitReply { result: reply, phases: log@ })));
            proof! {
                assert(prior@.len() == i);
                assert(ext_equal(replies@.drop_last(),prior@));
                if reply.is_ok() { assert(units_written(fs,replies@)); }
                else { assert(stopped(fs,replies@,i,reply.unwrap_err())); }
            }
        }
        reply?;
        if !rows.accept(request,Some((4,i)),true) { unreachable!(); }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(definitions(t@,fs,i as int,old_block@.used as int,genesis@,tactic@,
                old_block@.target@,old_block@.script@));
            reveal(definitions);
            assert(pairs(t@,cells@,vstd::utf8::encode_utf8(fs[i as int].name@),cells.len() as int,
                old_block@.target@,block.target@,old_block@.script@,block.script@));
            assert(definitions(t@,fs,i+1,block.used as int,genesis@,tactic@,
                block.target@,block.script@));
        }
        open = Some(block);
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
    // A carried row must also belong to the input at this absolute label.
    pub open spec fn replay_source(program: &TraceProgram, rows: &[Vec<u64>], start: int,
            first: int, i: int, pending: Seq<Cell>, cs: Seq<Cell>) -> bool {
        &&& 0 <= i-start < rows.len() && program.row_for(rows[i-start]@,cs)
        &&& i == first && pending.len() > 0 ==> cs == pending
    }

    #[verifier::opaque]
    pub open spec fn packed(program: &TraceProgram, rows: &[Vec<u64>], start: int,
                            t: Templates, first: int, end: int, pending: Seq<Cell>,
                            used: int, a: Seq<u8>, b: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool
        decreases end - first
    {
        if end <= first {
            first == end && used == 0 && a == b && p == q
        } else {
            exists|cs: Seq<Cell>, name: Seq<u8>, m: Seq<u8>, s: Seq<u8>| {
                &&& 2 <= cs.len() <= used
                &&& replay_source(program,rows,start,first,end-1,pending,cs)
                &&& replay_label(t,end - 1,name)
                &&& #[trigger] pairs(t,cs,name,cs.len() as int,m,b,s,q)
                &&& packed(program,rows,start,t,first,end - 1,pending,used - cs.len(),a,m,p,s)
            }
        }
    }

    #[verifier::opaque]
    pub open spec fn closed_part(program: &TraceProgram, rows: &[Vec<u64>], start: int,
                                 t: Templates, genesis: Seq<u8>, tactic: Seq<u8>,
                                 first: int, end: int, prior: Seq<Cell>, waiting: int,
                                 target: Seq<u8>, script: Seq<u8>) -> bool {
        exists|open: Seq<u8>, body: Seq<u8>, used: int| {
            &&& 2 <= used <= 4072
            &&& waiting > 0 ==> used + waiting > 4072
            &&& row_text(t,7,seq![genesis,tactic],seq![],open)
            &&& #[trigger] packed(program,rows,start,t,first,end,prior,used,genesis,target,open,body)
            &&& row_text(t,8,seq![],body,script)
        }
    }

    proof fn pack_one(program: &TraceProgram, rows: &[Vec<u64>], start: int,
                      t: Templates, first: int, i: int, pending: Seq<Cell>, used: int,
                      a: Seq<u8>, m: Seq<u8>, b: Seq<u8>, p: Seq<u8>, s: Seq<u8>, q: Seq<u8>,
                      cs: Seq<Cell>, name: Seq<u8>)
        requires first <= i, used >= 0, cs.len() >= 2,
            replay_source(program,rows,start,first,i,pending,cs),
            packed(program,rows,start,t,first,i,pending,used,a,m,p,s), replay_label(t,i,name),
            pairs(t,cs,name,cs.len() as int,m,b,s,q),
        ensures packed(program,rows,start,t,first,i+1,pending,used+cs.len(),a,b,p,q),
    {
        reveal_with_fuel(packed,2);
        assert(exists|x: Seq<Cell>, y: Seq<u8>, u: Seq<u8>, v: Seq<u8>| {
            &&& 2 <= x.len() <= used + cs.len()
            &&& replay_source(program,rows,start,first,i,pending,x)
            &&& replay_label(t,i,y)
            &&& #[trigger] pairs(t,x,y,x.len() as int,u,b,v,q)
            &&& packed(program,rows,start,t,first,i,pending,used+cs.len()-x.len(),a,u,p,v)
        });
    }
}

// The continuation owns the cut and borrows the original program and inputs.
// The host can discard it on failure but cannot substitute a different row.
pub struct ReplayBatch<'a> {
    program: &'a TraceProgram<'a>,
    rows: &'a [Vec<u64>],
    start: usize,
    next: usize,
    pending: Vec<Cell>,
}

impl<'a> ReplayBatch<'a> {
    #[cfg(verus_keep_ghost)]
    verus! {
        pub closed spec fn ready(&self) -> bool {
            &&& self.program.ready()
            &&& self.start + self.rows.len() <= usize::MAX
            &&& self.next < self.rows.len()
            &&& if self.next == 0 { self.pending.len() == 0 } else {
                &&& 2 <= self.pending.len() <= 4072
                &&& self.program.row_for(self.rows[self.next as int]@,self.pending@)
            }
        }

        pub closed spec fn at(&self, program: &TraceProgram, rows: &[Vec<u64>],
                              start: usize, next: usize) -> bool {
            self.program == program && self.rows == rows && self.start == start && self.next == next
        }

        pub closed spec fn delivered(&self, t: Templates, genesis: Seq<u8>, tactic: Seq<u8>,
                first: usize, files: (Vec<u8>,Vec<u8>), rest: Option<Self>) -> bool {
            let end = if rest.is_some() { rest.unwrap().next } else { self.rows.len() as usize };
            let waiting = if rest.is_some() { rest.unwrap().pending.len() as int } else { 0 };
            &&& first == self.start + self.next
            &&& self.next < end <= self.rows.len()
            &&& rest.is_some() == (end < self.rows.len())
            &&& rest.is_some() ==> rest.unwrap().ready()
                && rest.unwrap().at(self.program,self.rows,self.start,end)
            &&& closed_part(self.program,self.rows,self.start as int,t,genesis,tactic,
                first as int,self.start + end,self.pending@,waiting,files.0@,files.1@)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures r.is_ok() ==> self.delivered(t@,genesis@,tactic@,
            r.unwrap().0,r.unwrap().1,r.unwrap().2),
    ))]
    pub fn part(self, t: &ProofTemplates, genesis: &[u8], tactic: &[u8])
        -> Result<(usize,(Vec<u8>,Vec<u8>),Option<Self>), ReplayError>
    {
        let first = replay_cursor(self.start,self.next,self.rows.len(),0).label;
        let mut rest = self;
        let (files,retain) = replay_part(t,genesis,tactic,rest.program,rest.start,rest.rows,
                                         &mut rest.next,&mut rest.pending)?;
        let more = if retain { Some(rest) } else { None };
        Ok((first,files,more))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires program.ready(), rows.len() > 0, start + rows.len() <= usize::MAX,
    ensures r.ready(), r.at(program,rows,start,0),
))]
pub fn replay_batch<'a>(program: &'a TraceProgram<'a>, rows: &'a [Vec<u64>], start: usize)
    -> ReplayBatch<'a>
{
    ReplayBatch { program, rows, start, next: 0, pending: Vec::new() }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires program.ready(), *old(next) < rows.len(), start + rows.len() <= usize::MAX,
        old(pending).len() == 0 || 2 <= old(pending).len() <= 4072,
        old(pending).len() > 0 ==> program.row_for(rows[*old(next) as int]@,old(pending)@),
    ensures r.is_ok() ==> *old(next) < *final(next) <= rows.len(),
        r.is_ok() ==> r.unwrap().1 == (*final(next) < rows.len()),
        r.is_ok() ==> (*final(next) == rows.len()) == (final(pending).len() == 0),
        r.is_ok() && *final(next) < rows.len() ==> 2 <= final(pending).len() <= 4072,
        r.is_ok() && *final(next) < rows.len() ==> program.row_for(rows[*final(next) as int]@,final(pending)@),
        r.is_ok() ==> closed_part(program,rows,start as int,t@,genesis@,tactic@,start + *old(next),start + *final(next),
                         old(pending)@,final(pending).len() as int,r.unwrap().0.0@,r.unwrap().0.1@),
))]
fn replay_part(t: &ProofTemplates, genesis: &[u8], tactic: &[u8], program: &TraceProgram<'_>,
                   start: usize, rows: &[Vec<u64>], next: &mut usize, pending: &mut Vec<Cell>)
    -> Result<((Vec<u8>,Vec<u8>),bool), ReplayError>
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
    let mut cursor = replay_cursor(start,*next,rows.len(),0);
    while cursor.read {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(program.ready()),
            verus_proof_expr!(*old(next) <= *next <= rows.len() && *old(next) < rows.len()),
            verus_proof_expr!(start + rows.len() <= usize::MAX),
            verus_proof_expr!(cursor.label == start + *next),
            verus_proof_expr!(cursor.retain == (*next < rows.len())),
            verus_proof_expr!(cursor.read ==> cursor.retain),
            verus_proof_expr!(if *next == *old(next) {
                block.used == 0 && pending@ == old(pending)@
                    && (pending.len() == 0 || 2 <= pending.len() <= 4072)
                    && (pending.len() > 0 ==> program.row_for(rows[*next as int]@,pending@))
            } else { 2 <= block.used <= 4072 && (!cursor.read || pending.len() == 0) }),
            verus_proof_expr!(!cursor.read && cursor.retain ==> *old(next) < *next < rows.len()
                && program.row_for(rows[*next as int]@,pending@)
                && 2 <= pending.len() <= 4072 && block.used + pending.len() > 4072),
            verus_proof_expr!(!cursor.retain ==> pending.len() == 0),
            verus_proof_expr!(row_text(t@,7,seq![genesis@,tactic@],seq![],opening@)),
            verus_proof_expr!(packed(program,rows,start as int,t@,start + *old(next),start + *next,old(pending)@,
                block.used as int,genesis@,block.target@,opening@,block.script@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((rows.len() - *next, cursor.read as u64));
        match program.record(t, ProofInput::Replay(cursor.label, &rows[*next]), &mut name, &mut temps, pending) {
            Ok(()) => {}
            Err(RecordError::Label(e)) => return Err(ReplayError::Pair(e)),
            Err(RecordError::Row(e)) => return Err(ReplayError::Row(name,e)),
        };
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(usize, Seq<u8>, Seq<u8>)> =
            verus_exec_expr!(Ghost((block.used, block.target@, block.script@)));
        let reply = match block.append(t, &name, pending, true) {
            Err(e) => return Err(ReplayError::Block(name, e)),
            Ok(false) => 2,
            Ok(true) => 1,
        };
        cursor = replay_cursor(start,*next,rows.len(),reply);
        if cursor.clear {
            #[cfg(verus_keep_ghost)]
            proof! {
                pack_one(program,rows,start as int,t@,start + *old(next),start + *next,old(pending)@,prev@.0 as int,
                    genesis@,prev@.1,block.target@,opening@,prev@.2,block.script@,pending@,name@);
            }
            pending.clear();
        }
        *next = cursor.next;
    }
    #[cfg(verus_keep_ghost)]
    let body: Ghost<(usize, Seq<u8>)> = verus_exec_expr!(Ghost((block.used, block.script@)));
    match block.finish(t) {
        Err(e) => Err(ReplayError::Pair(e)),
        Ok(files) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(closed_part);
                assert(packed(program,rows,start as int,t@,start + *old(next),start + *next,old(pending)@,
                    body@.0 as int,genesis@,files.0@,opening@,body@.1));
                assert(closed_part(program,rows,start as int,t@,genesis@,tactic@,start + *old(next),start + *next,
                    old(pending)@,pending.len() as int,files.0@,files.1@));
            }
            Ok((files,cursor.retain))
        }
    }
}

#[derive(Clone, Copy)]
pub enum OrderSource {
    Node(usize, Node),
    Check((Atom, Atom), bool),
    Premise((Atom, Atom)),
    Guard((Atom, Atom)),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Comparison {
    pub query: u64,
    pub low: usize,
    pub high: usize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tag <= 10,
    ensures r.query == match tag { 3 => 1int, 4 => 2, 5 | 8 => 3, 7 => 4, _ => 0 },
        (r.low,r.high) == if 3 <= tag <= 5 { (1usize,0usize) } else { (0usize,1usize) },
))]
fn comparison(tag: u64) -> Comparison {
    let [query,low,high] = generated_word::omega_inspection([tag]).1;
    Comparison { query, low: low as usize, high: high as usize }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if call { 7u64 } else { 8u64 },
))]
fn check_tag(call: bool) -> u64 {
    generated_validation::omega_check_kind([call as u64]).1[0]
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
        OrderSource::Check((a,b), call) => (check_tag(call), 0, a, b),
        OrderSource::Premise((a,b)) => (9, 0, a, b),
        OrderSource::Guard((a,b)) => (10, 0, a, b),
    };
    let (x, y) = (key(a), key(b));
    let [admitted,low,high] = generated_word::omega_order_pair([
        tag, at as u64, prefix as u64, paired as u64, looped as u64,
        x.0, x.1, y.0, y.1, size as u64,
    ]).1;
    if admitted == 0 {
        return None;
    }
    let words = [a,b];
    Some((words[low as usize],words[high as usize]))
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

// Omega updates the strongest literal bounds and decides whether to keep
// looking for evidence. The endpoint order is the original low <= high.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (edge != (Atom::Param(lo),Atom::Param(hi)) && r.1 > r.2),
        r.1 == match edge {
            (Atom::Param(i),Atom::Const(n)) if i == lo && n < top => n,
            _ => top,
        },
        r.2 == match edge {
            (Atom::Const(n),Atom::Param(i)) if i == hi && n > bottom => n,
            _ => bottom,
        },
))]
fn path_evidence(lo: usize, hi: usize, edge: (Atom,Atom), top: u64, bottom: u64) -> (bool,u64,u64) {
    let (a,b) = (key(edge.0),key(edge.1));
    let [search,upper,lower] = generated_interval::omega_path_evidence([
        lo as u64,hi as u64,a.0,a.1,b.0,b.1,top,bottom,
    ]).1;
    (search == 1,upper,lower)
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
    let mut phase = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2, size >= 3, !looped,
            verus_proof_expr!(low == Atom::Param(lo) && high == Atom::Param(hi) && low != high),
            verus_proof_expr!(lo < size && hi < size),
            verus_proof_expr!(phase >= 1 ==> !premises@.contains((low,high))),
            verus_proof_expr!(phase >= 2 ==> !active@.contains((low,high))),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-phase);
        let Some((next_phase,_,_,list)) = range_step(1,phase,premises,active,false) else {
            return true;
        };
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= list.len(),
                verus_proof_expr!(low == Atom::Param(lo) && high == Atom::Param(hi)),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] list[k] != (low,high)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                i == list.len(),
                verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] list[k] != (low,high)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(list.len()-i);
            let Some((index,_,_,next)) = node_step(0,i,list.len(),0) else { break; };
            let (search,upper,lower) = path_evidence(lo,hi,list[index],top,bottom);
            if !search { return false; }
            top = upper;
            bottom = lower;
            i = next;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(!list@.contains((low,high))); }
        phase = next_phase;
    }
}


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
    requires pos < queued, pos < limit, edge <= degree,
    ensures r == if edge < degree { (1u64,pos,(edge+1) as usize) }
        else if pos+1 < queued && pos+1 < limit { (2u64,(pos+1) as usize,0usize) }
        else { (0u64,pos,edge) },
))]
fn path_frontier(pos: usize, edge: usize, queued: usize, degree: usize, limit: usize)
    -> (u64,usize,usize)
{
    let [action,next,cursor] = generated_validation::omega_path_frontier([
        pos as u64,edge as u64,queued as u64,degree as u64,limit as u64,
    ]).1;
    (action,next as usize,cursor as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (parent < pos),))]
fn path_parent(pos: usize, parent: usize) -> bool {
    generated_validation::omega_path_parent([pos as u64,parent as u64]).1[0] == 1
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
    let mut phase = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2, rows.len() == n, verus_proof_expr!(order_indexed(rows@,p@,g@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-phase);
        let Some((next_phase,_,_,list)) = range_step(1,phase,p,g,false) else { return rows; };
        let mut k = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                k <= list.len(), rows.len() == n,
                next_phase == 1 || next_phase == 2,
                verus_proof_expr!(list@ == p@ || list@ == g@),
                verus_proof_expr!(order_indexed(rows@,p@,g@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(list.len()-k);
            let Some((index,_,_,next)) = node_step(0,k,list.len(),0) else { break; };
            let pair = list[index];
            let source = match generated_word::omega_order_source([next_phase as u64]).1[0] {
                9 => OrderSource::Premise(pair),
                10 => OrderSource::Guard(pair),
                _ => unreachable!(),
            };
            if let Some((Atom::Param(x),Atom::Param(y))) = order_pair(source,n,0,true,false) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(list@.contains(pair)); assert(supplied(p@,g@,x,y)); }
                rows[x].out.push(y);
            }
            k = next;
        }
        phase = next_phase;
    }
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
        let more = path_parent(pos,parent);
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
        pos = parent;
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            result.len() <= rev.len(),
            verus_proof_expr!(forall|k:int| 0 <= k < result.len() ==>
                #[trigger] result@[k] == rev@[rev.len()-1-k]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            result.len() == rev.len(),
            verus_proof_expr!(forall|k:int| 0 <= k < result.len() ==>
                #[trigger] result@[k] == rev@[rev.len()-1-k]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(rev.len() - result.len());
        let Some((slot, _)) = operand_step(rev.len(), result.len(), Walk::Path) else { break };
        result.push(rev[slot]);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|k:int| 0 <= k && k+1 < result.len() implies
            premises@.contains((#[trigger] result@[k],result@[k+1]))
            || guards@.contains((result@[k],result@[k+1])) by {
            let j = rev.len()-2-k;
            assert(0 <= j && j+1 < rev.len());
            assert(result@[k] == rev@[j+1]);
            assert(result@[k+1] == rev@[j]);
            assert(premises@.contains((rev@[j+1],rev@[j])) ||
                   guards@.contains((rev@[j+1],rev@[j])));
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
    let mut edge = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at < q.len(), at < size, rows.len() == size,
            verus_proof_expr!(low == Atom::Param(start) && high == Atom::Param(goal)),
            verus_proof_expr!(order_indexed(rows@,premises@,guards@) && order_rooted(q@,size,start,premises@,guards@)),
            verus_proof_expr!(edge <= rows@[q@[at as int].0 as int].out.len()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size-at,verus_proof_expr!(rows@[q@[at as int].0 as int].out.len()-edge)));
        let here = q[at].0;
        let (action,next,cursor) = path_frontier(at,edge,q.len(),rows[here].out.len(),size);
        if action == 0 { return None; }
        if action == 1 {
            let y = rows[here].out[edge];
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
                        assert(q@[at as int] == pending@[at as int]);
                        assert(rows@[here as int].out@ == before@[here as int].out@);
                    }
                }
                2 => return Some(order_retrace(&q,at,goal,size,start,premises,guards)),
                _ => {}
            }
        }
        at = next;
        edge = cursor;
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
    let row = operand_record([seen as u64, 0,0,0,0,0,0,0,0], [here,goal,edge.0,edge.1]);
    generated_word::omega_order_link(row).1[0]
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
#[cfg(verus_keep_ghost)]
verus! {
    spec fn word_rule(op: Op, limb: Option<bool>, a: Interval, b: Interval, carry: u64,
                      ordered: bool, r: Result<Interval,u64>) -> bool {
        let out = r.unwrap();
        &&& (r == Err(3u64)) == (carry > 1)
        &&& (r == Err(1u64)) == (limb.is_none() && op == Op::Add && a.hi + b.hi > u64::MAX)
        &&& (r == Err(2u64)) == (limb.is_none() && op == Op::Sub && !ordered)
        &&& r.is_err() ==> 1 <= r.unwrap_err() <= 3
        &&& r.is_ok() && limb.is_some() ==> {
            let flag = if op == Op::Add { a.hi + b.hi + carry > u64::MAX } else { !ordered };
            out.lo == 0 &&
            out.hi == if limb == Some(true) { flag as int } else if flag { u64::MAX as int }
                else if op == Op::Add { a.hi + b.hi + carry } else { a.hi as int }
        }
        &&& r.is_ok() && limb.is_none() && a.lo <= a.hi && b.lo <= b.hi ==> {
            if op == Op::Add {
                out.lo == a.lo + b.lo && out.hi == a.hi + b.hi
            } else {
                out.lo == if a.lo >= b.hi { a.lo - b.hi } else { 0int } &&
                out.hi == if a.hi >= b.lo { a.hi - b.lo } else { 0int }
            }
        }
        &&& r.is_ok() ==> forall|x:u64,y:u64,c:u64|
            a.lo <= x <= a.hi && b.lo <= y <= b.hi && c <= carry &&
            (op == Op::Sub && ordered ==> x >= y + c) ==>
            out.lo <= #[trigger] word_output(op, limb, x, y, c) <= out.hi
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires plan.sub <= 1, plan.form <= 2, plan.form == 0 ==> args[2].range.hi == 0,
    ensures word_rule(if plan.sub == 1 { Op::Sub } else { Op::Add },
        if plan.form == 0 { None } else { Some(plan.form == 2) },
        args[0].range, args[1].range, args[2].range.hi, ordered, r),
))]
fn arithmetic_bound(plan: &Inspection, args: &[Term;4], ordered: bool)
    -> Result<Interval,u64>
{
    let (a,b,c) = (args[0].range,args[1].range,args[2].range);
    let (_, inputs) = generated_word::omega_arithmetic_inputs([
        plan.sub, plan.form, ordered as u64, a.lo, a.hi, b.lo, b.hi, c.lo, c.hi,
    ]);
    let (_, [error, lo, hi]) = generated_interval::omega_arithmetic_range(inputs);
    if error == 0 { Ok(Interval { lo, hi }) } else { Err(error) }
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
        Some(c) => initial.hi <= c.invariant && initial.hi <= 1024 && 0 < c.step
            && c.step <= c.guard && c.guard <= c.exit,
        None => true,
    },
))]
fn loop_check(countdown: Option<Countdown>, initial: Interval) -> bool {
    let params = match countdown {
        None => [0,0,0,0],
        Some(c) => [c.invariant,c.guard,c.step,c.exit],
    };
    generated_validation::omega_loop_check([countdown.is_some() as u64,
        initial.lo, initial.hi, params[0], params[1], params[2], params[3]]).1[0] == 1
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

enum ZeroEvidence {
    Reject,
    Zero,
    NeedTable,
    Earlier(Atom),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2, tag <= 6,
    ensures r.0 == if phase == 0 {
            if direct { 3int } else if ready { 4 } else { 2 }
        } else if phase == 1 {
            if !same { 3int } else if tag == 3 { 5 } else { 0 }
        } else { same as int },
        r.1 == if phase == 0 { 1int } else { 2 },
))]
fn zero_action(phase: u64, tag: u64, direct: bool, ready: bool, same: bool) -> (u64,u64) {
    let [action,next] = generated_interval::omega_zero_evidence([
        phase,tag,direct as u64,ready as u64,same as u64,
    ]).1;
    (action,next)
}

// A successful zero test supplies a reason about this exact node. A
// descending link carries the original borrow or the table's own entry.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        ZeroEvidence::Reject => true,
        ZeroEvidence::NeedTable => roots.len() == 0,
        ZeroEvidence::Zero => match n {
            Node::Binary(Op::Sub,x,y) => root_of(x,roots@) == root_of(y,roots@),
            _ => false,
        },
        ZeroEvidence::Earlier(source) => source == root_of(a,roots@) || match n {
            Node::Binary(Op::Sub,x,y) => x == y && source == Atom::Const(0),
            Node::Limb { op: Op::Sub,x,y,carry,.. } => x == y && source == carry,
            _ => false,
        },
    },
))]
fn zero_definition(n: Node, a: Atom, roots: &[Atom]) -> ZeroEvidence {
    let (tag,x,y,_,_) = n.ordered();
    let direct = n.zero_source();
    let mut source = direct.unwrap_or(a);
    let mut same = false;
    let mut phase = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2, tag <= 6,
            verus_proof_expr!(tag == 3 ==> n == Node::Binary(Op::Sub,x,y)),
            verus_proof_expr!(direct.is_some() ==> match n {
                Node::Binary(Op::Sub,l,r) => l == r && direct.unwrap() == Atom::Const(0),
                Node::Limb { op: Op::Sub,x,y,carry,.. } => x == y && direct.unwrap() == carry,
                _ => false,
            }),
            verus_proof_expr!(phase == 0 ==> source == direct.unwrap_or(a)),
            verus_proof_expr!(phase == 1 ==> same == (a == source) && source == root_of(a,roots@)),
            verus_proof_expr!(phase == 2 ==> tag == 3 && same == (root_of(x,roots@) == root_of(y,roots@))),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(2-phase);
        let (action,next) = zero_action(phase,tag,direct.is_some(),!roots.is_empty(),same);
        match action {
            0 => return ZeroEvidence::Reject,
            1 => return ZeroEvidence::Zero,
            2 => return ZeroEvidence::NeedTable,
            3 => return ZeroEvidence::Earlier(source),
            4 => {
                source = word_root(a,roots);
                same = same_atom(a,source);
            }
            _ => same = same_atom(word_root(x,roots),word_root(y,roots)),
        }
        phase = next;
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
        match zero_definition(n,a,roots) {
            ZeroEvidence::Reject => return Some(false),
            ZeroEvidence::NeedTable => return None,
            ZeroEvidence::Zero => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (x,y) = match n {
                        Node::Binary(Op::Sub,x,y) => (x,y),
                        _ => { assert(false); (a,a) },
                    };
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
            ZeroEvidence::Earlier(source) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|read:spec_fn(Atom) -> u64| #[trigger] zero_model(nodes@,roots@,read)
                        && read(source) == 0 implies read(a) == 0 by {
                        if source == root_of(a,roots@) {
                            root_value(a,roots@,read);
                        } else {
                            assert(zero_row(nodes@,i,read));
                            match n { Node::Binary(..) => {}, Node::Limb { .. } => {}, _ => {} }
                        }
                    }
                }
                a = source;
            }
        }
        end = i;
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Inspection {
    pub words: [Atom;4],
    pub used: usize,
    pub choice: bool,
    pub sub: u64,
    pub form: u64,
    pub comparison: Comparison,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.used <= 4, r.comparison.query <= 3,
        r.sub <= 1, r.form <= 2, r.form == 0 ==> r.used == 2,
        r == match n {
            Node::Binary(op,x,y) => Inspection {
                words: [x,y,Atom::Param(0),Atom::Param(0)], used: 2, choice: false,
                sub: (op == Op::Sub) as u64, form: 0,
                comparison: if op == Op::Sub { Comparison {query:1,low:1,high:0} }
                    else { Comparison {query:0,low:0,high:1} },
            },
            Node::Limb {op,x,y,carry,high} => Inspection {
                words: [x,y,carry,Atom::Param(0)], used: 3, choice: false, sub: (op == Op::Sub) as u64,
                form: if high { 2u64 } else { 1u64 },
                comparison: if op == Op::Sub { Comparison {query:if high {3} else {2},low:1,high:0} }
                    else { Comparison {query:0,low:0,high:1} },
            },
            Node::Select {left,right,yes,no} => Inspection {
                words: [left,right,yes,no], used: 4, choice: true, sub: 0, form: 2,
                comparison: Comparison {query:0,low:0,high:1},
            },
        },
))]
pub(crate) fn inspect(n: Node) -> Inspection {
    let (tag,x,y,c,d) = n.ordered();
    let [family,sub,_,_,count,form] = generated_ssa::omega_parts([tag]).1;
    Inspection { words: [x,y,c,d], used: count as usize, choice: family == 2, sub, form,
        comparison: comparison(tag) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (Comparison { query: if call { 4u64 } else { 3u64 }, low:0, high:1 }),
))]
pub(crate) fn local_comparison(call: bool) -> Comparison {
    comparison(check_tag(call))
}


#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if state == Some(true) { 1int } else if state.is_none() && !retried { 2 } else { 0 },
))]
fn validation_verdict(state: Option<bool>, retried: bool) -> u64 {
    generated_validation::omega_verdict([
        state.unwrap_or(false) as u64,state.is_none() as u64,retried as u64,
    ]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 3,
    ensures r.0 == if phase == 0 { 1int } else if !ready { 0 } else if phase <= 1 { 1 } else { phase as int },
        r.1 == if phase <= 1 { phase as int } else { 0 },
        r.2 == if phase <= 2 { phase + 1 } else { 3 },
))]
fn check_step(phase: u64, ready: bool) -> (u64,usize,u64) {
    let [action, slot, next] = generated_validation::omega_check_step([phase,ready as u64]).1;
    (action, slot as usize, next)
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
    Some(proof_range(source,interval,false).0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires nodes.len() <= 4096,
    ensures old(roots).len() > 0 ==> final(roots)@ == old(roots)@,
        final(roots).len() > 0 || nodes.len() == 0,
))]
fn validation_roots(nodes: &[Node], roots: &mut Vec<Atom>) {
    if roots.is_empty() { *roots = words(nodes).roots; }
}

#[cfg(verus_keep_ghost)]
verus! {
    // This statement refers to every original edge, even when resolving
    // the first zero comparison allocated the table partway through.
    pub open spec fn accepted_edges(rows: Seq<Edge>, n: int, nodes: Seq<Node>, roots: Seq<Atom>) -> bool {
        forall|j:int, read:spec_fn(Atom) -> u64|
            0 <= j < n && #[trigger] zero_model(nodes,roots,read) ==>
                read(#[trigger] rows[j].0) == read(rows[j].1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nodes.len() <= 4096,
    ensures r.is_some() ==> r.unwrap() < rows.len(),
        accepted_edges(rows@, if r.is_some() { r.unwrap() as int } else { rows.len() as int },
                       nodes@, final(roots)@),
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= rows.len(), nodes.len() <= 4096,
            verus_proof_expr!(accepted_edges(rows@,i as int,nodes@,roots@)),
            verus_proof_expr!(failed ==> forall|j:int| 0 <= j < i ==> #[trigger] rows[j].0 == rows[j].1),
            verus_proof_expr!(failed || old(roots).len() > 0 ==> roots@ == old(roots)@),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(rows.len()-i);
        let Some((index,_,_,next)) = node_step(0,i,rows.len(),0) else { return None; };
        let (a,b) = rows[index];
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(roots@));
        let accepted = match equality(a,b,failed) {
            Ok(None) => true,
            Err(()) => false,
            Ok(Some(source)) => {
                let mut action = validation_verdict(zero_chain(nodes,source,roots),false);
                if action == 2 {
                    validation_roots(nodes,roots);
                    action = validation_verdict(zero_chain(nodes,source,roots),true);
                }
                action == 1
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let count = if accepted { next } else { index };
            assert forall|j:int, read:spec_fn(Atom) -> u64|
                0 <= j < count && #[trigger] zero_model(nodes@,roots@,read)
                implies read(#[trigger] rows@[j].0) == read(rows@[j].1) by {
                if j < i {
                    assert(zero_model(nodes@,before@,read));
                }
            }
        }
        if !accepted { return Some(index); }
        i = next;
    }
}

pub(crate) struct ValidationScope<'a> {
    pub(crate) pre: &'a [Edge],
    pub(crate) active: &'a [Edge],
    pub(crate) prefix: usize,
    pub(crate) paired: bool,
    pub(crate) looped: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn covers_order(small: (Atom,Interval), large: (Atom,Interval), carry: u64) -> bool {
        carry <= 1 && (small.1.hi + carry <= large.1.lo || (carry == 0 && small.0 == large.0))
    }

    pub struct OrderFacts {
        pre: Seq<Edge>,
        active: Seq<Edge>,
        prefix: Seq<Node>,
    }

    impl OrderFacts {
        spec fn connects(self, low: Atom, high: Atom) -> bool {
            exists|path: Seq<Atom>| path.len() >= 2 && path[0] == low && path.last() == high
                && #[trigger] path_steps(path,self.pre,self.active)
        }

        // A high subtraction bit cannot justify itself. Only a low word
        // can reuse a matching borrow bit constrained to zero.
        spec fn supports(self, n: Node, inputs: Seq<Interval>, limits: Seq<Interval>) -> bool {
            let (x,y,c) = match n {
                Node::Binary(_,x,y) => (x,y,0u64),
                Node::Limb { x,y,carry,.. } => (x,y,limit_at(carry,inputs,limits).unwrap().hi),
                _ => (Atom::Const(0),Atom::Const(0),0u64),
            };
            ||| limit_at(y,inputs,limits).unwrap().hi + c <= limit_at(x,inputs,limits).unwrap().lo
            ||| c == 0 && (x == y || self.pre.contains((y,x)) || self.active.contains((y,x)))
            ||| match n {
                Node::Binary(Op::Sub,_,_) => self.connects(y,x),
                Node::Limb {op: Op::Sub,carry,high:false,..} =>
                    exists|j:usize| j < self.prefix.len() &&
                        #[trigger] self.prefix[j as int] == (Node::Limb {op: Op::Sub,x,y,carry,high:true})
                        && (self.pre.contains((Atom::Temp(j),Atom::Const(0)))
                            || self.active.contains((Atom::Temp(j),Atom::Const(0)))),
                _ => false,
            }
        }
    }

    impl ValidationScope<'_> {
        pub closed spec fn facts(&self, prefix: Seq<Node>, success: bool) -> OrderFacts {
            OrderFacts { pre: self.pre@, active: if success { self.active@ } else { Seq::empty() }, prefix }
        }

        spec fn connects(&self, low: Atom, high: Atom) -> bool {
            self.facts(Seq::empty(),true).connects(low,high)
        }

        pub(crate) closed spec fn direct(&self, plan: Comparison, rows: [(Atom,Interval);2], carry: Interval) -> bool {
            let x = rows[plan.low as int];
            let y = rows[plan.high as int];
            covers_order(x,y,carry.hi)
                || (carry.hi == 0 && (self.pre@.contains((x.0,y.0)) || self.active@.contains((x.0,y.0))))
        }

        pub(crate) closed spec fn path(&self, size: usize, source: OrderSource) -> bool {
            &&& !self.looped
            &&& match source {
                OrderSource::Node(i,Node::Binary(Op::Sub,x,y)) => i >= self.prefix
                    && input_atom(x,size) && input_atom(y,size) && self.connects(y,x),
                OrderSource::Check((a,b),call) => call && input_atom(a,size) && input_atom(b,size)
                    && self.connects(a,b),
                _ => true,
            }
        }

        pub(crate) closed spec fn borrow(prefix: Seq<Node>, bounds: Seq<Edge>, source: OrderSource) -> bool {
            match source {
                OrderSource::Node(_,Node::Limb { op:Op::Sub,x,y,carry,high:false }) =>
                    borrow_matches(prefix,bounds,x,y,carry),
                _ => false,
            }
        }

        // A local check can use a path only for a callee's precondition.
        // In particular, an unreadable operand cannot pass even by identity.
        #[verifier::opaque]
        pub closed spec fn justified(&self, check: Check, inputs: Seq<Interval>, limits: Seq<Interval>) -> bool {
            let ((a,b),origin) = check;
            let x = limit_at(a,inputs,limits);
            let y = limit_at(b,inputs,limits);
            &&& x.is_some() && y.is_some()
            &&& x.unwrap().hi <= y.unwrap().lo || a == b
                || self.pre@.contains((a,b)) || self.active@.contains((a,b))
                || (origin == Origin::Call && !self.looped && self.connects(a,b))
        }
    }
}

pub(crate) struct ValidationPass {
    pub(crate) op: u64,
    pub(crate) source: usize,
    pub(crate) span: (usize,usize,usize),
    pub(crate) phase: u64,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= 6, split <= size,
    ensures ({
            let phase = if pos == 6 { 7u64 } else {
                scheduled(post as int,failed as int,split as int,size as int,count as int,checks as int)[pos as int]
            };
            &&& r.phase == phase
            &&& r.op == if phase == 2 { 1u64 } else if phase == 5 { 3 } else { phase }
            &&& r.source == if phase == 2 || phase == 5 { 1usize } else { 0usize }
            &&& r.span == if phase == 5 { (split,size,count) } else { (0usize,split,0usize) }
        }),
))]
pub(crate) fn validation_read(pos: usize, post: usize, failed: usize, split: usize, size: usize,
    count: usize, checks: usize) -> ValidationPass
{
    let [op,source,a,b,c,phase] = generated_validation::omega_validation_read([
        pos as u64,post as u64,failed as u64,split as u64,size as u64,count as u64,checks as u64,
    ]).1;
    ValidationPass { op, source: source as usize, span: (a as usize,b as usize,c as usize), phase }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos < 6, phase <= 6, issue.is_some() ==> phase != 0 && phase != 4,
    ensures r == match issue {
        None => Ok((pos + 1) as usize),
        Some((index,detail)) => Err(match phase {
            1 | 2 => ValidationError::Post,
            3 | 5 => ValidationError::Node(index,detail),
            _ => ValidationError::Check(index),
        }),
    },
))]
pub(crate) fn validation_reply(pos: usize, phase: u64, issue: Option<(usize,u64)>)
    -> Result<usize,ValidationError>
{
    let (index,detail) = issue.unwrap_or((0,0));
    let [action,at,row,code] = generated_validation::omega_validation_reply([
        pos as u64, phase, issue.is_some() as u64, index as u64, detail,
    ]).1;
    match action {
        0 => Ok(at as usize),
        1 => Err(ValidationError::Post),
        2 => Err(ValidationError::Node(row as usize,code)),
        3 => Err(ValidationError::Check(row as usize)),
        _ => unreachable!(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == covers_order(small,large,carry),
))]
fn interval_covers_order(small: (Atom,Interval), large: (Atom,Interval), carry: u64) -> bool {
    let (a,b) = (key(small.0),key(large.0));
    generated_word::omega_covered([a.0,a.1,b.0,b.1,small.1.hi,large.1.lo,carry]).1[0] == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires query <= 4, phase <= 6,
    ensures {
        let fallback = match query { 1 | 4 => 4int, 2 => 5, _ => 0 };
        let next = if query == 0 { 0int } else if found { 1 } else {
            match phase {
                0 => if carry == 0 { 2int } else { fallback },
                2 => 3,
                3 => fallback,
                5 => 6,
                _ => 0,
            }
        };
        &&& r.0 as int == (if next <= 2 { next } else if next == 3 { 2int } else if next == 4 { 3 } else { 4 })
        &&& r.1 == (next == 3 || next == 6) as usize
        &&& r.2 == next && r.2 <= 6 && (r.2 > 1 ==> phase < r.2)
    },
))]
fn order_request(query: u64, phase: u64, found: bool, carry: u64) -> (u64,usize,u64) {
    let [action,table,next] = generated_delivery::omega_evidence([query,phase,found as u64,carry]).1;
    (action,table as usize,next)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires query <= 3, phase <= 2,
    ensures r.0 == if choice { 6int } else if query == 0 { 0 } else if query != 1 { 7 }
        else if phase == 0 {
            if x == y { 1 } else if x is Temp || y is Temp { if ready { 3int } else { 2 } } else { 7 }
        } else if phase == 1 {
            if hit { 1 } else if x is Temp { 4 } else { 7 }
        } else { if hit { 5int } else { 7 } },
        r.1 == if phase == 0 { 1int } else { 2 },
))]
fn range_action(choice: bool, query: u64, phase: u64, ready: bool, hit: bool, x: Atom, y: Atom) -> (u64,u64) {
    let a = key(x);
    let b = key(y);
    let [action,next] = generated_interval::omega_node_range([
        choice as u64,query,phase,ready as u64,hit as u64,a.0,a.1,b.0,b.1,
    ]).1;
    (action,next)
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

    // The original operand lies in its earlier interval. A prior exact
    // addition with a literal also fixes its value relative to the base.
    spec fn fits_input(a: Atom, prior: Seq<Node>, inputs: Seq<Interval>, limits: Seq<Interval>,
                       read: spec_fn(Atom) -> u64) -> bool {
        let range = limit_at(a,inputs,limits);
        let source = match a {
            Atom::Temp(j) if j < prior.len() => Some(prior[j as int]),
            _ => None,
        };
        let (base,add) = term_origin(a,source);
        &&& range.is_some()
        &&& range.unwrap().lo <= read(a) <= range.unwrap().hi
        &&& read(a) == read(base) + add
    }

    // State the choice on the source node, without consulting the slot
    // plan, the projected arguments or the inferred truth of the test.
    spec fn choice_result(node: Node, prior: Seq<Node>, inputs: Seq<Interval>,
                          limits: Seq<Interval>, r: Result<Interval,u64>) -> bool {
        match node {
            Node::Select {left,right,yes,no} => {
                if limit_at(left,inputs,limits).is_none() || limit_at(right,inputs,limits).is_none()
                    || limit_at(yes,inputs,limits).is_none() || limit_at(no,inputs,limits).is_none() {
                    r == Err(4u64)
                } else {
                    &&& r.is_ok()
                    &&& forall|read:spec_fn(Atom) -> u64|
                        #[trigger] fits_input(left,prior,inputs,limits,read)
                        && fits_input(right,prior,inputs,limits,read)
                        && fits_input(yes,prior,inputs,limits,read)
                        && fits_input(no,prior,inputs,limits,read) ==>
                        r.unwrap().lo <= (if read(left) <= read(right) { read(yes) } else { read(no) })
                            <= r.unwrap().hi
                }
            }
            _ => true,
        }
    }

    // Read the node again in the specification. Neither the tag decoder
    // nor the executable argument buffer supplies these operands.
    spec fn original_word(node: Node, inputs: Seq<Interval>, limits: Seq<Interval>,
                          ordered: bool, r: Result<Interval,u64>) -> bool {
        match node {
            Node::Binary(op,x,y) => {
                let a = limit_at(x,inputs,limits);
                let b = limit_at(y,inputs,limits);
                if a.is_none() || b.is_none() { r == Err(4u64) }
                else { word_rule(op,None,a.unwrap(),b.unwrap(),0,ordered,r) }
            },
            Node::Limb {op,x,y,carry,high} => {
                let a = limit_at(x,inputs,limits);
                let b = limit_at(y,inputs,limits);
                let c = limit_at(carry,inputs,limits);
                if a.is_none() || b.is_none() || c.is_none() { r == Err(4u64) }
                else { word_rule(op,Some(high),a.unwrap(),b.unwrap(),c.unwrap().hi,ordered,r) }
            },
            _ => false,
        }
    }

    // Ordinary arithmetic uses the actual ordering decision at its call
    // site. The two earlier exits can only simplify an exact subtraction.
    spec fn node_result(facts: OrderFacts, node: Node, prior: Seq<Node>, inputs: Seq<Interval>,
                        limits: Seq<Interval>, roots: Seq<Atom>, r: Result<Interval,u64>) -> bool {
        ||| node is Select && choice_result(node,prior,inputs,limits,r)
        ||| original_word(node,inputs,limits,false,r)
        ||| facts.supports(node,inputs,limits) && original_word(node,inputs,limits,true,r)
        ||| match node {
            Node::Binary(Op::Sub,x,y) => {
                let source = left_over(prior,node);
                &&& limit_at(x,inputs,limits).is_some() && limit_at(y,inputs,limits).is_some()
                &&& (root_of(x,roots) == root_of(y,roots) && r == Ok(Interval { lo: 0, hi: 0 }))
                    || (source.is_some() && match limit_at(source.unwrap(),inputs,limits) {
                        Some(bound) => r == Ok(bound),
                        None => r == Err(4u64),
                    })
            },
            _ => false,
        }
    }

    pub closed spec fn checked_node_ranges(facts: OrderFacts, nodes: Seq<Node>, start: int,
        inputs: Seq<Interval>, limits: Seq<Interval>, roots: Seq<Atom>) -> bool {
        forall|j:int| start <= j < limits.len() ==>
            node_result(facts,nodes[j],nodes.take(j),inputs,limits.take(j),roots,Ok(#[trigger] limits[j]))
    }
}

// Use the checked source for both the range and any defining node.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires limits.len() == prior.len(), read.0 != 0,
        read.0 == operand_code(atom,inputs.len() as int,limits.len() as int),
        read.1 as int == rust_key(atom).1,
    ensures binds_arg(r,atom,choice,prior@,inputs@,limits@),
))]
fn validation_arg(atom: Atom, read: (u64,u64), choice: bool, inputs: &[Interval],
    limits: &[Interval], prior: &[Node]) -> Term
{
    let (source,slot) = read;
    #[cfg(verus_keep_ghost)]
    proof! { match atom { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} } }
    let bound = read_source(source,slot,Interval { lo: slot, hi: slot },inputs,limits).unwrap();
    let (range,definition) = proof_range(source,bound,choice);
    let origin = if definition { Some(prior[slot as usize]) } else { None };
    term(atom,range,origin)
}

// Resolve the original prefix together. Padding has no source, even for
// a zero-input function. A missing carry is distinct from an unused slot.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires prior.len() == limits.len(), 1 <= plan.used <= 4,
    ensures r.is_some() <==> (forall|j:int| 0 <= j < plan.used ==>
            limit_at(#[trigger] plan.words[j],inputs@,limits@).is_some()),
        r.is_some() ==> forall|j:int| 0 <= j < plan.used ==>
            binds_arg(#[trigger] r.unwrap()[j],plan.words[j],plan.choice,prior@,inputs@,limits@),
        r.is_some() && plan.used == 2 ==> r.unwrap()[2].range.hi == 0,
))]
fn validation_args(plan: &Inspection, inputs: &[Interval], limits: &[Interval], prior: &[Node])
    -> Option<[Term;4]>
{
    let read = |i: usize, req: (u64,u64)| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::requires([
            verus_proof_expr!(i < plan.used <= 4 && prior.len() == limits.len() && req.0 != 0
                && req == operand_request(plan.words[i as int],inputs.len(),limits.len(),false)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|out: Term| [
            verus_proof_expr!(binds_arg(out,plan.words[i as int],plan.choice,prior@,inputs@,limits@)),
        ]);
        #[cfg(verus_keep_ghost)]
        proof! { match plan.words[i as int] { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} } }
        validation_arg(plan.words[i],req,plan.choice,inputs,limits,prior)
    };
    let zero = Term { base: Atom::Const(0), add: 0, range: Interval { lo: 0, hi: 0 } };
    let args = map_operands(plan.words,plan.used,inputs.len(),limits.len(),false,zero,read);
    #[cfg(verus_keep_ghost)]
    proof! {
        match args {
            None => {
                let j = choose|j:int| 0 <= j < plan.used
                    && operand_request(#[trigger] plan.words[j],inputs.len(),limits.len(),false).0 == 0;
                assert(limit_at(plan.words[j],inputs@,limits@).is_none());
            }
            Some(words) => {
                assert forall|j:int| 0 <= j < plan.used implies
                    limit_at(#[trigger] plan.words[j],inputs@,limits@).is_some() by {
                    assert(Some(words[j].range) == limit_at(plan.words[j],inputs@,limits@));
                }
            }
        }
    }
    args
}

impl ValidationScope<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i == limits.len(), i < nodes.len() <= 4096, split <= nodes.len(),
        ensures r.is_err() ==> 1 <= r.unwrap_err() <= 4,
            node_result(self.facts(nodes@.take(split as int),true),nodes[i as int],
                        nodes@.take(i as int),inputs@,limits@,final(roots)@,r),
            old(roots).len() > 0 ==> final(roots)@ == old(roots)@,
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    fn validation_node(&self, nodes: &[Node], i: usize, split: usize, inputs: &[Interval],
        limits: &[Interval], roots: &mut Vec<Atom>) -> Result<Interval,u64>
    {
        let node = nodes[i];
        let (prior,_) = nodes.split_at(i);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(prior@, nodes@.take(i as int))); }
        let plan = inspect(node);
        let Some(args) = validation_args(&plan,inputs,limits,prior) else { return Err(4); };
        let query = plan.comparison.query;
        let (x,y) = (plan.words[0],plan.words[1]);
        let (a,b) = (args[0].range,args[1].range);
        let mut phase = 0u64;
        let mut hit = false;
        let mut source = None;
        let order = loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 2,
                query == plan.comparison.query, query <= 3,
                verus_proof_expr!(x == plan.words[0] && y == plan.words[1] && nodes[i as int] == node),
                verus_proof_expr!(limit_at(x,inputs@,limits@).is_some() && limit_at(y,inputs@,limits@).is_some()),
                verus_proof_expr!(prior@ == nodes@.take(i as int) && i < nodes.len() <= 4096),
                verus_proof_expr!(query == 1 ==> node == Node::Binary(Op::Sub,x,y)),
                verus_proof_expr!(phase == 1 ==> hit == (root_of(x,roots@) == root_of(y,roots@))),
                verus_proof_expr!(phase == 2 ==> source == left_over(prior@,node) && hit == source.is_some()),
                verus_proof_expr!(old(roots).len() > 0 ==> roots@ == old(roots)@),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(2-phase);
            let (action,next) = range_action(plan.choice,query,phase,!roots.is_empty(),hit,x,y);
            match action {
                0 | 7 => break action == 7,
                1 => return Ok(Interval { lo: 0, hi: 0 }),
                2 | 3 => {
                    if action == 2 { validation_roots(nodes,roots); }
                    hit = same_atom(word_root(x,roots),word_root(y,roots));
                }
                4 => {
                    source = remainder(prior,node);
                    hit = source.is_some();
                }
                5 => return match validation_limit(source.unwrap(),inputs,limits) {
                    Some(bound) => Ok(bound), None => Err(4),
                },
                _ => {
                    let bound = select_interval(args);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        if let Node::Select {left,right,yes,no} = node {
                            assert forall|read:spec_fn(Atom) -> u64|
                                #[trigger] fits_input(left,prior@,inputs@,limits@,read)
                                && fits_input(right,prior@,inputs@,limits@,read)
                                && fits_input(yes,prior@,inputs@,limits@,read)
                                && fits_input(no,prior@,inputs@,limits@,read)
                                implies bound.lo <= (if read(left) <= read(right) { read(yes) } else { read(no) })
                                    <= bound.hi by {
                                assert(value(args[0],read) == read(left));
                            }
                        }
                    }
                    return Ok(bound);
                }
            }
            phase = next;
        };
        let ordered = order && self.order_evidence(plan.comparison,[(x,a),(y,b)],args[2].range,
            inputs.len(),OrderSource::Node(i,node),&nodes[..split]);
        let result = arithmetic_bound(&plan,&args,ordered);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ordered ==> self.facts(nodes@.take(split as int),true).supports(node,inputs@,limits@));
            assert(original_word(nodes@[i as int],inputs@,limits@,ordered,result));
        }
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires split <= nodes.len() <= 4096,
            span == if success { (split,nodes.len(),self.active.len()) } else { (0usize,split,0usize) },
            old(limits).len() == if success { split } else { 0usize },
        ensures r.is_none() ==> final(limits).len() == if success { nodes.len() } else { split },
            r.is_some() ==> r.unwrap().0 == final(limits).len()
                && old(limits).len() <= r.unwrap().0 < (if success { nodes.len() } else { split })
                && 1 <= r.unwrap().1 <= 4,
            final(limits)@.take(old(limits).len() as int) == old(limits)@,
            checked_node_ranges(self.facts(nodes@.take(split as int),success),nodes@,
                old(limits).len() as int,inputs@,final(limits)@,final(roots)@),
            r.is_some() ==> node_result(self.facts(nodes@.take(split as int),success),
                nodes[r.unwrap().0 as int],nodes@.take(r.unwrap().0 as int),inputs@,
                final(limits)@,final(roots)@,Err(r.unwrap().1)),
    ))]
    fn validation_nodes(&self, nodes: &[Node], split: usize, #[cfg(verus_keep_ghost)] success: bool,
        span: (usize,usize,usize), inputs: &[Interval],
        limits: &mut Vec<Interval>, roots: &mut Vec<Atom>) -> Option<(usize,u64)>
    {
        let (mut i,end,count) = span;
        let (active,_) = self.active.split_at(count);
        let scope = ValidationScope { active, ..*self };
        #[cfg(verus_keep_ghost)]
        let facts: Ghost<OrderFacts> = verus_exec_expr!(Ghost(self.facts(nodes@.take(split as int),success)));
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(scope.active@,facts@.active)); }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                limits.len() == i, i <= end, end <= nodes.len(), nodes.len() <= 4096,
                split <= nodes.len(), scope.active.len() == count,
                verus_proof_expr!(end == if success { nodes.len() } else { split }),
                verus_proof_expr!(facts@ == self.facts(nodes@.take(split as int),success)),
                verus_proof_expr!(facts@ == scope.facts(nodes@.take(split as int),true)),
                verus_proof_expr!(old(limits).len() <= i),
                verus_proof_expr!(limits@.take(old(limits).len() as int) == old(limits)@),
                verus_proof_expr!(checked_node_ranges(facts@,nodes@,old(limits).len() as int,inputs@,limits@,roots@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(end-i);
            let Some((index,_,_,next)) = node_step(0,i,end,0) else { return None; };
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<Atom>> = verus_exec_expr!(Ghost(roots@));
            let result = scope.validation_node(nodes,index,split,inputs,limits,roots);
            #[cfg(verus_keep_ghost)]
            proof! {
                if before@.len() == 0 {
                    assert forall|j:int| old(limits).len() <= j < i implies
                        node_result(facts@,nodes@[j],nodes@.take(j),inputs@,limits@.take(j),
                                    roots@,Ok(#[trigger] limits@[j])) by {
                        assert(node_result(facts@,nodes@[j],nodes@.take(j),inputs@,limits@.take(j),
                                           before@,Ok(limits@[j])));
                    }
                }
            }
            match result {
                Ok(bound) => {
                    #[cfg(verus_keep_ghost)]
                    let prior: Ghost<Seq<Interval>> = verus_exec_expr!(Ghost(limits@));
                    limits.push(bound);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert forall|j:int| old(limits).len() <= j < limits.len() implies
                            node_result(facts@,nodes@[j],nodes@.take(j),inputs@,limits@.take(j),
                                        roots@,Ok(#[trigger] limits@[j])) by {
                            if j < i { assert(ext_equal(limits@.take(j), prior@.take(j))); }
                            else { assert(ext_equal(limits@.take(j), prior@)); }
                        }
                    }
                }
                Err(code) => return Some((index,code)),
            }
            i = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> self.path(size,source),
    ))]
    fn validation_chain(&self, size: usize, source: OrderSource) -> bool {
        let Some((low,high)) = order_pair(source,size,self.prefix,self.paired,self.looped)
            else { return false; };
        let path = order_path(low,high,size,self.looped,self.pre,self.active);
        #[cfg(verus_keep_ghost)]
        proof! {
            if path.is_some() {
                assert(path_steps(path.unwrap()@,self.pre@,self.active@));
                let facts = self.facts(Seq::empty(),true);
                assert(path_steps(path.unwrap()@,facts.pre,facts.active));
                assert(facts.connects(low,high));
                assert(self.connects(low,high));
            }
        }
        path.is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires plan.low < 2, plan.high < 2, plan.query <= 4,
            plan.query == 2 ==> source matches OrderSource::Node(_,Node::Limb {op:Op::Sub,high:false,..}),
        ensures r ==> plan.query != 0 && (self.direct(plan,rows,carry)
            || ((plan.query == 1 || plan.query == 4) && self.path(size,source))
            || (plan.query == 2 && (Self::borrow(prefix@,self.pre@,source)
                || Self::borrow(prefix@,self.active@,source)))),
            plan.query != 0 && self.direct(plan,rows,carry) ==> r,
            plan.query == 2 ==> r == (self.direct(plan,rows,carry)
                || Self::borrow(prefix@,self.pre@,source) || Self::borrow(prefix@,self.active@,source)),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    pub(crate) fn order_evidence(&self, plan: Comparison, rows: [(Atom,Interval);2], carry: Interval,
        size: usize, source: OrderSource, prefix: &[Node]) -> bool
    {
        let tables = [self.pre,self.active];
        let (x,y) = (rows[plan.low],rows[plan.high]);
        let pair = (x.0,y.0);
        let mut phase = 0;
        let mut found = interval_covers_order(x,y,carry.hi);
        #[cfg(verus_keep_ghost)]
        let local: Ghost<bool> = verus_exec_expr!(Ghost(covers_order(x,y,carry.hi)));
        #[cfg(verus_keep_ghost)]
        let direct: Ghost<bool> = verus_exec_expr!(Ghost(self.direct(plan,rows,carry)));
        #[cfg(verus_keep_ghost)]
        let path: Ghost<bool> = verus_exec_expr!(Ghost(self.path(size,source)));
        #[cfg(verus_keep_ghost)]
        let borrows: Ghost<(bool,bool)> = verus_exec_expr!(Ghost((
            Self::borrow(prefix@,self.pre@,source),Self::borrow(prefix@,self.active@,source))));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 6, phase != 1, plan.query <= 4,
                verus_proof_expr!(plan.query == 2 ==> source matches OrderSource::Node(_,Node::Limb {op:Op::Sub,high:false,..})),
                verus_proof_expr!(tables[0] == self.pre && tables[1] == self.active),
                verus_proof_expr!(phase == 0 ==> found == local@),
                verus_proof_expr!(phase != 0 ==> plan.query != 0 && !local@),
                verus_proof_expr!(phase == 2 ==> carry.hi == 0 && found == self.pre@.contains(pair)),
                verus_proof_expr!(phase == 3 ==> carry.hi == 0 && !self.pre@.contains(pair)
                    && found == self.active@.contains(pair)),
                verus_proof_expr!(phase >= 4 ==> !direct@),
                verus_proof_expr!(phase == 4 ==> (plan.query == 1 || plan.query == 4) && (found ==> path@)),
                verus_proof_expr!(phase == 5 ==> plan.query == 2 && found == borrows@.0),
                verus_proof_expr!(phase == 6 ==> plan.query == 2 && !borrows@.0 && found == borrows@.1),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(6-phase);
            let (action,table,next) = order_request(plan.query,phase,found,carry.hi);
            #[cfg(verus_keep_ghost)]
            proof! {
                reveal(ValidationScope::direct);
                if next >= 4 && phase < 4 { assert(!direct@); }
            }
            match action {
                1 => return true,
                2 => found = has_bound(tables[table],pair),
                3 => found = self.validation_chain(size,source),
                4 => {
                    let OrderSource::Node(_,node) = source else { unreachable!() };
                    let (_,x,y,c,_) = node.ordered();
                    found = cleared_borrow(prefix,tables[table],x,y,c);
                }
                _ => return false,
            }
            phase = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r ==> self.justified(check,inputs@,limits@),
    ))]
    fn check_bound(&self, check: Check, inputs: &[Interval], limits: &[Interval]) -> bool {
        let ((a,b),origin) = check;
        let ends = [a,b];
        let mut bounds = [None,None];
        let mut phase = 0;
        let mut ready = true;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 3,
                verus_proof_expr!(check == ((a,b),origin)),
                verus_proof_expr!(ends[0] == a && ends[1] == b),
                verus_proof_expr!(phase >= 1 ==> bounds[0] == limit_at(a,inputs@,limits@)),
                verus_proof_expr!(phase >= 2 ==> bounds[0].is_some() && bounds[1] == limit_at(b,inputs@,limits@)),
                verus_proof_expr!(phase == 1 ==> ready == bounds[0].is_some()),
                verus_proof_expr!(phase == 2 ==> ready == bounds[1].is_some()),
                verus_proof_expr!(phase == 3 && ready ==> self.justified(check,inputs@,limits@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(3-phase);
            let (action,slot,next) = check_step(phase,ready);
            match action {
                0 => return false,
                1 => {
                    #[cfg(verus_keep_ghost)]
                    let before: Ghost<[Option<Interval>;2]> = verus_exec_expr!(Ghost(bounds));
                    let value = validation_limit(ends[slot],inputs,limits);
                    bounds[slot] = value;
                    ready = value.is_some();
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(phase <= 1 && slot == phase && next == phase + 1);
                        assert(bounds[slot as int] == value);
                        if phase == 0 {
                            assert(ends[slot as int] == a);
                            assert(bounds[0] == limit_at(a,inputs@,limits@));
                        } else {
                            assert(ends[slot as int] == b);
                            assert(bounds[0] == before@[0]);
                            assert(bounds[1] == limit_at(b,inputs@,limits@));
                            assert(bounds[0].is_some());
                        }
                    }
                }
                2 => {
                    let call = matches!(origin,Origin::Call);
                    let (x,y) = (bounds[0].unwrap(),bounds[1].unwrap());
                    ready = self.order_evidence(local_comparison(call),[(a,x),(b,y)],Interval { lo: 0, hi: 0 },
                        inputs.len(),OrderSource::Check((a,b),call),&[]);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(bounds[0] == limit_at(a,inputs@,limits@) && bounds[1] == limit_at(b,inputs@,limits@));
                        assert(ready ==> self.justified(check,inputs@,limits@)) by {
                            reveal(ValidationScope::justified);
                            reveal(ValidationScope::direct);
                            reveal(ValidationScope::path);
                        }
                    }
                }
                _ => return true,
            }
            phase = next;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_some() ==> r.unwrap() < checks.len(),
            forall|j:int| 0 <= j < (if r.is_some() { r.unwrap() as int } else { checks.len() as int })
                ==> self.justified(#[trigger] checks[j],inputs@,limits@),
    ))]
    pub(crate) fn validation_checks(&self, checks: &[Check], inputs: &[Interval],
        limits: &[Interval]) -> Option<usize>
    {
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= checks.len(),
                verus_proof_expr!(forall|j:int| 0 <= j < i ==>
                    self.justified(#[trigger] checks[j],inputs@,limits@)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(checks.len()-i);
            let Some((index,_,_,next)) = node_step(0,i,checks.len(),0) else { return None; };
            if !self.check_bound(checks[index],inputs,limits) { return Some(index); }
            i = next;
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ValidationError {
    Size, Witness, Countdown, Post, Node(usize,u64), Check(usize),
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(log)@.len() == 0,
        ensures self.reported(final(log)@,r),
            r.is_ok() ==> self.nodes.len() <= 4096 && self.witness.len() == self.inputs,
            r == Err(ValidationError::Size) <==> self.nodes.len() > 4096,
            r == Err(ValidationError::Witness) <==> self.nodes.len() <= 4096 && self.witness.len() != self.inputs,
            forall|i:usize| r == Err(ValidationError::Check(i)) ==> i < self.checks.len(),
    ))]
    pub(crate) fn validate(&self, #[cfg(verus_keep_ghost)] log: &mut Ghost<Seq<Reply>>)
        -> Result<(), ValidationError>
    {
        self.validate_count(self.witness.len(), #[cfg(verus_keep_ghost)] log)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(log)@.len() == 0,
        ensures self.reported_count(count,final(log)@,r),
            r.is_ok() ==> self.nodes.len() <= 4096 && count == self.inputs,
            r == Err(ValidationError::Size) <==> self.nodes.len() > 4096,
            r == Err(ValidationError::Witness) <==> self.nodes.len() <= 4096 && count != self.inputs,
            forall|i:usize| r == Err(ValidationError::Check(i)) ==> i < self.checks.len(),
    ))]
    pub(crate) fn validate_count(&self, count: usize, #[cfg(verus_keep_ghost)] log: &mut Ghost<Seq<Reply>>)
        -> Result<(), ValidationError>
    {
        admission(self.nodes.len(), count, self.inputs)?;
        let mut ranges = premise_ranges(self.inputs, &self.requires);
        self.validation_run(&mut ranges,
            #[cfg(verus_keep_ghost)] log)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(log)@.len() == 0,
        ensures self.reported(final(log)@,match r { Ok(_) => Ok(()), Err(e) => Err(e) }),
            r.is_ok() ==> self.prepared(&r.unwrap()),
    ))]
    pub(crate) fn trace(&self, #[cfg(verus_keep_ghost)] log: &mut Ghost<Seq<Reply>>)
        -> Result<TraceProgram<'_>, ValidationError>
    {
        self.validate(#[cfg(verus_keep_ghost)] log)?;
        let nodes = trace_nodes(&self.nodes, self.predicate_len);
        Ok(TraceProgram {
            name: self.name.as_str().as_bytes(),
            witness: &self.witness, prefix: self.predicate_len, nodes, countdown: self.countdown,
            premises: &self.requires, guards: &self.guard, checks: &self.checks, post: &self.post,
        })
    }
}

// Keep each pass's unmodified reply for the proof only. A postcondition
// reports no row to callers, but its first failed row is still recorded.
#[cfg(verus_keep_ghost)]
verus! {
    pub enum Reply {
        Empty,
        Equality(bool,Option<usize>),
        Node(bool,Option<(usize,u64)>),
        Guard,
        Check(Option<usize>),
    }

    impl Reply {
        spec fn tag(self) -> u64 {
            match self {
                Reply::Empty => 0,
                Reply::Equality(failed,_) => if failed { 2 } else { 1 },
                Reply::Node(active,_) => if active { 5 } else { 3 },
                Reply::Guard => 4,
                Reply::Check(_) => 6,
            }
        }

        spec fn result(self) -> Result<(),ValidationError> {
            match self {
                Reply::Equality(_,Some(_)) => Err(ValidationError::Post),
                Reply::Node(_,Some((i,c))) => Err(ValidationError::Node(i,c)),
                Reply::Check(Some(i)) => Err(ValidationError::Check(i)),
                _ => Ok(()),
            }
        }
    }

    pub closed spec fn scheduled(post: int, failed: int, split: int, size: int, guards: int,
                      checks: int) -> Seq<u64> {
        seq![if post > 0 { 1u64 } else { 0 }, if failed > 0 { 2u64 } else { 0 },
             if split > 0 { 3u64 } else { 0 }, if guards > 0 { 4u64 } else { 0 },
             if split < size { 5u64 } else { 0 }, if checks > 0 { 6u64 } else { 0 }]
    }

    pub closed spec fn countdown_ok(c: Option<Countdown>, ranges: Seq<Interval>) -> bool {
        let x = endpoint(Atom::Param(0),ranges);
        let high = if x.lo > x.hi { u64::MAX } else { x.hi };
        match c {
            Some(k) => high <= k.invariant && high <= 1024 && 0 < k.step
                && k.step <= k.guard && k.guard <= k.exit,
            None => true,
        }
    }

    pub closed spec fn completed(log: Seq<Reply>, plan: Seq<u64>, p: int) -> bool {
        &&& log.len() == p
        &&& forall|j:int| 0 <= j < p ==> #[trigger] log[j].tag() == plan[j]
        &&& forall|j:int| 0 <= j < p ==> #[trigger] log[j].result().is_ok()
    }

    // Every completed position matches the independent schedule. Failure
    // ends the prefix at that very reply, including the original payload.
    pub(crate) closed spec fn delivered(log: Seq<Reply>, plan: Seq<u64>, result: Result<(),ValidationError>) -> bool {
        &&& log.len() <= 6
        &&& forall|j:int| 0 <= j < log.len() ==> #[trigger] log[j].tag() == plan[j]
        &&& forall|j:int| 0 <= j < log.len() - 1 ==> #[trigger] log[j].result().is_ok()
        &&& result.is_ok() ==> log.len() == 6
        &&& log.len() > 0 && log.last().result() == result
    }

    impl Compiled {
        pub open spec fn reported(&self, log: Seq<Reply>, result: Result<(),ValidationError>) -> bool {
            self.reported_count(self.witness.len(),log,result)
        }

        pub closed spec fn reported_count(&self, count: usize, log: Seq<Reply>,
            result: Result<(),ValidationError>) -> bool
        {
            let size = self.nodes.len() as int;
            let full = Seq::new(self.inputs as nat, |i:int| Interval { lo:0, hi:u64::MAX });
            let rs = passes(self.requires@,seq![],full,self.inputs as int);
            let active = self.fallback.len() > 0 && self.countdown.is_none()
                && self.predicate_len <= size && self.guard.len() > 0;
            &&& match result {
                Err(ValidationError::Check(i)) => i < self.checks.len(),
                Err(ValidationError::Node(i,code)) => i < size && 1 <= code <= 4,
                _ => true,
            }
            &&& if size > 4096 {
                log.len() == 0 && result == Err(ValidationError::Size)
            } else if count != self.inputs {
                log.len() == 0 && result == Err(ValidationError::Witness)
            } else if !countdown_ok(self.countdown,rs) {
                log.len() == 0 && result == Err(ValidationError::Countdown)
            } else {
                delivered(log,scheduled(self.post.len() as int,self.otherwise.len() as int,
                    if active { self.predicate_len as int } else { size }, size,
                    if active { self.guard.len() as int } else { 0 }, self.checks.len() as int),result)
            }
        }
    }
}

impl Compiled {
    // Inputs hold the bounds from the premises alone. Guard refinement happens
    // after the predicate prefix, even when no ordinary arithmetic follows it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.nodes.len() <= 4096, old(log)@.len() == 0,
        ensures r != Err(ValidationError::Size), r != Err(ValidationError::Witness),
            match r {
                Err(ValidationError::Check(i)) => i < self.checks.len(),
                Err(ValidationError::Node(i,code)) => i < self.nodes.len() && 1 <= code <= 4,
                _ => true,
            },
            ({
                let enabled = self.fallback.len() > 0 && self.countdown.is_none() && self.predicate_len <= self.nodes.len() && self.guard.len() > 0;
                let size = self.nodes.len() as int;
                let split = if enabled { self.predicate_len as int } else { size };
                let count = if enabled { self.guard.len() as int } else { 0 };
                let plan = scheduled(self.post.len() as int,self.otherwise.len() as int,split,size,count,self.checks.len() as int);
                &&& if countdown_ok(self.countdown,old(ranges)@) { delivered(final(log)@,plan,r) }
                    else { final(log)@.len() == 0 && r == Err(ValidationError::Countdown) }
                &&& final(ranges)@ == if enabled && final(log)@.len() >= 4 {
                    passes(self.requires@,self.guard@,old(ranges)@,old(ranges).len() as int)
                } else { old(ranges)@ }
            }),
    ))]
    pub(crate) fn validation_run(&self, ranges: &mut [Interval],
        #[cfg(verus_keep_ghost)] log: &mut Ghost<Seq<Reply>>,
    ) -> Result<(),ValidationError>
    {
        let nodes = self.nodes.as_slice();
        let pre = self.requires.as_slice();
        let guard = self.guard.as_slice();
        let paired = !self.fallback.is_empty();
        let prefix = self.predicate_len;
        let checks = self.checks.as_slice();
        let countdown = self.countdown;
        let tables = [self.post.as_slice(),self.otherwise.as_slice()];
        let initial = proof_range(1,input_range(Atom::Param(0),ranges),false).0;
        if !loop_check(countdown, initial) { return Err(ValidationError::Countdown); }
        let looped = countdown.is_some();
        let (split,count) = input_scope(nodes.len(),prefix,paired,looped,guard.len());
        let (active,_) = guard.split_at(count);
        let scope = ValidationScope { pre,active,prefix,paired,looped };
        #[cfg(verus_keep_ghost)]
        let plan: Ghost<Seq<u64>> = verus_exec_expr!(Ghost(scheduled(self.post.len() as int,
            self.otherwise.len() as int,split as int,nodes.len() as int,count as int,checks.len() as int)));
        let mut roots = Vec::new();
        let mut limits = Vec::with_capacity(nodes.len());
        let mut p = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                p <= 6, split <= nodes.len(), nodes.len() <= 4096,
                verus_proof_expr!(nodes@ == self.nodes@ && pre@ == self.requires@ && guard@ == self.guard@),
                verus_proof_expr!(paired == (self.fallback.len() > 0) && prefix == self.predicate_len),
                verus_proof_expr!(checks@ == self.checks@ && countdown == self.countdown),
                verus_proof_expr!(tables[0]@ == self.post@ && tables[1]@ == self.otherwise@),
                verus_proof_expr!(scope.active == active && active.len() == count),
                verus_proof_expr!(countdown_ok(countdown,old(ranges)@)),
                verus_proof_expr!(count == if paired && countdown.is_none() && prefix <= nodes.len()
                    { guard.len() } else { 0usize }),
                verus_proof_expr!(split == if count > 0 { prefix } else { nodes.len() }),
                verus_proof_expr!(count > 0 ==> active@ == guard@),
                verus_proof_expr!(completed(log@,plan@,p as int)),
                verus_proof_expr!(ranges@ == if count > 0 && p >= 4 {
                    passes(pre@,active@,old(ranges)@,old(ranges).len() as int)
                } else { old(ranges)@ }),
                verus_proof_expr!(limits.len() == if p <= 2 { 0usize } else if p <= 4 { split } else { nodes.len() }),
                verus_proof_expr!(plan@ == scheduled(self.post.len() as int,self.otherwise.len() as int,
                    split as int,nodes.len() as int,count as int,checks.len() as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(6-p);
            let ValidationPass { op, source, span, phase } =
                validation_read(p,self.post.len(),self.otherwise.len(),split,nodes.len(),count,checks.len());
            if op == 7 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(log@[5].result().is_ok()); }
                return Ok(());
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(phase <= 6); }
            let issue = match op {
                1 => {
                    let other = source != 0;
                    let rows = tables[source];
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(rows@ == if phase == 1 { self.post@ } else { self.otherwise@ }); }
                    let reply = validation_equalities(rows,other,nodes,&mut roots);
                    #[cfg(verus_keep_ghost)]
                    { *log = verus_exec_expr!(Ghost(log@.push(Reply::Equality(other,reply)))); }
                    match reply { Some(i) => Some((i,0)), None => None }
                }
                3 => {
                    #[cfg(verus_keep_ghost)]
                    let success = source != 0;
                    let reply = scope.validation_nodes(nodes,split,#[cfg(verus_keep_ghost)] success,
                        span,ranges,&mut limits,&mut roots);
                    #[cfg(verus_keep_ghost)]
                    { *log = verus_exec_expr!(Ghost(log@.push(Reply::Node(success,reply)))); }
                    reply
                }
                4 => {
                    propagate(pre,active,ranges);
                    #[cfg(verus_keep_ghost)]
                    { *log = verus_exec_expr!(Ghost(log@.push(Reply::Guard))); }
                    None
                }
                6 => {
                    let reply = scope.validation_checks(checks,ranges,&limits);
                    #[cfg(verus_keep_ghost)]
                    { *log = verus_exec_expr!(Ghost(log@.push(Reply::Check(reply)))); }
                    match reply { Some(i) => Some((i,0)), None => None }
                }
                _ => {
                    #[cfg(verus_keep_ghost)]
                    { *log = verus_exec_expr!(Ghost(log@.push(Reply::Empty))); }
                    None
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let next = p + 1;
                assert(log@.len() == next);
                assert(log@.last().tag() == phase);
                assert(phase == 6 && issue.is_some() ==> issue.unwrap().0 < checks.len());
                assert forall|j:int| 0 <= j < next implies #[trigger] log@[j].tag() == plan@[j] by {}
                assert forall|j:int| 0 <= j < p implies #[trigger] log@[j].result().is_ok() by {}
            }
            let reply = validation_reply(p,phase,issue);
            #[cfg(verus_keep_ghost)]
            proof! {
                match reply {
                    Ok(next) => {
                        assert(next == p + 1 && log@.last().result().is_ok());
                    }
                    Err(error) => {
                        assert(log@.last().result() == Err(error));
                    }
                }
            }
            p = reply?;
        }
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
    if generated_rewrite::omega_sum_index([op, src, idx, prefix.len() as u64]).1[0] == 0 {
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
    generated_delivery::omega_chain_edge([at as u64, seen as u64]).1[0] == 1
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Compiled {
        pub closed spec fn base_ranges(&self) -> Seq<Interval> {
            passes(self.requires@,seq![],Seq::new(self.inputs as nat, |i:int| Interval { lo:0, hi:u64::MAX }),self.inputs as int)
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

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires kind == 0 && end == 0 || (kind == 1 || kind == 2) && end == self.nodes.len()
            || kind == 3 && end == self.checks.len(),
        ensures final(out)@ == self.proof_prefix(kind,end as int,old(out)@),
    ))]
    fn proof_pass(&self, kind: u64, end: usize, out: &mut Vec<Edge>) {
        let mut ranges: Option<Vec<Interval>> = None;
        let mut i = 0usize;
        loop {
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
            let Some((idx,_,_,next)) = node_step(0,i,end,0) else { return; };
            let item = if kind == 1 {
                let node = self.nodes[idx];
                let (prefix,_) = self.nodes.split_at(idx);
                if let Some(other) = remainder(prefix,node) {
                    if ranges.is_none() {
                        ranges = Some(premise_ranges(self.inputs,&self.requires));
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
        let [first,n,second,m] = generated_delivery::omega_proof_passes([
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
            &&& path_steps(path,self.requires@,if self.fallback.len()>0 && self.countdown.is_none()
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
        order_path(low,high,self.inputs,self.countdown.is_some(),&self.requires,active)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (at+1 >= path.len()),
        r.is_some() ==> r.unwrap().0 == (path@[0],path@[at as int],path@[at+1]) && r.unwrap().1 == at+1,
))]
pub(crate) fn chain_span(path: &[Atom], at: usize) -> Option<((Atom,Atom,Atom),usize)> {
    if generated_control::omega_chain_cursor([at as u64,path.len() as u64]).1[0] == 0 {
        return None;
    }
    let [start,mid,end] = generated_delivery::omega_chain_span([at as u64]).1;
    Some(((path[start as usize],path[mid as usize],path[end as usize]),end as usize))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if debit { [row[0],row[1],row[3],row[4],row[5],0] } else { row },
))]
fn chain_pins(row: ProofPins, debit: bool) -> ProofPins {
    let [a,b,c,x,y,z] = row;
    let [p,q,r,s,t,u] = generated_control::omega_chain_pins([
        debit as u64,a as u64,b as u64,c as u64,x as u64,y as u64,z as u64,
    ]).1;
    [p as u16,q as u16,r as u16,s as u16,t as u16,u as u16]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.borrow == [row[0],row[1],row[2]], r.inputs == [row[3],row[4],row[5]],
))]
pub(crate) fn order_bit(row: ProofPins) -> OrderBit {
    let [ab,bc,ac,x,y,z] = chain_pins(row,false);
    OrderBit { borrow: [ab,bc,ac], inputs: [x,y,z] }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == [row[0],row[1],row[3],row[4],row[5]],
))]
pub(crate) fn debit_bit(row: ProofPins) -> [u16;5] {
    let [carry,borrow,a,b,incoming,_] = chain_pins(row,true);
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
    let (x,y) = (key(sum),key(paid));
    let (_, inputs) = generated_word::omega_debit_inputs([x.0,x.1,y.0,y.1,a.lo,a.hi,b.lo,b.hi]);
    if generated_interval::omega_debit(inputs).1[0] == 1 { Some(paid) } else { None }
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
        let (_, [slot,offset]) = generated_word::omega_offset_source([tag,x.0,x.1,y.0,y.1]);
        ([atom,a,b][slot as usize],offset)
    } else { (atom, 0) };
    Term { base, add, range }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn lower_endpoint(lo: int, same: bool, bound: int) -> int {
        if !same || bound <= lo { lo } else if bound > u64::MAX { u64::MAX as int } else { bound }
    }

    spec fn upper_endpoint(hi: int, same: bool, bound: int) -> int {
        if !same || hi <= bound { hi } else if bound < 0 { 0 } else { bound }
    }

    // The specification reads the original four SSA operands. In particular
    // neither a matching payload nor a matching offset identifies a base.
    pub closed spec fn choice_limits(args: [Term;4], r: Interval) -> bool {
        let (a,b,y,n) = (args[0],args[1],args[2],args[3]);
        let yl = lower_endpoint(y.range.lo as int, y.base == b.base, a.range.lo + y.add - b.add);
        let yh = upper_endpoint(y.range.hi as int, y.base == a.base, b.range.hi + y.add - a.add);
        let nl = lower_endpoint(n.range.lo as int, n.base == a.base, b.range.lo + n.add - a.add + 1);
        let nh = upper_endpoint(n.range.hi as int, n.base == b.base, a.range.hi + n.add - b.add - 1);
        if a.base == b.base {
            if a.add <= b.add { r.lo == yl && r.hi == yh }
            else { r.lo == nl && r.hi == nh }
        } else if a.range.hi <= b.range.lo { r.lo == yl && r.hi == yh }
        else if a.range.lo > b.range.hi { r.lo == nl && r.hi == nh }
        else { r.lo == (if yl <= nl { yl } else { nl }) && r.hi == (if yh <= nh { nh } else { yh }) }
    }

    pub open spec fn value(t: Term, read: spec_fn(Atom) -> u64) -> int {
        read(t.base) + t.add
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures choice_limits(args,r), {
        let (left,right,yes,no) = (args[0],args[1],args[2],args[3]);
        forall|read: spec_fn(Atom) -> u64|
            left.range.lo <= #[trigger] value(left, read) <= left.range.hi &&
            right.range.lo <= value(right, read) <= right.range.hi &&
            yes.range.lo <= value(yes, read) <= yes.range.hi &&
            no.range.lo <= value(no, read) <= no.range.hi ==>
            r.lo <= (if value(left, read) <= value(right, read) {
                value(yes, read)
            } else { value(no, read) }) <= r.hi
    },
))]
pub fn select_interval(args: [Term;4]) -> Interval {
    let [a,b,y,n] = args;
    let words = operand_record([
        a.add, a.range.lo, a.range.hi, b.add, b.range.lo, b.range.hi,
        y.add, y.range.lo, y.range.hi, n.add, n.range.lo, n.range.hi,
        0,0,0,0,0,0,0,0,
    ], [a.base,b.base,y.base,n.base]);
    let (_, inputs) = generated_word::omega_choice_inputs(words);
    let (_, inclusive) = generated_interval::omega_choice_true(inputs);
    let (_, [lo,hi]) = generated_interval::omega_choice_range(inclusive);
    Interval { lo, hi }
}

pub enum BitStep {
    More { frame: TermFrame, digit: u64, child: (u64, u64, u64, [u64;2]) },
    End { tag: u8, tail: [u8; 9], len: usize },
}

/// Each live step preserves the signed remainder after removing its low bit.
/// A terminal supplies the same unpadded suffix to both expressions.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires c <= 1,
    ensures { let n = signed_words(value); match r {
        Err(TermError::Digit) => (x > 0 || y > 0) && n % 2 != conversion(op,x as int,y as int,c as int) % 2,
        Err(TermError::Terminal) => x == 0 && y == 0 && n != conversion(op,0,0,c as int),
        Ok(BitStep::End { tag, tail, len }) => {
            n == conversion(op,0,0,c as int) && x == 0 && y == 0 &&
            tag == (if op == Op::Sub { 115int } else { 97int }) && len <= 9 &&
            (tail, len) == terminal(op,c)
        },
        Ok(BitStep::More { frame, digit, child }) => {
            let (a,b,next,rest) = child;
            let (bits,cell,cut,split) = frame;
            let name = [if op == Op::Sub { b's' } else { b'a' },
                (48 + x%2) as u8, (48 + y%2) as u8, (48 + c) as u8];
            a == x / 2 && b == y / 2 && n == digit + 2 * signed_words(rest) &&
            (x > 0 || y > 0) && next <= 1 && digit <= 1 &&
            bits == [b'(',b' ',b'b',(48 + digit) as u8,b' ',b' ',b')'] &&
            cell == (if next == 0 {
                [b'(',b' ',name[0],name[1],name[2],name[3],b' ',b' ',b'd',b'e',b'a',b'd',b' ',b')']
            } else {
                [b'(',b' ',name[0],name[1],name[2],name[3],b' ',b'd',b'e',b'a',b'd',b' ',b' ',b')']
            }) && cut == 5 && split == (if next == 0 { 7int } else { 12 })
            && (if op == Op::Sub {
                (next == 1) == (x % 2 < y % 2 + c)
                && x - y - c == digit + 2 * (x / 2 - y / 2 - next)
            } else {
                (next == 1) == (x % 2 + y % 2 + c >= 2)
                && x + y + c == digit + 2 * (x / 2 + y / 2 + next)
            })
        },
    } },
))]
pub fn bit_step(op: Op, x: u64, y: u64, c: u64, value: [u64;2]) -> Result<BitStep, TermError> {
    let sub = match op { Op::Sub => 1u64, Op::Add => 0 };
    let (xl,yl) = (x % 2,y % 2);
    let [lo,hi] = value;
    let lo_half = lo >> 1;
    let hi_half = hi >> 1;
    let seen = lo & 1;
    let cross = hi & 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        let n = signed_words(value);
        let half = n >> 1;
        assert((n == -1) == (lo == u64::MAX && hi == u64::MAX) &&
            (n == 0) == (lo == 0 && hi == 0) &&
            (n == 1) == (lo == 1 && hi == 0)) by(bit_vector)
            requires n == ((hi as i128) << 64) | lo as i128;
        assert(lo_half <= 9223372036854775807 && hi_half <= 9223372036854775807 &&
            seen <= 1 && cross <= 1) by(bit_vector)
            requires lo_half == lo >> 1, hi_half == hi >> 1, seen == lo & 1, cross == hi & 1;
        assert(n == ((half + half) as i128 + seen as i128) as i128 &&
            half <= 85070591730234615865843651857942052863i128 &&
            half >= -85070591730234615865843651857942052864i128) by(bit_vector)
            requires half == n >> 1, n == ((hi as i128) << 64) | lo as i128, seen == lo & 1;
    }
    let [action, tag, a, b, next, qlo, qhi, u0,u1,u2,u3,u4,u5,u6,
         v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13, cut, split, digit] =
        generated_proof_bits::omega_bit_check([
            sub, xl, yl, c, seen, cross, lo, hi, x / 2, y / 2, lo_half, hi_half,
        ]).1;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(x == 2 * (x / 2) + xl && y == 2 * (y / 2) + yl);
        assert((x == 0 && y == 0) == (x / 2 == 0 && y / 2 == 0 && xl + yl == 0));
        let sum = if op == Op::Sub { xl + (1-yl) + (1-c) } else { xl+yl+c };
        if action <= 1 {
            assert(digit == sum % 2);
            assert((next == 1) == (if op == Op::Sub { xl < yl+c } else { xl+yl+c >= 2 }));
            let low = conversion(op,xl as int,yl as int,c as int);
            assert(low == digit + (if op == Op::Sub { -2 * next } else { 2 * next }));
        }
        if action == 1 {
            let n = signed_words(value);
            let q = signed_words([qlo,qhi]);
            assert(q == n >> 1) by(bit_vector)
                requires n == ((hi as i128) << 64) | lo as i128,
                    lo_half == lo >> 1, hi_half == hi >> 1, cross == hi & 1,
                    qlo == (lo_half + if cross == 1 { 9223372036854775808u64 } else { 0 }) as u64,
                    qhi == (hi_half + if 9223372036854775808u64 <= hi { 9223372036854775808u64 } else { 0 }) as u64,
                    q == ((qhi as i128) << 64) | qlo as i128;
        }
    }
    match action {
        0 => Err(TermError::Digit),
        1 => Ok(BitStep::More {
            frame: (
                [u0 as u8,u1 as u8,u2 as u8,u3 as u8,u4 as u8,u5 as u8,u6 as u8],
                [v0 as u8,v1 as u8,v2 as u8,v3 as u8,v4 as u8,v5 as u8,v6 as u8,
                 v7 as u8,v8 as u8,v9 as u8,v10 as u8,v11 as u8,v12 as u8,v13 as u8],
                cut as usize, split as usize,
            ),
            digit, child: (a,b,next,[qlo,qhi]),
        }),
        2 => Ok(BitStep::End {
            tag: tag as u8,
            tail: [v0 as u8,v1 as u8,v2 as u8,v3 as u8,v4 as u8,v5 as u8,
                   v6 as u8,v7 as u8,v8 as u8],
            len: split as usize,
        }),
        _ => Err(TermError::Terminal),
    }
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
    pub open spec fn terminal(op: Op, carry: u64) -> ([u8; 9], usize) {
        if carry == 0 {
            ([b'n',b'0',0,0,0,0,0,0,0], 2usize)
        } else if op == Op::Sub {
            ([b'd',b'e',b'f',b'i',b'c',b'i',b't',0,0], 7usize)
        } else {
            ([b'(',b' ',b'b',b'1',b' ',b'n',b'0',b' ',b')'], 9usize)
        }
    }

    proof fn leaf_text(op: Op, carry: u64, tail: [u8; 9], len: usize)
        requires carry <= 1, (tail, len) == terminal(op,carry),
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

#[derive(Debug)]
pub enum TermError { Digit, Terminal }

// Both suffixes belong to the same digit and close together.
pub type TermFrame = ([u8; 7], [u8; 14], usize, usize);

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires frame.2 <= 7, frame.3 <= 14,
    ensures final(expected)@ == old(expected)@ +
            (if closing { frame.0@.skip(frame.2 as int) } else { frame.0@.take(frame.2 as int) }),
        final(actual)@ == old(actual)@ +
            (if closing { frame.1@.skip(frame.3 as int) } else { frame.1@.take(frame.3 as int) }),
))]
fn write_term_frame(frame: TermFrame, closing: bool, expected: &mut Vec<u8>, actual: &mut Vec<u8>) {
    let (bits, cell, cut, split) = frame;
    let [first, end, start, last] = generated_proof_bits::omega_bit_slices([
        closing as u64, cut as u64, split as u64,
    ]).1;
    let number = &bits[first as usize..end as usize];
    let term = &cell[start as usize..last as usize];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(number@,
            if closing { bits@.skip(cut as int) } else { bits@.take(cut as int) }));
        assert(ext_equal(term@,
            if closing { cell@.skip(split as int) } else { cell@.take(split as int) }));
    }
    expected.extend_from_slice(number);
    actual.extend_from_slice(term);
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::opaque]
    pub open spec fn endings(s: Seq<TermFrame>, number: bool) -> Seq<u8>
        decreases s.len(),
    {
        if s.len() == 0 { Seq::empty() } else {
            let f = s.last();
            let tail = if number { f.0@.skip(f.2 as int) } else { f.1@.skip(f.3 as int) };
            tail + endings(s.drop_last(),number)
        }
    }

    pub open spec fn fits_depth(x: u64, d: u64) -> bool {
        if d < 64 { x <= u64::MAX >> d } else { x == 0 }
    }

    proof fn descend(x: u64, d: u64)
        requires d < 64, fits_depth(x,d),
        ensures fits_depth(x/2,(d+1) as u64),
    {
        assert(if d == 63 { x/2 == 0 } else { x/2 <= u64::MAX >> ((d+1) as u64) })
            by(bit_vector) requires d < 64, x <= u64::MAX >> d;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires depth <= 64,
        forall|j:int| 0 <= j < depth ==> stack@[j].2 <= 7 && stack@[j].3 <= 14,
    ensures final(expected)@ == old(expected)@ + endings(stack@.take(depth as int),true),
            final(actual)@ == old(actual)@ + endings(stack@.take(depth as int),false),
))]
fn close_terms(stack: &[TermFrame; 64], depth: usize, expected: &mut Vec<u8>, actual: &mut Vec<u8>) {
    let mut d = depth;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            d <= depth, depth <= 64,
            verus_proof_expr!(forall|j:int| 0 <= j < depth ==> stack@[j].2 <= 7 && stack@[j].3 <= 14),
            verus_proof_expr!(expected@ + endings(stack@.take(d as int),true)
                == old(expected)@ + endings(stack@.take(depth as int),true)),
            verus_proof_expr!(actual@ + endings(stack@.take(d as int),false)
                == old(actual)@ + endings(stack@.take(depth as int),false)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((d,));
        let [more, index] = generated_proof_bits::omega_bit_resume([d as u64]).1;
        #[cfg(verus_keep_ghost)]
        proof! { reveal(endings); }
        if more == 0 { return; }
        let i = index as usize;
        let frame = stack[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let s = stack@.take(d as int);
            assert(s.last() == stack@[i as int]);
            assert(ext_equal(s.drop_last(),stack@.take(i as int)));
        }
        write_term_frame(frame, true, expected, actual);
        d = i;
    }
}

/// Only the caller's private buffers can contain a rejected prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires carry <= 1,
    ensures
        r.is_ok() == (signed_words(n) == conversion(op, x as int, y as int, carry as int)),
        r.is_ok() ==> r == Ok(if op == Op::Sub { b's' } else { b'a' }),
        r.is_ok() ==> final(expected)@ == old(expected)@ + mm0_term(op, x as int, y as int, carry as int, true),
        r.is_ok() ==> final(actual)@ == old(actual)@ + mm0_term(op, x as int, y as int, carry as int, false),
))]
pub fn write_terms(op: Op, x: u64, y: u64, carry: u64, n: [u64;2],
    expected: &mut Vec<u8>, actual: &mut Vec<u8>) -> Result<u8, TermError>
{
    let mut stack: [TermFrame; 64] = [([0;7], [0;14], 0, 0);64];
    let mut d = 0usize;
    let mut state = (x, y, carry, n);
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(endings);
        assert(u64::MAX >> 0u64 == u64::MAX) by(bit_vector);
    }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            d <= 64, state.2 <= 1,
            verus_proof_expr!(fits_depth(state.0,d as u64) && fits_depth(state.1,d as u64)),
            verus_proof_expr!(forall|j:int| 0 <= j < d ==> stack@[j].2 <= 7 && stack@[j].3 <= 14),
            verus_proof_expr!((signed_words(state.3) == conversion(op,state.0 as int,state.1 as int,state.2 as int))
                == (signed_words(n) == conversion(op,x as int,y as int,carry as int))),
            verus_proof_expr!(expected@ + mm0_term(op,state.0 as int,state.1 as int,state.2 as int,true)
                + endings(stack@.take(d as int),true) == old(expected)@ + mm0_term(op,x as int,y as int,carry as int,true)),
            verus_proof_expr!(actual@ + mm0_term(op,state.0 as int,state.1 as int,state.2 as int,false)
                + endings(stack@.take(d as int),false) == old(actual)@ + mm0_term(op,x as int,y as int,carry as int,false)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((64-d,));
        let (a,b,c,value) = state;
        match bit_step(op,a,b,c,value)? {
            BitStep::End { tag, tail, len } => {
                #[cfg(verus_keep_ghost)]
                proof! { leaf_text(op,c,tail,len); }
                expected.extend_from_slice(&tail[..len]);
                actual.extend_from_slice(&tail[..len]);
                close_terms(&stack,d,expected,actual);
                return Ok(tag);
            }
            BitStep::More { frame, digit: _digit, child } => {
                #[cfg(verus_keep_ghost)]
                let prior: Ghost<Seq<TermFrame>> = verus_exec_expr!(Ghost(stack@.take(d as int)));
                #[cfg(verus_keep_ghost)]
                proof! {
                    descend(a,d as u64);
                    descend(b,d as u64);
                    frame_text(op,a as int,b as int,c as int,child.2 as int,_digit as int,
                        frame.0,frame.1,frame.3 as int);
                }
                let Some((slot, _, _, next)) = node_step(0,d,64,0) else { return Err(TermError::Terminal); };
                write_term_frame(frame, false, expected, actual);
                stack[slot] = frame;
                d = next;
                state = child;
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal(endings);
                    let s = stack@.take(d as int);
                    assert(s.last() == frame);
                    assert(ext_equal(s.drop_last(),prior@));
                }
            }
        }
    }
}



/// Events 1 and 2 advance, 3 finishes, 4 reports a non-byte before any field error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 <= 4,
        (r.0 == 1) == (pos < 128 && slot <= 128 && count <= 128 && 1 <= raw <= 255 && raw != 64),
        (r.0 == 2) == (pos < 128 && slot < count <= 128 && raw == 64),
        (r.0 == 3) == (pos <= 128 && count <= 128 && slot == count && raw == 0),
        (r.0 == 4) == (pos <= 128 && slot <= 128 && raw > 255),
        pos > 128 || slot > 128 || raw > 255 || count > 128 ==> r.1 == pos && r.2 == slot,
        r.0 == 1 || r.0 == 2 ==> r.1 == pos + 1 && r.1 <= 128,
        r.0 == 1 ==> r.2 == slot,
        r.0 == 2 ==> r.2 == slot + 1 && r.2 <= count,
))]
pub fn render_step(pos: usize, slot: usize, count: usize, raw: u64) -> (u8, usize, usize) {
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
    let (_, [next, a,b,c,d,e,f,g,h]) = generated_rewrite::omega_finite_files([changed as u64, seen as u64]);
    (next == 1, [a,b,c,d,e,f,g,h])
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn finite_path_row(slot: u64) -> Seq<u8> {
        match slot {
            1 => seq![b'@', b'.', b'b', b'e', b'f', b'o', b'r', b'e', b'.', b'o', b'c', b'i', b'r', b'c'],
            2 => seq![b'@', b'.', b'o', b's', b'0', b'1'],
            3 => seq![b'x', b'o', b'r', b'-', b's', b'e', b'l', b'f', b'.', b'o', b'c', b'i', b'r', b'c'],
            4 => seq![b'x', b'o', b'r', b'-', b's', b'e', b'l', b'f', b'.', b'w', b'i', b't', b'n', b'e', b's', b's'],
            5 => seq![b'x', b'o', b'r', b'-', b's', b'e', b'l', b'f', b'.', b'l', b'r', b'a', b't'],
            6 => seq![b'@', b'.', b'o', b'c', b'i', b'r', b'c'],
            7 => seq![b'@', b'.', b'l', b'r', b'a', b't'],
            _ => seq![b'@', b'.', b'w', b'i', b't', b'n', b'e', b's', b's'],
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= slot <= 8, offset <= 128,
    ensures r.0, r.1[0] == (if offset < finite_path_row(slot).len() {
        finite_path_row(slot)[offset as int] as u64
    } else { 0u64 }),
))]
pub fn finite_path([slot, offset]: [u64; 2]) -> (bool, [u64; 1]) {
    let (ok, rows) = generated_program::omega_finite_rows([offset]);
    (ok, [rows[(slot - 1) as usize]])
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
pub struct ProofFiles {
    pub target: usize,
    pub script: usize,
    pub certificate: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Writer {
    Proof(ProofFiles),
    Rust(usize, RustFile),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WriterReceipt {
    pub first: usize,
    pub second: usize,
    pub count: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckStage {
    Circuit,
    Sample(bool),
    Replay(ProofFiles),
    Report(bool),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires code <= 6,
    ensures r == match code {
        1 => Some(CheckStage::Circuit),
        2 => Some(CheckStage::Sample(false)),
        3 => Some(CheckStage::Replay(proof)),
        4 => Some(CheckStage::Report(false)),
        5 => Some(CheckStage::Sample(true)),
        6 => Some(CheckStage::Report(true)),
        _ => None,
    },
))]
fn check_stage(code: u64, proof: ProofFiles) -> Option<CheckStage> {
    use CheckStage::*;
    [None, Some(Circuit), Some(Sample(false)), Some(Replay(proof)), Some(Report(false)),
        Some(Sample(true)), Some(Report(true))][code as usize]
}

#[derive(Clone, Copy)]
pub struct OutputPlan {
    pub slots: [bool; 10],
    pub stages: [Option<CheckStage>; 4],
    pub module: bool,
    pub check_count: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(super) open spec fn planned_writer(module: bool, pos: usize) -> Option<Writer> {
        if pos == 0 { Some(Writer::Proof(ProofFiles { target:4, script:5, certificate:6 })) }
        else if !module && pos == 1 { Some(Writer::Rust(7usize,RustFile::Program)) }
        else if module && pos == 1 { Some(Writer::Rust(2usize,RustFile::Module)) }
        else if module && pos == 2 { Some(Writer::Rust(3usize,RustFile::Driver)) }
        else if module && pos == 3 { Some(Writer::Rust(7usize,RustFile::Program)) }
        else { None }
    }

    pub(super) open spec fn writer_accepts(writer: Option<Writer>, receipt: WriterReceipt) -> bool {
        match writer {
            Some(Writer::Proof(files)) =>
                receipt.first == files.target && receipt.second == files.script && receipt.count == 2,
            Some(Writer::Rust(file,_)) =>
                receipt.first == file && receipt.second == 0 && receipt.count == 1,
            None => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == planned_writer(module,pos),
))]
fn writer_step(module: bool, pos: usize) -> Option<Writer> {
    use Writer::*;
    let [action, slot, script, certificate] =
        generated_emit::omega_writer_step([module as u64,pos as u64]).1;
    let slot = slot as usize;
    match action {
        1 => Some(Proof(ProofFiles { target:slot, script:script as usize, certificate:certificate as usize })),
        2 => Some(Rust(slot,RustFile::Program)),
        3 => Some(Rust(slot,RustFile::Module)),
        4 => Some(Rust(slot,RustFile::Driver)),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires end <= 4, *old(at) <= 4,
    ensures r == if *old(at) >= end { None } else { steps[*old(at) as int] },
        *final(at) == if r.is_some() { *old(at) + 1 } else { *old(at) as int },
))]
fn next_output_step<T: Copy>(steps: &[Option<T>; 4], end: usize, at: &mut usize) -> Option<T> {
    if *at > end { return None; }
    let (index,_,_,next) = node_step(0,*at,end,0)?;
    let step = steps[index]?;
    *at = next;
    Some(step)
}

impl OutputPlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == planned_writer(self.module,at),
    ))]
    pub(crate) fn writer_at(&self, at: usize) -> Option<Writer> {
        writer_step(self.module,at)
    }

    #[cfg(test)]
    pub(crate) fn accept_writer(&self, at: &mut usize, receipt: WriterReceipt) -> bool {
        let Some(writer) = self.writer_at(*at) else { return false; };
        writer.accept(at,receipt)
    }
}

impl Writer {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (*old(at) < 4 && writer_accepts(Some(self),receipt)),
            *final(at) == if r { *old(at) + 1 } else { *old(at) as int },
    ))]
    pub(crate) fn accept(self, at: &mut usize, receipt: WriterReceipt) -> bool {
        let (kind,target,script) = match self {
            Writer::Proof(files) => (1,files.target,files.script),
            Writer::Rust(slot,_) => (2,slot,0),
        };
        let (_, [accepted,next]) = generated_body::omega_writer_reply([
            kind,target as u64,script as u64,*at as u64,
            receipt.first as u64,receipt.second as u64,receipt.count as u64,
        ]);
        *at = next as usize;
        accepted == 1
    }
}

impl OutputPlan {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires *old(at) <= 4, self.check_count <= 4,
        ensures *final(at) <= 4,
            r == if *old(at) >= self.check_count { None } else { self.stages[*old(at) as int] },
            *final(at) == if r.is_some() { *old(at) + 1 } else { *old(at) as int },
    ))]
    pub(crate) fn next_check(&self, at: &mut usize) -> Option<CheckStage> {
        next_output_step(&self.stages,self.check_count,at)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (replay && (!finite || functions != 1)),
        r.is_some() ==> {
            let p = r.unwrap();
            let proof = ProofFiles { target:4, script:5, certificate:6 };
            &&& p.slots == [replay, finite, module, module, true, true, true, true, true, true]
            &&& p.module == module
            &&& p.check_count == if replay { 4usize } else if finite { 3usize } else { 2usize }
            &&& p.stages[0] == Some(if finite { CheckStage::Circuit } else { CheckStage::Sample(false) })
            &&& p.stages[1] == Some(if finite { CheckStage::Sample(true) } else { CheckStage::Report(false) })
            &&& p.stages[2] == if replay { Some(CheckStage::Replay(proof)) }
                else if finite { Some(CheckStage::Report(true)) } else { None }
            &&& p.stages[3] == if replay { Some(CheckStage::Report(true)) } else { None }
            &&& replay ==> functions == 1 && finite
        },
))]
pub fn outputs(module: bool, finite: bool, replay: bool, functions: usize) -> Option<OutputPlan> {
    let (_, [ok, rows, circuits, lib, driver, mm0, mm1, mmb, program, native, report,
        checks,e,f,g,h]) =
        generated_emit::omega_outputs([module as u64, finite as u64, replay as u64, functions as u64]);
    if ok == 0 { return None; }
    let Some(Writer::Proof(proof)) = writer_step(module,0) else { unreachable!() };
    Some(OutputPlan {
        slots: [rows == 1, circuits == 1, lib == 1, driver == 1, mm0 == 1,
            mm1 == 1, mmb == 1, program == 1, native == 1, report == 1],
        module,
        stages: [check_stage(e,proof),check_stage(f,proof),check_stage(g,proof),check_stage(h,proof)],
        check_count: checks as usize,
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

// Discriminants carry the output plan's mode through all three program rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RustFile {
    Program,
    Module,
    Driver,
}

/// A position in the file or function plan. Only definition, dispatch
/// and check rows can contain more than one item.
#[derive(Clone, Copy)]
pub struct Visits<'a> {
    plan: &'a [u64],
    file: bool,
    count: usize,
    pos: usize,
    item: usize,
}

/// A read-only request is committed after its matching renderer succeeds.
#[derive(Clone, Copy)]
pub struct VisitRequest<'a> {
    pub(crate) event: Option<(u64,usize)>,
    origin: Visits<'a>,
    next: Visits<'a>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match event {
        Some((a,i)) => r[2] == 1 && r[3] == a && r[4] == i,
        None => r[2] == 0 && r[3] == 0 && r[4] == 0,
    }, r[0] == pos, r[1] == item,
))]
fn visit_key(pos: usize, item: usize, event: Option<(u64,usize)>) -> [u64;5] {
    match event {
        Some((action,index)) => [pos as u64,item as u64,1,action,index as u64],
        None => [pos as u64,item as u64,0,0,0],
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a@ == b@),
))]
fn same_visit_plan(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() { return false; }
    let mut pos = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= a.len(), a.len() == b.len(),
            verus_proof_expr!(forall|i:int| 0 <= i < pos ==> #[trigger] a[i] == b[i]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(a.len()-pos);
        let Some((slot,_,_,next)) = node_step(0,pos,a.len(),0) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(a@,b@)); }
            return true;
        };
        if a[slot] != b[slot] { return false; }
        pos = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> VisitRequest<'a> {
        pub closed spec fn valid(&self) -> bool {
            self.origin.valid() && self.next.valid()
                && self.origin.progress(&self.next,self.event)
        }

        pub closed spec fn issued(&self, rows: Visits<'a>) -> bool {
            self.origin == rows && self.valid()
        }

        pub closed spec fn matches(&self, rows: Visits<'a>, actual: Option<(u64,usize)>, ok: bool) -> bool {
            ok && actual == self.event
                && rows.plan@ == self.origin.plan@ && rows.file == self.origin.file
                && rows.count == self.origin.count
                && rows.pos == self.origin.pos && rows.item == self.origin.item
        }

        pub closed spec fn committed(&self, before: Visits<'a>, after: Visits<'a>) -> bool {
            after == self.next && before.progress(&after,self.event)
        }
    }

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

        pub closed spec fn hit(&self, next: &Self, p: int, a: u64, i: usize) -> bool {
            &&& self.pos <= p < self.plan.len()
            &&& forall|k: int| self.pos <= k < p ==> #[trigger] self.width(k) == 0
            &&& a == self.plan[p] && i == self.item && i < self.width(p)
            &&& if i+1 == self.width(p) { next.pos == p+1 && next.item == 0 }
                else { next.pos == p && next.item == i+1 }
        }

        pub closed spec fn progress(&self, next: &Self, r: Option<(u64,usize)>) -> bool {
            &&& next.plan@ == self.plan@ && next.file == self.file && next.count == self.count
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

/// The plan owns its repetition rule. Writers supply only the collection length.
pub struct VisitPlan<const N: usize> {
    actions: [u64; N],
    file: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<const N: usize> VisitPlan<N> {
        pub closed spec fn layout(&self, actions: Seq<u64>, file: bool) -> bool {
            self.actions@ == actions && self.file == file
        }

        pub closed spec fn starts(&self, rows: &Visits, count: usize) -> bool {
            &&& rows.plan@ == self.actions@ && rows.file == self.file && rows.count == count
            &&& rows.pos == 0 && rows.item == 0
        }
    }
}

impl<const N: usize> VisitPlan<N> {
    #[cfg(test)]
    pub(crate) fn with_action(mut self, index: usize, action: u64) -> Self {
        self.actions[index] = action;
        self
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires N <= 16,
        ensures r.valid(), self.starts(&r, count),
    ))]
    pub fn visits(&self, count: usize) -> Visits<'_> {
        Visits { plan: &self.actions, file: self.file, count, pos: 0, item: 0 }
    }
}

impl<'a> Visits<'a> {

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).progress(final(self), r),
    ))]
    fn planned_next(&mut self) -> Option<(u64, usize)> {
        loop {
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
            let (p,_,_,_) = node_step(0,self.pos,self.plan.len(),0)?;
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
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.issued(*self),
    ))]
    pub(crate) fn request(&self) -> VisitRequest<'a> {
        let mut next = *self;
        let event = next.planned_next();
        VisitRequest { event, origin:*self, next }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), request.valid(),
        ensures r == request.matches(*old(self),actual,ok),
            final(self).valid(),
            r ==> request.committed(*old(self),*final(self)),
            !r ==> *final(self) == *old(self),
    ))]
    pub(crate) fn accept(&mut self, request: VisitRequest<'a>, actual: Option<(u64,usize)>, ok: bool) -> bool {
        // Only requests from the same logical plan carry a compatible cursor.
        if self.file != request.origin.file || self.count != request.origin.count
            || !same_visit_plan(self.plan,request.origin.plan) { return false; }
        let expected = visit_key(request.origin.pos,request.origin.item,request.event);
        let received = visit_key(self.pos,self.item,actual);
        if generated_body::omega_visit_reply([
            expected[0],expected[1],expected[2],expected[3],expected[4],
            received[0],received[1],received[2],received[3],received[4],ok as u64,
        ]).1[0] != 1 { return false; }
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(VisitRequest::valid);
            reveal(VisitRequest::matches);
            reveal(VisitRequest::committed);
            reveal(Visits::progress);
            reveal(Visits::hit);
            reveal(Visits::width);
            assert(request.origin.pos == self.pos && request.origin.item == self.item);
            assert(request.origin.plan@ == self.plan@ && request.origin.file == self.file
                && request.origin.count == self.count);
            assert forall|p:int| #[trigger] self.width(p) == request.origin.width(p) by {
                assert(self.plan@ == request.origin.plan@);
            }
            assert(self.progress(&request.next,request.event));
        }
        *self = request.next;
        true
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.layout(seq![raw[0],raw[1],raw[2],raw[3],raw[4],raw[5],raw[6],raw[7]], raw[8] == 1),
))]
fn file_rows(raw: [u64; 9]) -> VisitPlan<8> {
    let [a,b,c,d,e,f,g,h,file] = raw;
    VisitPlan { actions: [a,b,c,d,e,f,g,h], file: file == 1 }
}

/// A module never emits main. Only a module with a loop needs the feature.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.layout(file_sequence(file,loops), true),
))]
pub fn file_plan(file: RustFile, loops: bool) -> VisitPlan<8> {
    file_rows(generated_program::omega_file_plan([file as u64, loops as u64]).1)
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
    let [kind, layout, number, index] =
        generated_program::omega_file_fields([action, file as u64, i as u64]).1;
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
    ensures r.0.layout(function_order(module, countdown, guard, prefix != 0), false),
        r.1 == (if module { prefix } else { 0usize }),
))]
pub fn function_plan(module: bool, countdown: bool, guard: bool, prefix: usize)
    -> (VisitPlan<16>, usize)
{
    let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,end,file] = generated_program::omega_function_plan([
        module as u64, countdown as u64, guard as u64, prefix as u64,
    ]).1;
    (VisitPlan { actions: [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p], file: file == 1 }, end as usize)
}

// Each form has a fixed arity, independent of the values it carries.
pub enum FunctionFields<'a> {
    Fixed,
    Check(u64, bool, Edge),
    Statements(bool, usize, &'a [Node]),
    List(u64, bool),
    Signature(&'a str, u64, u64),
    Number(u64),
    Pair(u64, u64),
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.accepts(action, item), self.predicate_len <= self.nodes.len(),
        ensures r.0 < 23,
            match action {
                1 | 2 => r == (8usize, FunctionFields::List((9 + action) as u64, false)),
                3 => r == (10usize, FunctionFields::Number(self.countdown.unwrap().exit)),
                4 => r == (11usize, FunctionFields::Fixed),
                5 | 6 => r == (12usize, FunctionFields::List((7 + action) as u64, false)),
                7 | 12 | 18 => match r.1 {
                    FunctionFields::Statements(spec, start, body) => {
                        &&& r.0 == (if action == 7 { 1int } else { 0 })
                        &&& spec == (action == 7)
                        &&& start == (if action == 18 { self.predicate_len as int } else { 0 })
                        &&& body@ == if action == 7 { self.nodes@ }
                            else if action == 12 { self.nodes@.take(self.predicate_len as int) }
                            else { self.nodes@.skip(self.predicate_len as int) }
                    },
                    _ => false,
                },
                8 | 9 => r == ((action + 5) as usize, FunctionFields::List((6 + action) as u64, false)),
                10 => r == (15usize, FunctionFields::Fixed),
                11 => match r.1 {
                    FunctionFields::Signature(name, x, y) =>
                        r.0 == 16 && name@ == self.name@ && x == self.inputs && y == self.result.len(),
                    _ => false,
                },
                13 => r == (17usize, FunctionFields::List(10, true)),
                14 => r == (18usize, FunctionFields::Fixed),
                15 => r == (19usize, FunctionFields::Number(self.countdown.unwrap().invariant)),
                16 => r == (20usize, FunctionFields::Pair(self.countdown.unwrap().guard, self.countdown.unwrap().step)),
                17 => r == (21usize, FunctionFields::List(12, true)),
                19 => r == (17usize, FunctionFields::Check(10, true, self.checks@[item as int].0)),
                _ => r == (22usize, FunctionFields::List(16, false)),
            },
    ))]
    pub fn function_fields(&self, action: u64, item: usize) -> (usize, FunctionFields<'_>) {
        let [exit, invariant, guard, step] = match self.countdown {
            Some(c) => [c.exit, c.invariant, c.guard, c.step],
            None => [0; 4],
        };
        let [form, template, x, y, native] = generated_program::omega_function_fields([
            action, item as u64, self.inputs as u64, self.result.len() as u64,
            exit, invariant, guard, step, self.predicate_len as u64, self.nodes.len() as u64,
        ]).1;
        let fields = match form {
            0 => FunctionFields::Fixed,
            1 => FunctionFields::Check(y, native != 0, self.checks[x as usize].0),
            2 => {
                let start = x as usize;
                let nodes = &self.nodes[start..y as usize];
                #[cfg(verus_keep_ghost)]
                proof! {
                    let p = self.predicate_len as int;
                    if action == 7 { assert(ext_equal(nodes@, self.nodes@)); }
                    if action == 12 { assert(ext_equal(nodes@, self.nodes@.take(p))); }
                    if action == 18 { assert(ext_equal(nodes@, self.nodes@.skip(p))); }
                }
                FunctionFields::Statements(template != 0, start, nodes)
            }
            3 => FunctionFields::List(x, native != 0),
            4 => FunctionFields::Signature(self.name.as_str(), x, y),
            5 => FunctionFields::Number(x),
            _ => FunctionFields::Pair(x, y),
        };
        (template as usize, fields)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListAction {
    Plain,
    Wrap(usize),
    Append(u64),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match action {
        ListAction::Plain => [0usize,0,2,0],
        ListAction::Wrap(_) => [1usize,2,3,0],
        ListAction::Append(_) => [0usize,0,2,3],
    },
))]
fn list_sources(action: ListAction) -> [usize;4] {
    let mode = match action {
        ListAction::Plain => 0,
        ListAction::Wrap(_) => 1,
        ListAction::Append(_) => 2,
    };
    let [a,b,c,d] = generated_program::omega_list_sources([mode]).1;
    [a as usize,b as usize,c as usize,d as usize]
}

// A list has one set of punctuation, even when there are many lanes.
// The first retained item skips the separator.
#[derive(Clone, Copy)]
struct ListPlan {
    bounds: usize,
    values: usize,
    size: usize,
    action: ListAction,
    open: u8,
    close: u8,
    split: usize,
    end: usize,
    paired: bool,
    row: [u8; 13],
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn list_action(field: u64, native: bool) -> ListAction {
        if field == 11 || field == 13 { ListAction::Wrap(9) }
        else if native && field == 12 { ListAction::Append(17) }
        else { ListAction::Plain }
    }

    impl ListPlan {
        pub closed spec fn fits(self, field: u64) -> bool {
            let h = list_separator(field) + list_head(field);
            &&& self.split == h.len()
            &&& self.end == h.len() + list_gap(field).len()
            &&& self.end <= 13
            &&& self.paired == (field <= 15)
            &&& self.row@.take(self.split as int) == h
            &&& self.row@.subrange(self.split as int, self.end as int) == list_gap(field)
            &&& 10 <= field <= 17
            &&& self.bounds == (if field <= 11 { 0int } else { 1 })
            &&& self.values == (if field == 14 || field == 16 { 0int } else { 1 })
            &&& self.open == (if field >= 16 { b'[' } else { 0u8 })
            &&& self.close == (if field >= 16 { b']' } else { 0u8 })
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

    pub open spec fn list_fields_match(fields: [u64;5], field: u64, i: int,
                                       x: Atom, y: Atom, more: bool) -> bool {
        &&& fields[0] <= 3 && fields[2] <= 2
        &&& fields[4] == (if more { 0int } else { list_separator(field).len() as int })
        &&& ((fields[0] as int,fields[1] as int),(fields[2] as int,fields[3] as int))
            == list_keys(field,i,x,y)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 10 <= field <= 17,
    ensures r.fits(field), r.action == list_action(field, native),
        r.size == (if field <= 11 { sizes[0] } else if field <= 13 { sizes[1] }
            else if field == 14 || field == 16 { sizes[2] } else { sizes[3] }),
))]
fn list_fields(field: u64, native: bool, sizes: [usize; 4]) -> ListPlan {
    let [bounds, values, size, action, slot, l, r, split, end, paired, a,b,c,d,e,f,g,h,i,j,k,m,n] =
        generated_rust::omega_list_fields([
            field, native as u64, sizes[0] as u64, sizes[1] as u64, sizes[2] as u64, sizes[3] as u64,
        ]).1;
    let action = match action {
        1 => ListAction::Wrap(slot as usize),
        2 => ListAction::Append(slot),
        _ => ListAction::Plain,
    };
    let plan = ListPlan {
        bounds: bounds as usize, values: values as usize, size: size as usize,
        action, open: l as u8, close: r as u8,
        split: split as usize, end: end as usize, paired: paired == 1,
        row: [a as u8,b as u8,c as u8,d as u8,e as u8,f as u8,g as u8,h as u8,
              i as u8,j as u8,k as u8,m as u8,n as u8],
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let head = list_separator(field) + list_head(field);
        assert(ext_equal(plan.row@.take(plan.split as int), head));
        assert(ext_equal(plan.row@.subrange(plan.split as int, plan.end as int), list_gap(field)));
    }
    plan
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.fits(field), list_fields_match(fields,field,i as int,x,y,more),
        ensures list_entry(field, i as int, x, y, more, old(out)@, final(out)@),
    ))]
    fn append(&self, out: &mut Vec<u8>, fields: [u64;5],
              #[cfg(verus_keep_ghost)] field: u64, #[cfg(verus_keep_ghost)] i: usize,
              #[cfg(verus_keep_ghost)] x: Atom, #[cfg(verus_keep_ghost)] y: Atom,
              #[cfg(verus_keep_ghost)] more: bool) {
        let [first, a, second, b, start] = fields;
        let mut phase = 0;
        #[cfg(verus_keep_ghost)]
        let mut head: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(Seq::empty()));
        #[cfg(verus_keep_ghost)]
        let mut left: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(Seq::empty()));
        #[cfg(verus_keep_ghost)]
        let mut right: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(Seq::empty()));
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                phase <= 4, verus_proof_expr!(phase == 4 ==> self.paired),
                verus_proof_expr!(ext_equal([first,a,second,b,start],fields)),
                first <= 3, second <= 2, verus_proof_expr!(start <= self.split),
                self.split <= self.end, self.end <= 13,
                verus_proof_expr!(self.fits(field) && list_fields_match(fields,field,i as int,x,y,more)),
                verus_proof_expr!(phase >= 1 ==> head@ == (if more { old(out)@ + list_separator(field) }
                    else { old(out)@ }) + list_head(field)),
                verus_proof_expr!(phase >= 2 ==> spells(left@,list_keys(field,i as int,x,y).0)),
                verus_proof_expr!(phase == 4 ==> spells(right@,list_keys(field,i as int,x,y).1)),
                verus_proof_expr!(phase < 4 ==> right@.len() == 0),
                verus_proof_expr!(out@ == if phase == 0 { old(out)@ } else if phase == 1 { head@ }
                    else if phase == 2 { head@ + left@ } else { head@ + left@ + list_gap(field) + right@ }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(4-phase);
            let [action,next] = list_emit(phase,self.paired);
            match action {
                1 => {
                    out.extend_from_slice(&self.row[start as usize..self.split]);
                    #[cfg(verus_keep_ghost)]
                    {
                        head = verus_exec_expr!(Ghost(out@));
                        proof! {
                            let text = list_separator(field) + list_head(field);
                            assert(ext_equal(self.row@.subrange(start as int,self.split as int),text.skip(start as int)));
                            assert(ext_equal(head@,(if more { old(out)@ + list_separator(field) } else { old(out)@ })
                                + list_head(field)));
                        }
                    }
                },
                2 => {
                    write_field(out,first,a);
                    #[cfg(verus_keep_ghost)]
                    {
                        left = verus_exec_expr!(Ghost(out@.skip(head@.len() as int)));
                        proof! { assert(ext_equal(out@,head@ + left@)); }
                    }
                },
                3 => {
                    out.extend_from_slice(&self.row[self.split..self.end]);
                },
                4 => {
                    write_field(out,second,b);
                    #[cfg(verus_keep_ghost)]
                    {
                        right = verus_exec_expr!(Ghost(out@.skip((head@ + left@ + list_gap(field)).len() as int)));
                        proof! { assert(ext_equal(out@,head@ + left@ + list_gap(field) + right@)); }
                    }
                },
                _ => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        finish_entry(field,i as int,x,y,more,old(out)@,out@,left@,right@);
                    }
                    return;
                },
            }
            phase = next;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 4,
    ensures r[0] == if phase <= 2 { phase+1 } else if phase == 3 && paired { 4int } else { 0 },
        r[1] == if r[0] == 0 { phase as int } else { phase+1 },
))]
fn list_emit(phase: u64, paired: bool) -> [u64;2] {
    generated_emit::omega_list_emit([phase,paired as u64]).1
}

pub enum ListRow {
    Item(usize, bool, Atom, Atom, [u64;5]),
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
    requires 10 <= field <= 17, *old(cursor) <= size, native ==> field <= 13,
        size == (if field <= 13 { bounds.len() } else { values.len() }),
    ensures match r {
        ListRow::Item(i, sep, x, y, fields) => *old(cursor) <= i < size && sep == (*old(cursor) > 0)
            && (x,y) == (if field <= 13 { bounds@[i as int] } else { (values@[i as int],Atom::Const(0)) })
            && *final(cursor) == i + 1
            && !omitted(bounds@, i as int, native)
            && (forall|j:int| *old(cursor) <= j < i ==> omitted(bounds@, j, native))
            && list_fields_match(fields,field,i as int,x,y,sep)
            && (!native ==> i == *old(cursor)),
        ListRow::Done => (!native || *old(cursor) > 0) && *final(cursor) == *old(cursor)
            && (forall|j:int| *old(cursor) <= j < size ==> omitted(bounds@, j, native)),
        ListRow::Omit => native && *old(cursor) == 0 && *final(cursor) == 0
            && (forall|j:int| 0 <= j < size ==> omitted(bounds@, j, native)),
    },
))]
pub fn list_next(field: u64, bounds: &[(Atom, Atom)], values: &[Atom], size: usize,
                 cursor: &mut usize, native: bool) -> ListRow
{
    let from = *cursor;
    let mut i = from;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            from <= i, i <= size, native || i == from,
            verus_proof_expr!(10 <= field <= 17 && (native ==> field <= 13)),
            verus_proof_expr!(size == (if field <= 13 { bounds.len() } else { values.len() })),
            verus_proof_expr!(from == *old(cursor) && from == *cursor),
            verus_proof_expr!(forall|j:int| from <= j < i ==> omitted(bounds@, j, native)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((size - i,));
        let (left, right) = match generated_rust::omega_list_fetch([field,i as u64,size as u64]).1[0] {
            1 => bounds[i],
            2 => (values[i], Atom::Const(0)),
            _ => (Atom::Const(0), Atom::Const(0)),
        };
        let (a, b) = (key(left), key(right));
        let [event, next, first, x, second, y, start] = generated_rust::omega_list_step([
            field, i as u64, size as u64, from as u64, native as u64, a.0, a.1, b.0, b.1,
        ]).1;
        match event {
            0 => return ListRow::Done,
            1 => i = next as usize,
            4 => return ListRow::Omit,
            _ => {
                *cursor = next as usize;
                return ListRow::Item(i, event == 3, left, right, [first,x,second,y,start]);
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
        plan.size == (if field <= 13 { bounds.len() } else { values.len() }),
    ensures list_result(field, native, bounds@, values@, r),
))]
fn write_list(plan: ListPlan, field: u64, native: bool, bounds: &[(Atom,Atom)], values: &[Atom])
    -> Option<Vec<u8>>
{
    let mut text = Vec::new();
    if plan.open != 0 { text.push(plan.open); }
    let size = plan.size;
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
        match list_next(field, bounds, values, size, &mut cursor, native) {
            ListRow::Item(i, more, x, y, fields) => {
                #[cfg(verus_keep_ghost)]
                let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(text@));
                #[cfg(not(verus_keep_ghost))]
                let _ = (i, more, x, y);
                plan.append(&mut text, fields, #[cfg(verus_keep_ghost)] field,
                    #[cfg(verus_keep_ghost)] i, #[cfg(verus_keep_ghost)] x,
                    #[cfg(verus_keep_ghost)] y, #[cfg(verus_keep_ghost)] more);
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
    ensures bug ==> ext_equal(r, [1u64,2,3,4,5,6,7,8,9,10]),
        !bug ==> ext_equal(r, [1u64,2,3,0,0,0,0,0,0,10]),
))]
pub fn smt_steps(bug: bool) -> [u64; 10] {
    generated_scout::omega_smt_steps([bug as u64]).1
}

// Input lengths come from the actual function. The body shares the
// predicate table and must keep its absolute definition numbers.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 10, f.predicate_len <= f.nodes.len(),
    ensures r.0 == if phase == 5 { f.predicate_len } else { 0 },
        r.1 == match phase {
            1 => f.inputs, 2 => f.predicate_len, 3 => f.requires.len(),
            4 => f.guard.len(), 5 => f.nodes.len(), 6 => f.checks.len(),
            7 => f.post.len(), 8 => f.otherwise.len(), _ => 0,
        },
        r.0 <= r.1,
))]
pub(crate) fn query_range(f: &Compiled, phase: u64) -> (usize,usize) {
    let [first, end] = generated_control::omega_query_range([
        phase, f.inputs as u64, f.predicate_len as u64, f.nodes.len() as u64,
        f.requires.len() as u64, f.guard.len() as u64, f.checks.len() as u64,
        f.post.len() as u64, f.otherwise.len() as u64,
    ]).1;
    (first as usize, end as usize)
}

// Rows 11, 12 and 13 bookend the declaration list and the guard.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 10, slot < usize::MAX, end < usize::MAX - 1,
    ensures r.is_some() ==> r.unwrap().2 == slot + 1,
        r == if phase == 0 { None }
            else if phase == 1 && slot == 0 { Some((11u64,0usize,1usize)) }
            else if phase == 4 && slot == 0 { Some((12u64,0usize,1usize)) }
            else if (phase == 1 || phase == 4) && slot <= end { Some((phase,(slot-1) as usize,(slot+1) as usize)) }
            else if phase == 4 && slot == end + 1 { Some((13u64,0usize,(slot+1) as usize)) }
            else if phase >= 9 && slot == 0 { Some((phase,0usize,1usize)) }
            else if phase != 1 && phase != 4 && phase < 9 && start <= slot < end { Some((phase,slot,(slot+1) as usize)) }
            else { None },
))]
pub(crate) fn query_row(phase: u64, slot: usize, start: usize, end: usize)
    -> Option<(u64,usize,usize)>
{
    let [op,index,next] = generated_control::omega_query_row([
        phase, slot as u64, start as u64, end as u64,
    ]).1;
    if op == 0 { None } else { Some((op,index as usize,next as usize)) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires op <= 13,
    ensures r.1 == (op == 2),
        r.0 == match op {
            5 => 2u64, 9 => 4, 10 => 5, 11 => 0, 12 => 6, 13 => 3, _ => op,
        },
))]
pub(crate) fn query_frame(op: u64) -> (u64,bool) {
    let [row,predicate] = generated::omega_query_frame([op]).1;
    (row,predicate == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match exact { Some(i) => i < 5, None => true },
    ensures r <= 6, r == if field { 6int } else {
        match exact { Some(i) => i + 1, None => 0 }
    },
))]
pub(crate) fn model_mark(field: bool, exact: Option<usize>) -> u64 {
    let args = [field as u64, exact.is_some() as u64, exact.unwrap_or(0) as u64];
    super::syntax::lexer::generated_tokens::omega_model_mark(args).1[0]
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
    requires wide <= 2, failure <= 2,
    ensures r.0 == (wide != 0), r.1 == (if failure == 2 {1int} else {0}),
        r.2 == r.1 + 1, r.2 < 3,
))]
pub(crate) fn smt_fields(wide: u64, failure: u64) -> (bool,usize,usize) {
    let [wrap,first,second] = generated_scout::omega_smt_fields([wide,failure]).1;
    (wrap == 1,first as usize,second as usize)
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
    requires i <= 64,
    ensures r == if i == 64 { None } else { Some((i,(i+1) as usize)) },
))]
pub(crate) fn model_cursor(i: usize) -> Option<(usize,usize)> {
    let [more, at, next] = generated_control::omega_model_cursor([i as u64]).1;
    if more == 0 { None } else { Some((at as usize,next as usize)) }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn model_bits(s: Seq<u8>, n: nat) -> Option<nat>
        decreases s.len()
    {
        if s.len() == 0 { Some(n) }
        else if s[0] == 48 || s[0] == 49 {
            model_bits(s.drop_first(), 2*n + (s[0]-48) as nat)
        } else { None }
    }

    pub open spec fn bit_limit(i: nat) -> nat
        decreases i
    {
        if i == 0 { 1 } else { 2 * bit_limit((i-1) as nat) }
    }

    proof fn bit_bound(i: nat, end: nat)
        requires i <= end,
        ensures bit_limit(i) <= bit_limit(end),
        decreases end
    {
        if i < end { bit_bound(i,(end-1) as nat); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bits.len() == 64,
    ensures match r { Some(n) => model_bits(bits@,0) == Some(n as nat), None => model_bits(bits@,0).is_none() },
))]
pub(crate) fn model_word(bits: &[u8]) -> Option<u64> {
    let mut i = 0;
    let mut value = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(bits@,bits@.skip(0))); }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 64, bits.len() == 64,
            verus_proof_expr!(value < bit_limit(i as nat)),
            verus_proof_expr!(model_bits(bits@,0) == model_bits(bits@.skip(i as int),value as nat)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(64-i);
        let Some((at,next)) = model_cursor(i) else { return Some(value); };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(bit_limit(63) == 9223372036854775808) by (compute);
            bit_bound(i as nat,63);
            assert(ext_equal(bits@.skip(i as int).drop_first(),bits@.skip(i as int+1)));
        }
        value = model_bit(value,bits[at])?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(bit_limit((i+1) as nat) == 2*bit_limit(i as nat)); }
        i = next;
    }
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
    let (_, [action, point]) = generated_interval::omega_sample_pick([mode,lo,hi]);
    if action == 0 { None } else { Some((action == 2, point)) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match a { Atom::Param(_) => 1int, Atom::Temp(_) => 2, _ => 0 },
))]
pub fn sample_path(a: Atom) -> u64 {
    generated_scout::omega_sample_path([key(a).0]).1[0]
}
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mode <= 5, slot <= count, reply <= 3, stream <= 1,
    ensures r == if mode == 0 { [0u64,0,0,0,0] }
        else if reply == 3 {
            if slot == count { [2u64,slot as u64,slot as u64,guards as u64,stream] }
            else { [1u64,slot as u64,(slot+1) as u64,guards as u64,stream] }
        } else if reply == 1 { [3u64,slot as u64,slot as u64,guards as u64,stream] }
        else if reply == 2 { [4u64,0,0,0,1] }
        else { [5u64,slot as u64,slot as u64,guards as u64,stream] },
))]
pub(crate) fn draw_step(mode: u64, slot: usize, count: usize, reply: u64, guards: usize, stream: u64) -> [u64;5] {
    generated_control::omega_draw([mode,slot as u64,count as u64,reply,guards as u64,stream]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == matches!(node,Node::Limb { .. }),
        match (node,r) {
            (Node::Limb { x,y,carry, .. }, Some((a,b,write_y,write_x,older))) => {
                &&& (a,b) == (x,y)
                &&& write_y == match y { Atom::Param(j) => Some(j), _ => None }
                &&& write_x == match x { Atom::Param(j) => Some(j), _ => None }
                &&& older == match carry { Atom::Temp(j) if j < index => Some(j), _ => None }
            },
            (_, None) => true,
            _ => false,
        },
))]
pub(crate) fn sample_borrow(node: Node, index: usize)
    -> Option<(Atom,Atom,Option<usize>,Option<usize>,Option<usize>)>
{
    let (tag,x,y,carry,_) = node.ordered();
    let (source,j) = key(carry);
    let (xa,x_slot) = key(x);
    let (ya,y_slot) = key(y);
    let [read,write_y,write_x,follow] =
        generated_control::omega_borrow([tag,xa,ya,source,index as u64,j]).1;
    if read == 0 {
        return None;
    }
    let y_slot = if write_y == 1 { Some(y_slot as usize) } else { None };
    let x_slot = if write_x == 1 { Some(x_slot as usize) } else { None };
    let older = if follow == 1 { Some(j as usize) } else { None };
    Some((x,y,y_slot,x_slot,older))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if tie { earlier } else { None },
))]
pub(crate) fn sample_borrow_next(tie: bool, earlier: Option<usize>) -> Option<usize> {
    let [follow,slot] = generated_control::omega_borrow_next([
        tie as u64, earlier.is_some() as u64, earlier.unwrap_or(0) as u64,
    ]).1;
    if follow == 1 { Some(slot as usize) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires floor <= value,
    ensures r == (if limit < floor { floor } else if limit < value { limit } else { value }),
))]
pub fn sample_clip(value: u64, limit: u64, floor: u64) -> u64 {
    generated_scout::omega_sample_clip([value, limit, floor]).1[0]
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
    ensures source == 1 ==> r.0.lo <= r.0.hi,
        source != 1 || x.lo <= x.hi ==> r.0 == x,
        source == 1 && x.lo > x.hi ==> r.0.lo == 0 && r.0.hi == u64::MAX,
        r.1 == (source == 3 && choice),
))]
fn proof_range(source: u64, x: Interval, choice: bool) -> (Interval,bool) {
    let (_, [lo, hi, definition]) = generated_scout::omega_proof_range([x.lo,x.hi,source,choice as u64]);
    (Interval { lo, hi },definition == 1)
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
                    self.emits(1, (if spec { 27int } else { 23int }) + (op == Op::Sub) as int, seq![0u64,1,2]),
                Node::Select { left, right, yes, no } =>
                    self.first == 1 && self.end == 2 && self.args == [left, right, yes, no] &&
                    (if !spec && (left == Atom::Const(0) || right == Atom::Const(u64::MAX)) {
                        self.emits(1, 26, seq![0u64,3])
                    } else { self.emits(1, if spec { 29int } else { 25int }, seq![0u64,1,2,3,4]) }),
                Node::Limb { op, x, y, carry, high } => {
                    let variant = (if spec { 2int } else { 0int }) + (op == Op::Sub) as int;
                    self.args[0] == x && self.args[1] == y && self.args[2] == carry &&
                    (self.first == 0) == (!spec && carry != Atom::Const(0) && carry != Atom::Const(1)) &&
                    self.end == 3 && self.emits(0, 30, seq![3u64]) &&
                    self.emits(1, 31 + variant, seq![0u64,1,2,3]) &&
                    if high { self.emits(2, 38 + variant, seq![0u64,0]) }
                    else { self.emits(2, if spec { 34 + variant } else { 35int }, seq![0u64,0,0,0]) }
                },
            }
        }

        pub open spec fn ready(&self) -> bool {
            &&& self.first <= 1 && 2 <= self.end <= 3
            &&& self.fields <= 7
            &&& forall|j: int| 0 <= j < self.fields ==> #[trigger] self.sources[j] <= 4
            &&& forall|i: int| self.first <= i < self.end ==> {
                let r = #[trigger] self.rows[i];
                &&& 23 <= r[0] < 42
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
        let args = [a, b, c, d];
        let row = operand_record([tag, spec as u64, 0,0,0,0,0,0,0,0], args);
        let (_, [statement, mode, check, kind]) =
            generated_ssa::omega_emit_plan(row);
        Emission { args, statement, mode, check: check == 1, kind }
    }

    // Source zero is the current temporary number. The other sources
    // index the ordered operands, including the guard and both arms.
    #[cfg_attr(verus_keep_ghost, verus_spec(p =>
        ensures
            p.ready(), p.describes(self, spec),
    ))]
    pub fn statements(self, spec: bool) -> Statements {
        let p = self.emission(spec);
        let row = operand_record(
            [p.statement, p.mode, p.check as u64, spec as u64, 0,0,0,0,0,0,0,0], p.args);
        let (_, [first, end, fields, c0,c1,c2, m0,m1,m2, r0,r1,r2, a,b,c,d,e,f,g]) =
            generated_rust::omega_statement_plan(row);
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
    requires pos < 7, source <= 4, prior <= 4,
    ensures r.0 == (pos > 0 && prior == source), r.1 <= 3, (r.1 as int, r.2 as int) == field_key(args, id, source),
))]
fn statement_field(args: [Atom; 4], id: usize, pos: usize, source: u64, prior: u64) -> (bool, u64, u64) {
    let row = operand_record([pos as u64, source, prior, id as u64, 0,0,0,0,0,0,0,0], args);
    let (_, [reuse, kind, value]) = generated_rust::omega_field(row);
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
    let parts = [&left[..p as usize],&digits[at..],&right[..q as usize]];
    #[cfg(verus_keep_ghost)]
    proof! {
        let s = parts[0]@ + parts[1]@ + parts[2]@;
        assert(s.len() == p + (40-at) + q);
        assert(ext_equal(s.subrange(p as int,s.len()-q),digits@.skip(at as int)));
        assert(s[p as int] == digits[at as int]);
        assert(spells(s,(kind as int,value as int)));
    }
    let mut phase = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 3, p <= 2, q <= 3, at < 40,
            verus_proof_expr!(parts[0]@ == left@.take(p as int)
                && parts[1]@ == digits@.skip(at as int) && parts[2]@ == right@.take(q as int)),
            verus_proof_expr!(parts[0].len() == p && parts[1].len() == 40-at && parts[2].len() == q),
            verus_proof_expr!(spells(parts[0]@ + parts[1]@ + parts[2]@,(kind as int,value as int))),
            verus_proof_expr!(out@ == old(out)@
                + (if phase >= 1 { parts[0]@ } else { Seq::empty() })
                + (if phase >= 2 { parts[1]@ } else { Seq::empty() })
                + (if phase >= 3 { parts[2]@ } else { Seq::empty() })),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(3-phase);
        let [action,next] = list_emit(phase,false);
        if action == 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(phase == 3);
                let s = out@.skip(old(out)@.len() as int);
                assert(ext_equal(out@.take(old(out)@.len() as int),old(out)@));
                assert(ext_equal(s,parts[0]@ + parts[1]@ + parts[2]@));
            }
            return;
        }
        out.extend_from_slice(parts[(action-1) as usize]);
        phase = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Statements {
        #[verifier::opaque]
        pub open spec fn bound(&self, id: usize, j: int, text: Seq<u8>, span: (usize, usize)) -> bool {
            &&& span.0 < span.1 <= text.len()
            &&& spells(text.subrange(span.0 as int, span.1 as int),
                       field_key(self.args, id, self.sources[j]))
        }

        // Appending the next field cannot change any already bound byte range.
        proof fn keep_bound(&self, id: usize, j: int, text: Seq<u8>, end: int, span: (usize,usize))
            requires 0 <= end <= text.len(), self.bound(id,j,text.take(end),span),
            ensures self.bound(id,j,text,span),
        {
            reveal(Statements::bound);
            let (a,b) = span;
            assert(ext_equal(text.subrange(a as int,b as int),
                text.take(end).subrange(a as int,b as int)));
        }
    }
}

impl Statements {
    // The cache has no sentinel. The first field must write even when
    // its source matches the starting value.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            forall|j: int| 0 <= j < self.fields ==>
                self.bound(id, j, final(text)@, #[trigger] r[j]),
            self.fields == 0 ==> final(text)@.len() == 0,
            self.fields > 0 ==> r[0].0 == 0 && r[self.fields-1].1 == final(text)@.len(),
            forall|j: int| 0 < j < self.fields ==> {
                let span = #[trigger] r[j];
                if self.sources[j] == self.sources[j-1] { span == r[j-1] }
                else { span.0 == r[j-1].1 }
            },
            forall|j: int| self.fields <= j < 7 ==> #[trigger] r[j] == (0usize,0usize),
    ))]
    pub fn bind(&self, id: usize, text: &mut Vec<u8>) -> [(usize, usize); 7] {
        text.clear();
        let mut spans = [(0usize, 0usize); 7];
        let mut cache = (0u64, (0usize,0usize));
        let mut i = 0usize;
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.ready()),
                verus_proof_expr!(i <= self.fields <= 7),
                verus_proof_expr!(cache.0 <= 4 && cache.1.1 == text@.len()),
                verus_proof_expr!(i == 0 ==> text@.len() == 0),
                verus_proof_expr!(i > 0 ==> spans[0].0 == 0 &&
                    cache == (self.sources[i-1],spans[i-1])),
                verus_proof_expr!(forall|j: int| i <= j < 7 ==> #[trigger] spans[j] == (0usize,0usize)),
                verus_proof_expr!(forall|j: int| 0 <= j < i ==>
                    self.bound(id, j, text@, #[trigger] spans[j])),
                verus_proof_expr!(forall|j: int| 0 < j < i ==> {
                    let span = #[trigger] spans[j];
                    if self.sources[j] == self.sources[j-1] { span == spans[j-1] }
                    else { span.0 == spans[j-1].1 }
                }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((self.fields - i,));
            let Some((slot,_,_,next)) = node_step(0,i,self.fields,0) else { return spans; };
            let source = self.sources[slot];
            let (reuse, kind, value) = statement_field(self.args, id, slot, source, cache.0);
            if reuse {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(self.bound(id, i-1, text@, spans[i-1]));
                    assert(self.bound(id, i as int, text@, cache.1)) by { reveal(Statements::bound); }
                }
                spans[slot] = cache.1;
            } else {
                let start = text.len();
                write_field(text, kind, value);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j: int| 0 <= j < i implies
                        self.bound(id, j, text@, #[trigger] spans[j]) by {
                        self.keep_bound(id, j, text@, start as int, spans[j]);
                    }
                    assert(self.bound(id, i as int, text@, (start, text.len()))) by {
                        reveal(Statements::bound);
                        assert(ext_equal(text@.subrange(start as int, text@.len() as int), text@.skip(start as int)));
                    }
                }
                spans[slot] = (start, text.len());
            }
            cache = (source, spans[slot]);
            i = next;
        }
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 1 <= used <= 4,
    ensures
        r.is_none() ==> exists|j:int| 0 <= j < used
            && source_value(#[trigger] atoms[j],inputs,temps@).is_none(),
        r.is_some() ==> forall|j:int| 0 <= j < 4 ==> if j < used {
            source_value(#[trigger] atoms[j],inputs,temps@) == Some(r.unwrap()[j])
        } else { r.unwrap()[j] == 0 },
))]
fn concrete_operands(atoms: [Atom;4], used: usize, inputs: &[u64], temps: &[u64]) -> Option<[u64;4]> {
    let literal = |word: u64| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|value:u64| [value == word]);
        word
    };
    #[cfg(verus_keep_ghost)]
    let expected = verus_exec_expr!(Ghost(Seq::new(4, |j:int| rust_key(atoms[j]).1 as u64)));
    let mapped = bind_operands(atoms,literal,used,0,inputs,temps,#[cfg(verus_keep_ghost)] expected);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int| 0 <= j < used implies
            source_value(#[trigger] atoms[j],inputs,temps@) ==
                operand_value(atoms[j],rust_key(atoms[j]).1 as u64,inputs@,temps@) by {
            match atoms[j] { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} }
        }
    }
    mapped
}

#[cfg(verus_keep_ghost)]
verus! {
    impl TraceStep {
        // This relation reads the original operands, independently of the
        // generated positions. A failed read appends neither a word nor a cell.
        pub closed spec fn effect(&self, inputs: &[u64], prior: Seq<u64>, before: Seq<Cell>,
            words: Seq<u64>, cells: Seq<Cell>, r: Result<(),TraceError>) -> bool
        {
            let x = source_value(self.args[0], inputs, prior);
            let y = source_value(self.args[1], inputs, prior);
            let a = source_value(self.args[2], inputs, prior);
            let b = source_value(self.args[3], inputs, prior);
            let valid = self.record != 6;
            let bound = x.is_some() && y.is_some() && (self.record <= 1 || a.is_some())
                && (self.record != 4 || b.is_some());
            let op = if !self.sub { Op::Add } else { Op::Sub };
            let (l, h) = (x.unwrap(), y.unwrap());
            let exact = if op == Op::Add { l + h } else { l - h };
            let limb = 2 <= self.record && self.record != 4;
            let bad = self.record <= 1 && !(0 <= exact <= u64::MAX);
            let carry = limb && a.unwrap() > 1;
            &&& (r == Err(TraceError::Predicate)) == !valid
            &&& (r == Err(TraceError::Operand)) == (valid && !bound)
            &&& (r == Err(TraceError::Carry)) == (valid && bound && carry)
            &&& (r == Err(TraceError::Overflow)) == (valid && bound && bad)
            &&& r.is_ok() == (valid && bound && !bad && !carry)
            &&& r.is_err() ==> words == prior && cells == before
            &&& r.is_ok() ==> {
                let write = words.last();
                let k = before.len() as int;
                let n = cells.len() - k;
                let pair = cells.skip(k);
                &&& words == prior.push(write)
                &&& cells.take(k) == before
                &&& if self.record <= 1 {
                    n == 1 && write == exact && pair[0] == (Cell { op, x: l, y: h })
                } else if self.record == 4 {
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
        }

        pub closed spec fn ready(&self) -> bool {
            &&& self.record <= 6
            &&& match self.record {
                0 | 1 => self.arity == 2 && self.output == 0 && self.sub == (self.record == 1),
                2 | 3 | 5 => self.arity == 3 && 2 <= self.output <= 3
                    && (self.record != 5 ==> self.sub == (self.record == 3)),
                4 => self.arity == 4 && self.output == 1 && !self.sub,
                _ => self.arity == 0,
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

pub(crate) struct TraceOperands {
    pub(crate) tag: u64,
    pub(crate) args: [Atom;4],
}

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures node_slots(self,r.tag,r.args)))]
    pub(crate) fn trace_operands(self) -> TraceOperands {
        let (tag,a,b,c,d) = self.ordered();
        TraceOperands { tag, args: [a,b,c,d] }
    }
}

impl TraceOperands {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.tag <= 6,
        ensures r.ready(),
            forall|n:Node| #[trigger] node_slots(n,self.tag,self.args) ==> r.plans(n,predicate,first < at),
    ))]
    pub(crate) fn step(&self, predicate: bool, at: usize, first: usize) -> TraceStep {
        let (_, [record, output, sub, arity]) = generated_ssa::omega_trace_kind([
            self.tag, predicate as u64, at as u64, first as u64,
        ]);
        TraceStep { args: self.args, record, arity: arity as usize, output, sub: sub == 1 }
    }
}

impl TraceStep {
    // The unused slots in ordered() need not denote valid inputs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures self.effect(inputs,old(temps)@,old(cells)@,final(temps)@,final(cells)@,r),
    ))]
    pub(crate) fn trace(&self, inputs: &[u64], temps: &mut Vec<u64>,
                        cells: &mut Vec<Cell>) -> Result<(), TraceError>
    {
        let plan_arity = self.arity as u64;
        let (_, [request, arity]) = generated_rewrite::omega_trace_read([self.record, plan_arity, 0]);
        if request == 0 { return Err(TraceError::Predicate); }
        let values = concrete_operands(self.args,arity as usize,inputs,temps);
        let reply = super::syntax::lookup_reply(values.is_some());
        let (_, [request, _]) = generated_rewrite::omega_trace_read([self.record, plan_arity, reply]);
        if request == 2 { return Err(TraceError::Operand); }
        let values = values.unwrap();
        let (_, input) = generated_rewrite::omega_trace_input([
            self.record, self.output, self.sub as u64, arity,
            values[0], values[1], values[2], values[3],
        ]);
        let row = generated_rewrite::omega_trace_node(input).1;
        match row[0] {
            0 => (),
            1 => return Err(TraceError::Overflow),
            _ => return Err(TraceError::Carry),
        }
        append_records(cells, row);
        temps.push(row[1]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let [_,write,first,_,l,r,second,_,pick,q] = row;
            let n = first as int + second as int;
            assert(temps@.last() == write);
            assert(temps@ == old(temps)@.push(temps@.last()));
            assert(ext_equal(cells@.take(old(cells)@.len() as int), old(cells)@));
            let pair = cells@.skip(old(cells)@.len() as int);
            assert(pair.len() == n);
            if n > 0 { assert(pair[0].x == l && pair[0].y == r); }
            if n > 1 { assert(pair[1].x == pick && pair[1].y == q); }
        }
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
    let mut row = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            2 <= last, last <= 6, row <= 4, op <= 3,
            verus_proof_expr!(last == row + 2),
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(gate_prefix(p,slots,last as int,host.levels())),
            verus_proof_expr!(correct(p,op,a,b,host.levels()[a as int],host.levels()[b as int])),
            verus_proof_expr!(slots[1] == a && slots[2] == b),
            verus_proof_expr!(p[0] <= 2 && p[1] <= 2 && (p[0] != 0 || p[1] != 0)),
            verus_proof_expr!(p[2] <= 3 && p[3] <= 3 && p[4] <= 4 && p[5] <= 4 && p[6] <= 5 && p[7] <= 5),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((6-last,));
        let Some((_,lhs,rhs,slot,next,_)) = gate_step(0,row) else {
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
            return Ok(z);
        };
        let l = p[lhs];
        let r = p[rhs];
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
        last = slot;
        row = next;
        slots[last] = z;
        #[cfg(verus_keep_ghost)]
        proof! {
            extend_gate(p,before,last-1,host.levels(),z,l,r,slots);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires kind <= 2, i <= 7,
    ensures r.is_some() == (i < (if kind == 0 { 4int } else if kind == 1 { 5 } else { 7 })),
        r.is_some() ==> {
            let (offset,left,right,slot,next,last) = r.unwrap();
            &&& next == i+1
            &&& slot == i + (if kind == 0 { 3int } else { 4 })
            &&& offset == (if kind == 2 { 2+3*i } else { 2*i })
            &&& left == offset + (if kind == 2 { 1int } else { 0 })
            &&& right == left+1
            &&& last + 1 == slot
        },
))]
fn gate_step(kind: u64, i: usize) -> Option<(usize,usize,usize,usize,usize,usize)> {
    let [read,next,slot,offset,left,right,last] = generated_proof_bits::omega_gate_step([kind,i as u64]).1;
    if read == 0 { None } else {
        Some((offset as usize,left as usize,right as usize,slot as usize,next as usize,last as usize))
    }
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
        p[0] != 0 ==> p[0] == inputs * 64 && p[0] + 2 <= u16::MAX,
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
    let mut plan = generated_wiring::omega_obligations([
        inputs as u64, prefix as u64, nodes as u64, checks as u64,
        sizes[0] as u64,sizes[1] as u64,sizes[2] as u64,sizes[3] as u64,
    ]).1;
    plan[0] = generated_wiring::omega_graph_pins([plan[0]]).1[0];
    plan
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            k <= p.len(), k % 5 == 0, p.len() % 5 == 0,
            verus_proof_expr!(host.calls() == old(host).calls() + wire_calls(p@,k as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((p.len()-k,));
        let Some((_,_,_,next)) = node_step(0,k/5,p.len()/5,0) else { return Ok(()); };
        let mut i = p[k+1];
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(k+5 <= p.len()), k % 5 == 0, p.len() % 5 == 0,
                verus_proof_expr!(p[k as int+1] <= i && (i == p[k as int+1] || i <= p[k as int+2])),
                verus_proof_expr!(host.calls() == old(host).calls() +
                    wire_calls(p@,k as int) + expand_row(p@,k as int,i as int)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                verus_proof_expr!(host.calls() == old(host).calls() + wire_calls(p@,k+5)),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((u64::MAX-i,));
            let Some(after) = wire_row(i,p[k+2]) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(expand_row(p@,k as int,i as int) == expand_row(p@,k as int,p[k as int+2] as int));
                    assert(ext_equal(host.calls(), old(host).calls() + wire_calls(p@,k+5)));
                }
                break;
            };
            host.execute(p[k],i,p[k+3],p[k+4])?;
            i = after;
        }
        k = next*5;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (end <= at), r.is_some() ==> r.unwrap() == at+1,
))]
fn wire_row(at: u64, end: u64) -> Option<u64> {
    let [read,next] = generated_control::omega_wire_row([at,end]).1;
    if read == 0 { None } else { Some(next) }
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
    let (_, [source,address]) = generated_word::omega_read_at([tag,n,inputs as u64,table.len() as u64,1]);
    if source == 0 { return None; }
    Some(read_wire_word(a,(source,address),inputs,table))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires req.0 != 0, req == operand_request(a,inputs,table.len(),true),
    ensures r == pins(a,table@), match a {
        Atom::Temp(i) => r == table[i as int],
        _ => pin_vector(a,r),
    },
))]
fn read_wire_word(a: Atom, req: (u64,u64), inputs: usize, table: &[[u16;64]]) -> [u16;64] {
    let _ = (a,inputs);
    let (source,address) = req;
    #[cfg(verus_keep_ghost)]
    proof! { match a { Atom::Param(_) | Atom::Const(_) | Atom::Temp(_) => {} } }
    let (_, [literal,offset,value]) = generated_wiring::omega_pin_location([source,address]);
    if source == 3 { return table[value as usize]; }
    let mut out = [0u16;64];
    let mut i: usize = 0;
    loop {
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
        let Some((index,_,_,next)) = node_step(0,i,64,0) else {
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
            return out;
        };
        let bit = (value >> index) & 1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(bit <= 1) by(bit_vector) requires bit == ((value >> i) & 1u64); }
        let (_, [wire]) = generated::omega_input_wire([literal,offset,index as u64,bit]);
        out[index] = wire as u16;
        i = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r.1[0] == 3) == (predicate && !matches!(node,
            Node::Limb { op: Op::Sub, high: true, .. })),
        r.1[0] != 3 ==> match node {
            Node::Binary(op, x, y) => r.0[0] == x && r.0[1] == y &&
                ext_equal(r.1, [0u64, (op == Op::Sub) as u64, 0, 2, 0, 1, 0,
                    1, 1, 0, 1, 0, (op == Op::Sub && x == y) as u64]),
            Node::Limb { op, x, y, carry, high } =>
                r.0[0] == x && r.0[1] == y && r.0[2] == carry &&
                ext_equal(r.1, [1u64, (op == Op::Sub) as u64, high as u64, 3, 0, 1, 3,
                    0, 0, 0, 0, 0, 0]),
            Node::Select { left, right, yes, no } =>
                ext_equal(r.0, [left, right, yes, no]) &&
                ext_equal(r.1, [2u64, 0, 0, 4, 0, 1, 0, 2, 2, 3, 0, (checks > 0) as u64, 0]),
        },
))]
pub fn circuit_node(node: Node, predicate: bool, checks: usize) -> ([Atom; 4], [u64; 13]) {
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires zeros <= 64,
    ensures r == 64-zeros, r <= 64,
))]
pub(crate) fn state_bits(zeros: u32) -> usize {
    generated_wiring::omega_state_bits([zeros as u64]).1[0] as usize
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 5,
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            verus_proof_expr!(s[1] == x && s[2] == y && s[3] == input),
            verus_proof_expr!(borrow_value(p,host.levels()[x as int],host.levels()[y as int],host.levels()[input as int]) ==
                ((host.levels()[x as int] as int) < (host.levels()[y as int] as int) + (host.levels()[input as int] as int))),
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
        let Some((offset,lhs,rhs,slot,next,_)) = gate_step(1,i) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let t = host.levels();
                assert(s[4] > 0 && s[5] > 0 && s[6] > 0 && s[7] > 0 && s[8] > 0);
                read_borrow(p,s,t);
            }
            return Ok(s[8]);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(1 <= p[2*i] < 4+i && 1 <= p[2*i+1] < 4+i);
        }
        let z = host.nand(s[p[lhs] as usize],s[p[rhs] as usize])?;
        #[cfg(verus_keep_ghost)]
        let before = s;
        s[slot] = z;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(slot == 4+i && offset == 2*i && next == i+1);
            let t = host.levels();
            assert(t[s[slot as int] as int] == !(t[s[p[offset as int] as int] as int] &&
                t[s[p[offset as int+1] as int] as int]));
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
        i = next;
    }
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
    let mut row = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(host.levels() == old(host).levels() && levels_ok(host.levels())),
            row <= 7,
            verus_proof_expr!(slots[0] == 1 && slots[1] == x && slots[2] == y && slots[3] == input),
            verus_proof_expr!(forall|j:int| 4 <= j < row + 4 ==>
                #[trigger] filled(*p,slots,j,host.levels())),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((7-row,));
        let Some((i,lhs,rhs,slot,after,last)) = gate_step(2,row) else {
            if generated::omega_bit_action([4,p[0],p[1],10]).1[0] == 5 { return Ok(None); }
            #[cfg(verus_keep_ghost)]
            proof! { filled_bits(*p,slots,host.levels()); }
            return Ok(Some((slots[p[0] as usize],slots[p[1] as usize])));
        };
        let l = p[lhs];
        let r = p[rhs];
        let (_, [op]) = generated::omega_bit_action([p[i],l,r,last as u64]);
        if op == 5 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ordered_gates(*p) ==> p[i as int] <= 4 && l < slot && r < slot);
            }
            return Ok(None);
        }
        let left = slots[l as usize];
        let right = slots[r as usize];
        let out = if op == 4 { 1 } else { emit_gate(host,op as u8,left,right)? };
        #[cfg(verus_keep_ghost)]
        let before = slots;
        slots[slot] = out;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 4 <= j < slot+1 implies #[trigger] filled(*p,slots,j,host.levels()) by {
                if j < slot { assert(filled(*p,before,j,host.levels())); }
            }
        }
        row = after;
    }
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
    loop {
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
        let Some((index,_,_,after)) = node_step(0,i,64,0) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(lane_weight(64) == 18446744073709551616int) by(compute); }
            return Ok((out,flag));
        };
        let (bit,next) = if compact {
            (1,emit_borrow(host,a[index],b[index],flag)?)
        } else {
            emit_bits(host,&plan,a[index],b[index],flag)?.unwrap()
        };
        #[cfg(verus_keep_ghost)]
        let before = out;
        out[index] = bit;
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
        i = after;
    }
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
    requires mark <= 7,
    ensures r == if layout != 1 || !capacity || last != u16::MAX { 0u64 }
        else if mark == 7 { 1 } else if mark == 6 { 2 } else { 0 },
))]
fn retry_step(layout: u64, capacity: bool, last: usize, mark: u64) -> u64 {
    generated_wiring::omega_retry([layout,capacity as u64,last as u64,mark]).1[0]
}

// Consulted only on a failed lowering. The capacity diagnostic alone
// also covers invalid input dimensions and predicate prefixes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <==> layout == 1 && capacity && last == u16::MAX &&
        (exists|i:int| 0 <= i < nodes.len() && (#[trigger] nodes@[i]) is Select),
))]
pub(crate) fn retry_compact(layout: u64, capacity: bool, last: usize, nodes: &[Node]) -> bool {
    if retry_step(layout,capacity,last,7) != 1 { return false; }
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= nodes.len(), layout == 1, capacity, last == u16::MAX as usize,
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> !(#[trigger] nodes@[k] is Select)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((nodes.len()-i,));
        let Some((slot,_,_,next)) = node_step(0,i,nodes.len(),0) else { return false; };
        let mark = nodes[slot].ordered().0;
        #[cfg(verus_keep_ghost)]
        proof! { assert((mark == 6) == (nodes@[i as int] is Select)); }
        if retry_step(layout,capacity,last,mark) == 2 { return true; }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(!(nodes@[i as int] is Select));
            assert forall|k:int| 0 <= k < next implies !(#[trigger] nodes@[k] is Select) by {
                if k < i { assert(!(nodes@[k] is Select)); }
            }
        }
        i = next;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ProofGroup {
    pub kind: u64,
    pub(crate) rows: usize,
    pub(crate) width: u8,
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
    ensures r.0 == if sites == 0 { [0u64,0,0] } else { [1u64,2,3] },
        forall|i:int| 0 <= i < 7 ==> {
            let g = #[trigger] r.1[i];
            &&& g.kind == if sizes[i] == 0 { 0 } else { i + 1 }
            &&& g.rows == sizes[i]
            &&& g.width == if i == 1 { 3u8 } else if i == 2 { 5 } else if i == 6 { 65 } else { 1 }
        },
))]
pub(crate) fn proof_ports(sites: usize, sizes: [usize;7]) -> ([u64;3],[ProofGroup;7]) {
    let (_, [first,next,last,a,b,c,d,e,f,g,u,v,w,x,y,z,t]) = generated_wiring::omega_proof_ports([
        sites as u64, sizes[0] as u64, sizes[1] as u64, sizes[2] as u64, sizes[3] as u64,
        sizes[4] as u64, sizes[5] as u64, sizes[6] as u64,
    ]);
    ([first,next,last], [
        ProofGroup { kind: a, rows: sizes[0], width: u as u8 },
        ProofGroup { kind: b, rows: sizes[1], width: v as u8 },
        ProofGroup { kind: c, rows: sizes[2], width: w as u8 },
        ProofGroup { kind: d, rows: sizes[3], width: x as u8 },
        ProofGroup { kind: e, rows: sizes[4], width: y as u8 },
        ProofGroup { kind: f, rows: sizes[5], width: z as u8 },
        ProofGroup { kind: g, rows: sizes[6], width: t as u8 },
    ])
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait PortTrace {
        spec fn transfers(&self) -> Seq<(u64,Option<String>)>;
    }
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait PortTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> PortTrace for T {}

pub(crate) trait PortHost: PortTrace {
    type Checked;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).transfers() == old(self).transfers().push((
            if dest.is_some() { 3u64 } else { 1u64 },
            match r { Err(e) => Some(e), Ok(_) => None })),
    ))]
    fn links(&mut self, groups: [ProofGroup;7], dest: Option<&mut Self::Checked>) -> Result<(),String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures final(self).transfers() == old(self).transfers().push((
            2u64, match r { Err(e) => Some(e), Ok(_) => None })),
    ))]
    fn checked(&mut self) -> Result<Self::Checked,String>;
}

// A checked graph stays private until every auxiliary proof input is rebound.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ({
        let before = old(host).transfers();
        let after = final(host).transfers();
        let ok = seq![(1u64,None::<String>),(2u64,None),(3u64,None)];
        if sites == 0 {
            r == Ok(None) && after == before
        } else if r.is_ok() {
            r.unwrap().is_some() && after == before + ok
        } else {
            let n = after.len() - before.len() - 1;
            0 <= n < 3 && after == (before + ok.take(n)).push(((n+1) as u64,
                match r { Err(e) => Some(e), Ok(_) => None }))
        }
    }),
))]
pub(crate) fn transfer_ports<H: PortHost>(host: &mut H, sites: usize, sizes: [usize;7])
    -> Result<Option<H::Checked>,String>
{
    let (actions, groups) = proof_ports(sites,sizes);
    let mut graph = None;
    let mut i = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 3,
            verus_proof_expr!(actions == if sites == 0 { [0u64,0,0] } else { [1u64,2,3] }),
            verus_proof_expr!(i > 0 ==> sites > 0),
            verus_proof_expr!(graph.is_some() == (i >= 2)),
            verus_proof_expr!(host.transfers() == old(host).transfers() +
                seq![(1u64,None::<String>),(2u64,None),(3u64,None)].take(i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(3usize-i);
        let Some((slot,_,_,next)) = node_step(0,i,actions.len(),0) else { return Ok(graph); };
        match actions[slot] {
            0 => return Ok(None),
            1 => host.links(groups,None)?,
            2 => graph = Some(host.checked()?),
            _ => host.links(groups,Some(graph.as_mut().unwrap()))?,
        }
        i = next;
    }
}

// Both passes request exactly the same sequence of (table, row) pairs.
// The limit is computed once per group, before its first request.
pub(crate) struct ProofRows {
    groups: [ProofGroup;7],
    limits: [usize;7],
    group: usize,
    row: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl ProofRows {
        pub closed spec fn prefix_end(groups: [ProofGroup;7], start: usize, n: nat) -> int
            decreases n
        {
            if n == 0 || n > 7 { start as int } else {
                Self::prefix_end(groups,start,(n-1) as nat) + groups[n-1].rows * groups[n-1].width
            }
        }

        pub(crate) closed spec fn valid(&self) -> bool {
            &&& self.group <= 7
            &&& self.group < 7 ==> self.row <= self.groups[self.group as int].rows
        }

        pub(crate) closed spec fn begins(&self, groups: [ProofGroup;7], start: usize) -> bool {
            &&& self.groups == groups && self.group == 0 && self.row == 0
            &&& forall|i:int| 0 <= i < 7 ==> #[trigger] self.limits[i] ==
                (if i == 0 { start } else { self.limits[i-1] }) + groups[i].rows * groups[i].width
        }

        pub(crate) closed spec fn progress(&self, b: &Self, r: Option<(ProofGroup,usize,usize)>) -> bool {
            &&& b.groups == self.groups && b.limits == self.limits
            &&& self.group <= b.group <= 7
            &&& forall|k:int| self.group <= k < b.group ==>
                #[trigger] self.groups[k].rows == (if k == self.group { self.row } else { 0usize })
            &&& match r {
                None => b.group == 7,
                Some((g,i,end)) => b.group < 7 && g == self.groups[b.group as int]
                    && end == self.limits[b.group as int] && i < g.rows && b.row == i + 1
                    && i == (if b.group == self.group { self.row } else { 0usize }),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() ==> r.unwrap().valid() && r.unwrap().begins(groups,start),
        r.is_none() ==> exists|n:nat| 1 <= n <= 7 && #[trigger] ProofRows::prefix_end(groups,start,n) > usize::MAX,
))]
pub(crate) fn proof_rows(groups: [ProofGroup;7], start: usize) -> Option<ProofRows> {
    let mut limits = [0usize;7];
    let (mut at, mut pos) = (0, start);
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at <= 7,
            verus_proof_expr!(pos == ProofRows::prefix_end(groups,start,at as nat)),
            verus_proof_expr!(pos == if at == 0 { start } else { limits[at-1] }),
            verus_proof_expr!(forall|i:int| 0 <= i < at ==> #[trigger] limits[i] ==
                (if i == 0 { start } else { limits[i-1] }) + groups[i].rows * groups[i].width),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(7usize-at);
        let Some((slot,_,_,next)) = node_step(0,at,7,0) else {
            return Some(ProofRows { groups, limits, group: 0, row: 0 });
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ProofRows::prefix_end(groups,start,next as nat) == pos + groups[slot as int].rows * groups[slot as int].width);
        }
        pos = groups[slot].end(pos)?;
        limits[slot] = pos;
        at = next;
    }
}

impl ProofRows {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).progress(final(self),r),
    ))]
    pub(crate) fn next(&mut self) -> Option<(ProofGroup,usize,usize)> {
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                old(self).group <= self.group, self.group <= 7,
                verus_proof_expr!(self.groups == old(self).groups && self.limits == old(self).limits),
                verus_proof_expr!(self.row == if self.group == old(self).group { old(self).row } else { 0usize }),
                verus_proof_expr!(self.group < 7 ==> self.row <= self.groups[self.group as int].rows),
                verus_proof_expr!(forall|k:int| old(self).group <= k < self.group ==>
                    #[trigger] self.groups[k].rows == (if k == old(self).group { old(self).row } else { 0usize })),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases(7usize-self.group);
            let (slot,_,_,following) = node_step(0,self.group,7,0)?;
            let g = self.groups[slot];
            if let Some((row,_,_,next)) = node_step(0,self.row,g.rows,0) {
                self.row = next;
                return Some((g,row,self.limits[slot]));
            }
            self.group = following;
            self.row = 0;
        }
    }
}

// Copy one field only after the whole record has passed the admission check.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires bind ==> at + old(part).len() <= old(w).len(),
        !bind ==> at == old(w).len() && at + old(part).len() <= usize::MAX,
    ensures final(part).len() == old(part).len(),
        bind ==> final(w)@ == old(w)@ &&
            final(part)@ == old(w)@.subrange(at as int, at + old(part).len()),
        !bind ==> final(part)@ == old(part)@ && final(w)@ == old(w)@ + old(part)@,
))]
fn port_part(w: &mut Vec<u16>, at: usize, part: &mut [u16], bind: bool) {
    if !bind {
        w.extend_from_slice(part);
        return;
    }
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            bind, i <= part.len(), part.len() == old(part).len(),
            verus_proof_expr!(w@ == old(w)@),
            verus_proof_expr!(at as int + part.len() <= w.len()),
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] part@[j] == w@[at + j]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(part.len()-i);
        let Some((slot,_,_,next)) = node_step(0,i,part.len(),0) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(ext_equal(part@, w@.subrange(at as int, at + part.len()))); }
            return;
        };
        part[slot] = w[at+slot];
        i = next;
    }
}

impl ProofGroup {
    // Map storage supplies the key first. On the wire it follows the value.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        requires 1 <= self.kind <= 7, 1 <= self.width <= 65,
        ensures ({
            let p = *old(pos) as int;
            let e = p + self.width;
            let n = if self.kind == 4 || self.kind == 6 || self.kind == 7 { 1int } else { 0 };
            &&& ok == (old(key).len() == n && old(value).len() == self.width - n
                && e <= limit && (if bind { e <= old(w).len() } else { p == old(w).len() }))
            &&& !ok ==> *final(pos) == p && final(w)@ == old(w)@
                && final(key)@ == old(key)@ && final(value)@ == old(value)@
            &&& ok ==> *final(pos) == e && final(key).len() == n && final(value).len() == self.width - n
            &&& ok && bind ==> final(w)@ == old(w)@
                && final(value)@ == old(w)@.subrange(p,e-n) && final(key)@ == old(w)@.subrange(e-n,e)
            &&& ok && !bind ==> final(key)@ == old(key)@ && final(value)@ == old(value)@
                && final(w)@ == old(w)@ + old(value)@ + old(key)@
        }),
    ))]
    pub(crate) fn transfer(&self, w: &mut Vec<u16>, pos: &mut usize, key: &mut [u16],
        value: &mut [u16], bind: bool, limit: usize) -> bool
    {
        let [valid,offset] = generated_rewrite::omega_proof_fields([
            self.kind,self.width as u64,key.len() as u64,value.len() as u64,
        ]).1;
        if valid == 0 { return false; }
        let Some(end) = pos.checked_add(self.width as usize) else { return false; };
        let action = generated_rewrite::omega_proof_row([
            *pos as u64,end as u64,w.len() as u64,limit as u64,bind as u64,
        ]).1[0];
        if action == 0 { return false; }
        port_part(w,*pos,value,action == 2);
        port_part(w,*pos + offset as usize,key,action == 2);
        *pos = end;
        true
    }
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
    loop {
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
        let Some((index,_,_,next)) = node_step(0,i,count,0) else { return; };
        let row = match tag {
            1 => operand_wires(yes[index],table),
            2 => operand_wires(no[index],table),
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
        i = next;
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            pos <= w.len(), pos % 64 == 0, w.len() % 64 == 0,
            verus_proof_expr!(pos == rows.len()*64),
            verus_proof_expr!(forall|i:int| 0 <= i < rows.len() ==>
                (#[trigger] rows@[i])@ == w@.subrange(64*i,64*i+64)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((w.len()-pos,));
        let Some((index,_,_,next)) = node_step(0,pos/64,w.len()/64,0) else { return rows; };
        let mut row = Vec::with_capacity(64);
        row.extend_from_slice(&w[index*64..next*64]);
        rows.push(row);
        pos = next*64;
    }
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= w.len(), w.len() == old(w).len(),
            verus_proof_expr!(forall|k:int| i <= k < w.len() ==> #[trigger] w@[k] == old(w)@[k]),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> map.at(old(w)@[k]) == Some(#[trigger] w@[k])),
            verus_proof_expr!(forall|k:int| 0 <= k < i ==> #[trigger] map.at(old(w)@[k]).is_some()),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((w.len()-i,));
        let Some((index,_,_,next)) = node_step(0,i,w.len(),0) else { return Ok(()); };
        let wire = w[index];
        let Some(image) = map.lookup(wire) else { return Err(wire); };
        w[index] = image;
        i = next;
    }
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

    pub(crate) open spec fn node_output(n: Node, rows: Seq<[u16;64]>, t: Seq<bool>,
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
    let read = |i: usize, req: (u64,u64)| {
        #[cfg(verus_keep_ghost)]
        verus_builtin::requires([
            verus_proof_expr!(i < used <= 4 && req.0 != 0
                && req == operand_request(args[i as int],inputs,table.len(),true)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures(|out: [u16;64]| [
            verus_proof_expr!(out == pins(args[i as int],table@)),
        ]);
        read_wire_word(args[i],req,inputs,table)
    };
    let out = map_operands(args,used,inputs,table.len(),true,[1u16;64],read);
    #[cfg(verus_keep_ghost)]
    proof! {
        if out.is_none() {
            let i = choose|i:int| 0 <= i < used
                && operand_request(#[trigger] args[i],inputs,table.len(),true).0 == 0;
            assert(!wire_arg(args[i],inputs,table.len() as nat));
        } else {
            assert forall|i:int| 0 <= i < used implies wire_arg(#[trigger] args[i],inputs,table.len() as nat) by {
                assert(operand_request(args[i],inputs,table.len(),true).0 != 0);
            }
        }
    }
    out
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
    let (args,[mode,sub,high,used,left,right,carry,finish,first,second,gate,save,reflexive]) =
        circuit_node(node,predicate,checks);
    if mode == 3 { return Err(gap.to_string()); }
    let Some(pins_in) = wire_inputs(args,used as usize,inputs,table) else {
        return Err(invalid.to_string());
    };
    let carry_sources = [1,pins_in[0][0],pins_in[1][0],pins_in[2][0]];
    let input = carry_sources[carry as usize];
    if input == 0 { return Err(invalid.to_string()); }
    let (lane,flag) = emit_lane(host,&pins_in[left as usize],&pins_in[right as usize],
        mode,sub == 1,high == 1,input,compact)?;
    let first = first as usize;
    let second = second as usize;
    let result = match finish {
        1 => {
            let goal = emit_gate(host,gate as u8,w[first],flag)?;
            let same = if reflexive == 1 { Some((args[left as usize],args[right as usize])) } else { None };
            NodeWires { out: lane, choice: None, goal, same }
        }
        2 => {
            let (out,_) = emit_branch(host,&pins_in[first],&pins_in[second],flag,gate == 1)?;
            let choice = if save == 1 { Some((flag,args[first],args[second])) } else { None };
            NodeWires { out, choice, goal: 1, same: None }
        }
        _ => NodeWires { out: lane, choice: None, goal: 1, same: None },
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(lane_weight(64) == 18446744073709551616int) by(compute);
        word_range(pins(args[left as int],table@),host.levels(),64);
        word_range(pins(args[right as int],table@),host.levels(),64);
    }
    Ok(result)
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
    pub(crate) prior: usize,
    pub enable: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    // Read the original request independently of the generated record layout.
    pub(crate) open spec fn requested_wire(f: &Compiled, op: u64, i: u64, a: u64, b: u64,
        filled: usize, words: usize, next: usize) -> Option<Visit>
    {
        let table = if a == 0 { f.requires@ } else if a == 1 { f.guard@ }
            else if a == 2 { f.post@ } else { f.otherwise@ };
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
pub(crate) fn connection(op: u64, i: u64, a: u64, b: u64, f: &Compiled,
    filled: usize, words: usize, next: usize) -> Option<Connection>
{
    let (_, [kind, step, prior, enable, left, right, valid]) =
        generated_lrat::omega_connection([op,i,a,b]);
    if valid == 0 { return None; }
    let tables = [f.requires.as_slice(),f.guard.as_slice(),f.post.as_slice(),f.otherwise.as_slice()];
    let [action] = generated_delivery::omega_wire_access([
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
        let [invert,gate] = generated_delivery::omega_guard_route([self.step]).1;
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
    match collect(wire,same_atom(a, b),known) {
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            bits == 64, j <= bits,
            verus_proof_expr!(host.levels() == old(host).levels()),
            verus_proof_expr!(host.records() == exit_records(old(host).records(),*ab,*ba,j as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bits-j,));
        let Some((index,_,_,_)) = node_step(0,j,bits,0) else { return; };
        let [next,count,first,second] = generated_wiring::omega_exit_pair([
            index as u64,ab[index] as u64,ba[index] as u64,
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
pub(crate) fn execute_wire<H: WireSink>(host: &mut H, f: &Compiled,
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
    let [first,_,_] = generated_control::omega_chain_run([mode,0,0]).1;
    let first = [add,sub][first as usize];
    let (low,h) = emit_bits(host,first,l as u16,r as u16,x as u16)?.unwrap();
    let [_,left,tail] = generated_control::omega_chain_run([mode,low as u64,m]).1;
    let k = emit_bits(host,sub,left as u16,n as u16,y as u16)?.unwrap().1;
    let last = if tail == 0 { 1 } else {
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
    loop {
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
        let Some((index,_,_,_)) = node_step(0,i,64,0) else {
            return Ok(rows);
        };
        let (next,row) = chain_bit(host,index,debit,[a[index],b[index],c[index]],prior,&add,&sub)?;
        #[cfg(verus_keep_ghost)]
        let before = rows;
        rows[index] = row;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0 <= j < next implies chain_link(host.levels(),debit,
                [a[j],b[j],c[j]],if j == 0 { [1u16,1,1,1,1,1] } else { rows[j-1] },#[trigger] rows[j]) by {
                if j < index {
                    assert(rows[j] == before[j]);
                    if j > 0 { assert(rows[j-1] == before[j-1]); }
                } else {
                    assert(j == index);
                    assert(rows[j] == row);
                    if j > 0 { assert(rows[j-1] == prior); }
                }
            }
        }
        prior = row;
        i = next;
    }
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
    loop {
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
        let Some((index,_,_,after)) = node_step(0,i,64,0) else { return Ok((first,second)); };
        let (a,b) = emit_bits(host,&plan,left[index],right[index],branch)?.unwrap();
        first[index] = a;
        second[index] = b;
        i = after;
    }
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
    pub(crate) learned: std::collections::BTreeMap<usize,usize>,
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
    loop {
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
        let Some((slot,_,_,next)) = node_step(0,k,width,0) else {
            #[cfg(verus_keep_ghost)]
            proof! { reveal_with_fuel(cnf_hits,4); }
            return;
        };
        let lit = row[slot];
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
        k = next;
    }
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
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                i <= assumed.len(), assumed.len() <= 3,
                verus_proof_expr!(forall|j:int| 0 <= j < 3 ==>
                    #[trigger] row[j] == if j < i { -(assumed@[j] as int) } else { 0int }),
                verus_proof_expr!(forall|j:int| 0 <= j < assumed.len() ==>
                    0 < lrat_var(#[trigger] assumed@[j]) < self.incident.len() <= 65536),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::ensures([
                verus_proof_expr!(forall|j:int| 0 <= j < 3 ==>
                    #[trigger] row[j] == if j < assumed.len() { -(assumed@[j] as int) } else { 0int }),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((assumed.len()-i,));
            let Some((slot,_,_,next)) = node_step(0,i,assumed.len(),0) else { break; };
            row[slot] = learned_literal(assumed[slot]);
            i = next;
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
        let (_, [action,next,z,slot]) =
            generated_lrat::omega_cnf_step([inputs as u64,gates.len() as u64,at as u64]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<[i32;3]>> = verus_exec_expr!(Ghost(table.clauses@));
        match action {
            5 => return table,
            4 => {
                let (a,b) = gates[slot as usize];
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            at <= roots.len(), live.len() == states.len(),
            verus_proof_expr!(forall|j:int| 0 <= j < roots.len() ==> 0 < #[trigger] roots@[j] < states.len()),
            verus_proof_expr!(live@ == cone_seed(roots@,states@.len(),at as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            verus_proof_expr!(live@ == cone_seed(roots@,states@.len(),roots.len() as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((roots.len()-at,));
        let Some((slot,_,_,next)) = node_step(0,at,roots.len(),0) else { break; };
        live[roots[slot] as usize] = true;
        at = next;
        #[cfg(verus_keep_ghost)]
        proof! { assert(live@ == cone_seed(roots@,states@.len(),at as int)); }
    }

    #[cfg(verus_keep_ghost)]
    let seed: Ghost<Seq<bool>> = verus_exec_expr!(Ghost(live@));
    let mut left = gates.len();
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            left <= gates.len(), live.len() == states.len(),
            verus_proof_expr!(first == 3+inputs && states.len() == first+gates.len()),
            verus_proof_expr!(cnf_wires(inputs,gates@)),
            verus_proof_expr!(live@ == cone_marks(first as int,gates@,seed@,left as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            verus_proof_expr!(live@ == cone_marks(first as int,gates@,seed@,0)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left,));
        let Some((slot,_)) = operand_step(gates.len(),gates.len()-left,Walk::Reverse) else { break; };
        left = slot;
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            3 <= i, i <= first, first <= 65536, first <= live.len(), live.len() == states.len(),
            verus_proof_expr!(first == 3+inputs && seed@ == cone_seed(roots@,states@.len(),roots.len() as int)),
            verus_proof_expr!(live@ == cone_marks(first as int,gates@,seed@,0)),
            verus_proof_expr!(lrat_states(states@)),
            verus_proof_expr!(out@ == cone_list(live@,states@,i as int)),
            verus_proof_expr!(forall|j:int| 0 <= j < out.len() ==>
                3 <= #[trigger] out@[j] < i && states@[out@[j] as int][0] == 1),
            verus_proof_expr!(forall|j:int,k:int| 0 <= j < k < out.len() ==>
                #[trigger] out@[j] < #[trigger] out@[k]),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((first-i,));
        let Some((slot,_,_,next)) = node_step(0,i,first,0) else { return (out,first); };
        if focus(false,live[slot],states[slot][0]) {
            out.push(slot as u16);
        }
        i = next;
        #[cfg(verus_keep_ghost)]
        proof! { assert(out@ == cone_list(live@,states@,i as int)); }
    }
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(out.len() == old(out).len() && left + right == out.len()),
            verus_proof_expr!(forall|i:int| 0 <= i < out.len() ==> #[trigger] out@[i] ==
                if left <= i < right { old(out)@[i] } else { old(out)@[out.len()-1-i] }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((right,));
        let Some(next) = wire_row(left as u64,right as u64) else { return; };
        right = lrat_previous(right);
        let x = out[left];
        out[left] = out[right];
        out[right] = x;
        left = next as usize;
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
    loop {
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
        let Some((slot,_)) = operand_step(trail.len(),trail.len()-left,Walk::Reverse) else {
            lrat_restore(&mut hints);
            return hints;
        };
        left = slot;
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
    ensures at == end ==> r.0 == phase+1 && r.1 == 0 && r.2 == 0,
        at < end ==> r.0 == phase && r.1 == at+1 && r.2 == phase+1,
))]
fn lrat_advance(phase: u64, at: usize, end: usize) -> (u64,usize,u64) {
    let [next,cursor,request] = generated_lrat::omega_queue([phase,at as u64,end as u64]).1;
    (next,cursor as usize,request)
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 1, cursor <= assumed.len(),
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
        verus_builtin::ensures([
            cursor == 0, values.len() == rows.len(),
            verus_proof_expr!(lrat_final(assumed@,values@,assumed.len() as int)),
            verus_proof_expr!(lrat_states(values@) && lrat_queue(q@,clauses.len())),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((2-phase,assumed.len()-cursor));
        let (next,at,request) = lrat_advance(phase,cursor,assumed.len());
        if request != 0 {
            let lit = assumed[cursor];
            let i = lrat_variable(lit);
            if request == 1 { values[i] = assigned(false,lit); }
            else { lrat_wake(&mut q,rows,i,values[i][0]); }
        }
        cursor = at;
        if next == 2 { break; }
        phase = next;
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
        let (_,at,request) = lrat_advance(2,cursor,q.len());
        if request == 0 { return Err(values); }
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
    let mut done = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            start <= end, done <= end-start, end <= 65536, end <= lists.len(), end <= values.len(),
            verus_proof_expr!(forall|k: int| start <= k < end ==> (#[trigger] values@[k])[0] <= 2),
            verus_proof_expr!(forall|k: int| end-done <= k < end ==> !#[trigger] eligible_input(lists@,values@,k)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((end-start-done,));
        let Some((slot,next)) = operand_step(end-start,done,Walk::Reverse) else { return None; };
        let i = start+slot;
        let live = !lists[i][0].is_empty() || !lists[i][1].is_empty();
        if focus(false, live, values[i][0]) {
            return Some(i as u16);
        }
        done = next;
    }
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == (width <= 128), r.1 == (prior < child),
))]
pub(crate) fn search_entry(width: usize, prior: usize, child: usize) -> (bool,bool) {
    let (_, [fits, fresh]) = generated_control::omega_search_entry([
        width as u64, prior as u64, child as u64,
    ]);
    (fits == 1, fresh == 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if parent { 1u64 } else if !ready { 2u64 } else if conflict { 3u64 } else { 4u64 },
))]
pub(crate) fn search_action(parent: bool, ready: bool, conflict: bool) -> u64 {
    generated_lrat::omega_search_action([parent as u64,ready as u64,conflict as u64]).1[0]
}

// Each fresh branch consumes one of the 128 assumption slots. Visiting
// a sibling requires a newly recorded proof row with a strictly larger ID.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> r.unwrap() > 0,
))]
pub(crate) fn lrat_search<H: LratHost>(host: &mut H, prefix: &[i32],
    mut source: LratSource, bits: &[u16]) -> Result<usize,LratError>
{
    if !search_entry(prefix.len(),0,0).0 { return Err(LratError::Width); }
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
        let hints = if search_action(pending.is_some(),false,false) == 1 {
            pending.unwrap()
        } else {
            let reply = host.propagate(&stack.assumed);
            if search_action(false,true,reply.is_ok()) == 3 {
                reply.unwrap()
            } else {
                let states = reply.unwrap_err();
                source = lrat_next(host,&mut stack,source,bits,&mut priority,&states)?;
                continue;
            }
        };
        let id = lrat_record(host,&stack.assumed,hints,last)?;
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
pub(crate) struct LratFrame<T> {
    pub(crate) negative: T,
    pub(crate) lit: i32,
    pub(crate) first: usize,
    pub(crate) seen: usize,
}

pub(crate) struct LratStack<T> {
    pub(crate) assumed: Vec<i32>,
    pub(crate) comparisons: Vec<u16>,
    pub(crate) frames: Vec<LratFrame<T>>,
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
        let (top,prior,saved) = match probe(1,depth,0) {
            Probe::Listed(i) => {
                let frame = self.frames[i];
                (i,frame.first,frame.seen)
            }
            _ => (0,0,0),
        };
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
                let frame = self.frames[top];
                self.frames[top] = LratFrame { first, ..frame };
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
    requires phase <= 4,
    ensures r == if induction { (6u64,0usize,phase,at) }
        else if phase == 4 { (5u64,0usize,phase,at) }
        else if at >= sizes[phase as int] { (0u64,0usize,(phase+1) as usize,0usize) }
        else { ((phase+1) as u64,at,phase,(at+1) as usize) },
))]
pub(crate) fn finite_pass(induction: bool, phase: usize, at: usize, sizes: [usize;4])
    -> (u64,usize,usize,usize)
{
    let [action,index,next,cursor] = generated_emit::omega_finite_pass([
        induction as u64, phase as u64, at as u64,
        sizes[0] as u64,sizes[1] as u64,sizes[2] as u64,sizes[3] as u64,
    ]).1;
    (action,index as usize,next as usize,cursor as usize)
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
        Ok(id) => id > prior,
        Err(LratError::Reason) | Err(LratError::Record(_)) => true,
        _ => false,
    },
))]
fn lrat_record<H:LratHost>(host: &mut H, assumed: &[i32], hints: Vec<usize>, prior: usize)
    -> Result<usize,LratError>
{
    match host.record(assumed,hints) {
        Ok(id) if search_entry(assumed.len(),prior,id).1 => Ok(id),
        Ok(_) => Err(LratError::Reason),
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
    let id = match learn(false,direct,hints.is_ok(),choice.is_some()) {
        1 => lrat_record(host,&[lit],hints.unwrap(),0)?,
        2 => lrat_search(host,&[lit],LratSource::Choice(choice.unwrap()),&[])?,
        _ => return Ok(()),
    };
    host.retain(&[lit],id);
    Ok(())
}

// Choose where to split the ordered live inputs. The fallback still
// covers the whole input range.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if at < end && wire < stop { (at+1) as usize } else { at },
))]
pub(crate) fn root_shift(at: usize, end: usize, wire: u16, stop: usize) -> usize {
    generated::omega_root_shift([at as u64, end as u64, wire as u64, stop as u64]).1[0] as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == bits.len(),
        exists|k:int| 0 <= k <= bits.len() &&
            (forall|i:int| 0 <= i < k ==> #[trigger] bits[i] < stop) &&
            (k == bits.len() || bits[k] >= stop) &&
            r@ == bits@.skip(k) + bits@.take(k),
))]
fn lrat_rotate(bits: &[u16], stop: usize) -> Vec<u16> {
    let mut count = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            count <= bits.len(),
            verus_proof_expr!(forall|i:int| 0 <= i < count ==> #[trigger] bits[i] < stop),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            count <= bits.len(),
            verus_proof_expr!(forall|i:int| 0 <= i < count ==> #[trigger] bits[i] < stop),
            verus_proof_expr!(count == bits.len() || bits[count as int] >= stop),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bits.len()-count,));
        let Some((index,_,_,_)) = node_step(0,count,bits.len(),0) else { break; };
        let next = root_shift(count,bits.len(),bits[index],stop);
        if next == count { break; }
        count = next;
    }
    let mut result = Vec::with_capacity(bits.len());
    result.extend_from_slice(&bits[count..]);
    result.extend_from_slice(&bits[..count]);
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r != Err(LratError::Conflict), r != Err(LratError::Width),
))]
fn lrat_reflexive<H:LratTarget>(host: &mut H) -> Result<(),LratError> {
    let Some((goal,word)) = host.comparison() else { return Err(LratError::Reason) };
    if learn(true,false,host.propagate(&[goal as i32]).is_ok(),false) != 3 { return Ok(()); }
    let mut bit = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([bit <= word.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((word.len()-bit,));
        let Some((slot,_,_,next)) = node_step(0,bit,word.len(),0) else { return Ok(()); };
        if let Some(wire) = host.complement(word[slot]) {
            lrat_unit(host,-(wire as i32),None,true)?;
        }
        bit = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|i:int| 0 <= i < debit.len() ==> (#[trigger] debit@[i])[0] > 0 && debit@[i][1] > 0,
    ensures r.is_ok() ==> r.unwrap() > 0,
))]
pub(crate) fn lrat_proof<H:LratTarget>(host: &mut H, bits: &[u16], order: &[OrderBit],
    debit: &[[u16;5]], faults: &[u16], reflexive: usize, inputs: u16) -> Result<usize,LratError>
{
    use LratSource::Bits;
    let sizes = [order.len(),debit.len(),faults.len(),reflexive];
    let mut phase = 0usize;
    let mut at = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 4, verus_proof_expr!(phase < 4 ==> at <= sizes[phase as int]),
            verus_proof_expr!(sizes == [order.len(),debit.len(),faults.len(),reflexive]),
            verus_proof_expr!(forall|k:int| 0 <= k < debit.len() ==> (#[trigger] debit@[k])[0] > 0 && debit@[k][1] > 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((4-phase,verus_proof_expr!(if phase < 4 { sizes[phase as int]-at } else { 0 })));
        let (action,i,next,cursor) = finite_pass(!bits.is_empty(),phase,at,sizes);
        match action {
            0 => (),
            1 => {
                let row = lrat_order(order[i].borrow);
                let id = lrat_search(host,&row,Bits(false,3,0),&order[i].inputs)?;
                host.retain(&row,id);
            }
            2 => {
                let [carry,borrow,x,y,prior] = debit[i];
                if let Some(row) = debit_assumptions(carry,borrow) {
                    let id = lrat_search(host,&row,Bits(false,3,0),&[x,y,prior])?;
                    host.retain(&row,id);
                }
            }
            3 => {
                let wire = faults[i];
                let choice = host.call_goal(wire);
                lrat_unit(host,wire as i32,choice,false)?;
            }
            4 => lrat_reflexive(host)?,
            5 => break,
            6 => return lrat_search(host,&[],Bits(false,bits.len(),0),bits),
            _ => unreachable!(),
        }
        phase = next;
        at = cursor;
    }
    let reply = host.propagate(&[]);
    if search_action(false,true,reply.is_ok()) == 3 {
        return lrat_record(host,&[],reply.unwrap(),0);
    }
    let states = reply.unwrap_err();
    let mut roots = Vec::new();
    let mut k = 0usize;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([k <= faults.len()]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((faults.len()-k,));
        let Some((index,_,_,next)) = node_step(0,k,faults.len(),0) else { break; };
        let w = faults[index];
        if w as usize >= states.len() || states[w as usize][0] > 2 { return Err(LratError::Reason); }
        if focus(true,false,states[w as usize][0]) { roots.push(w); }
        k = next;
    }
    let (live,_) = host.inputs(&states,&roots);
    let first = root_begin(live.is_empty(),live.first().copied().unwrap_or_default());
    if first == 0 { return Err(LratError::Reason); }
    let (stop,end) = root_limits(first,inputs);
    let priority = lrat_rotate(&live,stop);
    lrat_search(host,&[],Bits(false,priority.len(),end),&priority)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if empty { 3int } else if wire >= 3 { wire as int } else { 0 },
        r == 0 || r >= 3,
))]
pub(crate) fn root_begin(empty: bool, wire: u16) -> u16 {
    generated_control::omega_root_begin([empty as u64,wire as u64]).1[0] as u16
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
    ensures r == (if reflexive { if conflict { 0int } else { 3 } }
        else if conflict { 1 } else if !direct && choice { 2 } else { 0 }),
))]
fn learn(reflexive: bool, direct: bool, conflict: bool, choice: bool) -> u64 {
    generated_lrat::omega_learn([reflexive as u64, direct as u64, conflict as u64, choice as u64]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base <= 262144, last <= 524288,
    ensures r[0] == (if last >= base+16384 { 0int } else if width > 128 { 2 }
        else if hints == 0 { 3 } else { 1 }),
        r[1] == last+1,
        r[2] == 0, r[3] == 1, r[4] == 3, r[5] == 2, r[6] == 4,
))]
fn lrat_line(base: usize, last: usize, width: usize, hints: usize) -> [u64; 7] {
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
    requires 1 <= part <= 4,
    ensures ext_equal(r, [if part <= 2 {1u64} else if part == 3 {2} else {3},32,48,10,1]),
))]
fn lrat_layout(part: u64) -> [u64; 5] {
    generated_lrat::omega_layout([part]).1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires -65535 <= lit <= 65535,
    ensures r == -(lit as int),
))]
pub fn learned_literal(lit: i32) -> i32 {
    [lit, -lit][lrat_layout(1)[4] as usize]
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

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires 1 <= part <= 4,
    ensures preserves(old(out)@,final(out)@),
        part <= 2 ==> final(out)@ == old(out)@.push(32u8),
        part == 3 ==> final(out)@ == old(out)@ + seq![32u8,48u8],
        part == 4 ==> final(out).len() == old(out).len()+3 &&
            final(out)@.skip(old(out).len() as int) == seq![32u8,48u8,10u8],
))]
fn lrat_prefix(out: &mut Vec<u8>, part: u64) {
    let [n,space,zero,lf,_] = lrat_layout(part);
    let bytes = [space as u8,zero as u8,lf as u8];
    out.extend_from_slice(&bytes[..n as usize]);
    #[cfg(verus_keep_ghost)]
    proof! {
        let len = old(out).len() as int;
        assert(ext_equal(out@.take(len),old(out)@));
        if part <= 2 { assert(ext_equal(out@,old(out)@.push(32u8))); }
        else if part == 3 { assert(ext_equal(out@,old(out)@ + seq![32u8,48u8])); }
        else { assert(ext_equal(out@.skip(len),seq![32u8,48u8,10u8])); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires last <= 524288, 1 <= part <= 2,
        forall|i:int| 0 <= i < args.len() ==> -65535 <= #[trigger] args@[i] <= 65535,
    ensures preserves(old(out)@,final(out)@),
        ok == (part == 1 || forall|i:int| 0 <= i < ids.len() ==> 0 < #[trigger] ids@[i] <= last),
        ok ==> lrat_fields(old(out)@,final(out)@,args@,ids@,part == 2,
            if part == 2 { ids.len() as int } else { args.len() as int }),
))]
fn lrat_list(out: &mut Vec<u8>, args: &[i32], ids: &[usize], last: usize, part: u64) -> bool {
    let reasons = part == 2;
    let len = if reasons { ids.len() } else { args.len() };
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= len, last <= 524288, 1 <= part, part <= 2, reasons == (part == 2),
            len == if reasons { ids.len() } else { args.len() },
            verus_proof_expr!(preserves(old(out)@,out@)),
            verus_proof_expr!(forall|k:int| 0 <= k < args.len() ==> -65535 <= #[trigger] args@[k] <= 65535),
            verus_proof_expr!(reasons ==> forall|k:int| 0 <= k < i ==> 0 < #[trigger] ids@[k] <= last),
            verus_proof_expr!(lrat_fields(old(out)@,out@,args@,ids@,reasons,i as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((len-i,));
        let Some((slot,_,_,next)) = node_step(0,i,len,0) else { return true; };
        let value = if reasons {
            let id = ids[slot];
            if !lrat_check(id,last,0).0 { return false; }
            id as i64
        } else {
            learned_literal(args[slot]) as i64
        };
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        lrat_prefix(out,part);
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
        i = next;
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
    let plan = lrat_line(base,last,args.len(),ids.len());
    match plan[0] {
        0 => return Err(Clauses),
        2 => return Err(Width),
        3 => return Err(Missing),
        _ => {}
    }
    let number = plan[1];
    let start = out.len();
    // Skip status and clause ID. The remaining slots are writer actions.
    let mut pc = 2usize;
    #[cfg(verus_keep_ghost)]
    let mut header: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
    #[cfg(verus_keep_ghost)]
    let mut literals: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            2 <= pc, pc <= 7, plan.len() == 7, last <= 524288,
            verus_proof_expr!(number == last + 1 && number <= base + 16384),
            args.len() <= 128, ids.len() > 0,
            verus_proof_expr!(plan[2] == 0 && plan[3] == 1 && plan[4] == 3 && plan[5] == 2 && plan[6] == 4),
            verus_proof_expr!(start == old(out)@.len() && preserves(old(out)@,out@)),
            verus_proof_expr!(forall|k:int| 0 <= k < args.len() ==> -65535 <= #[trigger] args@[k] <= 65535),
            verus_proof_expr!(pc == 2 ==> out@ == old(out)@),
            verus_proof_expr!(pc >= 3 ==> preserves(old(out)@,header@) &&
                lrat_integer(header@.skip(start as int),number as int)),
            verus_proof_expr!(pc == 3 ==> out@ == header@),
            verus_proof_expr!(pc >= 4 ==> lrat_fields(header@,literals@,args@,ids@,false,args.len() as int)),
            verus_proof_expr!(pc == 4 ==> out@ == literals@),
            verus_proof_expr!(pc == 5 ==> out@ == literals@ + seq![32u8,48u8]),
            verus_proof_expr!(pc >= 6 ==> forall|i:int| 0 <= i < ids.len() ==> 0 < #[trigger] ids@[i] <= last),
            verus_proof_expr!(pc == 6 ==> lrat_fields(literals@ + seq![32u8,48u8],out@,args@,ids@,true,ids.len() as int)),
            verus_proof_expr!(pc == 7 ==> lrat_row(old(out)@,out@,number as int,args@,ids@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((plan.len()-pc,));
        let Some((slot,_,_,next)) = node_step(0,pc,plan.len(),0) else {
            if !lrat_check(0,last,out.len()).1 {
                out.truncate(start);
                return Err(Bytes);
            }
            return Ok(number as usize);
        };
        let part = plan[slot];
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        match part {
            0 => {
                lrat_integer_bytes(out,number as i64);
                #[cfg(verus_keep_ghost)]
                { header = verus_exec_expr!(Ghost(out@)); }
            }
            1 | 2 => {
                let valid = lrat_list(out,args,ids,last,part);
                #[cfg(verus_keep_ghost)]
                proof! { still_present(old(out)@,prior@,out@); }
                if !valid {
                    out.truncate(start);
                    return Err(Invalid);
                }
                #[cfg(verus_keep_ghost)]
                { if part == 1 { literals = verus_exec_expr!(Ghost(out@)); } }
            }
            _ => {
                lrat_prefix(out,part);
                #[cfg(verus_keep_ghost)]
                proof! {
                    still_present(old(out)@,prior@,out@);
                    if part == 4 {
                        assert(out@.take(out.len()-3) == prior@);
                        reveal(lrat_row);
                        assert(lrat_row(old(out)@,out@,number as int,args@,ids@));
                    }
                }
            }
        }
        pc = next;
    }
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
        let Some((slot,_,_,next)) = node_step(0,i,gates.len(),0) else { return bytes; };
        let (a, b) = gates[slot];
        bytes.extend_from_slice(&gate_record(a, b));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j: int| 0 <= j <= i implies
                gate_at(bytes@, j, #[trigger] gates@[j]) by {
                if j == i { assert(gates@[j] == (a, b)); }
            }
        }
        i = next;
    }
}

/// A countdown starts its independent state at the same input.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires words.len() <= usize::MAX / 16,
    ensures
        r.0@ == if countdown { seq![2u64,4,5,6] } else { seq![1u64,3,5,6] },
        r.1.len() == words.len() * (if countdown { 16int } else { 8int }),
        forall|j: int| 0 <= j < words.len() ==> witness_at(r.1@, j, #[trigger] words@[j]),
        countdown ==> forall|j: int| 0 <= j < words.len() ==>
            witness_at(r.1@, j + words.len(), #[trigger] words@[j]),
))]
pub(crate) fn circuit_path(words: &[u64], countdown: bool) -> ([u64;4], Vec<u8>) {
    let n = words.len();
    let [a,b,c,d,blocks] = generated_wiring::omega_circuit_path([countdown as u64]).1;
    let path = [a,b,c,d];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((blocks as usize) as int * n == if countdown { 2 * n } else { n as int }) by {
            if countdown { assert(blocks == 2); } else { assert(blocks == 1); }
        }
    }
    let end = blocks as usize * n;
    let mut bytes = Vec::with_capacity(8 * end);
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            n == words.len(), i <= end,
            verus_proof_expr!(ext_equal(path@, if countdown { seq![2u64,4,5,6] } else { seq![1u64,3,5,6] })),
            verus_proof_expr!(end == (if countdown { 2 * n } else { n as int })),
            verus_proof_expr!(bytes.len() == 8 * i),
            verus_proof_expr!(forall|j: int| 0 <= j < n && j < i ==>
                witness_at(bytes@, j, #[trigger] words@[j])),
            verus_proof_expr!(forall|j: int| 0 <= j < n && j + n < i ==>
                witness_at(bytes@, j + n, #[trigger] words@[j])),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((end - i,));
        let [base] = generated_wiring::omega_witness_base([i as u64,n as u64]).1;
        let Some((slot,_,_,next)) = node_step(base as usize,i,end,0) else {
            return (path,bytes);
        };
        bytes.extend_from_slice(&witness_record(words[slot]));
        i = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 4,
    ensures r == if ready == (match phase {0=>0u64,1=>1,2=>3,3=>7,_=>15}) {
        phase+1
    } else {0},
))]
pub(crate) fn bundle_stage(phase: u64, ready: u64) -> u64 {
    generated_program::omega_bundle_stage([phase,ready]).1[0]
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == first as int + 2 * second as int + 4 * third as int + 8 * fourth as int,
))]
pub(crate) fn bundle_ready(first: bool, second: bool, third: bool, fourth: bool) -> u64 {
    first as u64 + 2 * second as u64 + 4 * third as u64 + 8 * fourth as u64
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait BundleTrace {}
#[cfg(not(verus_keep_ghost))]
impl<T> BundleTrace for T {}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) trait BundleTrace {
        spec fn bundle_calls(&self) -> Seq<u64>;
    }
}

pub(crate) trait BundleHost: BundleTrace {
    type Lowered;
    type Roots;
    type Circuit;
    type Proof;
    type Output;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).bundle_calls() == old(self).bundle_calls().push(1u64)))]
    fn lower(&mut self) -> Result<Self::Lowered,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).bundle_calls() == old(self).bundle_calls().push(2u64)))]
    fn roots(&mut self, built: &Self::Lowered) -> Self::Roots;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).bundle_calls() == old(self).bundle_calls().push(3u64)))]
    fn circuit(&mut self, built: &mut Self::Lowered, roots: &mut Self::Roots) -> Result<Self::Circuit,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).bundle_calls() == old(self).bundle_calls().push(4u64)))]
    fn certificate(&mut self, built: &Self::Lowered, roots: &Self::Roots) -> Result<Self::Proof,String>;

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).bundle_calls() == old(self).bundle_calls().push(5u64)))]
    fn deliver(&mut self, built: Self::Lowered, roots: Self::Roots, graph: Self::Circuit, proof: Self::Proof)
        -> Self::Output;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> final(host).bundle_calls() == old(host).bundle_calls() + seq![1u64,2,3,4,5],
        r.is_err() ==> (
            final(host).bundle_calls() == old(host).bundle_calls().push(1u64) ||
            final(host).bundle_calls() == old(host).bundle_calls() + seq![1u64,2,3] ||
            final(host).bundle_calls() == old(host).bundle_calls() + seq![1u64,2,3,4]),
))]
pub(crate) fn construct_bundle<H: BundleHost>(host: &mut H, bad: &str) -> Result<H::Output,String> {
    let mut phase = 0;
    let mut built: Option<H::Lowered> = None;
    let mut public: Option<H::Roots> = None;
    let mut graph: Option<H::Circuit> = None;
    let mut proof: Option<H::Proof> = None;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 4, built.is_some() == (phase >= 1), public.is_some() == (phase >= 2),
            graph.is_some() == (phase >= 3), proof.is_some() == (phase == 4),
            verus_proof_expr!(host.bundle_calls() == old(host).bundle_calls() +
                seq![1u64,2,3,4,5].take(phase as int)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases(4-phase);
        let ready = bundle_ready(built.is_some(),public.is_some(),graph.is_some(),proof.is_some());
        let next = bundle_stage(phase,ready);
        match next {
            1 => built = Some(host.lower()?),
            2 => {
                let Some(b) = built.as_ref() else { return Err(bad.to_owned()); };
                public = Some(host.roots(b));
            }
            3 => {
                let Some(b) = built.as_mut() else { return Err(bad.to_owned()); };
                let Some(r) = public.as_mut() else { return Err(bad.to_owned()); };
                graph = Some(host.circuit(b,r)?);
            }
            4 => {
                let Some(b) = built.as_ref() else { return Err(bad.to_owned()); };
                let Some(r) = public.as_ref() else { return Err(bad.to_owned()); };
                if graph.is_none() { return Err(bad.to_owned()); }
                proof = Some(host.certificate(b,r)?);
            }
            5 => {
                let (Some(b),Some(r),Some(g),Some(p)) = (built,public,graph,proof)
                    else { return Err(bad.to_owned()); };
                let output = host.deliver(b,r,g,p);
                #[cfg(verus_keep_ghost)]
                proof! { assert(ext_equal(seq![1u64,2,3,4,5].take(phase as int).push(5),seq![1u64,2,3,4,5])); }
                return Ok(output);
            }
            _ => return Err(bad.to_owned()),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let order = seq![1u64,2,3,4,5];
            assert(ext_equal(order.take(phase as int).push(next),order.take(next as int)));
        }
        phase = next;
    }
}

// Omega returns templates in plan order. Both tracks store a byte at
// the same offset in each row, including the zero padding and terminator.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires first + col.len() <= old(t).len(), i < 129,
    ensures final(t).len() == old(t).len(),
        forall|k:int,j:int| 0 <= k < old(t).len() && 0 <= j < 129 ==>
            #[trigger] final(t)[k][j] == if first <= k < first + col.len() && j == i {
                col[k-first]
            } else { old(t)[k][j] },
))]
fn set_column(t: &mut [[u64;129]], first: usize, i: usize, col: &[u64]) {
    let mut k = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(first + col.len() <= t.len() == old(t).len()),
            k <= col.len(), i < 129,
            verus_proof_expr!(forall|r:int,j:int| 0 <= r < t.len() && 0 <= j < 129 ==>
                #[trigger] t[r][j] == if first <= r < first + k && j == i {
                    col[r-first]
                } else { old(t)[r][j] }),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((col.len()-k,));
        let Some((slot,_,_,next)) = node_step(0,k,col.len(),0) else { return };
        t[first+slot][i] = col[slot];
        k = next;
    }
}

pub type RustTemplates = [[u64; 129]; 42];

// Pass the destination and the bytes together so they cannot be mixed
// with the destination of a different group.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < 129, group.len() > 0, group[0] + group.len() - 1 <= 42,
    ensures forall|k:int,j:int| 0 <= k < 42 && 0 <= j < 129 ==>
        #[trigger] final(t)[k][j] == if group[0] <= k < group[0] + group.len() - 1 && j == i {
            group[k - group[0] + 1]
        } else { old(t)[k][j] },
))]
fn set_group(t: &mut RustTemplates, i: usize, group: &[u64]) {
    set_column(t, group[0] as usize, i, &group[1..]);
}

struct RustColumn {
    heading: [u64; 5],
    input: [u64; 3],
    dispatch: [u64; 3],
    contract: [u64; 9],
    body: [u64; 8],
    statement: [u64; 8],
    wide: [u64; 6],
    low: [u64; 4],
    flag: [u64; 5],
}

#[cfg(verus_keep_ghost)]
verus! {
    pub type Templates = Seq<[u64; 129]>;
    impl RustColumn {
        pub closed spec fn at(&self, k: int) -> u64 {
            if k < 4 { self.heading[k + 1] }
            else if k < 6 { self.input[k - 3] }
            else if k < 8 { self.dispatch[k - 5] }
            else if k < 16 { self.contract[k - 7] }
            else if k < 23 { self.body[k - 15] }
            else if k < 30 { self.statement[k - 22] }
            else if k < 35 { self.wide[k - 29] }
            else if k < 38 { self.low[k - 34] }
            else { self.flag[k - 37] }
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
            &&& generated_rust::omega_wide_rows.ensures(args, (true, self.wide))
            &&& generated_rust::omega_low_rows.ensures(args, (true, self.low))
            &&& generated_rust::omega_flag_rows.ensures(args, (true, self.flag))
        }
    }

    #[verifier::prophetic]
    pub closed spec fn generated_at(t: Templates, i: int) -> bool {
        exists|c: RustColumn| #[trigger] c.generated(i)
            && forall|k:int| 0 <= k < 42 ==> #[trigger] t[k][i] == c.at(k)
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
        wide: generated_rust::omega_wide_rows([i]).1,
        low: generated_rust::omega_low_rows([i]).1,
        flag: generated_rust::omega_flag_rows([i]).1,
    }
}
#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    ensures forall|i:int| 0 <= i < 129 ==> #[trigger] generated_at(t@, i),
))]
pub fn rust_templates() -> RustTemplates {
    let mut t = [[0u64; 129]; 42];
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= 129,
            verus_proof_expr!(forall|j:int| 0 <= j < i ==> #[trigger] generated_at(t@, j)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((129-i,));
        let Some((slot,_,_,next)) = node_step(0,i,129,0) else { return t };
        let col = read_column(slot as u64);
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Templates> = verus_exec_expr!(Ghost(t@));
        set_group(&mut t, slot, &col.heading);
        set_group(&mut t, slot, &col.input);
        set_group(&mut t, slot, &col.dispatch);
        set_group(&mut t, slot, &col.contract);
        set_group(&mut t, slot, &col.body);
        set_group(&mut t, slot, &col.statement);
        set_group(&mut t, slot, &col.wide);
        set_group(&mut t, slot, &col.low);
        set_group(&mut t, slot, &col.flag);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0 <= j < i implies #[trigger] generated_at(t@, j) by {
                assert(generated_at(prev@, j));
                let old_col = choose|c: RustColumn| #[trigger] c.generated(j)
                    && forall|k:int| 0 <= k < 42 ==> #[trigger] prev@[k][j] == c.at(k);
                assert forall|k:int| 0 <= k < 42 implies #[trigger] t[k][j] == old_col.at(k) by {
                    assert(prev@[k][j] == old_col.at(k));
                }
            }
            assert(col.generated(i as int));
            assert(generated_at(t@, i as int));
        }
        i = next;
    }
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(p.ready() && p.first <= i <= p.end),
            verus_proof_expr!(forall|j: int| 0 <= j < p.fields ==>
                p.bound(id, j, text@, #[trigger] spans[j])),
            verus_proof_expr!(rows_output(*p, id, i as int, layouts@, old(out)@, out@)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((3 - i,));
        let Some((row,_,_,next)) = node_step(0,i,p.end,0) else { return Ok(()); };
        let [k, a, z] = p.rows[row];
        let fields = Fields::Bound(text, &spans[a as usize..z as usize]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(out@));
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(Statements::bound);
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
        i = next;
    }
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
        else if row == 9 || 20 <= row <= 21 { seq![first, second] }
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

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn frame_slots(row: int) -> Seq<u64> {
        if row == 6 { seq![1u64,0] }
        else if row == 16 { seq![0u64,1,2] }
        else if row == 9 || 20 <= row <= 21 { seq![1u64,2] }
        else if row <= 7 || row == 11 || row == 15 || row == 18 { Seq::empty() }
        else { seq![1u64] }
    }

    pub open spec fn frame_decimal_count(row: int) -> u64 {
        if row == 16 || row == 20 { 2 }
        else if row == 6 || row == 10 || row == 19 { 1 } else { 0 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 23,
    ensures 1 <= r[0] <= 4, ext_equal(r@.subrange(1,r[0] as int),frame_slots(row as int)),
        r[4] == frame_decimal_count(row as int),
))]
fn frame_arguments(row: usize) -> [u64;5] {
    let order = generated_rust::omega_arguments([row as u64]).1;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ext_equal(order@.subrange(1,order[0] as int),frame_slots(row as int))); }
    order
}

// Textual and decimal values follow the same generated source order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 23, 1 <= order[0] <= 4,
        ext_equal(order@.subrange(1,order[0] as int),frame_slots(row as int)),
    ensures r.is_ok() ==> row_text(t@, row as int,
        row_args(row as int, name.spec_bytes(), first@, second@), old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_frame(out: &mut Vec<u8>, t: &RustTemplates, row: usize,
               name: &str, first: &[u8], second: &[u8], order: [u64;5]) -> LayoutResult {
    let sources = [name.as_bytes(), first, second];
    let args = Fields::Parts(&sources,&order[1..order[0] as usize]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(args.values(),row_args(row as int,name.spec_bytes(),first@,second@)));
        reveal(row_text);
    }
    render_row(out, &t[row], args)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires row < 23, frame_decimal_count(row as int) == 0,
    ensures r.is_ok() ==> row_text(t@, row as int,
        row_args(row as int, Seq::empty(), first@, second@), old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_text_frame(out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                    first: &[u8], second: &[u8]) -> LayoutResult {
    write_frame(out,t,row,"",first,second,frame_arguments(row))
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
    ensures r.is_ok() ==> numeric_row(t@, row as int, name.spec_bytes(), a as int, b as int,
                                      old(out)@, final(out)@),
        r.is_err() ==> final(out)@ == old(out)@,
))]
fn write_numbers(out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                 name: &str, a: u64, b: u64) -> LayoutResult {
    let order = frame_arguments(row);
    let (x,i) = decimal(a as u128, false);
    let (y,j) = if order[4] == 2 { decimal(b as u128, false) } else { ([0u8;40],40usize) };
    let first = &x[i..];
    let second = &y[j..];
    #[cfg(verus_keep_ghost)]
    proof! {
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
    write_frame(out, t, row, name, first, second, order)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn one_value(t: Templates, row: int, value: Seq<u8>,
                               before: Seq<u8>, after: Seq<u8>) -> bool {
        row_text(t, row, seq![value], before, after)
    }

    // Local bounds share the assertion renderer with preconditions, but
    // each check must still produce its own comparison in source order.
    pub open spec fn local_text(t: Templates, check: Edge, before: Seq<u8>, after: Seq<u8>) -> bool {
        if check.0 == Atom::Const(0) || check.1 == Atom::Const(u64::MAX) {
            &&& after == before
            &&& forall|read: spec_fn(Atom) -> u64|
                read(Atom::Const(0)) == 0 && read(Atom::Const(u64::MAX)) == u64::MAX ==>
                    #[trigger] read(check.0) <= read(check.1)
        } else {
            exists|s| list_entry(10, 0, check.0, check.1, false, seq![], s)
                && #[trigger] one_value(t, 17, s, before, after)
        }
    }

    proof fn one_check(f: &Compiled, t: Templates, check: Edge, before: Seq<u8>, after: Seq<u8>)
        requires f.condition_output(t, 17, 10, seq![check], before, after),
        ensures local_text(t, check, before, after),
    {
        let bs = seq![check];
        let vs = f.fallback@;
        if f.list_ok(10, true, bs, None) && before == after {
            assert(omitted(bs, 0, true));
        } else {
            let v = choose|v: Vec<u8>| #[trigger] f.list_ok(10, true, bs, Some(v))
                && row_text(t, 17, seq![v@], before, after);
            assert(list_prefix(10,true,bs,vs,1,v@));
            reveal(list_prefix);
            let log = choose|log| list_history(10,true,bs,vs,1,v@,log);
            assert(log.len() > 0);
            reveal(list_record);
            assert(log[0].0 == 0);
            if log.len() > 1 { assert(log[1].0 > 0); }
            assert(log.len() == 1);
            assert(list_entry(10,0,check.0,check.1,false,seq![],v@));
            assert(one_value(t,17,v@,before,after));
        }
    }

    impl Compiled {
        pub open spec fn list_ok(&self, id: u64, native: bool, pre: Seq<Edge>, list: Option<Vec<u8>>) -> bool {
            list_result(id, native, if id <= 11 { pre } else { self.guard@ },
                        if id == 14 || id == 16 { self.result@ } else { self.fallback@ }, list)
        }

        pub open spec fn list_output(&self, t: Templates, row: int, field: u64, prefix: Seq<u8>,
                                     before: Seq<u8>, after: Seq<u8>) -> bool {
            exists|text: Vec<u8>, value: Seq<u8>| {
                &&& #[trigger] self.list_ok(field, false, self.requires@, Some(text))
                &&& (if field == 11 || field == 13 {
                    row_text(t, 9, seq![prefix, text@], Seq::empty(), value)
                } else { value == text@ })
                &&& #[trigger] one_value(t, row, value, before, after)
            }
        }

        pub open spec fn condition_output(&self, t: Templates, row: int, field: u64, pre: Seq<Edge>,
                                         before: Seq<u8>, after: Seq<u8>) -> bool {
            (self.list_ok(field, true, pre, None) && before == after) ||
                exists|cond: Vec<u8>| #[trigger] self.list_ok(field, true, pre, Some(cond)) &&
                    (if field == 10 { row_text(t, row, seq![cond@], before, after) }
                     else { exists|fallback: Vec<u8>| #[trigger] self.list_ok(17, false, pre, Some(fallback))
                         && row_text(t, row, seq![cond@,fallback@], before, after) })
        }
    }
}

impl Compiled {
    // Use either the entry bounds or the currently selected local bound.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires 10 <= field <= 17, native ==> field == 10 || field == 12,
        ensures
            r.is_some() ==> r.unwrap().1 == list_action(field, native),
            self.list_ok(field, native, pre@, match r { None => None, Some((bytes,_)) => Some(bytes) }),
    ))]
    pub fn list_text(&self, field: u64, native: bool, pre: &[Edge]) -> Option<(Vec<u8>, ListAction)> {
        let bounds = [pre, self.guard.as_slice()];
        let values = [self.result.as_slice(), self.fallback.as_slice()];
        let plan = list_fields(field, native,
            [bounds[0].len(), bounds[1].len(), values[0].len(), values[1].len()]);
        match write_list(plan, field, native, bounds[plan.bounds], values[plan.values]) {
            None => None,
            Some(text) => Some((text, plan.action)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires !native ==> pre@ == self.requires@,
            if native { (row == 17 && field == 10) || (row == 21 && field == 12) }
            else { 10 <= field <= 16 && (row == 8 || row == 12 || row == 13 || row == 14 || row == 22) },
        ensures r.is_ok() ==> if native {
                self.condition_output(t@, row as int, field, pre@, old(out)@, final(out)@)
            } else { self.list_output(t@, row as int, field, prefix@, old(out)@, final(out)@) },
            r.is_err() ==> final(out)@ == old(out)@,
    ))]
    fn write_list_row(&self, out: &mut Vec<u8>, t: &RustTemplates, row: usize,
                      field: u64, native: bool, prefix: &[u8], pre: &[Edge]) -> LayoutResult {
        let Some((text, action)) = self.list_text(field, native, pre) else { return Ok(()) };
        #[cfg(verus_keep_ghost)]
        proof! { assert(self.list_ok(field, native, pre@, Some(text))); }
        let [a,b,c,d] = list_sources(action);
        let empty: &[u8] = &[];
        let input = [empty,prefix,text.as_slice()];
        let extra = match action {
            ListAction::Wrap(k) => {
                let mut wrapped = Vec::new();
                write_text_frame(&mut wrapped, t, k, input[a], input[b])?;
                wrapped
            }
            ListAction::Append(id) => {
                let (other, _) = self.list_text(id, false, pre).unwrap();
                #[cfg(verus_keep_ghost)]
                proof! { assert(self.list_ok(17, false, pre@, Some(other))); }
                other
            }
            ListAction::Plain => Vec::new(),
        };
        let sources = [input[0],input[1],input[2],extra.as_slice()];
        write_text_frame(out, t, row, sources[c], sources[d])?;
        #[cfg(verus_keep_ghost)]
        proof! {
            match action {
                ListAction::Wrap(_) => {
                    assert(one_value(t@,row as int,extra@,old(out)@,out@));
                }
                ListAction::Plain => {
                    assert(one_value(t@,row as int,text@,old(out)@,out@));
                }
                _ => {
                    assert(self.list_ok(17,false,pre@,Some(extra)));
                }
            }
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Compiled {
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
                11 => numeric_row(t, 16, vstd::utf8::encode_utf8(self.name@), self.inputs as int,
                                  self.result.len() as int, before, after),
                12 => nodes_output(self.nodes@.take(p), 0, false, p, t, before, after),
                13 => self.condition_output(t, 17, 10, self.requires@, before, after),
                14 => row_text(t, 18, Seq::empty(), before, after),
                15 => numeric_row(t, 19, Seq::empty(), self.countdown.unwrap().invariant as int, 0, before, after),
                16 => numeric_row(t, 20, Seq::empty(), self.countdown.unwrap().guard as int,
                                  self.countdown.unwrap().step as int, before, after),
                17 => self.condition_output(t, 21, 12, self.requires@, before, after),
                18 => nodes_output(self.nodes@.skip(p), self.predicate_len, false, end-p, t, before, after),
                19 => local_text(t, self.checks@[i as int].0, before, after),
                _ => self.list_output(t, 22, 16, prefix, before, after),
            }
        }
    }
}

impl Compiled {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.accepts(action, i),
        ensures r.is_ok() ==> r.unwrap() == (action,i)
            && self.action_text(t@, action, i, prefix@, old(out)@, final(out)@),
    ))]
    fn write_action(&self, out: &mut Vec<u8>, t: &RustTemplates, action: u64,
                    i: usize, prefix: &[u8]) -> Result<(u64,usize),(usize,usize,bool)> {
        let (row, fields) = self.function_fields(action, i);
        match fields {
            FunctionFields::Fixed => write_text_frame(out, t, row, &[], &[]),
            FunctionFields::Signature(name, x, y) => write_numbers(out, t, row, name, x, y),
            FunctionFields::Number(x) => write_numbers(out, t, row, "", x, 0),
            FunctionFields::Pair(x,y) => write_numbers(out, t, row, "", x, y),
            FunctionFields::Check(field, native, check) => {
                let bounds = [check];
                self.write_list_row(out, t, row, field, native, prefix, &bounds)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ext_equal(bounds@, seq![check]));
                    one_check(self, t@, check, old(out)@, out@);
                }
                Ok(())
            }
            FunctionFields::List(field, native) => self.write_list_row(out, t, row, field, native, prefix, &self.requires),
            FunctionFields::Statements(spec, start, nodes) => {
                write_statements(out, nodes, start, spec, t)
            }
        }?;
        Ok((action,i))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Compiled {
        pub open spec fn valid_plan(&self, plan: Seq<u64>) -> bool {
            forall|p:int| 0 <= p < plan.len() && #[trigger] plan[p] != 0 ==>
                1 <= plan[p] <= 20 && (plan[p] == 3 || plan[p] == 15 || plan[p] == 16
                                       ==> self.countdown.is_some())
        }
    }
}

impl Compiled {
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
        let mut rows = plan.visits(self.checks.len());
        #[cfg(verus_keep_ghost)]
        let effect: Ghost<Effect> = verus_exec_expr!(Ghost(self.actions(t@,prefix@)));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.valid_plan(plan.actions@));
            assert(ext_equal(plan.actions@,self.plan(module)));
            assert(self.prefix_text(module,t@,prefix@));
            begin_walk(rows,effect@,out@);
        }
        loop {
            #[cfg(verus_keep_ghost)]
            verus_builtin::invariant([
                verus_proof_expr!(self.valid() && self.valid_plan(plan.actions@)),
                verus_proof_expr!(plan.actions@ == self.plan(module) && self.prefix_text(module,t@,prefix@)),
                verus_proof_expr!(effect@ == self.actions(t@,prefix@)),
                verus_proof_expr!(rows.written(effect@,old(out)@,out@)),
                verus_proof_expr!(rows.valid() && !rows.file && rows.plan@ == plan.actions@ &&
                    rows.count == self.checks.len() && rows.item <= rows.count),
            ]);
            #[cfg(verus_keep_ghost)]
            verus_builtin::decreases((plan.actions.len() - rows.pos, rows.count - rows.item));
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<(Visits,Seq<u8>)> = verus_exec_expr!(Ghost((rows,out@)));
            let request = rows.request();
            let Some((action, i)) = request.event else {
                if !rows.accept(request,None,true) { unreachable!(); }
                #[cfg(verus_keep_ghost)]
                proof! { finish_walk(prior@.0, rows, effect@, old(out)@, out@); }
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let p = if request.next.item == 0 { request.next.pos - 1 } else { request.next.pos as int };
                assert(plan.actions@[p] == action && action != 0);
            }
            let rendered = self.write_action(out, t, action, i, &prefix)?;
            if !rows.accept(request,Some(rendered),true) { unreachable!(); }
            #[cfg(verus_keep_ghost)]
            proof! { extend_walk(prior@.0, rows, action, i, effect@, old(out)@, prior@.1, out@); }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn valid_functions(fs: &[Compiled]) -> bool {
        forall|i:int| 0 <= i < fs.len() ==> #[trigger] fs[i].valid()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid_functions(fs), 1 <= action <= 9,
        action == 4 || action == 8 ==> i < fs.len(),
    ensures r.is_ok() && action == 4 ==> fs[i as int].definition_text(mode == RustFile::Module,t@,old(out)@,final(out)@),
        r.is_ok() && action == 8 ==> numeric_row(t@, 6, vstd::utf8::encode_utf8(fs[i as int].name@),
        i as int, 0, old(out)@, final(out)@),
        r.is_ok() && action != 4 && action != 8 ==> row_text(t@,
            if action <= 3 { action - 1 } else { action - 2 }, Seq::empty(), old(out)@, final(out)@),
        r.is_ok() ==> r.unwrap() == (action,i),
))]
fn file_action(out: &mut Vec<u8>, t: &RustTemplates, fs: &[Compiled],
               mode: RustFile, action: u64, i: usize) -> Result<(u64,usize),(usize,usize,bool)> {
    let (row, fields) = file_fields(action, mode, i, fs);
    match fields {
        FileFields::Fixed => write_text_frame(out, t, row, &[], &[]),
        FileFields::Define(module, f) => f.definition(out, t, module),
        FileFields::Dispatch(number, f) => write_numbers(out, t, row, f.name.as_str(), number as u64, 0),
    }?;
    Ok((action,i))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.file, r.actions@ == file_order(fs,mode),
))]
fn header_plan(fs: &[Compiled], mode: RustFile) -> VisitPlan<8> {
    let mut i = 0;
    let mut found = false;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= fs.len(),
            !found || 0 < i,
            verus_proof_expr!(forall|k:int| 0 <= k < i ==>
                (#[trigger] fs[k].countdown.is_some()) == (found && k + 1 == i)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((fs.len() - i,));
        let (action,index,next) = feature_request(mode,i,fs.len(),found);
        if action != 2 {
            #[cfg(verus_keep_ghost)]
            proof! {
                if mode == RustFile::Module {
                    if found {
                        assert(fs[i - 1].countdown.is_some());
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
        found = fs[index].countdown.is_some();
        i = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= count,
    ensures r.0 == if mode != RustFile::Module { 0int }
        else if found { 1 } else if pos == count { 0 } else { 2 },
        r.1 == pos,
        r.2 == if r.0 == 2 { pos + 1 } else { pos as int },
))]
pub(crate) fn feature_request(mode: RustFile, pos: usize, count: usize, found: bool)
    -> (u64, usize, usize)
{
    let [action,index,next] = generated_program::omega_feature_scan([
        mode as u64, pos as u64, count as u64, found as u64,
    ]).1;
    (action,index as usize,next as usize)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid_functions(fs),
    ensures r.is_ok() ==> finished(file_order(fs,mode),true,fs.len(),file_effect(fs,mode,t@),old(out)@,final(out)@),
))]
pub fn write_file(out: &mut Vec<u8>, t: &RustTemplates, fs: &[Compiled], mode: RustFile) -> LayoutResult {
    let plan = header_plan(fs,mode);
    let mut rows = plan.visits(fs.len());
    #[cfg(verus_keep_ghost)]
    let effect: Ghost<Effect> = verus_exec_expr!(Ghost(file_effect(fs,mode,t@)));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ext_equal(plan.actions@,file_order(fs,mode)));
        begin_walk(rows,effect@,out@);
    }
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            verus_proof_expr!(valid_functions(fs)),
            verus_proof_expr!(plan.actions@ == file_order(fs,mode) && effect@ == file_effect(fs,mode,t@)),
            verus_proof_expr!(rows.written(effect@,old(out)@,out@)),
            verus_proof_expr!(forall|k:int| 0 <= k < plan.actions.len() ==> #[trigger] plan.actions[k] <= 9),
            verus_proof_expr!(rows.valid() && rows.file && rows.plan@ == plan.actions@ &&
                rows.count == fs.len() && rows.item <= rows.count),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((plan.actions.len() - rows.pos, rows.count - rows.item));
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<(Visits,Seq<u8>)> = verus_exec_expr!(Ghost((rows,out@)));
        let request = rows.request();
        let Some((action, item)) = request.event else {
            if !rows.accept(request,None,true) { unreachable!(); }
            #[cfg(verus_keep_ghost)]
            proof! { finish_walk(prior@.0, rows, effect@, old(out)@, out@); }
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = if request.next.item == 0 { request.next.pos - 1 } else { request.next.pos as int };
            assert(plan.actions@[p] == action && action != 0);
        }
        let rendered = file_action(out, t, fs, mode, action, item)?;
        if !rows.accept(request,Some(rendered),true) { unreachable!(); }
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

    impl Compiled {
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

    pub closed spec fn file_effect(fs: &[Compiled], mode: RustFile, t: Templates) -> Effect {
        |a:u64,i:usize,b:Seq<u8>,c:Seq<u8>| match a {
            4 => i < fs.len() && fs[i as int].definition_text(mode == RustFile::Module,t,b,c),
            8 => i < fs.len() && numeric_row(t,6,vstd::utf8::encode_utf8(fs[i as int].name@),i as int,0,b,c),
            _ => row_text(t,if a <= 3 { a-1 } else { a-2 },Seq::empty(),b,c),
        }
    }

    pub closed spec fn file_order(fs: &[Compiled], mode: RustFile) -> Seq<u64> {
        let loops = exists|k:int| 0 <= k < fs.len() && #[trigger] fs[k].countdown.is_some();
        file_sequence(mode,loops)
    }
}

// Statements use a shared buffer. Other rows borrow fields directly.
#[derive(Clone, Copy)]
pub enum Fields<'a> {
    Text(&'a [&'a str]),
    // Sources and the live prefix of the generated index list.
    Parts(&'a [&'a [u8]], &'a [u64]),
    Bound(&'a [u8], &'a [(usize, usize)]),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl<'a> Fields<'a> {
        pub open spec fn valid(self) -> bool {
            match self {
                Fields::Text(_) => true,
                Fields::Parts(p, ix) => forall|j:int| 0 <= j < ix.len() ==> #[trigger] ix[j] < p.len(),
                Fields::Bound(b, spans) => forall|j: int| 0 <= j < spans.len() ==>
                    (#[trigger] spans[j]).0 <= spans[j].1 <= b.len(),
            }
        }

        pub open spec fn values(self) -> Seq<Seq<u8>> {
            match self {
                Fields::Text(t) => Seq::new(t@.len(), |j: int| t[j].spec_bytes()),
                Fields::Parts(p,ix) => Seq::new(ix@.len(), |j: int| p[ix[j] as int]@),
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
            Fields::Parts(_,ix) => ix.len(),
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
            Fields::Parts(p,ix) => p[ix[slot] as usize],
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
        let Some((slot,_,_,next)) = node_step(0,i,map.len(),0) else { return b; };
        b.extend_from_slice(&wire_record(map[slot]));
        i = next;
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
        let Some((slot,_,_,next)) = node_step(0,j,sites.len(),0) else { return b; };
        b.extend_from_slice(&site_record(sites[slot]));
        j = next;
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
            else if j >= pending { assert(s[j][0] > z); }
            else { assert(j == pending-1); }
        }
        if found { assert(s[next][0] == z); }
        else {
            assert forall|j:int| 0 <= j < s.len() implies #[trigger] s[j][0] != z by {
                if j < pending { assert(s[j][0] < z); }
                else { assert(s[j][0] > z); }
            }
        }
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
    loop {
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
        verus_builtin::ensures([
            verus_proof_expr!(images.len() == plan@.len() && host.levels() == old(host).levels()),
            verus_proof_expr!(forall|i:int| 0 <= i < plan@.len() ==>
                #[trigger] rebuilt(gates@,first as int,plan@,images@,host.levels(),i)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((images.len() - z,));
        let Some((slot,_,_,next)) = node_step(0,z,images.len(),0) else { break; };
        let image = if image_slot(slot,first,images.len()) == 1 {
            slot as u16
        } else {
            let (a,b) = gates[slot-first];
            let x = images[a as usize];
            let y = images[b as usize];
            let action = generated_rewrite::omega_rebuild([images[slot] as u64,x as u64,y as u64]).1[0];
            match action {
                0 | 1 => action as u16,
                2 => host.nand(x,y)?,
                _ => return Err(gap.to_string()),
            }
        };
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<u16>> = verus_exec_expr!(Ghost(images@));
        images[slot] = image;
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
        z = next;
    }
    Ok(images)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if z >= end { 0int } else if first == 0 {
        if z == 0 { 0int } else { 1 }
    } else if z < first { 1 } else { 2 },
))]
fn image_slot(z: usize, first: usize, end: usize) -> u64 {
    generated_rewrite::omega_image_slot([z as u64,first as u64,end as u64]).1[0]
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
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            first >= 3, first <= end, end <= 65536, i <= sites.len(), m.len() == end,
            verus_proof_expr!(forall|z:int| 0 <= z < end && #[trigger] m@[z] != REBUILD ==>
                m@[z] == 0 && internal(sites@,z)),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((sites.len()-i,));
        let Some((slot,_,_,next)) = node_step(0,i,sites.len(),0) else { break; };
        let s = sites[slot];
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
        i = next;
    }
    let mut j = 0;
    loop {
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
        let Some((slot,_,_,next)) = node_step(0,j,roots.len(),0) else { return Some(m); };
        let z = roots[slot] as usize;
        if image_slot(z,0,end) == 0 { return None; }
        m[z] = REBUILD;
        j = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn live_inputs_from(gates: Seq<(u16,u16)>, first: int, images: Seq<u16>, i: int) -> bool {
        forall|k:int| i <= k < gates.len() && #[trigger] images[first+k] == REBUILD ==>
            images[gates[k].0 as int] != 0 && images[gates[k].1 as int] != 0
    }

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
    loop {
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
            verus_proof_expr!(live_inputs_from(gates@, first as int, images@, i as int)),
            verus_proof_expr!(forall|z:int| 0 <= z < first + i && #[trigger] images@[z] != 0 ==>
                images@[z] == REBUILD),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::ensures([
            remaining == 0,
            verus_proof_expr!(images.len() == demand@.len() && images.len() == first + gates.len()),
            verus_proof_expr!(forall|z: int| first <= z < first + gates.len() ==>
                (#[trigger] images@[z] == 1) == replaced(sites@, z)),
            verus_proof_expr!(forall|z:int| 0 <= z < demand@.len() && demand@[z] == REBUILD ==>
                #[trigger] images@[z] != 0),
            verus_proof_expr!(forall|k:int| 0 <= k < gates.len() && #[trigger] images@[first+k] == REBUILD ==>
                images@[gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((i,));
        let Some((slot,_)) = operand_step(gates.len(),gates.len()-i,Walk::Reverse) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if remaining > 0 { assert(sites@[0][0] >= first); }
                assert forall|z:int| 0 <= z < demand@.len() && demand@[z] == REBUILD implies
                    #[trigger] images@[z] != 0 by {}
                assert forall|k:int| 0 <= k < gates.len() && #[trigger] images@[first+k] == REBUILD implies
                    images@[gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0 by {}
            }
            break;
        };
        i = slot;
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
            assert forall|k:int| i <= k < gates.len() && #[trigger] images@[first+k] == REBUILD implies
                images@[gates@[k].0 as int] != 0 && images@[gates@[k].1 as int] != 0 by {
                if k == i { assert(mode == REBUILD && x == a && y == b); }
                else {
                    assert(prev@[first+k] == REBUILD);
                    assert(prev@[gates@[k].0 as int] != 0 && prev@[gates@[k].1 as int] != 0);
                }
            }
            assert(live_inputs_from(gates@, first as int, images@, i as int));
        }
    }
    if remaining == 0 { Some(images) } else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn borrow_matches(prefix: Seq<Node>, bounds: Seq<Edge>,
        x: Atom, y: Atom, carry: Atom) -> bool {
        exists|i: int, j: usize| 0 <= i < bounds.len() && j < prefix.len()
            && #[trigger] bounds[i] == (Atom::Temp(j), Atom::Const(0))
            && #[trigger] prefix[j as int] == (Node::Limb { op: Op::Sub, x, y, carry, high: true })
    }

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

// Check the bound before loading its definition. The definition then
// has to match all three operands of the low subtraction.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match atom {
        Atom::Temp(i) if i < size && ceiling == Atom::Const(0) => Some(i),
        _ => None,
    },
))]
fn borrow_reference(atom: Atom, ceiling: Atom, size: usize) -> Option<usize> {
    let (a,b) = (key(atom),key(ceiling));
    let [read,slot] = generated_rewrite::omega_borrow_reference([
        a.0,a.1,b.0,b.1,size as u64,
    ]).1;
    if read == 1 { Some(slot as usize) } else { None }
}

/// A comparison can discharge a limb bound only for the same subtraction,
/// including its incoming borrow. The caller supplies the active premises.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == borrow_matches(prefix@,bounds@,x,y,carry),
        r ==> forall|read: spec_fn(Atom) -> u64| #[trigger] checked_borrow(prefix@, bounds@, read)
            ==> read(x) >= read(y) + read(carry)
                && word_output(Op::Sub, Some(false), read(x), read(y), read(carry)) <= read(x),
))]
pub fn cleared_borrow(prefix: &[Node], bounds: &[(Atom, Atom)], x: Atom, y: Atom, carry: Atom) -> bool {
    let mut i = 0;
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            i <= bounds.len(),
            verus_proof_expr!(forall|k: int, j: usize| 0 <= k < i && j < prefix.len()
                && #[trigger] bounds@[k] == (Atom::Temp(j), Atom::Const(0))
                ==> #[trigger] prefix@[j as int] != (Node::Limb { op: Op::Sub, x, y, carry, high: true })),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((bounds.len() - i,));
        let Some((row,_,_,next)) = node_step(0,i,bounds.len(),0) else { return false; };
        let (a, ceiling) = bounds[row];
        if let Some(j) = borrow_reference(a, ceiling, prefix.len()) {
            let (tag, left, right, c, _) = prefix[j].ordered();
            let (end, l, r, bit) = (key(ceiling), key(left), key(right), key(c));
            let (u, v, incoming) = (key(x), key(y), key(carry));
            if generated_rewrite::omega_borrow_match([
                tag, end.0, end.1, l.0, l.1, r.0, r.1, bit.0, bit.1,
                u.0, u.1, v.0, v.1, incoming.0, incoming.1,
            ]).1[0] == 1 {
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
        i = next;
    }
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
    ensures r.0 == (match a { Atom::Param(i) if i < rs.len() => i, _ => rs.len() }),
        r.0 <= rs.len(), r.1 == endpoint(a, rs@),
))]
fn input_slot(a: Atom, rs: &[Interval]) -> (usize, Interval) {
    let (tag, value) = key(a);
    let (_, [slot, lo, hi]) = generated_validation::omega_interval_source([tag, value, rs.len() as u64]);
    let i = slot as usize;
    (i, if i != rs.len() { rs[i] } else { Interval { lo, hi } })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == endpoint(a, rs@),
))]
pub(crate) fn input_range(a: Atom, rs: &[Interval]) -> Interval {
    input_slot(a, rs).1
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
        changed == (final(rs)@ != old(rs)@),
        forall|i: int| 0 <= i < final(rs).len() ==> #[trigger] final(rs)@[i] ==
            restricted(edge, old(rs)@, i),
        forall|xs: Seq<u64>| #[trigger] in_ranges(xs, old(rs)@) && allowed_input(edge, xs)
            ==> in_ranges(xs, final(rs)@),
))]
fn relax_input(edge: (Atom, Atom), rs: &mut [Interval]) -> bool {
    let (a, b) = edge;
    let (left, x) = input_slot(a, rs);
    let (right, y) = input_slot(b, rs);
    let n = rs.len() as u64;
    let (_, [i, j, lo, hi]) = generated_scout::omega_tighten([
        left as u64, x.lo, x.hi, right as u64, y.lo, y.hi, n,
    ]);
    if i != n { rs[i as usize] = Interval { lo, hi }; }
    if j != n { rs[j as usize] = Interval { lo, hi }; }
    #[cfg(verus_keep_ghost)]
    proof! {
        if i != n { assert(rs@[i as int].hi < old(rs)@[i as int].hi); }
        if j != n { assert(rs@[j as int].lo > old(rs)@[j as int].lo); }
        assert forall|xs: Seq<u64>| #[trigger] in_ranges(xs, old(rs)@) && allowed_input(edge, xs)
            implies in_ranges(xs, rs@) by {
            if let Atom::Param(i) = a { if i < rs.len() { assert(x.lo <= xs[i as int] <= x.hi); } }
            if let Atom::Param(j) = b { if j < rs.len() { assert(y.lo <= xs[j as int] <= y.hi); } }
            assert forall|i: int| 0 <= i < xs.len() implies
                rs@[i].lo <= #[trigger] xs[i] <= rs@[i].hi by {}
        }
    }
    i != n || j != n
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires pos <= edges.len(),
    ensures r.is_none() == (pos == edges.len()),
        r.is_some() ==> r.unwrap().0 == edges@[pos as int] && r.unwrap().1 == pos + 1,
))]
pub(crate) fn range_edge(edges: &[Edge], pos: usize) -> Option<(Edge,usize)> {
    let Some((slot,_,_,next)) = node_step(0,pos,edges.len(),0) else { return None };
    Some((edges[slot],next))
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
    loop {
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
        let Some((edge,next)) = range_edge(edges,i) else { return changed };
        changed |= relax_input(edge, rs);
        i = next;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ext_equal(rs@, sweep_prefix(edges@, old(rs)@, i as int))); }
    }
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

// Both consumers start at phase zero. A restart returns an empty slice.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires phase <= 2,
    ensures
        r.is_none() == (left == 0 || ((phase >= 1 || pre.len() == 0)
            && (phase == 2 || guards.len() == 0) && (left <= 1 || !changed))),
        r.is_some() ==> {
            let (next, remaining, carry, edges) = r.unwrap();
            &&& next <= 2
            &&& if phase == 0 && pre.len() > 0 {
                next == 1 && remaining == left && carry == changed && edges@ == pre@
            } else if phase < 2 && guards.len() > 0 {
                next == 2 && remaining == left && carry == changed && edges@ == guards@
            } else {
                next == 0 && remaining + 1 == left && !carry && edges.len() == 0
            }
        },
))]
pub(crate) fn range_step<'a>(left: usize, phase: usize, pre: &'a [Edge], guards: &'a [Edge],
    changed: bool) -> Option<(usize,usize,bool,&'a [Edge])>
{
    let lists: [&[Edge]; 3] = [&[],pre,guards];
    let (_, [next, remaining, carry]) = generated_scout::omega_sweep([
        left as u64, phase as u64, pre.len() as u64, guards.len() as u64, changed as u64,
    ]);
    if next == 3 { return None; }
    Some((next as usize, remaining as usize, carry == 1, lists[next as usize]))
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(rs).len() == old(rs).len(),
        final(rs)@ == passes(pre@, guards@, old(rs)@, old(rs).len() as int),
        retains_both(old(rs)@, final(rs)@, pre@, guards@),
))]
pub(crate) fn propagate(pre: &[(Atom, Atom)], guards: &[(Atom, Atom)], rs: &mut [Interval]) {
    let mut left = rs.len();
    let mut phase = 0;
    let mut changed = false;
    #[cfg(verus_keep_ghost)]
    let mut start: Ghost<Seq<Interval>> = verus_exec_expr!(Ghost(rs@));
    loop {
        #[cfg(verus_keep_ghost)]
        verus_builtin::invariant([
            phase <= 2,
            verus_proof_expr!(rs.len() == old(rs).len() && start@.len() == rs.len()),
            verus_proof_expr!(retains_both(old(rs)@, rs@, pre@, guards@)),
            verus_proof_expr!(!changed ==> rs@ == start@),
            verus_proof_expr!(rs@ == sweep_prefix(guards@, sweep_prefix(pre@, start@,
                if phase == 0 { 0 } else { pre.len() as int }),
                if phase == 2 { guards.len() as int } else { 0 })),
            verus_proof_expr!(passes(pre@, guards@, start@, left as int) ==
                passes(pre@, guards@, old(rs)@, old(rs).len() as int)),
            verus_proof_expr!(left == 0 ==> rs@ == start@),
        ]);
        #[cfg(verus_keep_ghost)]
        verus_builtin::decreases((left, 2 - phase));
        let Some((next, remaining, carry, edges)) = range_step(left,phase,pre,guards,changed) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if left > 1 { stable_pass(pre@, guards@, start@, left as int); }
                if left == 1 { reveal_with_fuel(passes, 2); }
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        if next == 0 { start = verus_exec_expr!(Ghost(rs@)); }
        let updated = relax_list(edges, rs);
        changed = carry || updated;
        phase = next;
        left = remaining;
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
    ensures node_slots(n,r.0.tag,r.0.args), (r.1[0] != 0) == (prefix <= i && limb_sources(n).is_some()),
        r.1[0] != 0 ==> r.1 == record_key(n),
))]
fn trace_entry(n: Node, i: usize, prefix: usize) -> (TraceOperands, NodeKey) {
    let p = n.trace_operands();
    let row = operand_record([p.tag, i as u64, prefix as u64, 0,0,0,0,0,0,0,0], p.args);
    let k = generated_ssa::omega_trace_key(row).1;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(record_key); if k[0] != 0 { assert(ext_equal(k, record_key(n))); } }
    (p,k)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires nodes.len() <= 4096,
    ensures r.len() == nodes.len(),
        forall|j:int| 0 <= j < nodes.len() ==> {
            let row = #[trigger] r@[j];
            row.plans(nodes[j], j < prefix, repeated_word(nodes@, prefix, j))
        },
))]
pub(crate) fn trace_nodes(nodes: &[Node], prefix: usize) -> Vec<TraceStep> {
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
            return out;
        };
        let (plan, k) = trace_entry(nodes[index], id, prefix);
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<(NodeKey,usize)>> = verus_exec_expr!(Ghost(words.entries()));
        let first = words.first_if(k, k[0], id);
        #[cfg(verus_keep_ghost)]
        proof! {
            if k[0] != 0 && exists|r:int| 0 <= r < before@.len() && before@[r].0 == k {
                let r = choose|r:int| 0 <= r < before@.len() && before@[r] == (k,first);
                assert(first < i);
            }
            history_step(nodes@, prefix, i, k, before@, words.entries(), first < i);
        }
        out.push(plan.step(predicate, id, first));
        i = next;
    }
}
