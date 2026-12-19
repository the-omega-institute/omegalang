//! OC01 emission from the checked SSA. The proof producer is
//! untrusted. L0 rebuilds every input clause independently from the circuit.
use crate::{
    Result,
    column::{self, BitPlan},
    emit::push_decimal,
    front::{Atom, Bound, Countdown, Function, Node, Op},
};
use std::collections::{BTreeMap, BTreeSet};

type Wire = u16;
type Word = [Wire; 64];
// Borrows for (middle - low, high - middle, high - low) and the
// corresponding input bits. Only used to propose LRAT deductions.
struct OrderBit {
    borrow: [Wire; 3],
    inputs: [Wire; 3],
}
const F: Wire = 1;
const T: Wire = 2;
const GAP: &str = "PROOF_GAP: OC01 wire capacity";
const BAD_PLAN: &str = "PROOF_GAP: invalid OC01 gate plan";

enum Lane {
    Binary(Op),
    Limb(Op, bool, Wire),
    Ordered,
    Violation,
}

pub struct Bundle {
    pub substitution: Option<Substitution>,
    pub ocirc: Vec<u8>,
    pub witness: Vec<u8>,
    pub lrat: Vec<u8>,
    pub countdown_bound: Option<u64>,
    pub active: Wire,
    pub result: Vec<Vec<Wire>>,
    pub fallback: Vec<Vec<Wire>>,
}

pub struct Substitution {
    pub before: Vec<u8>,
    pub plan: Vec<u8>,
    pub lemma: Vec<u8>,
    pub lrat: Vec<u8>,
    pub sites: usize,
    pub active: Wire,
    pub result: Vec<Vec<Wire>>,
    pub fallback: Vec<Vec<Wire>>,
}

pub const LEMMA_WITNESS: &[u8] = &[0];

#[derive(Default)]
pub(crate) struct Circuit {
    compact: bool,
    pub(crate) inputs: Wire,
    gates: Vec<(Wire, Wire)>,
    intern: BTreeMap<(Wire, Wire), Wire>,
    inverses: BTreeMap<Wire, Wire>,
    faults: BTreeSet<Wire>,
    choices: BTreeMap<Atom, (Wire, Atom, Atom)>,
    call_goals: BTreeMap<Wire, Atom>,
    reflexive: BTreeMap<Wire, Word>,
    // Outgoing carry and borrow followed by the three local split wires.
    debits: Vec<[Wire; 5]>,
    sites: BTreeMap<Wire, [Wire; 5]>,
}
impl Circuit {
    // verus-boundary cb656e60349257e4fc61ee1d76de5b987a008b54d6eb3042dbc555ae9d86aea7 Translate a pair of SSA wire handles to a shared OC01 NAND record.
    pub(crate) fn nand(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        let key = crate::column::wire_key(a, b);
        let cached = self.intern.get(&key).copied().unwrap_or(0);
        let z = crate::column::wire_slot(self.inputs, self.gates.len(), key, cached).ok_or(GAP)?;
        if cached != 0 {
            return Ok(z);
        }
        self.gates.push(key);
        self.intern.insert(key, z);
        if a == b {
            self.inverses.insert(a, z);
            self.inverses.insert(z, a);
        }
        Ok(z)
    }
    // verus-boundary 56c217e9130f9b320df720f2b3228d5f424d3441f8a5dc1104a3e890e824ea8f Resolve generated gate slots using the OC01 wire and complement caches.
    fn gate(&mut self, op: u8, a: Wire, b: Wire) -> Result<Wire> {
        let plan = crate::column::gate_plan(op, a, b);
        let mut slots = [0, a, b, 0, 0, 0, 0];
        let mut last = 2;
        for pair in plan.chunks_exact(2) {
            let (l, r) = (pair[0] as usize, pair[1] as usize);
            if (l, r) == (0, 0) {
                break;
            }
            let (x, y) = (slots[l], slots[r]);
            let z = match (l, r) {
                (0, _) => y,
                (_, 0) => {
                    let cached = self.inverses.get(&x).copied().unwrap_or(0);
                    match crate::column::inverse(x, cached) {
                        Some(wire) => wire,
                        None => self.nand(x, x)?,
                    }
                }
                _ => self.nand(x, y)?,
            };
            last += 1;
            slots[last] = z;
        }
        let z = slots[last];
        if let Some(site) = column::xor_site(op, last, a, b, slots[3], slots[4], z) {
            self.sites.insert(site[0], site);
        }
        Ok(z)
    }
    // verus-boundary 7b6b13c88f579daad2eebd06ce0c70f8b21e7a0a1e625f8deddc51ae74e7392c Encode a complemented Boolean wire with a tied NAND input.
    fn not(&mut self, a: Wire) -> Result<Wire> {
        self.gate(0, a, a)
    }
    // verus-boundary da3880ca725505040e21094310f09f42f872dd90827e338ad23601d5c371bc78 Translate a Boolean conjunction to OC01 wire references.
    fn and(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.gate(1, a, b)
    }
    // verus-boundary 1d20be0df91b2196b121f42f935afc192e6113623d0552cf7b926d2167656be8 Translate a Boolean disjunction to OC01 wire references.
    fn or(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.gate(2, a, b)
    }
    // verus-boundary 313ecb9f8e46c8dd4608a50138b12fe34bf0672ceb51c6b4d2924786df73d052 Read only earlier slots and append each selected gate through the OC01 cache.
    pub(crate) fn bits(&mut self, plan: &BitPlan, x: Wire, y: Wire, input: Wire) -> Result<(Wire, Wire)> {
        let mut slots = [F; 11];
        slots[1..4].copy_from_slice(&[x, y, input]);
        for (i, gate) in plan[2..].chunks_exact(3).enumerate() {
            let next = 4 + i;
            if gate[0] > 4 || gate[1] >= next as u64 || gate[2] >= next as u64 {
                return Err(BAD_PLAN.into());
            }
            if gate[0] != 4 {
                slots[next] = self.gate(gate[0] as u8, slots[gate[1] as usize], slots[gate[2] as usize])?;
            }
        }
        if plan[0] > 10 || plan[1] > 10 {
            return Err(BAD_PLAN.into());
        }
        Ok((slots[plan[0] as usize], slots[plan[1] as usize]))
    }
    // verus-boundary 6e439c4609d429993f7d253f4f64fae721e3b2737041713b4a39666d5dd08bb8 Pack SSA operands, thread the chosen flag through 64 positions and collect the selected outputs.
    fn lane(&mut self, left: Word, right: Word, kind: Lane) -> Result<(Word, Wire)> {
        let (mode, sub, high, input) = match kind {
            Lane::Binary(op) => (0, op == Op::Sub, false, F),
            Lane::Limb(op, high, carry) => (1, op == Op::Sub, high, carry),
            Lane::Ordered => (2, false, false, F),
            Lane::Violation => (3, false, false, F),
        };
        let [l, r, initial, minus, only, invert, compact] =
            column::finite_lane(mode, sub, high, self.compact);
        let words = [&left, &right];
        let (a, b) = (words[l as usize], words[r as usize]);
        let mut flag = [F, input][initial as usize];
        let mut out = [F; 64];
        if compact == 1 {
            for (&x, &y) in a.iter().zip(b) {
                let plan = column::borrow_gates(x, y, flag);
                if plan[0] == 0 {
                    continue;
                }
                let mut slots = [0, x, y, flag, 0, 0, 0, 0, 0];
                for (i, pair) in plan.chunks_exact(2).enumerate() {
                    slots[4 + i] = self.nand(slots[pair[0] as usize], slots[pair[1] as usize])?;
                }
                flag = slots[8];
            }
        } else {
            let plan = column::ripple_plan(minus == 1, only == 1);
            for i in 0..64 {
                (out[i], flag) = self.bits(&plan, a[i], b[i], flag)?;
            }
        }
        if invert == 1 {
            flag = self.not(flag)?;
        }
        if only == 1 {
            out[0] = flag;
        }
        Ok((out, flag))
    }
    // verus-boundary 729721920b72e6a075d916aa3b0cc83ac2c8358229e5854276aa709c321cb7e5 Return the generated non-strict comparison wire.
    fn cmp(&mut self, left: Word, right: Word) -> Result<Wire> {
        Ok(self.lane(left, right, Lane::Ordered)?.1)
    }
    // verus-boundary 433f00050506b9ba56d3092848b40c36eb0d8b329b0ffb0328891c570069e576 Derive subtraction and call bounds on the original borrow gates without adding filter assumptions.
    fn order_bits(&mut self, f: &Function) -> Result<Vec<OrderBit>> {
        let mut steps = Vec::new();
        let mut done = BTreeSet::new();
        let values = Values::default();
        for (low, high) in crate::proof::order_targets(f) {
            let Some(path) = crate::proof::order_path(f, low, high) else { continue };
            let plan = column::ripple_plan(true, true);
            for edge in path.windows(2).skip(1) {
                let (mid, end) = (edge[0], edge[1]);
                if !done.insert((low, mid, end)) {
                    continue;
                }
                let [a, b, c] = [low, mid, end].map(|x| values.word(x));
                let mut borrow = [F; 3];
                for i in 0..64 {
                    let inputs = [a[i], b[i], c[i]];
                    for (slot, (x, y)) in borrow.iter_mut().zip([(b[i], a[i]), (c[i], b[i]), (c[i], a[i])]) {
                        *slot = self.bits(&plan, x, y, *slot)?.1;
                    }
                    steps.push(OrderBit { borrow, inputs });
                }
            }
        }
        Ok(steps)
    }
    // verus-boundary 9b0cf935cae97b8add9d942db60d932803641c0378f4576638a36a79044b4697 Resolve the existing ripple wires for each checked sum and matching subtraction.
    fn debit_bits(&mut self, f: &Function, values: &Values) -> Result<()> {
        let inputs = std::cell::OnceCell::new();
        for (i, &node) in f.nodes.iter().enumerate() {
            let Some(other) = column::remainder(&f.nodes[..i], node) else { continue };
            let Node::Binary(_, sum, paid) = node else { return Err(BAD_PLAN.into()) };
            // Keep the ordinary proof when the unguarded bounds already suffice.
            let limits = inputs.get_or_init(|| crate::proof::input_ranges(f));
            let [a, b] = [other, paid].map(|x| crate::proof::input_range(x, limits));
            let (_, total) = column::arithmetic_bound(Op::Add, None, a, b, 0, false);
            if column::covered((paid, b.hi), (sum, total.lo), false, false, 0) {
                continue;
            }
            let (x, y) = (values.word(other), values.word(paid));
            let (add, sub) = column::debit_plans();
            let (mut carry, mut borrow) = (F, F);
            for (a, b) in x.into_iter().zip(y) {
                let incoming = carry;
                let (sum, next) = self.bits(&add, a, b, incoming)?;
                carry = next;
                borrow = self.bits(&sub, sum, b, borrow)?.1;
                self.debits.push([carry, borrow, a, b, incoming]);
            }
        }
        Ok(())
    }
    // verus-boundary 1af738d145b7c87df454d79127af411d6e700d7ed69e292638e004e2accf7962 Translate a list of input comparisons to a conjunction wire.
    fn guard(&mut self, tests: &[Bound], values: &Values) -> Result<Wire> {
        let mut enabled = T;
        for &(a, b) in tests {
            let ok = self.cmp(values.word(a), values.word(b))?;
            enabled = self.and(enabled, ok)?;
        }
        Ok(enabled)
    }
    // verus-boundary 621e9710daac603f36b2cf50c8d36f0c5d4a032e849928ee86bbf1349ada9cbf Store each live wire and the selected source for its LRAT proof.
    fn record(&mut self, wire: Wire, check: Option<(Bound, &Values)>) {
        let (same, choice) = check.map_or((false, false), |((a, b), _)| {
            (a == b, self.choices.contains_key(&a))
        });
        match (column::collect(wire, same, choice), check) {
            (0, _) => return,
            (2, Some(((a, _), values))) => { self.reflexive.insert(wire, values.word(a)); }
            (3, Some(((a, _), _))) => { self.call_goals.insert(wire, a); }
            _ => {}
        }
        self.faults.insert(wire);
    }
    // verus-boundary d87afa864c5a37044a128cfa641b9e0fea0c21eb5bc89b3ae626b29d883dc4b9 Gate a violation on the selected branch before recording it.
    fn fault(&mut self, branch: Wire, violation: Wire) -> Result<()> {
        let wire = self.and(branch, violation)?;
        self.record(wire, None);
        Ok(())
    }
    // Retain both mismatch directions, even when the front end interned
    // the postcondition and the returned value into one SSA node.
    // verus-boundary be11145a1e681c147dde34f9b27dbb3d2925ff6c98ebee4fea4fe6c2cdc73be5 Encode per-bit equality violations for one SSA exit.
    fn post(&mut self, branch: Wire, tests: &[Bound], values: &Values) -> Result<()> {
        let plan = column::branch_plan(true);
        for &(a, b) in tests {
            for (x, y) in values.word(a).into_iter().zip(values.word(b)) {
                let (left, right) = self.bits(&plan, x, y, branch)?;
                self.record(left, None);
                self.record(right, None);
            }
        }
        Ok(())
    }
    // verus-boundary 38499d33ebd3892e3cc30923c084372f457edbe70660f6779f92eb825564aa91 Execute one ordered SSA operation and store the selected output and proof inputs.
    fn node(
        &mut self, node: Node, predicate: bool, checks: usize, wires: &[Wire; 4], values: &mut Values,
    ) -> Result<()> {
        let ([x, y, c, d], [kind, sub, high, branch, save]) =
            column::circuit_node(node, predicate, checks);
        let op = [Op::Add, Op::Sub][sub as usize];
        let (out, flag) = match kind {
            1 => self.lane(values.word(x), values.word(y), Lane::Binary(op))?,
            2 => self.lane(values.word(x), values.word(y),
                Lane::Limb(op, high == 1, values.word(c)[0]))?,
            3 => {
                let cond = self.cmp(values.word(x), values.word(y))?;
                if save == 1 {
                    self.choices.insert(Atom::Temp(values.0.len()), (cond, c, d));
                }
                let plan = column::branch_plan(false);
                let (a, b) = (values.word(c), values.word(d));
                let mut out = [F; 64];
                for i in 0..64 {
                    out[i] = self.bits(&plan, a[i], b[i], cond)?.0;
                }
                (out, F)
            }
            _ => return Err(GAP.into()),
        };
        if branch != 0 {
            // A same-source subtraction has the same borrow chain as x <= x.
            let goal = self.and(wires[branch as usize], flag)?;
            self.record(goal, node.zero_source().map(|_| ((x, y), &*values)));
        }
        values.0.push(out);
        Ok(())
    }

    // verus-boundary d68f51a1dad25f0b18e0a41bb524b1aeab3a0ed60a94bd6f022b7cfb654557cd Traverse selected slices and connect the generated obligations to real circuit wires.
    pub(crate) fn lower(&mut self, f: &Function) -> Result<(Wire, Wire, Values)> {
        let checks = f.checks.len();
        let [inputs, steps @ ..] = column::obligations(f.inputs, f.predicate_len, f.nodes.len(), checks);
        if inputs == 0 {
            return Err(GAP.into());
        }
        self.inputs = (inputs * 64) as Wire;
        let mut values = Values::default();
        let lists = [&f.requires, &f.guard, &f.post, &f.otherwise];
        // Filter, active, inactive, disjunction of failed guards.
        let mut wires = [F; 4];
        for &[action, x, y] in steps.as_chunks::<3>().0 {
            let (a, b) = (x as usize, y as usize);
            match action {
                0 => {}
                1 | 6 => {
                    for &node in &f.nodes[a..b] {
                        self.node(node, action == 1, checks, &wires, &mut values)?;
                    }
                }
                2 => wires[b] = self.guard(lists[a], &values)?,
                3 => wires[b] = self.not(wires[a])?,
                4 => {
                    for &(x, y) in lists[a] {
                        let (_, bad) = self.lane(values.word(x), values.word(y), Lane::Violation)?;
                        wires[3] = self.or(wires[3], bad)?;
                        self.fault(wires[b], bad)?;
                    }
                }
                5 => {
                    let absent = self.not(wires[a])?;
                    self.fault(wires[b], absent)?;
                }
                7 => {
                    for &(x, y) in f.checks.keys() {
                        let (_, bad) = self.lane(values.word(x), values.word(y), Lane::Violation)?;
                        let goal = self.and(wires[b], bad)?;
                        self.record(goal, Some(((x, y), &values)));
                    }
                }
                8 => self.post(wires[b], lists[a], &values)?,
                _ => return Err(BAD_PLAN.into()),
            }
        }
        Ok((wires[0], wires[1], values))
    }

    // A second, independent lane ranges over all states in the strengthened
    // invariant. The initial precondition need not hold after a subtraction.
    // verus-boundary ba992b3704565544dc150f23ff592cdcbd048afc5a76dae25c324ca7b22c05ff Connect the generated loop schedule to independent input and state wires.
    pub(crate) fn countdown(
        &mut self,
        f: &Function,
        c: Countdown,
        bound: u64,
    ) -> Result<(Wire, Wire, Word, Word)> {
        let [inputs, limit, next, stopped, steps @ ..] = column::induction(bound, c.invariant);
        self.inputs = inputs as Wire;
        let values = Values::default();
        let constant = |n| values.word(Atom::Const(n));
        let mut words = [
            values.word(Atom::Param(0)), values.word(Atom::Param(1)), constant(limit),
            constant(c.guard), constant(c.step), constant(c.exit), [F; 64],
        ];
        let mut filter = self.guard(&f.requires, &values)?;
        let mut branches = [T, F, F];
        for &[action, left, right, on] in steps.as_chunks::<4>().0 {
            let (a, b, gate) = (left as usize, right as usize, on as usize);
            match action {
                1 => {
                    let enabled = self.cmp(words[a], words[b])?;
                    filter = self.and(filter, enabled)?;
                }
                2 => branches[gate] = self.cmp(words[a], words[b])?,
                3 | 4 => {
                    let test = self.cmp(words[a], words[b])?;
                    let bad = if action == 4 { self.not(test)? } else { test };
                    self.fault(branches[gate], bad)?;
                }
                5 => {
                    let (out, borrow) = self.lane(words[a], words[b], Lane::Binary(Op::Sub))?;
                    words[next as usize] = out;
                    self.fault(branches[gate], borrow)?;
                }
                6 => branches[b] = self.not(branches[a])?,
                _ => return Err(BAD_PLAN.into()),
            }
        }
        Ok((filter, branches[1], words[next as usize], words[stopped as usize]))
    }

    // verus-boundary 683add4cf2512050def81ca24bd73bd7ec8f409450e73ecd1ef362ee72a2487b Combine the violation wires into the OC01 output.
    pub(crate) fn violation(&mut self) -> Result<Wire> {
        let mut bad = F;
        for v in self.faults.clone() {
            bad = self.or(bad, v)?;
        }
        Ok(bad)
    }
    // verus-boundary c895fcd8a18f90c78366120f3c761e0e69e9bb819fd601d73bb7965ada2b3390 Check the gate count and supply the ordered NAND list and output wires to the verified OC01 writer.
    pub(crate) fn bytes(&self, filter: Wire, bad: Wire) -> Vec<u8> {
        assert!(self.gates.len() <= u16::MAX as usize);
        column::circuit_bytes(self.inputs, &self.gates, filter, bad)
    }

    // Drop internal NANDs only when no retained consumer or public output
    // still uses them. Other gates keep their original operation.
    // verus-boundary b703741445f45a4c3c6fed39b5f20e94dc19d126848c1180ac19b76eb481f606 Serialize an untrusted OC01 proposal and the OS01 table for independent L0 validation.
    fn replace(&self, roots: &[Wire], sites: &[[Wire; 5]]) -> Result<(Self, Vec<Wire>, Vec<u8>)> {
        let first = self.inputs as usize + 3;
        // A single table holds demand, then the chosen action, then the
        // final image. Only the two private wires of a site can be dropped.
        let mut images = vec![column::REBUILD; first + self.gates.len()];
        for &[_, _, neg, taut, _] in sites {
            images[neg as usize] = 0;
            images[taut as usize] = 0;
        }
        for &root in roots.iter().chain(&self.faults) {
            images[root as usize] = column::REBUILD;
        }
        let mut images = column::replacement_modes(first, &self.gates, sites, images)
            .ok_or_else(|| BAD_PLAN.to_string())?;
        let mut dest = Self {
            inputs: self.inputs,
            ..Self::default()
        };
        for (i, image) in images[..first].iter_mut().enumerate() {
            *image = i as Wire;
        }
        for (i, &(a, b)) in self.gates.iter().enumerate() {
            let z = first + i;
            if images[z] == column::REBUILD {
                images[z] = dest.nand(images[a as usize], images[b as usize])?;
            }
        }
        let plan = column::substitution_bytes(&images[first..], sites);
        Ok((dest, images, plan))
    }
}
#[derive(Default)]
pub(crate) struct Values(Vec<Word>);
impl Values {
    // verus-boundary 50e17721ebc07caf34791b563896196826f6015a5e8e8e0467b08d837e540b61 Map each SSA operand to its ordered OC01 bit wires.
    fn word(&self, a: Atom) -> Word {
        match a {
            Atom::Param(i) => std::array::from_fn(|j| (3 + i * 64 + j) as Wire),
            Atom::Const(n) => std::array::from_fn(|j| if n & (1 << j) == 0 { F } else { T }),
            Atom::Temp(i) => self.0[i],
        }
    }
}

#[derive(Clone, Copy)]
enum Split<'a> {
    Inputs(&'a [Wire], usize),
    Comparison(usize, usize),
    Choice(&'a Circuit, Atom),
}

struct Branch<'a> {
    negative: Split<'a>,
    lit: i32,
    first: usize,
    comparisons: usize,
}

// A fixed clause order lets L0 rederive IDs without accepting a compiler CNF.
pub(crate) struct Cnf {
    clauses: Vec<[i32; 3]>,
    incident: Vec<[Vec<u32>; 2]>,
    units: Vec<u32>,
    learned: BTreeMap<usize, usize>,
}
impl Cnf {
    // verus-boundary 836a8df1bd1f76c5f0791aba0675597ab306867d49bc742e278e6cf61441a451 Index outgoing proof clauses by occurrence and clause number.
    fn push(&mut self, clause: [i32; 3]) {
        // Three clauses per gate plus four units and at most 16384 learned rows.
        let id = self.clauses.len() as u32;
        let (unit, width) = column::clause_arity(clause[1], clause[2]);
        if unit {
            self.units.push(id);
        }
        for &lit in &clause[..width] {
            self.incident[lit.unsigned_abs() as usize][column::occurrence(lit)].push(id);
        }
        self.clauses.push(clause);
    }
    // verus-boundary f35a14cd386efae41710ed6162e060c057d0f217150520494bc1ee83611c3781 Translate OC01 to the numbered clauses used by the LRAT wire protocol.
    pub(crate) fn from(c: &Circuit, filter: Wire, bad: Wire) -> Self {
        let mut cnf = Self {
            clauses: vec![],
            incident: vec![[vec![], vec![]]; 3 + c.inputs as usize + c.gates.len()],
            units: vec![],
            learned: BTreeMap::new(),
        };
        let [f, t, filter, bad] = column::cnf_units(filter, bad);
        cnf.push([f, 0, 0]);
        cnf.push([t, 0, 0]);
        for (i, &(a, b)) in c.gates.iter().enumerate() {
            let z = (i + c.inputs as usize + 3) as Wire;
            for row in column::nand_clauses(a, b, z) {
                cnf.push(row);
            }
        }
        cnf.push([filter, 0, 0]);
        cnf.push([bad, 0, 0]);
        cnf
    }
    // verus-boundary 66df5c390559b703510060b6fe39b41465128f00b72c934cb1b41b7ee6a0f884 Translate the propagation trace to LRAT hints or return the cached literal states for splitting.
    pub(crate) fn propagate(&self, assumed: &[i32]) -> std::result::Result<Vec<usize>, Vec<[u8; 2]>> {
        let mut values = vec![column::assigned(false, 0); self.incident.len()];
        values[0] = column::assigned(true, 0);
        let mut queue = self.units.clone();
        let enqueue = |queue: &mut Vec<u32>, i: usize, state: [u8; 2]| {
            queue.extend_from_slice(&self.incident[i][column::wake(state[0])]);
        };
        for &lit in assumed {
            let i = lit.unsigned_abs() as usize;
            values[i] = column::assigned(false, lit);
        }
        // All assumptions take effect before the first queued clause is read.
        for &lit in assumed {
            let i = lit.unsigned_abs() as usize;
            enqueue(&mut queue, i, values[i]);
        }
        let mut trail = Vec::new();
        let mut cursor = 0;
        while cursor < queue.len() {
            let id = queue[cursor] as usize;
            cursor += 1;
            let clause = self.clauses[id];
            let state = |lit: i32| values[lit.unsigned_abs() as usize][column::occurrence(lit)] as u64;
            let (position, unit) = column::propagation(clause, clause.map(state));
            if position == 4 {
                continue;
            }
            let v = unit.unsigned_abs() as usize;
            trail.push((v, id));
            if position == 0 {
                // Start with the conflict and retain the reasons for every
                // falsified literal it depends on, in propagation order.
                let mut needed = vec![false; values.len()];
                needed[0] = true;
                let mut hints = vec![];
                let [backward, restore, _] = column::trace(0, 0);
                let mut steps = trail.into_iter();
                while let Some((variable, reason)) = if backward == 1 { steps.next_back() } else { steps.next() } {
                    let learned = self.learned.get(&reason).copied().unwrap_or(0);
                    let hint = column::reason(needed[variable], reason, learned);
                    if hint != 0 {
                        hints.push(hint);
                        for lit in self.clauses[reason] {
                            needed[lit.unsigned_abs() as usize] = true;
                        }
                    }
                }
                if restore == 1 {
                    hints.reverse();
                }
                return Ok(hints);
            }
            values[v] = column::assigned(false, unit);
            enqueue(&mut queue, v, values[v]);
        }
        Err(values)
    }

    // verus-boundary acafc5ea605edab7c13d63d49eecbad775594f1849c6091bd4ce9fdd36f04f91 Trace the supplied goal wires backwards and retain only open input dependencies.
    fn live_inputs(c: &Circuit, states: &[[u8; 2]], roots: impl Iterator<Item = Wire>) -> Vec<Wire> {
        let end = 3 + c.inputs as usize;
        let mut live = vec![false; states.len()];
        for wire in roots {
            live[wire as usize] = true;
        }
        for (i, &(a, b)) in c.gates.iter().enumerate().rev() {
            if live[end + i] {
                live[a as usize] = true;
                live[b as usize] = true;
            }
        }
        (3..end).filter(|&i| column::focus(false, live[i], states[i][0]))
            .map(|i| i as Wire).collect()
    }

// verus-boundary fde0e39659be84271b350ef79a4f05ec889292af65593f0fbe365ec6e1c423b9 Store one pending sibling per added assumption and restore the caller's prefix on every exit.
    fn derive(&self, assumed: &mut Vec<i32>, mut source: Split<'_>, proof: &mut Lrat) -> Result<usize> {
        use column::Resume;
        let base = assumed.len();
        let mut stack = Vec::<Branch>::new();
        // A known comparison can come from propagation, without a branch
        // assumption. Keep its dependencies until we leave this path.
        let mut comparisons = Vec::new();
        // Only one choice leaf is active at a time. Comparison frames
        // retain a prefix length, so siblings share the same input list.
        let mut priority = Vec::new();
        let result = (|| 'visit: loop {
            let outcome = self.propagate(assumed);
            let mut id = loop {
                let states = outcome.as_ref().err();
                use column::Probe;
                let request = match source {
                    Split::Choice(..) => column::probe(0, 0, 0),
                    Split::Inputs(list, end) => column::probe(1, list.len(), end),
                    Split::Comparison(n, end) => column::probe(2, n, end),
                };
                let item = match (request, source) {
                    (Probe::Choice, Split::Choice(c, atom)) => c.choices.get(&atom).map(|&(bit, yes, no)| {
                        comparisons.push(bit);
                        (bit, [Split::Choice(c, yes), Split::Choice(c, no)])
                    }),
                    (Probe::Listed(i), Split::Inputs(list, end)) =>
                        Some((list[i], [Split::Inputs(&list[..i], end); 2])),
                    (Probe::Comparison(i), Split::Comparison(_, end)) =>
                        Some((priority[i], [Split::Comparison(i, end); 2])),
                    (Probe::Sweep(start, end), _) => states.and_then(|values|
                        column::open_input(&self.incident, values, start, end)
                            .map(|i| (i, [Split::Inputs(&[], i as usize); 2]))),
                    (Probe::Empty, _) => None,
                    _ => unreachable!(),
                };
                let bit = item.map_or(0, |(wire, _)| wire);
                let value = states.map_or(1, |values| values[bit as usize][0]);
                let (action, signs) = column::rup_split(outcome.is_ok(), item.is_some(),
                    matches!(source, Split::Choice(..)), value == 2, value == 0, assumed.len(), bit);
                match action {
                    0 => return Err("PROOF_GAP: no RUP conflict".into()),
                    1 => break proof.append(assumed, outcome.unwrap())?,
                    2 | 3 => source = item.unwrap().1[action as usize - 2],
                    4 => {
                        let [positive, negative] = item.unwrap().1;
                        stack.push(Branch { negative, lit: signs[1], first: 0, comparisons: comparisons.len() });
                        assumed.push(signs[0]);
                        source = positive;
                        continue 'visit;
                    }
                    6 => {
                        let Split::Choice(c, _) = source else { unreachable!() };
                        priority = Self::live_inputs(c, states.unwrap(), comparisons.iter().copied());
                        source = Split::Comparison(priority.len(), 3 + c.inputs as usize);
                    }
                    _ => return Err("PROOF_GAP: RUP clause width".into()),
                }
            };
            loop {
                let prior = stack.last().map_or(0, |frame| frame.first);
                match column::resume(stack.len(), prior, id) {
                    Resume::Done(root) => return Ok(root),
                    Resume::Negative(first) => {
                        let frame = stack.last_mut().unwrap();
                        frame.first = first;
                        comparisons.truncate(frame.comparisons);
                        *assumed.last_mut().unwrap() = frame.lit;
                        source = frame.negative;
                        continue 'visit;
                    }
                    Resume::Merge(hints) => {
                        stack.pop();
                        assumed.pop();
                        id = proof.append(assumed, hints.to_vec())?;
                    }
                    Resume::Invalid => return Err("PROOF_GAP: invalid RUP reason".into()),
                }
            }
        })();
        assumed.truncate(base);
        result
    }

    // verus-boundary 4132e2a94f243e10e2d0c1e410fd3123591eb60f7437275faf6648c4101dcb0f Index the checked parent clause with its proof ID after any child derivations.
    pub(crate) fn index_lemma<const N: usize>(&mut self, assumed: [i32; N], id: usize) {
        let index = self.clauses.len();
        if column::trace(index, id)[2] == 1 {
            self.learned.insert(index, id);
        }
        let mut row = [0; 3];
        row[..N].copy_from_slice(&assumed.map(column::learned_literal));
        self.push(row);
    }

// verus-boundary 616d901639a97dab16e75e56c98106fba5f37b940a2773dab9a076c688330ee9 Retain direct unit lemmas and pass the input range or bounded loop state to the proof traversal.
    fn proof(&mut self, c: &Circuit, bits: &[Wire], order: &[OrderBit]) -> Result<Vec<u8>> {
        let mut proof = Lrat::new(self.clauses.len());
        let passes = column::proof_passes(bits.len(), order.len(), c.debits.len(),
            c.faults.len(), c.reflexive.len());
        for pass in passes {
            match pass {
                0 => {}
                // Each prefix must satisfy borrow(c-a) -> borrow(b-a) or borrow(c-b).
                // Split only on this bit. The previous prefix is already indexed.
                1 => for step in order {
                    let [ab, bc, ac] = step.borrow.map(i32::from);
                    let assumed = [-ab, -bc, ac];
                    let id = self.derive(&mut assumed.to_vec(), Split::Inputs(&step.inputs, 0), &mut proof)?;
                    self.index_lemma(assumed, id);
                }
                2 => for &[carry, borrow, x, y, incoming] in &c.debits {
                    let Some(pair) = column::debit_assumptions(carry, borrow) else { continue };
                    let split = [x, y, incoming];
                    let id = self.derive(&mut pair.to_vec(), Split::Inputs(&split, 0), &mut proof)?;
                    self.index_lemma(pair, id);
                }
                // A fault without an immediate conflict stays in the violation
                // circuit. Never assume it false without a checked derivation.
                3 => for &goal in &c.faults {
                    let lit = goal as i32;
                    let hints = self.propagate(&[lit]);
                    let choice = c.call_goals.get(&goal);
                    let id = match column::learn(1, hints.is_ok(), choice.is_some()) {
                        1 => proof.append(&[lit], hints.unwrap())?,
                        2 => self.derive(&mut vec![lit], Split::Choice(c, *choice.unwrap()), &mut proof)?,
                        _ => continue,
                    };
                    self.index_lemma([lit], id);
                }
                // A bound on the second argument need not follow from a
                // split on the first. For v <= v each borrow starts with
                // !x & x. Prove the complementary NAND true at each bit,
                // then let propagation carry zero through the original gates.
                4 => for (&goal, word) in &c.reflexive {
                    if column::learn(2, self.propagate(&[goal as i32]).is_ok(), false) != 3 {
                        continue;
                    }
                    for &x in word {
                        let Some(&neg) = c.inverses.get(&x) else { continue };
                        let Some(&nand) = c.intern.get(&crate::column::wire_key(x, neg)) else { continue };
                        let opposite = [-(nand as i32)];
                        let hints = self.propagate(&opposite);
                        if column::learn(3, hints.is_ok(), false) == 1 {
                            let id = proof.append(&opposite, hints.unwrap())?;
                            self.index_lemma([opposite[0]], id);
                        }
                    }
                }
                5 => {
                    let states = match self.propagate(&[]) {
                        Ok(hints) => {
                            proof.append(&[], hints)?;
                            return Ok(proof.text.into_bytes());
                        }
                        Err(states) => states,
                    };
                    // An input can be observable without affecting any unresolved
                    // fault. Keep the full CNF and the fallback over all input bits.
                    let roots = c.faults.iter().copied()
                        .filter(|&w| column::focus(true, false, states[w as usize][0]));
                    let mut priority = Self::live_inputs(c, &states, roots);
                    let first = priority.first().copied().unwrap_or(3);
                    let (stop, end) = column::root_limits(first, c.inputs);
                    // Consume from the back, high bits of the first live word first.
                    let count = priority.partition_point(|&w| (w as usize) < stop);
                    priority.rotate_left(count);
                    self.derive(&mut Vec::new(), Split::Inputs(&priority, end), &mut proof)?;
                }
                6 => {
                    self.derive(&mut Vec::new(), Split::Inputs(bits, 0), &mut proof)?;
                }
                _ => unreachable!(),
            }
        }
        Ok(proof.text.into_bytes())
    }
}

pub(crate) struct Lrat {
    pub(crate) text: String,
    last: usize,
    base: usize,
}

impl Lrat {
    // verus-boundary e5d3ee5b5af1cdac95205157c322e40260ddfc90cf298293e7850aa7a4d58d45 Anchor the proof IDs to the initial clause count.
    pub(crate) fn new(base: usize) -> Self {
        Self { text: String::new(), last: base, base }
    }
    // verus-boundary f3a6bbb21756f0acef663d35a4cb18ce2fdfba883593778ff4a97220abba641f Number all derived clauses against the original CNF and enforce the L0 resource limits.
    pub(crate) fn append(&mut self, assumed: &[i32], hints: Vec<usize>) -> Result<usize> {
        let [status, number] = column::lrat_line(self.base, self.last, assumed.len(), hints.len());
        match status {
            0 => return Err("PROOF_GAP: RUP clause limit".into()),
            2 => return Err("PROOF_GAP: RUP clause width".into()),
            3 => return Err("PROOF_GAP: missing RUP reason".into()),
            _ => {}
        }
        let out = &mut self.text;
        let start = out.len();
        let layout = column::lrat_layout();
        let space = layout[8] as u8 as char;
        for &field in &layout[..8] {
            match field {
                1 => push_decimal(out, number.into(), false),
                2 => for &lit in assumed {
                    let value = column::learned_literal(lit);
                    push_decimal(out, value.unsigned_abs().into(), value < 0);
                    out.push(space);
                },
                3 => for &id in &hints {
                    if !column::lrat_check(id, self.last, 0).0 {
                        out.truncate(start);
                        return Err("PROOF_GAP: invalid RUP reason".into());
                    }
                    out.push(space);
                    push_decimal(out, id as u128, false);
                },
                byte => out.push(byte as u8 as char),
            }
        }
        if !column::lrat_check(0, self.last, out.len()).1 {
            out.truncate(start);
            return Err("PROOF_GAP: LRAT byte limit".into());
        }
        self.last = number as usize;
        Ok(self.last)
    }
}
// The first three gates are XOR(x,x). The final four compare that output
// to wire 1 (false) on all inputs. L0 requires this exact comparator order.
// verus-boundary 9b0b63e66c33a7a3e713f7907758a145f0e45bd7a440bc9343d66c24aed4232a Assemble the fixed comparator and serialize RUP hints for L0.
fn xor_lemma() -> Result<(Vec<u8>, Vec<u8>)> {
    let rule = Circuit {
        inputs: 1,
        gates: vec![(3, 3), (3, 4), (5, 5), (6, 1), (6, 7), (1, 7), (8, 9)],
        ..Circuit::default()
    };
    let proof = Cnf::from(&rule, T, 10).proof(&rule, &[3], &[])?;
    Ok((rule.bytes(T, 10), proof))
}

impl Substitution {
    // verus-boundary 9f7dbd122474f7f3b5f3cd04c68b8eff4a3576e14c157ea32a970e2c304ccf2d Forward serialized proof files to the pinned external kernel.
    pub fn checked<'a>(&'a self, after: &[u8]) -> Result<omegamm0_core::WireMap<'a>> {
        omegamm0_core::verify_substitution(
            &self.before,
            after,
            &self.lemma,
            LEMMA_WITNESS,
            &self.lrat,
            &self.plan,
        )
        .map_err(|e| format!("L0_REJECTED: OS01 substitution {e:?}"))
    }
}

// verus-boundary eb2ef9f73aa24226c1ae0d14e98eaffdf72cb74c9e9b8f11c57bea5e574d8e8d Select a fitting layout, serialize OC01 and LRAT and use checked images for observable wires.
pub fn encode(f: &Function) -> Result<Bundle> {
    let mut c = Circuit::default();
    let witness = column::witness_bytes(&f.witness, f.countdown.is_some());
    let mut countdown_bound = None;
    let mut split = Vec::new();
    let (mut filter, mut active, mut result, mut fallback) = if let Some(loop_spec) = f.countdown {
        crate::proof::validate(f)?;
        let bound = crate::proof::interval(Atom::Param(0), f, &[]).hi;
        let (filter, active, next, state) = c.countdown(f, loop_spec, bound)?;
        countdown_bound = Some(bound);
        // At most 11 state bits for the accepted bound of 1024. The
        // comparator forces all remaining bits to zero during propagation.
        split.extend_from_slice(&state[..(64 - bound.leading_zeros()) as usize]);
        (filter, active, vec![next.to_vec()], vec![state.to_vec()])
    } else {
        // Preserve every fitting layout. Rebuild a full table only once.
        let (filter, active, values) = match c.lower(f) {
            Err(e) if e == GAP && 2 + c.inputs as usize + c.gates.len() == u16::MAX as usize
                && f.nodes.iter().any(|n| matches!(n, Node::Select { .. })) =>
            {
                c = Circuit { compact: true, ..Circuit::default() };
                c.lower(f)?
            }
            other => other?,
        };
        c.debit_bits(f, &values)?;
        let lanes = |args: &[Atom]| args.iter().map(|&a| values.word(a).to_vec()).collect();
        (filter, active, lanes(&f.result), lanes(&f.fallback))
    };
    let mut order = c.order_bits(f)?;
    let mut bad = c.violation()?;
    let mut substitution = None;
    if !c.sites.is_empty() {
        let mut roots = vec![filter, bad, active];
        roots.extend(result.iter().chain(&fallback).flatten().copied());
        roots.extend(c.choices.values().map(|&(w, _, _)| w));
        roots.extend(order.iter().flat_map(|s| s.borrow));
        roots.extend(c.debits.iter().flatten().copied());
        // Recognition keys each site by its output. Keep that order for both passes.
        let sites: Vec<_> = std::mem::take(&mut c.sites).into_values().collect();
        let (mut dest, images, plan) = c.replace(&roots, &sites)?;
        let (lemma, lrat) = xor_lemma()?;
        let sub = Substitution {
            before: c.bytes(filter, bad),
            plan,
            lemma,
            lrat,
            sites: sites.len(),
            active,
            result: result.clone(),
            fallback: fallback.clone(),
        };
        // Proposed wire numbers supply the new header only. Accept every
        // observable wire, including auxiliary LRAT goals, via L0.
        let after = dest.bytes(images[filter as usize], images[bad as usize]);
        let map = sub.checked(&after)?;
        let image = |wire| {
            map.image(wire)
                .ok_or_else(|| format!("L0_REJECTED: missing OS01 image for {wire}"))
        };
        for wire in [&mut filter, &mut bad, &mut active]
            .into_iter()
            .chain(result.iter_mut().chain(&mut fallback).flatten())
            .chain(&mut split)
            .chain(order.iter_mut().flat_map(|s| &mut s.borrow))
        {
            *wire = image(*wire)?;
        }
        dest.debits = c.debits;
        for wire in dest.debits.iter_mut().flatten() {
            *wire = image(*wire)?;
        }
        for &fault in &c.faults {
            dest.faults.insert(image(fault)?);
        }
        for (a, (w, yes, no)) in c.choices {
            dest.choices.insert(a, (image(w)?, yes, no));
        }
        for (w, a) in c.call_goals {
            dest.call_goals.insert(image(w)?, a);
        }
        for (w, mut word) in c.reflexive {
            for bit in &mut word {
                *bit = image(*bit)?;
            }
            dest.reflexive.insert(image(w)?, word);
        }
        c = dest;
        substitution = Some(sub);
    }
    let mut cnf = Cnf::from(&c, filter, bad);
    let lrat = cnf.proof(&c, &split, &order)?;
    Ok(Bundle {
        substitution,
        ocirc: c.bytes(filter, bad),
        witness,
        lrat,
        countdown_bound,
        active,
        result,
        fallback,
    })
}

impl Bundle {
    // verus-boundary 0f98f77a4754197abaa92b4f313681d5836a2f9a5a88272c0a02b3ae60f9b62a Replay each OC01 transition to compare the entire call with native output.
    pub fn observe(&self, args: &[u64]) -> Result<(bool, Vec<u64>)> {
        let Some(bound) = self.countdown_bound else {
            return self.evaluate(args);
        };
        let &[x] = args else {
            return Err("INVALID_INPUT: countdown width".into());
        };
        let mut state = x;
        for _ in 0..=bound {
            let (enabled, values) = self.evaluate(&[x, state])?;
            if !enabled {
                return Ok((true, values));
            }
            if values[0] >= state {
                return Err("DIFF_MISMATCH: countdown failed to decrease".into());
            }
            state = values[0];
        }
        Err("DIFF_MISMATCH: countdown exceeded bound".into())
    }

    // Replay the serialized gates. This reader only consumes bundles that
    // already passed the independent L0 structural and proof checks.
    // verus-boundary b62d08c536f0ee55c40c04b7a4e2180fa4360d7fe5e9e7f5a5efbeff7a612cc9 Decode OC01 wire values into a row for differential testing.
    fn evaluate(&self, args: &[u64]) -> Result<(bool, Vec<u64>)> {
        let bytes = &self.ocirc;
        let word = |a: &[u8]| u16::from_le_bytes([a[0], a[1]]) as usize;
        if args.len() * 64 != word(&bytes[4..]) {
            return Err("INVALID_INPUT: circuit width".into());
        }
        let mut bits = Vec::with_capacity(3 + 64 * args.len() + word(&bytes[6..]));
        bits.extend([false, false, true]);
        for x in args {
            bits.extend((0..64).map(|j| (x >> j) & 1 != 0));
        }
        for gate in bytes[12..].chunks_exact(4) {
            bits.push(!(bits[word(gate)] && bits[word(&gate[2..])]));
        }
        if !bits[word(&bytes[8..])] {
            return Err("INVALID_INPUT: circuit filter".into());
        }
        if bits[word(&bytes[10..])] {
            return Err("DIFF_MISMATCH: circuit violation".into());
        }
        let active = bits[self.active as usize];
        let output = if active { &self.result } else { &self.fallback };
        let values = output
            .iter()
            .map(|lane| {
                lane.iter()
                    .enumerate()
                    .fold(0, |v, (i, &wire)| v | ((bits[wire as usize] as u64) << i))
            })
            .collect();
        Ok((active, values))
    }
}
