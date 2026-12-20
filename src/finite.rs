//! OC01 emission from the checked SSA. The proof producer is
//! untrusted. L0 rebuilds every input clause independently from the circuit.
use crate::{
    Result,
    column::{self, BitPlan, GateHost},
    front::{Atom, Bound, Countdown, Function, Node, Op},
};
use std::collections::{BTreeMap, BTreeSet};

type Wire = u16;
type Word = [Wire; 64];
use column::OrderBit;
const F: Wire = 1;
const T: Wire = 2;
const GAP: &str = "PROOF_GAP: OC01 wire capacity";
const BAD_PLAN: &str = "PROOF_GAP: invalid OC01 gate plan";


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
impl GateHost for Circuit {
    // verus-boundary 6310db7195474f535da621b7e76353040aeeb8594c5defca1bd3c47b89b9517d Translate a pair of SSA wire handles to a shared OC01 NAND record.
    fn nand(&mut self, a: Wire, b: Wire) -> Result<Wire> {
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
    // verus-boundary ae5e1051c972d4002eca9037d09c2438a1fa40e05f4e18e799a8298662f2a140 Return the exact cached inverse or zero on a miss.
    fn complement(&self, x: Wire) -> Wire {
        self.inverses.get(&x).copied().unwrap_or(0)
    }
    // verus-boundary e88e4bbe7ca5dbb7dc5a103adce4b28f671a2c4c304646f3d5481c98de2d71c4 Keep the supplied XOR site under its actual output wire.
    fn save_site(&mut self, site: [Wire; 5]) {
        self.sites.insert(site[0], site);
    }
}
impl Circuit {
    // verus-boundary fb2cced1f881d92039f8abfa8f11fda89481a7040a1f98ebe81883034bbe490c Translate a Boolean disjunction to OC01 wire references.
    fn or(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        column::emit_gate(self, 2, a, b)
    }
    // verus-boundary 7f7927407ba723e215b99eb2f4635731f6db6349551799f1ed85f028a24cca89 Read only earlier slots and append each selected gate through the OC01 cache.
    pub(crate) fn bits(&mut self, plan: &BitPlan, x: Wire, y: Wire, input: Wire) -> Result<(Wire, Wire)> {
        column::emit_bits(self,plan,x,y,input)?.ok_or_else(|| BAD_PLAN.into())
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
    // verus-boundary a88f44e75a355f4be259e131f732706b26e15569d1ea08a3e995d274a9c4b610 Supply the SSA dimensions, tables and initial wires to the verified traversal.
    pub(crate) fn lower(&mut self, f: &Function) -> Result<(Wire, Wire, Values)> {
        let lists = [&f.requires, &f.guard, &f.post, &f.otherwise];
        let [inputs, steps @ ..] = column::obligations(
            f.inputs, f.predicate_len, f.nodes.len(), f.checks.len(), lists.map(Vec::len),
        );
        if inputs == 0 {
            return Err(GAP.into());
        }
        self.inputs = (inputs * 64) as Wire;
        self.execute_plan(f, &steps, &mut [], 0)
    }

    // verus-boundary 7609a336476ecac9f9caa71a10b2af006b238113efcbb7e3774a6a9017a3501c Bind the SSA, ordered checks and optional countdown words to one wire traversal.
    fn execute_plan(&mut self, f: &Function, steps: &[u64], words: &mut [Word], next: usize)
        -> Result<(Wire, Wire, Values)>
    {
        // Slot 3 accumulates guard failures or enables unconditional induction checks.
        let wires = [T, T, F, if words.is_empty() { F } else { T }];
        let mut run = Wiring {
            circuit: self, f: f.backend(), values: Values::default(), wires, words, next,
        };
        column::run_wires(&mut run, steps)?;
        Ok((run.wires[0], run.wires[1], run.values))
    }

    // A second, independent lane ranges over all states in the strengthened
    // invariant. The initial precondition need not hold after a subtraction.
    // verus-boundary 62ddad99645da5f6902c4c95b507f7935476818673e2bdd00bb074350ebdd712 Connect the generated loop schedule to independent input and state wires.
    pub(crate) fn countdown(
        &mut self,
        f: &Function,
        c: Countdown,
        bound: u64,
    ) -> Result<(Wire, Wire, Word, Word)> {
        let [inputs, limit, next, stopped, steps @ ..] =
            column::induction(bound, c.invariant, f.requires.len());
        self.inputs = inputs as Wire;
        let values = Values::default();
        let constant = |n| values.word(Atom::Const(n));
        let mut words = [
            values.word(Atom::Param(0)), values.word(Atom::Param(1)), constant(limit),
            constant(c.guard), constant(c.step), constant(c.exit), [F; 64],
        ];
        let (filter, active, _) = self.execute_plan(f, &steps, &mut words, next as usize)?;
        Ok((filter, active, words[next as usize], words[stopped as usize]))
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
    // verus-boundary 899373b114cc598f31bb7c4ea8d527a047cdb847378d1c74b4d98ffb3419ddeb Supply the ordered graph and roots to the verified passes and serialize the proposal for L0.
    fn replace(&self, roots: &[Wire], sites: &[[Wire; 5]]) -> Result<(Self, Vec<Wire>, Vec<u8>)> {
        let first = self.inputs as usize + 3;
        // A single table holds demand, then the chosen action, then the
        // final image. Only the two private wires of a site can be dropped.
        let demand = column::replacement_demand(first, first + self.gates.len(), sites, roots)
            .ok_or(BAD_PLAN)?;
        let modes = column::replacement_modes(first, &self.gates, sites, demand)
            .ok_or_else(|| BAD_PLAN.to_string())?;
        let mut dest = Self {
            inputs: self.inputs,
            ..Self::default()
        };
        let images = column::rebuild_images(&mut dest, first, &self.gates, modes, BAD_PLAN)?;
        let plan = column::substitution_bytes(&images[first..], sites);
        Ok((dest, images, plan))
    }
}
#[derive(Default)]
pub(crate) struct Values(Vec<Word>);
impl Values {
    // verus-boundary b4f348d37773dceaabd14028363de248d52067461b6c8cdd9b0504532ca4b275 Map each SSA operand to its ordered OC01 bit wires.
    fn word(&self, a: Atom) -> Word {
        column::operand_wires(a, &self.0)
    }
}

struct Wiring<'a> {
    circuit: &'a mut Circuit,
    f: column::BackendFunction<'a>,
    values: Values,
    words: &'a mut [Word],
    next: usize,
    wires: [Wire; 4],
}

impl column::WireSink for Circuit {
    // verus-boundary ed7ee9e33b1e5eba9773109550c6012bd4d4201e776f47c1a54c67df6f2d80ec Store the chosen operands and selector at the supplied SSA index.
    fn remember(&mut self, index: usize, choice: (Wire, Atom, Atom)) {
        self.choices.insert(Atom::Temp(index), choice);
    }

    // verus-boundary 1135fd3db107d64bab1d683198c20e81f8b2989ef94908bdba9d1ad2f532190a Store each live wire and the selected source for its LRAT proof.
    fn record(&mut self, wire: Wire, check: Option<(Bound, &[Word])>) {
        let (same, choice) = check.map_or((false, false), |((a, b), _)| {
            (a == b, self.choices.contains_key(&a))
        });
        match (column::collect(wire, same, choice), check) {
            (0, _) => return,
            (2, Some(((a, _), values))) => { self.reflexive.insert(wire, column::operand_wires(a,values)); }
            (3, Some(((a, _), _))) => { self.call_goals.insert(wire, a); }
            _ => {}
        }
        self.faults.insert(wire);
    }
}

impl column::WireHost for Wiring<'_> {
    // verus-boundary b47478d0b1bb704176e7c0ba483e5f518b4a6c6d827d269a36fcc1643a96042f Supply the current circuit, SSA and mutable tables for this scheduled visit.
    fn execute(&mut self, op: u64, i: u64, a: u64, b: u64) -> Result<()> {
        let compact = self.circuit.compact;
        column::execute_wire(self.circuit, &self.f, &mut self.values.0, self.words, self.next,
            &mut self.wires, op, i, a, b, compact, GAP, BAD_PLAN)
    }
}

struct Search<'a> {
    cnf: &'a mut Cnf,
    reflexive: std::collections::btree_map::Iter<'a,Wire,Word>,
    circuit: &'a Circuit,
    proof: &'a mut Lrat,
}

impl column::LratHost for Search<'_> {
    // verus-boundary 7aaa4c73c4475b825d92ad12c2881e29a00556f4f693d28e438ff314c9604765 Run ordered propagation against the actual CNF and return its conflict or literal states.
    fn propagate(&self, assumed: &[i32]) -> std::result::Result<Vec<usize>, Vec<[u8;2]>> {
        self.cnf.propagate(assumed)
    }

    // verus-boundary 43bdeb40b1506d9d39e3af7387dfdf38e355238788db31e7d4c50b3a216ae6fa Read the ordered comparison and the two original arms from the circuit choice table.
    fn choice(&self, atom: Atom) -> Option<(Wire,Atom,Atom)> {
        self.circuit.choices.get(&atom).copied()
    }

    // verus-boundary e234e594064f1b276ad534e16f8137b83ec2dcd6a3fecdea9790b96a22db4d9c Bind topologically ordered gates and valid root wires to their matching propagation states.
    fn inputs(&self, states: &[[u8;2]], roots: &[Wire]) -> (Vec<Wire>,usize) {
        column::cone_inputs(self.circuit.inputs,&self.circuit.gates,states,roots)
    }

    // verus-boundary acede6f32e9d2e3bc644f3879301b8889c058613d2c8f1e39582386c10d40218 Bind the occurrence index to its corresponding literal state vector for a descending sweep.
    fn open(&self, states: &[[u8;2]], start: usize, end: usize) -> Option<Wire> {
        column::open_input(&self.cnf.incident,states,start,end)
    }

    // verus-boundary 5da2eb3ac9cdb94e2befca98baaaec70f607dcd6ff7153ba3fb5fd177c4b28c5 Write and number a clause against the actual LRAT byte and clause limits.
    fn record(&mut self, assumed: &[i32], hints: Vec<usize>) -> Result<usize> {
        self.proof.append(assumed,hints)
    }
}


impl column::LratTarget for Search<'_> {
    // verus-boundary 9c3d3b2beb068b25700163e674bcfcd780a2e6fb6932e2914032e894a972c5b8 Publish a successfully written clause to the ordered index.
    fn retain(&mut self, assumed: &[i32], id: usize) {
        self.cnf.index_lemma(assumed,id);
    }

    // verus-boundary 919759666e6e82230a056a98522a26731ab8f67e0b1e77b57653e1366a6beaa3 Read a fault's original selection from the circuit.
    fn call_goal(&self, wire: Wire) -> Option<Atom> {
        self.circuit.call_goals.get(&wire).copied()
    }

    // verus-boundary c90ccd0893ffada8dad79d8a4037009a17d475884f51bc35f57aef46804ea86d Yield the next self-comparison in increasing goal order.
    fn comparison(&mut self) -> Option<(Wire,Word)> {
        self.reflexive.next().map(|(&w,&v)| (w,v))
    }

    // verus-boundary aafdef8828aef930066e829b10ad1f1754cc1a747851eb7ebe61104de49370de Resolve the existing NAND for x and its complement.
    fn complement(&self, x: Wire) -> Option<Wire> {
        let neg = *self.circuit.inverses.get(&x)?;
        self.circuit.intern.get(&column::wire_key(x,neg)).copied()
    }
}

pub(crate) use column::Cnf;

impl Cnf {
    // verus-boundary 699c863b90bed6cfb5cacfd004001432cb13aedb701264eaf3c577c93dfcdeea Supply the ordered OC01 gates, filter and violation wires to the checked CNF index.
    pub(crate) fn from(c: &Circuit, filter: Wire, bad: Wire) -> Self {
        column::circuit_cnf(c.inputs,&c.gates,filter,bad)
    }

    // verus-boundary 9a0c2d2118879001a558c7e4245a4b71eec101f7e54709c0443ef8962a871c5b Bind the ordered circuit tables to the proof schedule and return the recorded LRAT bytes.
    fn proof(&mut self, c: &Circuit, bits: &[Wire], order: &[OrderBit]) -> Result<Vec<u8>> {
        use column::LratError::*;
        let mut proof = Lrat::new(self.clauses.len());
        let faults: Vec<_> = c.faults.iter().copied().collect();
        let mut host = Search { cnf: self, circuit: c, proof: &mut proof, reflexive: c.reflexive.iter() };
        column::lrat_proof(&mut host,bits,order,&c.debits,&faults,c.reflexive.len(),c.inputs)
            .map_err(|e| match e {
                Conflict => "PROOF_GAP: no RUP conflict".to_owned(),
                Width => "PROOF_GAP: RUP clause width".to_owned(),
                Reason => "PROOF_GAP: invalid RUP reason".to_owned(),
                Record(err) => err,
            })?;
        Ok(proof.text)
    }
}

pub(crate) struct Lrat {
    pub(crate) text: Vec<u8>,
    last: usize,
    base: usize,
}

impl Lrat {
    // verus-boundary 17adaafae0d930a064060fdb7d599ddbdb55348e6c59294c1693174670e7068c Anchor the proof IDs to the initial clause count.
    pub(crate) fn new(base: usize) -> Self {
        Self { text: Vec::new(), last: base, base }
    }
    // verus-boundary 029a1a1c203b8f577ea5e2bbb97cf14527aec3ec69d003cbba1f26f8d1f2cd29 Number all derived clauses against the original CNF and enforce the L0 resource limits.
    pub(crate) fn append(&mut self, assumed: &[i32], hints: Vec<usize>) -> Result<usize> {
        use column::LratWrite::*;
        let number = column::lrat_append(&mut self.text,self.base,self.last,assumed,&hints)
            .map_err(|error| match error {
                Clauses => "PROOF_GAP: RUP clause limit",
                Width => "PROOF_GAP: RUP clause width",
                Missing => "PROOF_GAP: missing RUP reason",
                Invalid => "PROOF_GAP: invalid RUP reason",
                Bytes => "PROOF_GAP: LRAT byte limit",
            }.to_owned())?;
        self.last = number;
        Ok(number)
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

impl column::WireImages for omegamm0_core::WireMap<'_> {
    // verus-boundary dd60062fc32ac7c79edbb3326915e69e71ddb9055567ab11ff6ef673c4543491 Read only the map returned by L0 after it verified the entire substitution.
    fn lookup(&self, wire: Wire) -> Option<Wire> {
        self.image(wire)
    }
}

// verus-boundary 7325bfa120aaded536305783b512f809d5067a529211b23f798dbe941ddc3b13 Enumerate each proof table in stable order for both demand collection and L0 rebinding.
fn proof_links(c: &mut Circuit, mut dest: Option<&mut Circuit>, groups: [u64;7],
    split: &mut [Wire], order: &mut [OrderBit], roots: &mut Vec<Wire>, mut pos: usize,
) -> Result<()> {
    let bind = dest.is_some();
    let mut row = |pins: &mut [Wire]| -> Result<()> {
        column::proof_row(roots, &mut pos, pins, bind).then_some(()).ok_or_else(|| BAD_PLAN.into())
    };
    for group in groups {
        match group {
            0 => {}
            1 => row(split)?,
            2 => for step in &mut *order { row(&mut step.borrow)?; },
            3 => {
                for debit in &mut c.debits { row(debit)?; }
                if let Some(d) = &mut dest { d.debits = std::mem::take(&mut c.debits); }
            }
            4 => for &key in &c.faults {
                let mut w = key;
                row(std::slice::from_mut(&mut w))?;
                if let Some(d) = &mut dest { d.faults.insert(w); }
            },
            5 => for (&atom, &(wire, yes, no)) in &c.choices {
                let mut w = wire;
                row(std::slice::from_mut(&mut w))?;
                if let Some(d) = &mut dest { d.choices.insert(atom, (w, yes, no)); }
            },
            6 => for (&key, &atom) in &c.call_goals {
                let mut w = key;
                row(std::slice::from_mut(&mut w))?;
                if let Some(d) = &mut dest { d.call_goals.insert(w, atom); }
            },
            7 => for (&key, &original) in &c.reflexive {
                let (mut w, mut word) = (key, original);
                row(&mut word)?;
                row(std::slice::from_mut(&mut w))?;
                if let Some(d) = &mut dest { d.reflexive.insert(w, word); }
            },
            _ => return Err(BAD_PLAN.into()),
        }
    }
    if pos != roots.len() { return Err(BAD_PLAN.into()); }
    Ok(())
}

// verus-boundary 67a6b2fec694e1bc36b41ff4babc22fcd9490a2c5efaca0eb5a37dfbb1ebf761 Collect public and proof roots and accept the proposed remapping only through the L0 wire map.
pub fn encode(f: &Function) -> Result<Bundle> {
    let mut c = Circuit::default();
    let witness = column::witness_bytes(&f.witness, f.countdown.is_some());
    let mut countdown_bound = None;
    let mut split = Vec::new();
    let mut order = Vec::new();
    let (mut filter, mut active, mut bad) = (0, 0, 0);
    let mut values = Values::default();
    let mut state = None;
    for op in column::circuit_path(f.countdown.is_some()) {
        match op {
            1 => {
                (filter, active, values) = match c.lower(f) {
                    Err(e) if column::retry_compact(op, e == GAP,
                        2 + c.inputs as usize + c.gates.len(), &f.nodes) =>
                    {
                        c = Circuit { compact: true, ..Circuit::default() };
                        c.lower(f)?
                    }
                    other => other?,
                };
            }
            2 => {
                let spec = f.countdown.ok_or(BAD_PLAN)?;
                crate::proof::validate(f)?;
                let bound = crate::proof::interval(Atom::Param(0), f, &[]).hi;
                let (a, b, next, stopped) = c.countdown(f, spec, bound)?;
                (filter, active) = (a, b);
                state = Some((next, stopped));
                countdown_bound = Some(bound);
            }
            3 => c.debit_bits(f, &values)?,
            4 => {
                let bound = countdown_bound.ok_or(BAD_PLAN)?;
                let (_, stopped) = state.as_ref().ok_or(BAD_PLAN)?;
                split.extend_from_slice(&stopped[..(64 - bound.leading_zeros()) as usize]);
            }
            5 => order = c.order_bits(f)?,
            6 => bad = c.violation()?,
            _ => return Err(BAD_PLAN.into()),
        }
    }
    let (mut roots, mid) = column::public_wires(filter, bad, active, &f.result,
        &f.fallback, &values.0, state);
    let end = roots.len();
    let mut substitution = None;
    if let Some(groups) = column::proof_ports(c.sites.len(), [
        split.len(), order.len(), c.debits.len(), c.faults.len(),
        c.choices.len(), c.call_goals.len(), c.reflexive.len(),
    ]) {
        proof_links(&mut c, None, groups, &mut split, &mut order, &mut roots, end)?;
        // Recognition keys each site by its output. Keep that order for both passes.
        let sites: Vec<_> = std::mem::take(&mut c.sites).into_values().collect();
        let (mut dest, images, plan) = c.replace(&roots, &sites)?;
        let (lemma, lrat) = xor_lemma()?;
        let (active, result, fallback) = column::report_ports(&roots[..end], mid);
        let sub = Substitution {
            before: c.bytes(filter, bad),
            plan,
            lemma,
            lrat,
            sites: sites.len(),
            active,
            result,
            fallback,
        };
        // Proposed wire numbers supply the new header only. Accept every
        // observable wire, including auxiliary LRAT goals, via L0.
        let after = dest.bytes(images[filter as usize], images[bad as usize]);
        let map = sub.checked(&after)?;
        let missing = |wire| format!("L0_REJECTED: missing OS01 image for {wire}");
        column::map_ports(&mut roots, &map).map_err(missing)?;
        proof_links(&mut c, Some(&mut dest), groups, &mut split, &mut order, &mut roots, end)?;
        c = dest;
        substitution = Some(sub);
    }
    let (filter, bad) = (roots[0], roots[1]);
    let mut cnf = Cnf::from(&c, filter, bad);
    let lrat = cnf.proof(&c, &split, &order)?;
    let (active, result, fallback) = column::report_ports(&roots[..end], mid);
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
