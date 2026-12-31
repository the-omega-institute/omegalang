//! OC01 emission from the checked SSA. The proof producer is
//! untrusted. L0 rebuilds every input clause independently from the circuit.
use crate::{
    Result,
    column::{self, GateHost},
    front::{Atom, Countdown},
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
    // verus-boundary 9947a15bd70200eb6a3ab7ee215cf734c4f9d6a35ae4096eaf1888c60abe9761 Translate a pair of SSA wire handles to a shared OC01 NAND record.
    fn nand(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        let key = crate::column::wire_key(a, b);
        let cached = self.intern.get(&key).copied().unwrap_or(0);
        let (z, action) = column::wire_slot(self.inputs, self.gates.len(), key, cached).ok_or(GAP)?;
        if action == 0 {
            return Ok(z);
        }
        self.gates.push(key);
        self.intern.insert(key, z);
        if action == 2 {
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
    #[cfg(test)]
    pub(crate) fn bits(&mut self, plan: &column::BitPlan, x: Wire, y: Wire, input: Wire) -> Result<(Wire, Wire)> {
        column::emit_bits(self,plan,x,y,input)?.ok_or_else(|| BAD_PLAN.into())
    }
    // verus-boundary 17f35c2c65a4019bb2ac9b897b4e0a0d24ff39e2f6a3f9e5886344f701262af4 Derive subtraction and call bounds on the original borrow gates without adding filter assumptions.
    pub(crate) fn order_bits(&mut self, f: &column::Compiled) -> Result<Vec<OrderBit>> {
        let mut steps = Vec::new();
        let mut done = BTreeSet::new();
        let values = Values::default();
        let targets = f.proof_targets(false);
        let mut cursor = 0;
        while let Some((index,_,_,next)) = column::node_step(0,cursor,targets.len(),0) {
            cursor = next;
            let (low,high) = targets[index];
            let path = f.order_path(low,high).unwrap_or_default();
            let mut at = 0;
            while let Some((triple,next)) = column::chain_span(&path,at) {
                let take = column::chain_edge(at,done.contains(&triple));
                at = next;
                if !take { continue; }
                done.insert(triple);
                let (x,y,z) = triple;
                let [a,b,c] = [x,y,z].map(|v| values.word(v));
                let rows = column::proof_chain(self, false, &a, &b, &c)?;
                steps.extend(rows.map(column::order_bit));
            }
        }
        Ok(steps)
    }
    // verus-boundary 148a45cf30896aab47957e3fc8edb7023f882226e1892864da8ba2f731d6bcb2 Resolve the existing ripple wires for each checked sum and matching subtraction.
    fn debit_bits(&mut self, f: &column::Compiled, values: &Values) -> Result<()> {
        let targets = f.proof_targets(true);
        let mut cursor = 0;
        while let Some((index,_,_,next)) = column::node_step(0,cursor,targets.len(),0) {
            cursor = next;
            let (other,paid) = targets[index];
            let (x, y) = (values.word(other), values.word(paid));
            let rows = column::proof_chain(self, true, &x, &y, &[F;64])?;
            self.debits.extend(rows.map(column::debit_bit));
        }
        Ok(())
    }
    // verus-boundary 92b3d047faa929db7ff6a3ef96e54a71f68d8f72be995d788c8dbb313b6f2004 Supply the SSA dimensions and keep the generated input pin count for traversal.
    pub(crate) fn lower(&mut self, f: &column::Compiled) -> Result<(Wire, Wire, Values)> {
        let lengths = [f.requires.len(), f.guard.len(), f.post.len(), f.otherwise.len()];
        let [input_pins, steps @ ..] = column::obligations(
            f.inputs, f.predicate_len, f.nodes.len(), f.checks.len(), lengths,
        );
        if input_pins == 0 {
            return Err(GAP.into());
        }
        self.inputs = input_pins as Wire;
        self.execute_plan(f, &steps, &mut [], 0)
    }

    // verus-boundary ef3d97c535f7cb331d92be29ad4e65448fbed20a68096fd193a4fea018363409 Bind the SSA, ordered checks and optional countdown words to one wire traversal.
    fn execute_plan(&mut self, f: &column::Compiled, steps: &[u64], words: &mut [Word], next: usize)
        -> Result<(Wire, Wire, Values)>
    {
        let wires = column::initial_wires(!words.is_empty());
        let mut run = Wiring {
            circuit: self, f, values: Values::default(), wires, words, next,
        };
        column::run_wires(&mut run, steps)?;
        Ok((run.wires[0], run.wires[1], run.values))
    }

    // A second, independent lane ranges over all states in the strengthened
    // invariant. The initial precondition need not hold after a subtraction.
    // verus-boundary bb9ca32c11b7d425847e4c966030e9af13eede4a18e3ba14dc89293a2694960c Connect the generated loop schedule to independent input and state wires.
    pub(crate) fn countdown(
        &mut self,
        f: &column::Compiled,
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

    // verus-boundary a646a83a00126c83d0086eb3fb95bcf057aab8da69cda39a4bc83e89622c7fbe Supply the fault set in wire order to the verified fold.
    pub(crate) fn violation(&mut self) -> Result<Wire> {
        let faults: Vec<_> = self.faults.iter().copied().collect();
        column::violation(self, &faults)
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
    f: &'a column::Compiled,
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

    // verus-boundary a2b42eca75cd747f7812ece8620df48874d5bab22e325146ab33ae1edeab06ea Report membership of the exact operand in the selection table.
    fn has_choice(&self, atom: Atom) -> bool {
        self.choices.contains_key(&atom)
    }

    // verus-boundary 9af9d8161d021154fe9c16bf39bda832b233ee5f290dd21045749bdecb07d90d Store each live wire and the selected source for its LRAT proof.
    fn record(&mut self, wire: Wire, source: column::FaultSource, values: &[Word]) {
        use column::FaultSource::*;
        match source {
            Plain => {}
            Reflexive(a) => { self.reflexive.insert(wire, column::operand_wires(a,values)); }
            Choice(a) => { self.call_goals.insert(wire, a); }
        }
        self.faults.insert(wire);
    }
}

impl column::WireHost for Wiring<'_> {
    // verus-boundary 1cd12b1941cac2a34480b3819ec18e844f76c8b2952073a0d49c17dd2043ad23 Supply the current circuit, SSA and mutable tables for this scheduled visit.
    fn execute(&mut self, op: u64, i: u64, a: u64, b: u64) -> Result<()> {
        let compact = self.circuit.compact;
        column::execute_wire(self.circuit, self.f, &mut self.values.0, self.words, self.next,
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
// verus-boundary 120619b6dde4dee8f10a446e3ae0c0a714f76f9e3c6b3ad078222c29c4006c25 Assemble the fixed comparator and serialize RUP hints for L0.
fn xor_lemma() -> Result<(Vec<u8>, Vec<u8>)> {
    let (filter, bad, bit, gates) = column::xor_rule();
    let rule = Circuit {
        inputs: 1,
        gates: gates.to_vec(),
        ..Circuit::default()
    };
    let proof = Cnf::from(&rule, filter, bad).proof(&rule, &[bit], &[])?;
    Ok((rule.bytes(filter, bad), proof))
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

struct PortTables<'a> {
    circuit: &'a mut Circuit,
    split: &'a mut [Wire],
    order: &'a mut [OrderBit],
    roots: &'a mut Vec<Wire>,
    mid: usize,
    end: usize,
}

struct CheckedGraph {
    circuit: Circuit,
    bytes: Vec<u8>,
    substitution: Substitution,
}

impl PortTables<'_> {
    // verus-boundary db06935366f104c6784deb8b71b0148e160b010d5d7a308a3f5eab2d0a7bded0 Read the seven storage lengths in the order expected by proof_ports.
    fn sizes(&self) -> [usize;7] {
        let c = &self.circuit;
        [self.split.len(), self.order.len(), c.debits.len(), c.faults.len(),
            c.choices.len(), c.call_goals.len(), c.reflexive.len()]
    }
}

impl column::PortHost for PortTables<'_> {
    type Checked = CheckedGraph;

    // verus-boundary dd342a7eca52cf0b4874fe1a7f6235b1a78e49fe648b4d9b9e8e1b59dcf04d43 Supply each requested row from the ordered storage and index mapped entries by their actual keys.
    fn links(&mut self, groups: [column::ProofGroup;7], target: Option<&mut CheckedGraph>) -> Result<()> {
        if groups.map(|g| g.rows) != self.sizes() { return Err(BAD_PLAN.into()); }
        let c = &mut *self.circuit;
        let mut dest = target.map(|graph| &mut graph.circuit);
        let roots = &mut *self.roots;
        let mut pos = self.end;
        let bind = dest.is_some();
        let mut rows = column::proof_rows(groups, pos).ok_or(BAD_PLAN)?;
        let mut faults = c.faults.iter();
        let mut choices = c.choices.iter();
        let mut calls = c.call_goals.iter();
        let mut same = c.reflexive.iter();
        while let Some((group, index, limit)) = rows.next() {
            let mut row = |key: &mut [Wire], value: &mut [Wire]| -> Result<()> {
                group.transfer(roots, &mut pos, key, value, bind, limit)
                    .then_some(()).ok_or_else(|| BAD_PLAN.into())
            };
            match group.kind {
                1 => row(&mut [], std::slice::from_mut(&mut self.split[index]))?,
                2 => row(&mut [], &mut self.order[index].borrow)?,
                3 => row(&mut [], &mut c.debits[index])?,
                4 => {
                    let mut key = [*faults.next().ok_or(BAD_PLAN)?];
                    row(&mut key, &mut [])?;
                    if let Some(d) = &mut dest { d.faults.insert(key[0]); }
                }
                5 => {
                    let (&atom, &(wire, yes, no)) = choices.next().ok_or(BAD_PLAN)?;
                    let mut value = [wire];
                    row(&mut [], &mut value)?;
                    if let Some(d) = &mut dest { d.choices.insert(atom, (value[0], yes, no)); }
                }
                6 => {
                    let (&wire, &atom) = calls.next().ok_or(BAD_PLAN)?;
                    let mut key = [wire];
                    row(&mut key, &mut [])?;
                    if let Some(d) = &mut dest { d.call_goals.insert(key[0], atom); }
                }
                7 => {
                    let (&wire, &word) = same.next().ok_or(BAD_PLAN)?;
                    let (mut key, mut value) = ([wire], word);
                    row(&mut key, &mut value)?;
                    if let Some(d) = &mut dest { d.reflexive.insert(key[0], value); }
                }
                _ => return Err(BAD_PLAN.into()),
            }
        }
        if pos != roots.len() { return Err(BAD_PLAN.into()); }
        if let Some(d) = dest { d.debits = std::mem::take(&mut c.debits); }
        Ok(())
    }

    // verus-boundary 815512a6defa535eaba6e45c5a88535bc2e34d5f49aa2cf821911ed3c880242e Submit the proposed graph to L0 and use only the returned images for every root.
    fn checked(&mut self) -> Result<CheckedGraph> {
        let c = &mut *self.circuit;
        let roots = &mut *self.roots;
        let (filter, bad) = (roots[0], roots[1]);
        // Recognition keys each site by its output. Keep that order for both passes.
        let sites: Vec<_> = std::mem::take(&mut c.sites).into_values().collect();
        let (dest, images, plan) = c.replace(roots, &sites)?;
        let (lemma, lrat) = xor_lemma()?;
        let (active, result, fallback) = column::report_ports(&roots[..self.end], self.mid);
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
        column::map_ports(roots, &map).map_err(missing)?;
        Ok(CheckedGraph { circuit: dest, bytes: after, substitution: sub })
    }
}

// verus-boundary 6f8c4757cfeec2a7a4eb0007c2e3a5a4304de2cfb73803e1469ec9d1359efe80 Supply the real finite artifact operations to the verified generation schedule.
pub fn encode(f: &column::Compiled) -> Result<Bundle> {
    column::construct_bundle(&mut BundleSource(f),BAD_PLAN)
}

struct Lowered {
    c: Circuit,
    witness: Vec<u8>,
    countdown_bound: Option<u64>,
    split: Vec<Wire>,
    order: Vec<OrderBit>,
    filter: Wire,
    active: Wire,
    bad: Wire,
    values: Values,
    state: Option<(Word,Word)>,
}

struct BundleSource<'a>(&'a column::Compiled);

impl column::BundleHost for BundleSource<'_> {
    type Lowered = Lowered;
    type Roots = (Vec<Wire>,usize);
    type Circuit = (Vec<u8>,Option<Substitution>,usize);
    type Proof = Vec<u8>;
    type Output = Bundle;

    // verus-boundary f830adeabe98db58f85b8490c9a90c96df3c9e33bee81935d2fff762a3ccbac1 Lower the SSA using the selected circuit and witness plan.
    fn lower(&mut self) -> Result<Lowered> {
        lowered(self.0)
    }

    // verus-boundary ed6119a7bce9087d83e395ef9177fe8ad209591e381408b97d33d94bb8077c9c Bind each public output to its selected source wires.
    fn roots(&mut self, b: &Lowered) -> Self::Roots {
        column::public_wires(b.filter,b.bad,b.active,&self.0.result,
            &self.0.fallback,&b.values.0,b.state)
    }

    // verus-boundary f46b9b59397757c30d5153256c3068171a16c791229658bf1666e1954322c5d6 Serialize the original graph or bind the graph checked by L0.
    fn circuit(&mut self, b: &mut Lowered, public: &mut Self::Roots) -> Result<Self::Circuit> {
        let (roots,mid) = public;
        let end = roots.len();
        let sites = b.c.sites.len();
        let mut tables = PortTables {
            circuit: &mut b.c, split: &mut b.split, order: &mut b.order,
            roots, mid: *mid, end,
        };
        let sizes = tables.sizes();
        Ok(match column::transfer_ports(&mut tables,sites,sizes)? {
            None => (b.c.bytes(b.filter,b.bad),None,end),
            Some(graph) => {
                b.c = graph.circuit;
                (graph.bytes,Some(graph.substitution),end)
            }
        })
    }

    // verus-boundary f7dcc5b71692ca115380929b9087823233bd5a64f5e8fdc3b8d2aea6587c0e9f Bind the certified graph and its mapped outputs to the LRAT producer.
    fn certificate(&mut self, b: &Lowered, public: &Self::Roots) -> Result<Vec<u8>> {
        let (roots,_) = public;
        let mut cnf = Cnf::from(&b.c,roots[0],roots[1]);
        cnf.proof(&b.c,&b.split,&b.order)
    }

    // verus-boundary f609d0f25d131d233916d530891b6ed26820d55f67bd91488e920f905981f362 Package the generated OC01, LRAT, witness and exact public mapping.
    fn deliver(&mut self, b: Lowered, public: Self::Roots, graph: Self::Circuit, lrat: Vec<u8>) -> Bundle {
        let (roots,mid) = public;
        let (ocirc,substitution,end) = graph;
        let (active,result,fallback) = column::report_ports(&roots[..end],mid);
        Bundle { substitution,ocirc,witness:b.witness,lrat,
            countdown_bound:b.countdown_bound,active,result,fallback }
    }
}

// verus-boundary ac35aa6ca5e7b0177532471996f5450115e3d45522d79c082299ac2519727c70 Bind the circuit traversal to the current SSA and retain the generated proof roots and witness.
fn lowered(f: &column::Compiled) -> Result<Lowered> {
    let mut c = Circuit::default();
    let (path, witness) = column::circuit_path(&f.witness, f.countdown.is_some());
    let mut countdown_bound = None;
    let mut split = Vec::new();
    let mut order = Vec::new();
    let (mut filter, mut active, mut bad) = (0, 0, 0);
    let mut values = Values::default();
    let mut state = None;
    let mut cursor = 0;
    while let Some((slot,_,_,next)) = column::node_step(0,cursor,path.len(),0) {
        cursor = next;
        let op = path[slot];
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
                split.extend_from_slice(&stopped[..column::state_bits(bound.leading_zeros())]);
            }
            5 => order = c.order_bits(f)?,
            6 => bad = c.violation()?,
            _ => return Err(BAD_PLAN.into()),
        }
    }
    Ok(Lowered { c,witness,countdown_bound,split,order,filter,active,bad,values,state })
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
