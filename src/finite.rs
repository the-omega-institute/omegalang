//! OC01 emission from the checked SSA. The proof producer is
//! untrusted. L0 rebuilds every input clause independently from the circuit.
use crate::{
    Result,
    front::{Atom, Bound, Countdown, Function, Node, Op},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

type Wire = u16;
type Word = [Wire; 64];
const F: Wire = 1;
const T: Wire = 2;
const GAP: &str = "PROOF_GAP: OC01 wire capacity";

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
struct Circuit {
    compact: bool,
    inputs: Wire,
    gates: Vec<(Wire, Wire)>,
    intern: BTreeMap<(Wire, Wire), Wire>,
    inverses: BTreeMap<Wire, Wire>,
    faults: BTreeSet<Wire>,
    choices: BTreeMap<Atom, (Wire, Atom, Atom)>,
    call_goals: BTreeMap<Wire, Atom>,
    reflexive: BTreeMap<Wire, Word>,
    sites: BTreeMap<Wire, [Wire; 5]>,
}
impl Circuit {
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
    // verus-boundary 1071fe3cd6a3d6ea8a991718b7f8c94d2d37600cbe1e312766278b2344d4b95d Resolve generated gate slots using the OC01 wire and complement caches.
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
        if op == 3 && last == 6
            && let Some(site) = crate::limits::xor_site(a, b, slots[3], slots[4], z)
        {
            self.sites.insert(z, site);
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
    // verus-boundary 96e36252abe4368fc98f4a1b94afbd2392063fe78a73cfdda89e26a8c21f62c1 Encode a sum or difference bit as a NAND subcircuit.
    fn xor(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        self.gate(3, a, b)
    }
    // Full binary adder or subtractor. Only the majority function's
    // first operand changes polarity for borrow propagation.
    // verus-boundary b850265b5053774a21ce4331e17f469c1516a4144834e1fda30c5eed748f363e Lower one SSA lane to NAND sum and carry or borrow wires.
    fn arithmetic(&mut self, a: Word, b: Word, sub: bool, only_flag: bool) -> Result<(Word, Wire)> {
        self.ripple(a, b, sub, only_flag, F)
    }
    // verus-boundary 2915635e7a0a4b79d3f1743bbc798a0fbfe2d8f797549c4f7a34c95b53cee257 Connect the incoming bit and materialize the selected carry or borrow gates.
    fn ripple(
        &mut self,
        a: Word,
        b: Word,
        sub: bool,
        only_flag: bool,
        mut flag: Wire,
    ) -> Result<(Word, Wire)> {
        let mut out = [F; 64];
        if self.compact && sub && only_flag {
            for (x, y) in a.into_iter().zip(b) {
                let plan = crate::column::borrow_gates(x, y, flag);
                if plan[0] == 0 {
                    continue;
                }
                let mut slots = [0, x, y, flag, 0, 0, 0, 0, 0];
                for (i, pair) in plan.chunks_exact(2).enumerate() {
                    slots[4 + i] = self.nand(slots[pair[0] as usize], slots[pair[1] as usize])?;
                }
                flag = slots[8];
            }
            return Ok((out, flag));
        }
        for i in 0..64 {
            if !only_flag {
                let xy = self.xor(a[i], b[i])?;
                out[i] = self.xor(xy, flag)?;
            }
            let x = if sub { self.not(a[i])? } else { a[i] };
            let both = self.and(x, b[i])?;
            let one = self.or(x, b[i])?;
            let carried = self.and(one, flag)?;
            flag = self.or(both, carried)?;
        }
        Ok((out, flag))
    }
    // verus-boundary f04fffe61ae86404de1686e9cceb37d531e74469d8563941a74389895ac6b5de Translate an unsigned comparison to a borrow wire.
    fn cmp(&mut self, left: Word, right: Word) -> Result<Wire> {
        let (_, borrow) = self.arithmetic(right, left, true, true)?;
        self.not(borrow)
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
    // verus-boundary 314f60ed20d00075488477c83ccec400012e8a1851741fd5e2601abde10906bc Encode a branch-specific violation as a wire in the certificate.
    fn fault(&mut self, branch: Wire, violation: Wire) -> Result<Wire> {
        let fault = self.and(branch, violation)?;
        if fault != F {
            self.faults.insert(fault);
        }
        Ok(fault)
    }
    // Retain both mismatch directions, even when the front end interned
    // the postcondition and the returned value into one SSA node.
    // verus-boundary f3119f45517c0521d8ab817d4c4bdcbd31021862c1cd985868da9f0fe95ef3e8 Encode per-bit equality violations for one SSA exit.
    fn post(&mut self, branch: Wire, tests: &[Bound], values: &Values) -> Result<()> {
        for &(a, b) in tests {
            for (x, y) in values.word(a).into_iter().zip(values.word(b)) {
                let (nx, ny) = (self.not(x)?, self.not(y)?);
                let (left, right) = (self.and(x, ny)?, self.and(y, nx)?);
                self.fault(branch, left)?;
                self.fault(branch, right)?;
            }
        }
        Ok(())
    }
    // verus-boundary 2c4431bdf28e3812f9600be863fc4cbdd16cea9c51d2bca0461912a60f99a674 Translate typed straight-line SSA to OC01 records and output wire maps.
    fn lower(&mut self, f: &Function) -> Result<(Wire, Wire, Values)> {
        if f.inputs == 0 || f.inputs > 1023 {
            return Err(GAP.into());
        }
        self.inputs = (f.inputs * 64) as Wire;
        let mut values = Values::default();
        for &node in &f.nodes[..f.predicate_len] {
            let Node::Limb { op: Op::Sub, x, y, carry, high: true } = node else {
                return Err(GAP.into());
            };
            let mut out = [F; 64];
            out[0] = self.ripple(
                values.word(x), values.word(y), true, true, values.word(carry)[0],
            )?.1;
            values.0.push(out);
        }
        let filter = self.guard(&f.requires, &values)?;
        let active = self.guard(&f.guard, &values)?;
        let inactive = self.not(active)?;
        let mut failed = F;
        for &(a, b) in &f.guard {
            let (_, violation) = self.arithmetic(values.word(b), values.word(a), true, true)?;
            failed = self.or(failed, violation)?;
            self.fault(active, violation)?;
        }
        let no_failure = self.not(failed)?;
        self.fault(inactive, no_failure)?;
        for &node in &f.nodes[f.predicate_len..] {
            let word = match node {
                Node::Binary(op, a, b) => {
                    let (sum, flag) =
                        self.arithmetic(values.word(a), values.word(b), op == Op::Sub, false)?;
                    self.fault(active, flag)?;
                    sum
                }
                Node::Limb {
                    op,
                    x,
                    y,
                    carry,
                    high,
                } => {
                    let (word, flag) = self.ripple(
                        values.word(x),
                        values.word(y),
                        op == Op::Sub,
                        high,
                        values.word(carry)[0],
                    )?;
                    if high {
                        let mut out = [F; 64];
                        out[0] = flag;
                        out
                    } else {
                        word
                    }
                }
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => {
                    let cond = self.cmp(values.word(left), values.word(right))?;
                    if !f.checks.is_empty() {
                        self.choices
                            .insert(Atom::Temp(values.0.len()), (cond, yes, no));
                    }
                    let off = self.not(cond)?;
                    let (a, b) = (values.word(yes), values.word(no));
                    let mut out = [F; 64];
                    for i in 0..64 {
                        let t = self.and(cond, a[i])?;
                        let e = self.and(off, b[i])?;
                        out[i] = self.or(t, e)?;
                    }
                    out
                }
            };
            values.0.push(word);
        }
        for &(a, b) in f.checks.keys() {
            let (_, violation) = self.arithmetic(values.word(b), values.word(a), true, true)?;
            let goal = self.fault(active, violation)?;
            if a == b && goal != F {
                self.reflexive.insert(goal, values.word(a));
            } else if self.choices.contains_key(&a) && goal != F {
                self.call_goals.insert(goal, a);
            }
        }
        self.post(active, &f.post, &values)?;
        self.post(inactive, &f.otherwise, &values)?;
        Ok((filter, active, values))
    }

    // A second, independent lane ranges over all states in the strengthened
    // invariant. The initial precondition need not hold after a subtraction.
    // verus-boundary c62044ddec57d453d660ee2c8350a191dd0b775f7bb9ef1a15a656456898eea8 Encode initialization, strict descent, closure and exit as OC01 obligations.
    fn countdown(
        &mut self,
        f: &Function,
        c: Countdown,
        bound: u64,
    ) -> Result<(Wire, Wire, Word, Word)> {
        self.inputs = 128;
        let values = Values::default();
        let (x, state) = (values.word(Atom::Param(0)), values.word(Atom::Param(1)));
        let constant = |n| values.word(Atom::Const(n));
        let limit = constant(bound.min(c.invariant));
        let requires = self.guard(&f.requires, &values)?;
        let in_range = self.cmp(state, limit)?;
        let filter = self.and(requires, in_range)?;
        let init = self.cmp(x, limit)?;
        let outside = self.not(init)?;
        self.fault(T, outside)?;

        let active = self.cmp(constant(c.guard), state)?;
        let (next, borrow) = self.arithmetic(state, constant(c.step), true, false)?;
        self.fault(active, borrow)?;
        let no_decrease = self.cmp(state, next)?;
        self.fault(active, no_decrease)?;
        let preserved = self.cmp(next, limit)?;
        let escaped = self.not(preserved)?;
        self.fault(active, escaped)?;
        let stopped = self.not(active)?;
        let bad_exit = self.cmp(constant(c.exit), state)?;
        self.fault(stopped, bad_exit)?;
        Ok((filter, active, next, state))
    }

    // verus-boundary 6da73f8f80b1b7b9ae988c5f6cbcd4dae025bb05b48c68853d7dea3642fc359a Combine the violation wires into the OC01 output.
    fn violation(&mut self) -> Result<Wire> {
        let mut bad = F;
        for v in self.faults.clone() {
            bad = self.or(bad, v)?;
        }
        Ok(bad)
    }
    // verus-boundary 7584af52f1af301abd84baef934f1b4d30d31a7205d441f6d1757ded1449dbce Serialize header and NAND records as little-endian OC01.
    fn bytes(&self, filter: Wire, bad: Wire) -> Vec<u8> {
        let mut out = b"OC01".to_vec();
        for n in [self.inputs, self.gates.len() as u16, filter, bad] {
            out.extend(n.to_le_bytes());
        }
        for &(a, b) in &self.gates {
            out.extend(a.to_le_bytes());
            out.extend(b.to_le_bytes());
        }
        out
    }

    // Drop internal NANDs only when no retained consumer or public output
    // still uses them. Other gates keep their original operation.
    // verus-boundary 5fecc9b39f32f41d921396b00620a58dad8ff99083276461f697928f3775ecce Serialize an untrusted OC01 proposal and the OS01 table for independent L0 validation.
    fn replace(&self, roots: &[Wire]) -> Result<(Self, Vec<Wire>, Vec<u8>)> {
        let first = self.inputs as usize + 3;
        let mut live = vec![true; first + self.gates.len()];
        for &[_, _, neg, taut, _] in self.sites.values() {
            live[neg as usize] = false;
            live[taut as usize] = false;
        }
        for &root in roots.iter().chain(&self.faults) {
            live[root as usize] = true;
        }
        for (i, &(a, b)) in self.gates.iter().enumerate().rev() {
            let z = first + i;
            if let Some(&[_, x, _, _, _]) = self.sites.get(&(z as Wire)) {
                live[x as usize] = true;
            } else if live[z] {
                live[a as usize] = true;
                live[b as usize] = true;
            }
        }
        let mut dest = Self {
            inputs: self.inputs,
            ..Self::default()
        };
        let mut images = (0..=self.inputs + 2).collect::<Vec<_>>();
        let mut plan = b"OS01".to_vec();
        for &(a, b) in &self.gates {
            let z = images.len();
            let image = if self.sites.contains_key(&(z as Wire)) {
                F
            } else if live[z] {
                dest.nand(images[a as usize], images[b as usize])?
            } else {
                0
            };
            images.push(image);
            plan.extend(image.to_le_bytes());
        }
        for site in self.sites.values() {
            for word in site {
                plan.extend(word.to_le_bytes());
            }
        }
        Ok((dest, images, plan))
    }
}
#[derive(Default)]
struct Values(Vec<Word>);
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

// A fixed clause order lets L0 rederive IDs without accepting a compiler CNF.
struct Cnf {
    clauses: Vec<[i32; 3]>,
    incident: Vec<Vec<usize>>,
    units: Vec<usize>,
    learned: BTreeMap<usize, usize>,
}
impl Cnf {
    // verus-boundary 7428cec39bae7ad34ce6ecf33f830e60a0ccd52dddc759d9ca9bfce842b341a0 Index outgoing proof clauses by occurrence and clause number.
    fn push(&mut self, clause: [i32; 3]) {
        let id = self.clauses.len();
        if clause[1] == 0 {
            self.units.push(id);
        }
        for &lit in clause.iter().take_while(|x| **x != 0) {
            self.incident[lit.unsigned_abs() as usize].push(id);
        }
        self.clauses.push(clause);
    }
    // verus-boundary 0cb3afd95e42000ff3bf55dff9e28372137334cd992bc0f583bf070555d37745 Translate OC01 to the numbered clauses used by the LRAT wire protocol.
    fn from(c: &Circuit, filter: Wire, bad: Wire) -> Self {
        let mut cnf = Self {
            clauses: vec![],
            incident: vec![vec![]; 3 + c.inputs as usize + c.gates.len()],
            units: vec![],
            learned: BTreeMap::new(),
        };
        cnf.push([-1, 0, 0]);
        cnf.push([2, 0, 0]);
        for (i, &(a, b)) in c.gates.iter().enumerate() {
            let (a, b, z) = (a as i32, b as i32, i as i32 + c.inputs as i32 + 3);
            cnf.push([a, z, 0]);
            cnf.push([b, z, 0]);
            cnf.push(if a == b { [-a, -z, 0] } else { [-a, -b, -z] });
        }
        cnf.push([filter as i32, 0, 0]);
        cnf.push([bad as i32, 0, 0]);
        cnf
    }
    // verus-boundary 4b656a8003714d392b748c742ce423f8b173759666c01fdf994c1ee0d8360671 Translate the clause database to an untrusted LRAT reason sequence, rechecked in L0.
    fn propagate(&self, assumed: &[i32]) -> Option<Vec<usize>> {
        let mut values = vec![0i32; self.incident.len()];
        let mut queue = self.units.clone();
        for &lit in assumed {
            let i = lit.unsigned_abs() as usize;
            values[i] = lit.signum();
            queue.extend_from_slice(&self.incident[i]);
        }
        let mut trail = Vec::new();
        let mut cursor = 0;
        'next: while cursor < queue.len() {
            let id = queue[cursor];
            cursor += 1;
            let mut unit = 0;
            for &lit in &self.clauses[id] {
                if lit == 0 {
                    break;
                }
                let v = values[lit.unsigned_abs() as usize];
                let Some(next) = crate::limits::rup_literal(v == lit.signum(), v == 0, lit, unit)
                else {
                    continue 'next;
                };
                unit = next;
            }
            let v = unit.unsigned_abs() as usize;
            trail.push((v, id));
            if unit == 0 {
                // Start with the conflict and retain the reasons for every
                // falsified literal it depends on, in propagation order.
                let mut needed = vec![false; values.len()];
                needed[0] = true;
                let mut hints = vec![];
                for (variable, reason) in trail.into_iter().rev() {
                    if needed[variable] {
                        hints.push(self.learned.get(&reason).copied().unwrap_or(reason + 1));
                        for lit in self.clauses[reason] {
                            needed[lit.unsigned_abs() as usize] = true;
                        }
                    }
                }
                hints.reverse();
                return Some(hints);
            }
            values[v] = unit.signum();
            queue.extend_from_slice(&self.incident[v]);
        }
        None
    }

    // Each leaf excludes one partial assignment. For a split on bit b,
    // the two child clauses force b and !b under the parent assumptions.
    // verus-boundary e5d7a91bb036a52c9dd87ffa08ab268c35de1d6e290a0ea8010fed31054d0ef0 Derive LRAT clauses by bounded case splitting on primary input wires.
    fn derive(&self, assumed: &mut Vec<i32>, bits: &[Wire], proof: &mut Lrat) -> Result<usize> {
        let hints = if let Some(hints) = self.propagate(assumed) {
            hints
        } else {
            let (&bit, rest) = bits.split_last().ok_or("PROOF_GAP: no RUP conflict")?;
            let mut children = Vec::with_capacity(2);
            for lit in [bit as i32, -(bit as i32)] {
                assumed.push(lit);
                children.push(self.derive(assumed, rest, proof)?);
                assumed.pop();
            }
            children
        };
        proof.append(assumed, hints)
    }

    // Split a selected argument on its actual condition. Only the final
    // unit is indexed for later propagation. Its LRAT ID includes both
    // child proofs, which need no entries in the occurrence lists.
    // verus-boundary 0b2e8646d9e68580055662022164e171c8e0d019750a1aaf83d65d053dde8f4d Serialize the finite branch proof for each argument bound.
    fn choice(
        &self,
        c: &Circuit,
        a: Atom,
        assumed: &mut Vec<i32>,
        proof: &mut Lrat,
    ) -> Result<usize> {
        let mut next = a;
        loop {
            if let Some(hints) = self.propagate(assumed) {
                return proof.append(assumed, hints);
            }
            let &(wire, yes, no) = c
                .choices
                .get(&next)
                .ok_or("PROOF_GAP: call argument is not bounded by propagation")?;
            let bit = wire as i32;
            if assumed.contains(&bit) {
                next = yes;
                continue;
            }
            if assumed.contains(&-bit) {
                next = no;
                continue;
            }
            if assumed.len() >= 128 {
                return Err("PROOF_GAP: RUP clause width".into());
            }
            assumed.push(bit);
            let one = self.choice(c, yes, assumed, proof)?;
            assumed.pop();
            assumed.push(-bit);
            let zero = self.choice(c, no, assumed, proof)?;
            assumed.pop();
            return proof.append(assumed, vec![one, zero]);
        }
    }

    // verus-boundary 59591316243d394629eee38e0ae2e3447063c0a3ae04c9350dcdb6a046e58364 Retain direct unit lemmas and split remaining cases on the first input or loop state.
    fn proof(&mut self, c: &Circuit, bits: &[Wire]) -> Result<Vec<u8>> {
        let mut proof = Lrat {
            text: String::new(),
            last: self.clauses.len(),
            limit: self.clauses.len() + 16384,
        };
        let first = Values::default().word(Atom::Param(0));
        let split = if bits.is_empty() {
            // A fault without an immediate conflict stays in the violation
            // circuit. Never assume it false without a checked derivation.
            for &goal in &c.faults {
                let id = if let Some(hints) = self.propagate(&[goal as i32]) {
                    proof.append(&[goal as i32], hints)?
                } else if let Some(&value) = c.call_goals.get(&goal) {
                    self.choice(c, value, &mut vec![goal as i32], &mut proof)?
                } else {
                    continue;
                };
                if id != self.clauses.len() + 1 {
                    self.learned.insert(self.clauses.len(), id);
                }
                self.push([-(goal as i32), 0, 0]);
            }
            // A bound on the second argument need not follow from a
            // split on the first. For v <= v each borrow starts with
            // !x & x. Prove the complementary NAND true at each bit,
            // then let propagation carry zero through the original gates.
            for (&goal, word) in &c.reflexive {
                if self.propagate(&[goal as i32]).is_some() {
                    continue;
                }
                for &x in word {
                    let Some(&neg) = c.inverses.get(&x) else { continue };
                    let Some(&nand) = c.intern.get(&crate::column::wire_key(x, neg)) else { continue };
                    let opposite = [-(nand as i32)];
                    if let Some(hints) = self.propagate(&opposite) {
                        let id = proof.append(&opposite, hints)?;
                        self.learned.insert(self.clauses.len(), id);
                        self.push([nand as i32, 0, 0]);
                    }
                }
            }
            &first[..]
        } else {
            bits
        };
        self.derive(&mut Vec::new(), split, &mut proof)?;
        Ok(proof.text.into_bytes())
    }
}

struct Lrat {
    text: String,
    last: usize,
    limit: usize,
}

impl Lrat {
    // verus-boundary e3cfa75351c963301ad23435c8852b837ed974d8224cce60c721af376897f800 Number all derived clauses against the original CNF and enforce the L0 resource limits.
    fn append(&mut self, assumed: &[i32], hints: Vec<usize>) -> Result<usize> {
        if self.last >= self.limit {
            return Err("PROOF_GAP: RUP clause limit".into());
        }
        self.last += 1;
        let out = &mut self.text;
        write!(out, "{} ", self.last).unwrap();
        for &lit in assumed {
            write!(out, "{} ", -lit).unwrap();
        }
        out.push('0');
        for h in hints {
            write!(out, " {h}").unwrap();
        }
        out.push_str(" 0\n");
        if out.len() > 16 * 1024 * 1024 {
            return Err("PROOF_GAP: LRAT byte limit".into());
        }
        Ok(self.last)
    }
}
// The first three gates are XOR(x,x). The final four compare that output
// to wire 1 (false) on all inputs. L0 requires this exact comparator order.
// verus-boundary ce3574c1f2033390800229f64e432b3c25bcc3c56bb609f14a2b72a623c0354f Assemble the fixed comparator and serialize RUP hints for L0.
fn xor_lemma() -> Result<(Vec<u8>, Vec<u8>)> {
    let rule = Circuit {
        inputs: 1,
        gates: vec![(3, 3), (3, 4), (5, 5), (6, 1), (6, 7), (1, 7), (8, 9)],
        ..Circuit::default()
    };
    let proof = Cnf::from(&rule, T, 10).proof(&rule, &[3])?;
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

// verus-boundary 2c0375c8a4f1235c3419d98ef46adbd19e4269451591580288b75f2b6d955dc0 Select a fitting layout, serialize OC01 and LRAT and use checked images for observable wires.
pub fn encode(f: &Function) -> Result<Bundle> {
    let mut c = Circuit::default();
    let mut witness: Vec<_> = f.witness.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut countdown_bound = None;
    let mut split = Vec::new();
    let (mut filter, mut active, mut result, mut fallback) = if let Some(loop_spec) = f.countdown {
        crate::proof::validate(f)?;
        let bound = crate::proof::high(Atom::Param(0), f, &[]);
        let (filter, active, next, state) = c.countdown(f, loop_spec, bound)?;
        countdown_bound = Some(bound);
        witness.extend_from_within(..);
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
        let lanes = |args: &[Atom]| args.iter().map(|&a| values.word(a).to_vec()).collect();
        (filter, active, lanes(&f.result), lanes(&f.fallback))
    };
    let mut bad = c.violation()?;
    let mut substitution = None;
    if !c.sites.is_empty() {
        let mut roots = vec![filter, bad, active];
        roots.extend(result.iter().chain(&fallback).flatten().copied());
        roots.extend(c.choices.values().map(|&(w, _, _)| w));
        let (mut dest, images, plan) = c.replace(&roots)?;
        let (lemma, lrat) = xor_lemma()?;
        let sub = Substitution {
            before: c.bytes(filter, bad),
            plan,
            lemma,
            lrat,
            sites: c.sites.len(),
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
        {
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
    let lrat = cnf.proof(&c, &split)?;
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
