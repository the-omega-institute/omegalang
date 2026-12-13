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
    pub ocirc: Vec<u8>,
    pub witness: Vec<u8>,
    pub lrat: Vec<u8>,
    pub countdown_bound: Option<u64>,
    pub active: Wire,
    pub result: Vec<Vec<Wire>>,
    pub fallback: Vec<Vec<Wire>>,
}

#[derive(Default)]
struct Circuit {
    inputs: Wire,
    gates: Vec<(Wire, Wire)>,
    intern: BTreeMap<(Wire, Wire), Wire>,
    inverses: BTreeMap<Wire, Wire>,
    faults: BTreeSet<Wire>,
}
impl Circuit {
    // verus-boundary 0cd1e23fe5e744e62994e97c9c60f1873ade9a0b0c09e1664adcd8b66155c620 Translate a pair of SSA wire handles to a shared OC01 NAND record.
    fn nand(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        let key = (a.min(b), a.max(b));
        if let Some(&z) = self.intern.get(&key) {
            return Ok(z);
        }
        let z = crate::limits::next_wire(self.inputs, self.gates.len()).ok_or(GAP)?;
        self.gates.push(key);
        self.intern.insert(key, z);
        if a == b {
            self.inverses.insert(a, z);
            self.inverses.insert(z, a);
        }
        Ok(z)
    }
    // verus-boundary 6f3be540f32abe31e6ad0460f8c6ed1373eac64997d2d3b760e6e4cab3a51427 Encode a complemented Boolean wire with a tied NAND input.
    fn not(&mut self, a: Wire) -> Result<Wire> {
        match a {
            T => Ok(F),
            F => Ok(T),
            _ => match self.inverses.get(&a) {
                Some(&b) => Ok(b),
                None => self.nand(a, a),
            },
        }
    }
    // verus-boundary 2d02a15335be8055852241db28b1b733d4c288ae8e75573112da986049d5b228 Translate a Boolean conjunction to OC01 wire references.
    fn and(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        if a == F || b == F {
            return Ok(F);
        }
        if a == b || b == T {
            return Ok(a);
        }
        if a == T {
            return Ok(b);
        }
        let x = self.nand(a, b)?;
        self.not(x)
    }
    // verus-boundary e0ee05807f44b0d6bae3a070130a1cea56e94fb1af359715ce86a3af00c01de4 Translate a Boolean disjunction to OC01 wire references.
    fn or(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        if a == T || b == T {
            return Ok(T);
        }
        if a == F || a == b {
            return Ok(b);
        }
        if b == F {
            return Ok(a);
        }
        let (x, y) = (self.not(a)?, self.not(b)?);
        self.nand(x, y)
    }
    // verus-boundary f27e7e8a0bfb7a24ab12032e6a4086eba89efa19a29172594192b9dbb39766bb Encode a sum or difference bit as a NAND subcircuit.
    fn xor(&mut self, a: Wire, b: Wire) -> Result<Wire> {
        if a == F {
            return Ok(b);
        }
        if b == F {
            return Ok(a);
        }
        if a == T {
            return self.not(b);
        }
        if b == T {
            return self.not(a);
        }
        let xy = self.nand(a, b)?;
        let (x, y) = (self.nand(a, xy)?, self.nand(b, xy)?);
        self.nand(x, y)
    }
    // Full binary adder or subtractor. Only the majority function's
    // first operand changes polarity for borrow propagation.
    // verus-boundary 4de1cd2d6271d843e6f875411d38e9ab47f564d88d79fcbbe9ae4906c15e14dd Lower one SSA lane to NAND sum and carry or borrow wires.
    fn arithmetic(&mut self, a: Word, b: Word, sub: bool, only_flag: bool) -> Result<(Word, Wire)> {
        let mut out = [F; 64];
        let mut flag = F;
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
    // verus-boundary a89ac60533e07117b30aa8b7b01ade0b60d33497f25ab80ca06a20f83aa6981e Encode a branch-specific violation as a wire in the certificate.
    fn fault(&mut self, branch: Wire, violation: Wire) -> Result<()> {
        let fault = self.and(branch, violation)?;
        if fault != F {
            self.faults.insert(fault);
        }
        Ok(())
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
    // verus-boundary 8f8ac4d1d2db822257ff04e627793d7f84f73149090bcb870a67816d2ef4643b Translate typed straight-line SSA to OC01 records and output wire maps.
    fn lower(&mut self, f: &Function) -> Result<(Wire, Wire, Values)> {
        if f.inputs == 0 || f.inputs > 1023 {
            return Err(GAP.into());
        }
        self.inputs = (f.inputs * 64) as Wire;
        let mut values = Values::default();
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
        for &node in &f.nodes {
            let word = match node {
                Node::Binary(op, a, b) => {
                    let (sum, flag) =
                        self.arithmetic(values.word(a), values.word(b), op == Op::Sub, false)?;
                    self.fault(active, flag)?;
                    sum
                }
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => {
                    let cond = self.cmp(values.word(left), values.word(right))?;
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
    // verus-boundary 793a68f7d1ba03e74a6dbd488d1d0a4b253573d98dd33535df091ce36a889e28 Translate OC01 to the numbered clauses used by the LRAT wire protocol.
    fn from(c: &Circuit, filter: Wire, bad: Wire) -> Self {
        let mut cnf = Self {
            clauses: vec![],
            incident: vec![vec![]; 3 + c.inputs as usize + c.gates.len()],
            units: vec![],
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
    // verus-boundary 9225e24fca4b49fe6b82541d17c6f626e504f7a51a28500f11996ef981b4d68f Translate the clause database to an untrusted LRAT reason sequence, rechecked in L0.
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
                        hints.push(reason + 1);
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

    // verus-boundary 315eb975ca88bbdde4e9cf7bdc4aea53a87c918419bbd23d65fbf5e2e2cc02c4 Retain direct unit lemmas and split remaining cases on the first input or loop state.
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
                if let Some(hints) = self.propagate(&[goal as i32]) {
                    proof.append(&[goal as i32], hints)?;
                    self.push([-(goal as i32), 0, 0]);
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
// verus-boundary c446aa36148045ea5dd130a6c1ce9359316c97869c8d89760850b3dc62dea93c Package the circuit, witness, LRAT proof and output wire map for L0.
pub fn encode(f: &Function) -> Result<Bundle> {
    let mut c = Circuit::default();
    let mut witness: Vec<_> = f.witness.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut countdown_bound = None;
    let mut split = Vec::new();
    let (filter, active, result, fallback) = if let Some(loop_spec) = f.countdown {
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
        let (filter, active, values) = c.lower(f)?;
        let lanes = |args: &[Atom]| args.iter().map(|&a| values.word(a).to_vec()).collect();
        (filter, active, lanes(&f.result), lanes(&f.fallback))
    };
    let bad = c.violation()?;
    let mut cnf = Cnf::from(&c, filter, bad);
    let lrat = cnf.proof(&c, &split)?;
    Ok(Bundle {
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
