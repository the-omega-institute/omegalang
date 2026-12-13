//! OC01 emission from the checked straight-line SSA. The proof producer is
//! untrusted. L0 rebuilds every input clause independently from the circuit.
use crate::{
    Result,
    front::{Atom, Bound, Function, Node, Op},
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
    // verus-boundary 72d29226590ead56cbbfbfcdcafac93d2a80eada1af0f8e36c993ea7ad208032 Translate typed straight-line SSA to OC01 records and output wire maps.
    fn lower(&mut self, f: &Function) -> Result<(Wire, Wire, Wire, Values)> {
        if f.countdown.is_some() {
            return Err("PROOF_GAP: --finite requires loop-free SSA".into());
        }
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
        let mut bad = F;
        for v in self.faults.clone() {
            bad = self.or(bad, v)?;
        }
        Ok((filter, bad, active, values))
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
    // verus-boundary b723af101c6b18d0864a4dbc873992c206129cc3f9e44d410f5fce4b755f4e6d Translate the clause database to an untrusted LRAT reason sequence, rechecked in L0.
    fn propagate(&self, assumed: Wire) -> Result<Vec<usize>> {
        let mut values = vec![0i32; self.incident.len()];
        let mut queue = self.units.clone();
        if assumed != 0 {
            values[assumed as usize] = 1;
            queue.extend_from_slice(&self.incident[assumed as usize]);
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
                return Ok(hints);
            }
            values[v] = unit.signum();
            queue.extend_from_slice(&self.incident[v]);
        }
        Err(format!("PROOF_GAP: no RUP conflict at wire {assumed}"))
    }
    // verus-boundary 711a77ad8c4cb72e07d386aeee10a5b7a88c5622483515d07060466200d80833 Serialize derived unit clauses and the terminal conflict as ASCII LRAT.
    fn proof(&mut self, c: &Circuit) -> Result<Vec<u8>> {
        if c.faults.len() >= 16384 {
            return Err("PROOF_GAP: RUP clause limit".into());
        }
        let mut out = String::new();
        for goal in c.faults.iter().copied().chain(std::iter::once(0)) {
            let hints = self.propagate(goal)?;
            write!(out, "{} ", self.clauses.len() + 1).unwrap();
            if goal != 0 {
                write!(out, "-{goal} ").unwrap();
            }
            out.push('0');
            for h in hints {
                write!(out, " {h}").unwrap();
            }
            out.push_str(" 0\n");
            if out.len() > 16 * 1024 * 1024 {
                return Err("PROOF_GAP: LRAT byte limit".into());
            }
            if goal != 0 {
                self.push([-(goal as i32), 0, 0]);
            }
        }
        Ok(out.into_bytes())
    }
}
// verus-boundary f1e4d6403e74a545bbf99310e75a1ad2ae48233c86b04a1338ae6f80cac3a4dc Package the circuit, witness, LRAT proof and output wire map for L0.
pub fn encode(f: &Function) -> Result<Bundle> {
    let mut c = Circuit::default();
    let (filter, bad, active, values) = c.lower(f)?;
    let mut cnf = Cnf::from(&c, filter, bad);
    let lrat = cnf.proof(&c)?;
    Ok(Bundle {
        ocirc: c.bytes(filter, bad),
        witness: f.witness.iter().flat_map(|x| x.to_le_bytes()).collect(),
        lrat,
        active,
        result: f.result.iter().map(|&a| values.word(a).to_vec()).collect(),
        fallback: f
            .fallback
            .iter()
            .map(|&a| values.word(a).to_vec())
            .collect(),
    })
}

impl Bundle {
    // Replay the serialized gates. This reader only consumes bundles that
    // already passed the independent L0 structural and proof checks.
    // verus-boundary 83ee64d04b89fb07b9565953fa60d83f882ed994b534f3ef7a9bc09e890b751d Decode OC01 wire values into a row for differential testing.
    pub fn observe(&self, args: &[u64]) -> Result<(bool, Vec<u64>)> {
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
