//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    column::{Cell, Record, proof_cells, proof_slot},
    emit::{expand, omega_bit_term, omega_name_suffix, omega_proof_stmt},
    front::{Atom, Function, Node, Op},
};
// The L0 name table already contains eight primitive terms and sixteen definitions.
pub const TRACE_CELLS: usize = 4096 - 24;
pub const OUTPUT_BYTES: usize = 4096 * 2048;

// verus-boundary 94c8012b78859a0aba5d39d53fe3c94822cc4c74dc1c230f81ad4fe191f059f5 Resolve a lane operand in a witness trace.
fn concrete(a: Atom, inputs: &[u64], temps: &[u64]) -> u64 {
    match a {
        Atom::Const(c) => c,
        Atom::Param(i) => inputs[i],
        Atom::Temp(i) => temps[i],
    }
}
// verus-boundary 4f282115e6c14ad0a4e99817bef110bee0738193c91f31f2f223a9473ddd3c3b Decode the tightest literal limit for a lane from the SSA precondition.
pub(crate) fn high(x: Atom, f: &Function, limits: &[u64]) -> u64 {
    match x {
        Atom::Const(n) => n,
        Atom::Temp(i) => limits[i],
        Atom::Param(_) => f
            .requires
            .iter()
            .filter_map(|&(a, b)| match b {
                Atom::Const(n) if a == x => Some(n),
                _ => None,
            })
            .min()
            .unwrap_or(u64::MAX),
    }
}

// verus-boundary 28dad9371a2e4c9c2847a891db1dcde55e1b3f63442eba79e07d2b10de0cea16 Translate per-node obligations to arithmetic checks and compiler diagnostics.
pub fn validate(f: &Function) -> Result<()> {
    if f.witness.len() != f.inputs {
        return Err("PROOF_GAP: missing complete witness".into());
    }
    if let Some(c) = f.countdown {
        let high = high(Atom::Param(0), f, &[]);
        if !crate::limits::countdown_valid(high, c.invariant, c.guard, c.step, c.exit) {
            return Err("PROOF_GAP: loop needs initial upper bound <=1024, preserved invariant, 0 < step <= guard and guard <= exit".into());
        }
    }
    if f.post.iter().chain(&f.otherwise).any(|(a, b)| a != b) {
        return Err("PROOF_GAP: SSA expression differs from postcondition".into());
    }
    let mut limits = vec![];
    for (i, &node) in f.nodes.iter().enumerate() {
        let (op, x, y) = match node {
            Node::Select { yes, no, .. } => {
                limits.push(high(yes, f, &limits).max(high(no, f, &limits)));
                continue;
            }
            Node::Limb {
                op,
                x,
                y,
                carry,
                high: upper,
            } => {
                let a = u128::from(high(x, f, &limits));
                let b = u128::from(high(y, f, &limits));
                let c = u128::from(high(carry, f, &limits));
                if c > 1 {
                    return Err("PROOF_GAP: invalid carry".into());
                }
                let bound = match op {
                    Op::Add if upper => ((a + b + c) >> 64) as u64,
                    Op::Add => (a + b + c).min(u128::from(u64::MAX)) as u64,
                    Op::Sub => {
                        let low = match x {
                            Atom::Const(n) => n,
                            _ => f
                                .requires
                                .iter()
                                .chain(&f.guard)
                                .filter_map(|&(l, r)| match l {
                                    Atom::Const(n) if r == x => Some(n),
                                    _ => None,
                                })
                                .max()
                                .unwrap_or(0),
                        };
                        let enough = c == 0
                            && (x == y
                                || f.requires.contains(&(y, x))
                                || f.guard.contains(&(y, x)));
                        let borrow = !enough && u128::from(low) < b + c;
                        if upper {
                            u64::from(borrow)
                        } else if borrow {
                            u64::MAX
                        } else {
                            a as u64
                        }
                    }
                };
                limits.push(bound);
                continue;
            }
            Node::Binary(op, x, y) => (op, x, y),
        };
        let a = high(x, f, &limits);
        let b = high(y, f, &limits);
        let bound = match op {
            Op::Add => crate::limits::sum_limit(a, b)
                .ok_or_else(|| format!("PROOF_GAP: OBL_HORIZON_U64 node {i}"))?,
            Op::Sub => {
                if !crate::limits::enough(
                    x == y,
                    y == Atom::Const(0),
                    f.requires.contains(&(y, x)),
                    f.guard.contains(&(y, x)),
                    matches!((x,y),(Atom::Const(m),Atom::Const(n)) if crate::limits::exact(m,n).is_some()),
                ) {
                    return Err(format!("PROOF_GAP: OBL_SUB_EXACT node {i}"));
                }
                a
            }
        };
        limits.push(bound);
    }
    for (&(a, b), reason) in &f.checks {
        let lower = match b {
            Atom::Const(n) => n,
            _ => 0,
        };
        if a != b
            && !f.requires.contains(&(a, b))
            && !f.guard.contains(&(a, b))
            && high(a, f, &limits) > lower
        {
            return Err(format!("PROOF_GAP: {reason} {a:?} <= {b:?}"));
        }
    }
    Ok(())
}

// verus-boundary bfad0fd4a5a7c0244fbd5fb920f1943e330c1355999ff44501dceadaf1df0f42 Append the checked prefix of the generated record and return the last conversion.
fn record(cells: &mut Vec<Cell>, kind: Record, x: u64, y: u64, a: u64, b: u64) -> Option<i128> {
    let (count, first, second) = proof_cells(kind, x, y, a, b);
    let pair = [first, second];
    let used = &pair[..count];
    cells.extend_from_slice(used);
    used.last().map(|c| c.result())
}
impl Cell {
    // verus-boundary dab8bac7192cc912519e79c0b8155817dfb2fe6dc3da8f651fc9806c0f052a64 Map a circuit opcode to signed reference arithmetic.
    fn result(self) -> i128 {
        crate::limits::signed(self.op == Op::Add, self.x, self.y)
    }
    // verus-boundary fd008ab5c150876a5ad6082993ba0f2a58e920c0a18266c8b364ea18b8e1b7e3 Encode the MM1 cell family.
    fn tag(self) -> char {
        match self.op {
            Op::Add => 'a',
            Op::Sub => 's',
        }
    }
    // Independent rendering of the two expected sides of the MM1 macro.
    // verus-boundary d36a344f9ad5363bd9f9c5ed173867288640b82ac2d182428cc9674a6da0a2c1 Serialize independent expected and computed MM0 bit-cell terms.
    fn expressions(self) -> (String, String) {
        let mut carry = 0u64;
        let mut cells = vec![];
        let mut n = self.result();
        let (mut x, mut y) = (self.x, self.y);
        while x | y != 0 {
            let (a, b) = (x & 1, y & 1);
            let (next, digit) = crate::column::column(self.op == Op::Sub, a, b, carry);
            if digit != (n & 1) as u64 {
                panic!("bootstrap digit mismatch")
            }
            cells.push((format!("{}{a}{b}{carry}", self.tag()), next, digit));
            carry = u64::from(next);
            x >>= 1;
            y >>= 1;
            n >>= 1;
        }
        let mut expected = match n {
            0 => "n0",
            1 => "( b1 n0 )",
            _ => "deficit",
        }
        .to_owned();
        let mut actual = match (carry, self.op) {
            (0, _) => "n0",
            (_, Op::Add) => "( b1 n0 )",
            _ => "deficit",
        }
        .to_owned();
        for (cell, high, digit) in cells.into_iter().rev() {
            expected = expand(omega_bit_term, 0, &[&digit.to_string(), &expected]);
            actual = expand(omega_bit_term, if high { 2 } else { 1 }, &[&cell, &actual]);
        }
        (expected, actual)
    }
}

// verus-boundary a87c982b6ceab94a28ef7937688a24705a940a95daabacc477e2abbca8e804b1 Write MM0 declarations and MM1 macro invocations from the witness trace.
pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    emit_rows(
        genesis,
        funcs
            .iter()
            .map(|f| (f, f.name.clone(), f.witness.as_slice())),
    )
}

// verus-boundary acecbdde7ff41362355fe45b5f7111c75b5f1cc8ff708264b2cbab993780bca9 Bind a slice of the input file to global ordinal theorem names and one checked function
pub fn replay(
    genesis: &str,
    f: &Function,
    rows: &[Vec<u64>],
    start: usize,
) -> Result<(String, String)> {
    let end = crate::limits::replay_end(start, rows.len()).ok_or("INVALID_INPUT: empty replay")?;
    emit_rows(
        genesis,
        rows[start..end]
            .iter()
            .enumerate()
            .map(|(i, row)| (f, format!("replay{}", start + i), row.as_slice())),
    )
}

// verus-boundary 1d173408b7557c67d3e612883e6104a788db3f1807f5e9187424423da1f1df33 Serialize checked SSA operands into MM0 declarations and MM1 instructions
fn emit_rows<'a>(
    genesis: &str,
    rows: impl Iterator<Item = (&'a Function, String, &'a [u64])>,
) -> Result<(String, String)> {
    let mut target = genesis.to_owned();
    let mut proof = format!(
        "{genesis}\n{}\ndo {{\n",
        include_str!("../tactics/omega_norm.mm1")
    );
    let mut emitted = 0usize;
    for (f, label, witness) in rows {
        validate(f)?;
        if witness.len() != f.inputs {
            return Err(format!("INVALID_INPUT: wrong arity for {label}"));
        }
        let mut cells = vec![];
        let mut temps = vec![];
        for &node in &f.nodes[..f.predicate_len] {
            let Node::Limb { op: Op::Sub, x, y, carry, high: true } = node else {
                return Err("PROOF_GAP: invalid predicate".into());
            };
            let read = |a| concrete(a, witness, &temps);
            let (x, y, c) = (read(x), read(y), read(carry));
            record(&mut cells, Record::Word(Op::Sub), x, y, c, 0);
            temps.push(crate::limits::limb(false, x, y, c, true));
        }
        let input = |x| concrete(x, witness, &temps);
        for &(a, b) in &f.requires {
            if input(a) > input(b) {
                return Err(format!(
                    "VACUOUS_PRECONDITION: {} witness violates requires",
                    label
                ));
            }
            record(&mut cells, Record::Bound, input(a), input(b), 0, 0);
        }
        if let Some(c) = f.countdown {
            let mut x = witness[0];
            // The final guard subtraction ends in a deficit and records the exit.
            loop {
                record(&mut cells, Record::Bound, c.guard, x, 0, 0);
                if x < c.guard {
                    break;
                }
                record(&mut cells, Record::Binary(Op::Sub), x, c.step, 0, 0);
                x = crate::limits::countdown_step(x, c.invariant, c.guard, c.step)
                    .ok_or("PROOF_GAP: non-decreasing loop or failed invariant")?;
            }
            if !crate::limits::countdown_exit(x, c.invariant, c.guard, c.exit) {
                return Err("PROOF_GAP: invalid loop exit".into());
            }
        }
        let mut active = true;
        for &(a, b) in &f.guard {
            record(&mut cells, Record::Bound, input(a), input(b), 0, 0);
            if input(a) > input(b) {
                active = false;
                break;
            }
        }
        if active {
            let mut recorded = std::collections::BTreeSet::new();
            for &node in &f.nodes[f.predicate_len..] {
                let value = |a| concrete(a, witness, &temps);
                let result = match node {
                    Node::Binary(op, x, y) =>
                        record(&mut cells, Record::Binary(op), value(x), value(y), 0, 0),
                    Node::Limb {
                        op,
                        x,
                        y,
                        carry,
                        high,
                    } => {
                        // Inlined prerequisites can have a borrow without a low output.
                        let key = (op == Op::Add, x, y, carry);
                        let kind = if high && recorded.contains(&key) {
                            Record::Covered
                        } else {
                            recorded.insert(key);
                            Record::Word(op)
                        };
                        let (x, y, c) = (value(x), value(y), value(carry));
                        record(&mut cells, kind, x, y, c, 0);
                        temps.push(crate::limits::limb(op == Op::Add, x, y, c, high));
                        continue;
                    }
                    Node::Select {
                        left,
                        right,
                        yes,
                        no,
                    } => record(&mut cells, Record::Select, value(left), value(right), value(yes), value(no)),
                };
                let result = result.ok_or("PROOF_GAP: missing conversion")?;
                temps.push(u64::try_from(result).map_err(|_| "PROOF_GAP: witness overflow")?);
            }
            for &(a, b) in f.checks.keys() {
                let left = concrete(a, witness, &temps);
                let right = concrete(b, witness, &temps);
                if left > right {
                    return Err("PROOF_GAP: witness violates local bound".into());
                }
                record(&mut cells, Record::Bound, left, right, 0, 0);
            }
        }
        // An identity may have only a precondition and no arithmetic nodes.
        // Use the actual output comparison as its second conversion.
        if cells.len() == 1 && active && f.nodes.is_empty() && f.countdown.is_none() {
            for &(left, right) in &f.post {
                record(&mut cells, Record::Binary(Op::Sub), concrete(left, witness, &temps),
                    concrete(right, witness, &temps), 0, 0);
            }
        }
        if cells.len() < 2 {
            return Err("PROOF_GAP: missing arithmetic witness trace".into());
        }
        if !crate::limits::fits(emitted, cells.len(), TRACE_CELLS) {
            return Err(format!(
                "CAPACITY: trace {} cell {} (global {})",
                label,
                TRACE_CELLS - emitted,
                TRACE_CELLS
            ));
        }
        emitted += cells.len();
        for (i, c) in cells.iter().enumerate() {
            let slot = proof_slot(i, cells.len()).ok_or("PROOF_GAP: invalid trace slot")?;
            let suffix = if slot == 1 {
                expand(omega_name_suffix, slot, &[&i.to_string()])
            } else {
                expand(omega_name_suffix, slot, &[])
            };
            let name = format!("{label}_{suffix}");
            let (expected, actual) = c.expressions();
            let statement = expand(omega_proof_stmt, 0, &[&name, &expected, &actual]);
            if !crate::limits::fits(target.len(), statement.len(), OUTPUT_BYTES) {
                return Err(format!(
                    "CAPACITY: target.mm0 byte {OUTPUT_BYTES} at {name}"
                ));
            }
            target.push_str(&statement);
            let n = c.result();
            let z = if n < 0 {
                format!("{{0 - {}}}", -n)
            } else {
                n.to_string()
            };
            let instruction = expand(
                omega_proof_stmt,
                1,
                &[
                    &name,
                    &c.tag().to_string(),
                    &c.x.to_string(),
                    &c.y.to_string(),
                    &z,
                ],
            );
            if !crate::limits::fits(proof.len(), instruction.len() + "};\n".len(), OUTPUT_BYTES) {
                return Err(format!("CAPACITY: proof.mm1 byte {OUTPUT_BYTES} at {name}"));
            }
            proof.push_str(&instruction);
        }
    }
    proof.push_str("};\n");
    Ok((target, proof))
}
