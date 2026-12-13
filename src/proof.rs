//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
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
// verus-boundary 8ef0c37cf7babec62639ce8987fea4a86fc0136a763c672f4e35fcef0e5a576c Decode the tightest literal limit for a lane from the SSA precondition.
fn high(x: Atom, f: &Function, limits: &[u64]) -> u64 {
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

// verus-boundary 2b66fa34c5fc4f39055b34bf255e46c42b69b6a228b28e8fa9a9b0f915aa8461 Translate per-node obligations to arithmetic checks and compiler diagnostics.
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
    Ok(())
}

#[derive(Clone, Copy)]
struct Cell {
    op: Op,
    x: u64,
    y: u64,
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
    // verus-boundary 1b699c8233cbf9865311c13c634fcab78a21d78281c0115d0e43a5c8a86686ec Serialize independent expected and computed MM0 bit-cell terms.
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
            expected = format!("( b{digit} {expected} )");
            let tail = if high {
                format!("dead {actual}")
            } else {
                format!("{actual} dead")
            };
            actual = format!("( {cell} {tail} )");
        }
        (expected, actual)
    }
}

// verus-boundary ede5a39db2ce4150fc43a64157902d593c99f284c861a0e99dd78314e0270871 Write MM0 declarations and MM1 macro invocations from the witness trace.
pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    let mut target = genesis.to_owned();
    let mut proof = format!(
        "{genesis}\n{}\ndo {{\n",
        include_str!("../tactics/omega_norm.mm1")
    );
    let mut emitted = 0usize;
    for f in funcs {
        validate(f)?;
        let input = |x| concrete(x, &f.witness, &[]);
        let mut cells = vec![];
        for &(a, b) in &f.requires {
            if input(a) > input(b) {
                return Err(format!(
                    "VACUOUS_PRECONDITION: {} witness violates requires",
                    f.name
                ));
            }
            cells.push(Cell {
                op: Op::Sub,
                x: input(b),
                y: input(a),
            });
        }
        if let Some(c) = f.countdown {
            let mut x = f.witness[0];
            // The final guard subtraction ends in a deficit and records the exit.
            loop {
                cells.push(Cell {
                    op: Op::Sub,
                    x,
                    y: c.guard,
                });
                if x < c.guard {
                    break;
                }
                cells.push(Cell {
                    op: Op::Sub,
                    x,
                    y: c.step,
                });
                x = crate::limits::countdown_step(x, c.invariant, c.guard, c.step)
                    .ok_or("PROOF_GAP: non-decreasing loop or failed invariant")?;
            }
            if !crate::limits::countdown_exit(x, c.invariant, c.guard, c.exit) {
                return Err("PROOF_GAP: invalid loop exit".into());
            }
        }
        let mut active = true;
        for &(a, b) in &f.guard {
            cells.push(Cell {
                op: Op::Sub,
                x: input(b),
                y: input(a),
            });
            if input(a) > input(b) {
                active = false;
                break;
            }
        }
        if active {
            let mut temps = vec![];
            for &node in &f.nodes {
                let value = |a| concrete(a, &f.witness, &temps);
                let cell = match node {
                    Node::Binary(op, x, y) => Cell {
                        op,
                        x: value(x),
                        y: value(y),
                    },
                    Node::Select {
                        left,
                        right,
                        yes,
                        no,
                    } => {
                        let test = Cell {
                            op: Op::Sub,
                            x: value(right),
                            y: value(left),
                        };
                        cells.push(test);
                        let pick = if test.result() >= 0 { yes } else { no };
                        Cell {
                            op: Op::Add,
                            x: value(pick),
                            y: 0,
                        }
                    }
                };
                temps
                    .push(u64::try_from(cell.result()).map_err(|_| "PROOF_GAP: witness overflow")?);
                cells.push(cell);
            }
        }
        if cells.len() < 2 {
            return Err("PROOF_GAP: missing arithmetic witness trace".into());
        }
        if !crate::limits::fits(emitted, cells.len(), TRACE_CELLS) {
            return Err(format!(
                "CAPACITY: trace {} cell {} (global {})",
                f.name,
                TRACE_CELLS - emitted,
                TRACE_CELLS
            ));
        }
        emitted += cells.len();
        for (i, c) in cells.iter().enumerate() {
            let suffix = if i == 0 {
                "witness".into()
            } else if i + 1 == cells.len() {
                "sound".into()
            } else {
                format!("trace{i}")
            };
            let name = format!("{}_{suffix}", f.name);
            let (expected, actual) = c.expressions();
            let statement = format!("theorem {name}: $ claim {expected} $ > $ claim {actual} $;\n");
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
            let instruction = format!("  (arithmetic '{name} '{} {} {} {z})\n", c.tag(), c.x, c.y);
            if !crate::limits::fits(proof.len(), instruction.len() + "};\n".len(), OUTPUT_BYTES) {
                return Err(format!("CAPACITY: proof.mm1 byte {OUTPUT_BYTES} at {name}"));
            }
            proof.push_str(&instruction);
        }
    }
    proof.push_str("};\n");
    Ok((target, proof))
}
