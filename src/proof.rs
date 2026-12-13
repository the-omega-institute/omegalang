//! Concrete conversion traces. Bounds and contract checking are compiler
//! decisions; the MMB format records arithmetic on the particular witness.
use crate::{
    Result,
    front::{Atom, Function, Op},
};
use std::fmt::Write;

fn concrete(a: Atom, inputs: &[u64], temps: &[u64]) -> u64 {
    match a {
        Atom::Const(c) => c,
        Atom::Param(i) => inputs[i],
        Atom::Temp(i) => temps[i],
    }
}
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

pub fn validate(f: &Function) -> Result<()> {
    if f.witness.len() != f.inputs {
        return Err("PROOF_GAP: missing complete witness".into());
    }
    if f.post.iter().chain(&f.otherwise).any(|(a, b)| a != b) {
        return Err("PROOF_GAP: SSA expression differs from postcondition".into());
    }
    let mut limits = vec![];
    for (i, &(op, x, y)) in f.nodes.iter().enumerate() {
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
    fn result(self) -> i128 {
        crate::limits::signed(self.op == Op::Add, self.x, self.y)
    }
    fn tag(self) -> char {
        match self.op {
            Op::Add => 'a',
            Op::Sub => 's',
        }
    }
    // Independent rendering of the two expected sides of the MM1 macro.
    fn expressions(self) -> (String, String) {
        let mut carry = 0i8;
        let mut cells = vec![];
        let mut n = self.result();
        let (mut x, mut y) = (self.x, self.y);
        while x | y != 0 {
            let (a, b) = ((x & 1) as i8, (y & 1) as i8);
            let next = match self.op {
                Op::Add => a + b + carry >= 2,
                Op::Sub => a - b - carry < 0,
            };
            cells.push((format!("{}{a}{b}{carry}", self.tag()), next, n & 1));
            carry = i8::from(next);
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

pub fn emit(genesis: &str, funcs: &[Function]) -> Result<(String, String)> {
    let mut target = genesis.to_owned();
    let mut proof = format!(
        "{genesis}\n{}\ndo {{\n",
        include_str!("../tactics/omega_norm.mm1")
    );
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
            for &(op, x, y) in &f.nodes {
                let cell = Cell {
                    op,
                    x: concrete(x, &f.witness, &temps),
                    y: concrete(y, &f.witness, &temps),
                };
                temps
                    .push(u64::try_from(cell.result()).map_err(|_| "PROOF_GAP: witness overflow")?);
                cells.push(cell);
            }
        }
        if cells.len() < 2 {
            return Err("PROOF_GAP: missing arithmetic witness trace".into());
        }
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
            writeln!(
                target,
                "theorem {name}: $ claim {expected} $ > $ claim {actual} $;"
            )
            .unwrap();
            let n = c.result();
            let z = if n < 0 {
                format!("{{0 - {}}}", -n)
            } else {
                n.to_string()
            };
            writeln!(
                proof,
                "  (arithmetic '{name} '{} {} {} {z})",
                c.tag(),
                c.x,
                c.y
            )
            .unwrap();
        }
    }
    proof.push_str("};\n");
    Ok((target, proof))
}
