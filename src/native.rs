//! Independent integer evaluator and checked native code for the same typed IR.
use crate::{
    Result,
    front::{Atom, Bound, Function, Op},
};
use std::fmt::Write;

fn read(a: Atom, args: &[u64], vals: &[u128]) -> u128 {
    match a {
        Atom::Param(i) => args[i].into(),
        Atom::Const(n) => n.into(),
        Atom::Temp(i) => vals[i],
    }
}
fn holds(bounds: &[Bound], args: &[u64]) -> bool {
    bounds
        .iter()
        .all(|&(a, b)| read(a, args, &[]) <= read(b, args, &[]))
}
pub fn interpret(f: &Function, args: &[u64]) -> Result<(bool, Vec<u128>)> {
    if args.len() != f.inputs || !holds(&f.requires, args) {
        return Err("INVALID_INPUT: requires".into());
    }
    let mut vals = vec![];
    let active = holds(&f.guard, args);
    if active {
        for &(op, a, b) in &f.nodes {
            let (x, y) = (read(a, args, &vals), read(b, args, &vals));
            let z = match op {
                Op::Add => x + y,
                Op::Sub if y <= x => x - y,
                Op::Sub => return Err("PROOF_GAP: OBL_SUB_EXACT".into()),
            };
            if z > u128::from(u64::MAX) {
                return Err("PROOF_GAP: OBL_HORIZON_U64".into());
            }
            vals.push(z);
        }
    }
    let output = if active { &f.result } else { &f.fallback };
    Ok((
        active,
        output.iter().map(|&v| read(v, args, &vals)).collect(),
    ))
}
fn rust(a: Atom) -> String {
    match a {
        Atom::Param(i) => format!("x[{i}]"),
        Atom::Const(n) => format!("{n}u64"),
        Atom::Temp(i) => format!("t{i}"),
    }
}
fn array(atoms: &[Atom]) -> String {
    format!(
        "[{}]",
        atoms
            .iter()
            .copied()
            .map(rust)
            .collect::<Vec<_>>()
            .join(", ")
    )
}
fn check(bounds: &[Bound]) -> String {
    bounds
        .iter()
        .map(|&(a, b)| format!("{} <= {}", rust(a), rust(b)))
        .collect::<Vec<_>>()
        .join(" && ")
}
pub fn source(functions: &[Function]) -> String {
    let mut code = "#![forbid(unsafe_code)]\n".to_string();
    let mut dispatch = String::new();
    for (i, f) in functions.iter().enumerate() {
        writeln!(
            code,
            "pub fn omega_{}(x: [u64; {}]) -> (bool, [u64; {}]) {{",
            f.name,
            f.inputs,
            f.result.len()
        )
        .unwrap();
        writeln!(code, "    assert!({});", check(&f.requires)).unwrap();
        if !f.guard.is_empty() {
            writeln!(
                code,
                "    if !({}) {{ return (false, {}); }}",
                check(&f.guard),
                array(&f.fallback)
            )
            .unwrap();
        }
        for (k, &(op, a, b)) in f.nodes.iter().enumerate() {
            let method = match op {
                Op::Add => "checked_add",
                Op::Sub => "checked_sub",
            };
            writeln!(
                code,
                "    let t{k} = {}.{method}({}).unwrap();",
                rust(a),
                rust(b)
            )
            .unwrap();
        }
        writeln!(code, "    (true, {})\n}}\n", array(&f.result)).unwrap();
        writeln!(dispatch,"            {i} => {{ let (b,v) = omega_{}(args.try_into().unwrap()); println!(\"{{b}} {{v:?}}\"); }}",f.name).unwrap();
    }
    code.push_str("fn main() {\n    for line in std::io::stdin().lines() {\n        let line = line.unwrap();\n        let mut nums = line.split_whitespace().map(|s| s.parse::<u64>().unwrap());\n        let id = nums.next().unwrap();\n        let args: Vec<_> = nums.collect();\n        match id {\n");
    code.push_str(&dispatch);
    code.push_str("            _ => panic!(\"unknown function\"),\n        }\n    }\n}\n");
    code
}

// Propagate order constraints before sampling. Reject, never silently keep,
// any case that still violates the precondition.
pub fn sample(f: &Function, k: usize, seed: &mut u64) -> Result<Vec<u64>> {
    if k == 0 {
        return Ok(f.witness.clone());
    }
    let mut lo = vec![0; f.inputs];
    let mut hi = vec![u64::MAX; f.inputs];
    for _ in 0..f.inputs {
        for &(a, b) in &f.requires {
            if let Atom::Param(i) = a {
                hi[i] = hi[i].min(read(b, &hi, &[]) as u64)
            }
            if let Atom::Param(i) = b {
                lo[i] = lo[i].max(read(a, &lo, &[]) as u64)
            }
        }
    }
    let mut args = vec![];
    for (&l, &h) in lo.iter().zip(&hi) {
        if h < l {
            return Err("VACUOUS_PRECONDITION: conflicting bounds".into());
        }
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        let random = (u128::from(*seed) % (u128::from(h - l) + 1)) as u64;
        args.push(match k {
            1 => l,
            2 => h,
            3 => l.saturating_add(1).min(h),
            4 => h.saturating_sub(1).max(l),
            _ => l + random,
        });
    }
    // Vary both outcomes of vector guards, including high-dimensional ones.
    let guards = if k > 4 && k % 2 == 1 {
        &f.guard[..]
    } else {
        &[]
    };
    for _ in 0..f.inputs {
        for &(a, b) in f.requires.iter().chain(guards) {
            if let Atom::Param(i) = a {
                args[i] = args[i].min(read(b, &args, &[]) as u64).max(lo[i]);
            }
        }
    }
    if !holds(&f.requires, &args) {
        return Err("PROOF_GAP: sampling failed".into());
    }
    Ok(args)
}
