//! Independent integer evaluator and checked native code for the same typed IR.
use crate::{
    Result,
    front::{Atom, Bound, Function, Op},
};
use std::fmt::Write;

// verus-boundary 126ccc738816d4c009c8433f9316410d10aa1e27a0a22cf789f930318c15a42b Decode a lane operand in a differential case.
fn read(a: Atom, args: &[u64], vals: &[u64]) -> u64 {
    match a {
        Atom::Param(i) => args[i],
        Atom::Const(n) => n,
        Atom::Temp(i) => vals[i],
    }
}
// verus-boundary 416d51bbb7cd686468c8e8c86292fdeaad38a5bf9fa9724241b6cc0e30a092e3 Decode a conjunction of SSA comparisons in an input record.
fn holds(bounds: &[Bound], args: &[u64]) -> bool {
    bounds
        .iter()
        .all(|&(a, b)| read(a, args, &[]) <= read(b, args, &[]))
}
// verus-boundary 012e125542f9deadd4b6c08c38e1c23761984f9d13c8f231489a9579d3f4c082 Translate the SSA record into the reference row using the verified arithmetic evaluator.
pub fn interpret(f: &Function, args: &[u64]) -> Result<(bool, Vec<u64>)> {
    if args.len() != f.inputs || !holds(&f.requires, args) {
        return Err("INVALID_INPUT: requires".into());
    }
    if let Some(c) = f.countdown {
        let mut x = args[0];
        if x > 1024 || x > c.invariant {
            return Err("INVALID_INPUT: loop bound".into());
        }
        while x >= c.guard {
            let y =
                crate::limits::reference(false, x, c.step).ok_or("PROOF_GAP: loop underflow")?;
            if y >= x || y > c.invariant {
                return Err("PROOF_GAP: loop invariant or decreases".into());
            }
            x = y;
        }
        if x >= c.exit {
            return Err("PROOF_GAP: loop exit".into());
        }
        return Ok((true, vec![x]));
    }
    let mut vals = vec![];
    let active = holds(&f.guard, args);
    if active {
        for &(op, a, b) in &f.nodes {
            let (x, y) = (read(a, args, &vals), read(b, args, &vals));
            let z = crate::limits::reference(op == Op::Add, x, y)
                .ok_or("PROOF_GAP: invalid arithmetic in reference evaluator")?;
            vals.push(z);
        }
    }
    let output = if active { &f.result } else { &f.fallback };
    Ok((
        active,
        output.iter().map(|&v| read(v, args, &vals)).collect(),
    ))
}
// verus-boundary 494e59f454230341cda1d9b7cfa4026c2b13c604c39248b68a641f2b294edbcc Render an SSA atom in Rust syntax.
fn rust(a: Atom) -> String {
    match a {
        Atom::Param(i) => format!("x[{i}]"),
        Atom::Const(n) => format!("{n}u64"),
        Atom::Temp(i) => format!("t{i}"),
    }
}
// verus-boundary 506183eb4ec2787771228072da29de96b48cbc694b90693e0fd393c7850e2b95 Render a fixed register result as a Rust array.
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
// verus-boundary fde26d85a0640b29529542572949fbdb05322bf8709750448b02f0dbd71cb263 Render guard clauses as Rust comparisons.
fn check(bounds: &[Bound]) -> String {
    bounds
        .iter()
        .map(|&(a, b)| format!("{} <= {}", rust(a), rust(b)))
        .collect::<Vec<_>>()
        .join(" && ")
}
// Verus evaluates the contract in mathematical integers. The same numbered
// SSA temporaries are referenced as in the checked Rust implementation.
// verus-boundary 9d8127f7d9bd376491fe1a0abc363321a898a3ec6ce83018cdd07781d25bc0bd Translate SSA arithmetic and guarded result expressions to Verus syntax.
fn contract(code: &mut String, f: &Function) {
    let enabled = if f.guard.is_empty() {
        "true".to_string()
    } else {
        check(&f.guard)
    };
    writeln!(code, "#[cfg_attr(verus_keep_ghost, verus_spec(r =>").unwrap();
    writeln!(code, "    requires {},", check(&f.requires)).unwrap();
    if let Some(c) = f.countdown {
        writeln!(code, "    ensures r.0, r.1[0] < {},\n))]", c.exit).unwrap();
        return;
    }
    writeln!(code, "    ensures r.0 == ({enabled}),").unwrap();
    writeln!(code, "            r.0 ==> {{").unwrap();
    for (k, &(op, a, b)) in f.nodes.iter().enumerate() {
        let symbol = match op {
            Op::Add => "+",
            Op::Sub => "-",
        };
        writeln!(
            code,
            "                let t{k} = ({} as int) {symbol} ({} as int);",
            rust(a),
            rust(b)
        )
        .unwrap();
    }
    let equality = |values: &[Atom]| {
        values
            .iter()
            .enumerate()
            .map(|(i, &v)| format!("r.1[{i}] == {}", rust(v)))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    writeln!(
        code,
        "                {}\n            }},",
        equality(&f.result)
    )
    .unwrap();
    if !f.guard.is_empty() {
        writeln!(code, "            !r.0 ==> ({}),", equality(&f.fallback)).unwrap();
    }
    writeln!(code, "))]").unwrap();
}

// verus-boundary e583488ddf63f1882424af626e8c96101c1528477decc3e67679235f136248e5 Emit an executable Rust source for the native differential protocol.
pub fn source(functions: &[Function]) -> String {
    render(functions, false)
}

// verus-boundary 6972cfa9d1584e467197dd35ce06ccc4b9b69a1831789dffb2296691821e6ea3 Render Rust library functions with Verus contracts or a standalone stdin driver.
pub fn render(functions: &[Function], module: bool) -> String {
    let mut code = if module {
        "// Generated by omegalang build --emit-module.\n#[cfg(verus_keep_ghost)]\nuse vstd::prelude::*;\n\n".to_string()
    } else {
        "#![forbid(unsafe_code)]\n".to_string()
    };
    if module && functions.iter().any(|f| f.countdown.is_some()) {
        code.insert_str(
            0,
            "#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]\n",
        );
    }
    for f in functions {
        if module {
            contract(&mut code, f);
        }
        writeln!(
            code,
            "pub fn omega_{}(x: [u64; {}]) -> (bool, [u64; {}]) {{",
            f.name,
            f.inputs,
            f.result.len()
        )
        .unwrap();
        writeln!(code, "    assert!({});", check(&f.requires)).unwrap();
        if let Some(c) = f.countdown {
            writeln!(code, "    let mut x = x;").unwrap();
            if module {
                writeln!(code, "    #[cfg_attr(verus_keep_ghost, verus_spec(invariant x[0] <= {}, decreases x[0],))]", c.invariant).unwrap();
            }
            writeln!(
                code,
                "    while x[0] >= {}u64 {{ x[0] = x[0].checked_sub({}u64).unwrap(); }}",
                c.guard, c.step
            )
            .unwrap();
        }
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
    }
    if !module {
        code.push_str(&driver(functions));
    }
    code
}

// verus-boundary 53e2c990b7642e05b90803defad58f39958ff5565b2dd73a98b85bf2c2075f69 Emit standalone stdin dispatch referring to generated library functions.
pub fn driver(functions: &[Function]) -> String {
    let mut code = String::new();
    let mut dispatch = String::new();
    for (i, f) in functions.iter().enumerate() {
        writeln!(dispatch,"            {i} => {{ let (b,v) = omega_{}(args.try_into().unwrap()); println!(\"{{b}} {{v:?}}\"); }}",f.name).unwrap();
    }
    code.push_str("fn main() {\n    for line in std::io::stdin().lines() {\n        let line = line.unwrap();\n        let mut nums = line.split_whitespace().map(|s| s.parse::<u64>().unwrap());\n        let id = nums.next().unwrap();\n        let args: Vec<_> = nums.collect();\n        match id {\n");
    code.push_str(&dispatch);
    code.push_str("            _ => panic!(\"unknown function\"),\n        }\n    }\n}\n");
    code
}

// Propagate order constraints before sampling. Reject, never silently keep,
// any case that still violates the precondition.
// verus-boundary f7da6399dedc8dad0c4a637b5ed36c4d53f2e3fa5a5644a800b70131dccdc681 Translate interval and guard constraints to a native input row using the verified range selector.
pub fn sample(f: &Function, k: usize, seed: &mut u64) -> Result<Vec<u64>> {
    if k == 0 {
        return Ok(f.witness.clone());
    }
    let mut lo = vec![0; f.inputs];
    let mut hi = vec![u64::MAX; f.inputs];
    for _ in 0..f.inputs {
        for &(a, b) in &f.requires {
            if let Atom::Param(i) = a {
                hi[i] = hi[i].min(read(b, &hi, &[]))
            }
            if let Atom::Param(i) = b {
                lo[i] = lo[i].max(read(a, &lo, &[]))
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
        args.push(match k {
            1 => l,
            2 => h,
            3 => l.saturating_add(1).min(h),
            4 => h.saturating_sub(1).max(l),
            _ => crate::limits::choose(l, h, *seed),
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
                args[i] = args[i].min(read(b, &args, &[])).max(lo[i]);
            }
        }
    }
    if !holds(&f.requires, &args) {
        return Err("PROOF_GAP: sampling failed".into());
    }
    Ok(args)
}
