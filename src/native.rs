//! Independent integer evaluator and checked native code for the same typed IR.
use crate::{
    Result,
    emit::{Layout, expand, omega_native_stmt, omega_operand, omega_verus_stmt},
    front::{Atom, Bound, Function, Node, Op},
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
// verus-boundary b5b32bac6509f97c0fc3373e6bd30655e475d67ea040e31f04f3badf692b41a5 Translate the SSA record into the reference row using the verified arithmetic evaluator.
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
        for &node in &f.nodes {
            let value = |a| read(a, args, &vals);
            let z = match node {
                Node::Binary(op, a, b) => {
                    crate::limits::reference(op == Op::Add, value(a), value(b))
                        .ok_or("PROOF_GAP: invalid arithmetic in reference evaluator")?
                }
                Node::Limb {
                    op,
                    x,
                    y,
                    carry,
                    high,
                } => crate::limits::limb(op == Op::Add, value(x), value(y), value(carry), high),
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => crate::limits::select(value(left), value(right), value(yes), value(no)),
            };
            vals.push(z);
        }
        for (&(a, b), reason) in &f.checks {
            if read(a, args, &vals) > read(b, args, &vals) {
                return Err(format!("INVALID_INPUT: {reason}"));
            }
        }
    }
    let output = if active { &f.result } else { &f.fallback };
    Ok((
        active,
        output.iter().map(|&v| read(v, args, &vals)).collect(),
    ))
}
// verus-boundary 5ab02c8740e576b6e672fdc7a38dc2ad18dbc9d7f2e5cbb8e156916a1e06c429 Render an SSA atom in Rust syntax.
fn rust(a: Atom) -> String {
    let (kind, value) = match a {
        Atom::Param(i) => (0, i.to_string()),
        Atom::Const(n) => (1, n.to_string()),
        Atom::Temp(i) => (2, i.to_string()),
    };
    expand(omega_operand, kind, &[&value])
}

// verus-boundary c1f602b89cf33c0942d59aaa6aae3b6c9a7bc2dcf7673d802955fb4acca3bf8b Supply the same SSA operands to the generated executable and specification layouts.
fn statements(code: &mut String, nodes: &[Node], spec: bool) {
    let layout: Layout = if spec {
        omega_verus_stmt
    } else {
        omega_native_stmt
    };
    for (k, node) in nodes.iter().copied().enumerate() {
        let id = k.to_string();
        let line = match node {
            Node::Binary(op, a, b) => {
                expand(layout, u64::from(op == Op::Sub), &[&id, &rust(a), &rust(b)])
            }
            Node::Limb {
                op,
                x,
                y,
                carry,
                high,
            } => {
                // The contract uses the signed mathematical difference.
                // Bias only executable subtraction by one radix to avoid underflow.
                let (x, y, c) = (rust(x), rust(y), rust(carry));
                let sign = if op == Op::Add { "+" } else { "-" };
                if !spec && !matches!(carry, Atom::Const(0 | 1)) {
                    writeln!(code, "    assert!({c} <= 1u64);").unwrap();
                }
                let (indent, ty) = if spec {
                    ("                ", "int")
                } else {
                    ("    ", "u128")
                };
                let radix = format!("18446744073709551616{ty}");
                let bias = if !spec && op == Op::Sub {
                    format!("{radix} + ")
                } else {
                    String::new()
                };
                let raw = format!("{bias}({x} as {ty}) {sign} ({y} as {ty}) {sign} ({c} as {ty})");
                writeln!(code, "{indent}let w{k} = {raw};").unwrap();
                let result = if high {
                    let flag = match (op, spec) {
                        (Op::Add, _) => format!("w{k} >= {radix}"),
                        (Op::Sub, true) => format!("w{k} < 0"),
                        (Op::Sub, false) => format!("w{k} < {radix}"),
                    };
                    format!("if {flag} {{ 1u64 }} else {{ 0u64 }}")
                } else if spec && op == Op::Sub {
                    format!("if w{k} < 0 {{ w{k} + {radix} }} else {{ w{k} }}")
                } else {
                    let cast = if spec { "" } else { " as u64" };
                    format!("if w{k} >= {radix} {{ (w{k} - {radix}){cast} }} else {{ w{k}{cast} }}")
                };
                format!("{indent}let t{k} = {result};\n")
            }
            Node::Select {
                left,
                right,
                yes,
                no,
            } => expand(
                layout,
                2,
                &[&id, &rust(left), &rust(right), &rust(yes), &rust(no)],
            ),
        };
        code.push_str(&line);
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
// verus-boundary d8726a66d5c57d6d9b721d47dcf4fecf3d5498a2a8ebd28f8c3beb00748a0846 Translate SSA arithmetic and guarded result expressions to Verus syntax.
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
    statements(code, &f.nodes, true);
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

// verus-boundary f324bc291c6a921aaeba7cf94f2536838e65c43032155a3a550153413cd97630 Render Rust library functions with Verus contracts or a standalone stdin driver.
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
        statements(&mut code, &f.nodes, false);
        for &(a, b) in f.checks.keys() {
            writeln!(code, "    assert!({} <= {});", rust(a), rust(b)).unwrap();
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
