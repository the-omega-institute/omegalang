//! Independent integer evaluator and checked native code for the same typed IR.
use crate::{
    Result,
    column::{self, RustFile, file_plan, function_plan, generated_rust::*},
    emit::{
        Layout, expand, omega_native_stmt, omega_operand, omega_verus_stmt, omega_word_check,
        omega_word_expr, omega_word_flag, omega_word_low,
    },
    front::{Atom, Bound, Function, Node, Op},
};
use std::{path::Path, process::Command};

// verus-boundary 62d30066870190be8eafb0cdd2c2a98456c8c09a756d982fb9d94d1a55c63763 Compile the staged source with a stable file name in the native program.
pub fn compile(
    src: &Path,
    bin: &Path,
    run: impl FnOnce(&mut Command, &str) -> Result<Vec<u8>>,
) -> Result<()> {
    let mut remap = src.as_os_str().to_owned();
    remap.push("=/omega/impl.rs");
    run(
        Command::new("rustc")
            .args(["--edition", "2024", "--crate-name", "omega_native", "-O"])
            .arg("--remap-path-prefix")
            .arg(remap)
            .arg(src)
            .arg("-o")
            .arg(bin),
        "NATIVE_BUILD",
    )?;
    Ok(())
}

// verus-boundary 662ad90f46bf209f93934849732bd4ad81559d8bc2abcc24c30cf490e08fbbfc Send one native request and compare one bounded newline-terminated response
pub fn exchange(
    input: &mut impl std::io::Write,
    output: &mut impl std::io::BufRead,
    id: usize,
    case: usize,
    args: &[u64],
    expected: &str,
) -> Result<()> {
    use std::io::{BufRead, Read};
    let io = |e| format!("NATIVE_RUN: case {case}: {e}");
    write!(input, "{id}").map_err(io)?;
    for arg in args {
        write!(input, " {arg}").map_err(io)?;
    }
    writeln!(input).map_err(io)?;
    input.flush().map_err(io)?;
    let mut actual = String::new();
    output
        .take(expected.len() as u64 + 1)
        .read_line(&mut actual)
        .map_err(io)?;
    if actual.strip_suffix('\n') != Some(expected) {
        return Err(format!(
            "DIFF_MISMATCH: case {case}, expected {expected}, got {actual:?}"
        ));
    }
    Ok(())
}

// verus-boundary 126ccc738816d4c009c8433f9316410d10aa1e27a0a22cf789f930318c15a42b Decode a lane operand in a differential case.
fn read(a: Atom, args: &[u64], vals: &[u64]) -> u64 {
    match a {
        Atom::Param(i) => args[i],
        Atom::Const(n) => n,
        Atom::Temp(i) => vals[i],
    }
}
// verus-boundary 601c0cc1dd40a46bfb78ac2691ad030813c694cd9cff859e900244fe074c38f5 Decode a conjunction of SSA comparisons in an input record.
fn holds(bounds: &[Bound], args: &[u64], vals: &[u64]) -> bool {
    bounds
        .iter()
        .all(|&(a, b)| read(a, args, vals) <= read(b, args, vals))
}

// verus-boundary fade4a588a1626f038e995a5bddbb2e8dc6102be7ead300c92b0010fcd321c92 Evaluate input-only borrow nodes with the same verified limb arithmetic as the body.
pub fn predicates(f: &Function, args: &[u64]) -> Vec<u64> {
    let mut values = Vec::with_capacity(f.predicate_len);
    for &node in &f.nodes[..f.predicate_len] {
        let Node::Limb { op: Op::Sub, x, y, carry, high: true } = node else {
            unreachable!("invalid input predicate")
        };
        let value = |a| read(a, args, &values);
        values.push(crate::limits::limb(false, value(x), value(y), value(carry), true));
    }
    values
}
// verus-boundary a2be89245a01ba08c5017d8c0da92d9a0f8697bd4fe9bc6494c18670a694da4a Translate the SSA record into the reference row using the verified arithmetic evaluator.
pub fn interpret(f: &Function, args: &[u64]) -> Result<(bool, Vec<u64>)> {
    if args.len() != f.inputs {
        return Err("INVALID_INPUT: wrong arity".into());
    }
    let mut vals = predicates(f, args);
    if !holds(&f.requires, args, &vals) {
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
    let active = holds(&f.guard, args, &vals);
    if active {
        for &node in &f.nodes[f.predicate_len..] {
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

// verus-boundary 621d148363dbf3052a801611df860bdb1a11554c8871cce6a34dc1926710871d Supply ordered operands to the selected executable and specification layouts.
fn statements(code: &mut String, nodes: &[Node], start: usize, spec: bool) {
    let layout: Layout = if spec {
        omega_verus_stmt
    } else {
        omega_native_stmt
    };
    for (k, node) in nodes.iter().copied().enumerate() {
        let id = (k + start).to_string();
        let plan = node.emission(spec);
        let [x, y, a, b] = plan.args;
        let line = match plan.statement {
            0 | 1 => expand(layout, plan.statement, &[&id, &rust(x), &rust(y)]),
            2 => expand(layout, plan.statement, &[&id, &rust(x), &rust(y), &rust(a), &rust(b)]),
            3 | 4 => {
                let c = rust(a);
                if plan.check {
                    code.push_str(&expand(omega_word_check, 0, &[&c]));
                }
                code.push_str(&expand(
                    omega_word_expr,
                    plan.mode,
                    &[&id, &rust(x), &rust(y), &c],
                ));
                if plan.statement == 4 {
                    expand(omega_word_flag, plan.mode, &[&id, &id])
                } else {
                    expand(omega_word_low, plan.mode, &[&id, &id, &id, &id])
                }
            }
            _ => unreachable!("invalid generated statement"),
        };
        code.push_str(&line);
    }
}
// verus-boundary 07f4e9c0400dbf5918bbadd15231b25cf32ecddc0500a9acc674b35f5e0447ff Fill the array and separator layouts in register order.
fn array(atoms: &[Atom]) -> String {
    let items = atoms.iter().copied().map(rust).collect::<Vec<_>>();
    expand(omega_fields, 2, &[&items.join(&expand(omega_fields, 0, &[]))])
}

// verus-boundary 69c4c8de9087f342b9d494a30e4d0c8c3ebdf8d084594a0461fb9ba35db97613 Supply comparison operands to the generated conjunction.
fn check(bounds: &[Bound]) -> String {
    bounds
        .iter()
        .map(|&(a, b)| expand(omega_fields, 3, &[&rust(a), &rust(b)]))
        .collect::<Vec<_>>()
        .join(&expand(omega_fields, 1, &[]))
}

// verus-boundary 5706dced003e8d4c22bf78a477508859ef15bae3d4e440159a98bdb98b77a8a7 Bind result indices to the corresponding ordered SSA operands.
fn equality(values: &[Atom]) -> String {
    values
        .iter()
        .enumerate()
        .map(|(i, &v)| expand(omega_fields, 4, &[&i.to_string(), &rust(v)]))
        .collect::<Vec<_>>()
        .join(&expand(omega_fields, 1, &[]))
}

// verus-boundary 5695eb001c70bef4f22d1164dc7200fc43e34267f41468603e143461b9ebb911 Fill the ordered contract and executable layouts from one function.
fn function(code: &mut String, f: &Function, module: bool) {
    let (prefix, body) = f.nodes.split_at(f.predicate_len);
    let plan = function_plan(module, f.countdown.is_some(), !f.guard.is_empty(), !prefix.is_empty());
    let condition = |bounds: &[Bound]| {
        let mut predicates = String::new();
        statements(&mut predicates, prefix, 0, true);
        expand(omega_precondition, 1, &[&predicates, &check(bounds)])
    };
    for action in plan {
        let piece = match action {
            0 => continue,
            1 => expand(omega_precondition, 0, &[&check(&f.requires)]),
            2 => expand(omega_precondition, 0, &[&condition(&f.requires)]),
            3 => expand(omega_guarantee, action, &[&f.countdown.unwrap().exit.to_string()]),
            4 => expand(omega_guarantee, action, &[]),
            5 => expand(omega_guarantee, action, &[&check(&f.guard)]),
            6 => expand(omega_guarantee, 5, &[&condition(&f.guard)]),
            7 => {
                statements(code, &f.nodes, 0, true);
                continue;
            }
            8 => expand(omega_postamble, action, &[&equality(&f.result)]),
            9 => expand(omega_postamble, action, &[&equality(&f.fallback)]),
            10 => expand(omega_postamble, action, &[]),
            11 => expand(omega_signature, action, &[&f.name, &f.inputs.to_string(), &f.result.len().to_string()]),
            12 => {
                statements(code, prefix, 0, false);
                continue;
            }
            13 => expand(omega_signature, action, &[&check(&f.requires)]),
            14 => expand(omega_signature, action, &[]),
            15 => expand(omega_countdown, action, &[&f.countdown.unwrap().invariant.to_string()]),
            16 => {
                let c = f.countdown.unwrap();
                expand(omega_countdown, action, &[&c.guard.to_string(), &c.step.to_string()])
            }
            17 => expand(omega_outcome, action, &[&check(&f.guard), &array(&f.fallback)]),
            18 => {
                statements(code, body, prefix.len(), false);
                continue;
            }
            19 => {
                for &(a, b) in f.checks.keys() {
                    code.push_str(&expand(omega_outcome, action, &[&rust(a), &rust(b)]));
                }
                continue;
            }
            20 => expand(omega_outcome, action, &[&array(&f.result)]),
            _ => unreachable!("invalid function action"),
        };
        code.push_str(&piece);
    }
}

// verus-boundary 7403b314f5b86b84ebcbb6bda80076baec1a7aa16327ea424257dd9a0aa0584e Traverse the requested definitions and driver entries in source order.
fn file(functions: &[Function], mode: RustFile) -> String {
    let mut code = String::new();
    let loops = functions.iter().any(|f| f.countdown.is_some());
    for action in file_plan(mode, loops) {
        match action {
            0 => {}
            1..=3 => code.push_str(&expand(omega_heading, action, &[])),
            4 => {
                for f in functions {
                    function(&mut code, f, matches!(mode, RustFile::Module));
                }
            }
            5 => code.push_str(&expand(omega_input_line, action, &[])),
            6 | 7 => code.push_str(&expand(omega_numbers, action, &[])),
            8 => {
                for (i, f) in functions.iter().enumerate() {
                    code.push_str(&expand(omega_dispatch, action, &[&i.to_string(), &f.name]));
                }
            }
            9 => code.push_str(&expand(omega_dispatch, action, &[])),
            _ => unreachable!("invalid file action"),
        }
    }
    code
}

// verus-boundary e583488ddf63f1882424af626e8c96101c1528477decc3e67679235f136248e5 Emit an executable Rust source for the native differential protocol.
pub fn source(functions: &[Function]) -> String {
    render(functions, false)
}

// verus-boundary 0f98d08ab1e3807b4b634c5e59e828732ae86131231b46b98cbb72197f09cdb1 Render the requested Rust file.
pub fn render(functions: &[Function], module: bool) -> String {
    file(functions, if module { RustFile::Module } else { RustFile::Program })
}

// verus-boundary 501716f18d4a165099a61136203942860f869735c1790b5d4dc7e74f3cfefb1f Emit standalone stdin dispatch referring to generated library functions.
pub fn driver(functions: &[Function]) -> String {
    file(functions, RustFile::Driver)
}

// verus-boundary b4fa3c80bc5fd936f5a94a4ff01b4765f22d6ed7cee527c7712197249c53ad8a Read and store the selected endpoints until a pass makes no change.
fn intervals(f: &Function) -> (Vec<u64>, Vec<u64>) {
    let mut lo = vec![0; f.inputs];
    let mut hi = vec![u64::MAX; f.inputs];
    for _ in 0..f.inputs {
        let mut changed = false;
        for &(a, b) in &f.requires {
            let (path, lower) = column::sample_path(a, b);
            if path == 1 {
                let Atom::Param(i) = a else { unreachable!() };
                let cap = column::sample_clip(hi[i], read(b, &hi, &[]), 0, false);
                changed |= cap != hi[i];
                hi[i] = cap;
            }
            if lower {
                let Atom::Param(i) = b else { unreachable!() };
                let floor = column::sample_clip(lo[i], read(a, &lo, &[]), 0, true);
                changed |= floor != lo[i];
                lo[i] = floor;
            }
        }
        if !changed {
            break;
        }
    }
    (lo, hi)
}

// verus-boundary c57674e69df2d6c70aa6656e1a0fdae7c3b3a13aaffb2dbb66768a612bdd6f19 Traverse constraints and predicate borrow links, writing only parameter lanes.
fn constrain(f: &Function, guards: usize, lo: &[u64], hi: &[u64], args: &mut [u64]) {
    for _ in 0..f.inputs {
        let mut changed = false;
        for &(a, b) in f.requires.iter().chain(&f.guard[..guards]) {
            match column::sample_path(a, b).0 {
                1 => {
                    let Atom::Param(i) = a else { unreachable!() };
                    let new = column::sample_clip(args[i], read(b, args, &[]), lo[i], false);
                    changed |= args[i] != new;
                    args[i] = new;
                }
                2 => {
                    let mut next = a;
                    while let Atom::Temp(i) = next {
                        let Node::Limb { x, y, carry, .. } = f.nodes[i] else { break };
                        let (left, right, descend) = column::sample_word(
                            read(x, args, &[]), read(y, args, &[]), read(x, hi, &[]), read(y, lo, &[]),
                        );
                        if let Atom::Param(j) = y {
                            changed |= args[j] != right;
                            args[j] = right;
                        }
                        if let Atom::Param(j) = x {
                            changed |= args[j] != left;
                            args[j] = left;
                        }
                        if !descend {
                            break;
                        }
                        next = carry;
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }
}

// verus-boundary 5a4c59742db140aeb1b130770269843246aebf140383d071d8c4fa9ac8a8b79b Advance the fixed stream, reuse the input buffer and independently evaluate the required predicates.
pub fn sample(f: &Function, k: usize, seed: &mut u64) -> Result<Vec<u64>> {
    let (mode, mut guards) = column::sample_plan(k, f.guard.len());
    if mode == 0 {
        return Ok(f.witness.clone());
    }
    let (lo, hi) = intervals(f);
    let mut args = Vec::with_capacity(f.inputs);
    // Only a failed guarded attempt redraws this row from its starting
    // state. The caller's stream advances exactly once per input lane.
    let mut saved = *seed;
    let mut state = seed;
    loop {
        args.clear();
        for (&l, &h) in lo.iter().zip(&hi) {
            let (random, point) = column::sample_pick(mode, l, h)
                .ok_or("VACUOUS_PRECONDITION: conflicting bounds")?;
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            args.push(if random { crate::limits::choose(l, h, *state) } else { point });
        }
        constrain(f, guards, &lo, &hi, &mut args);
        let valid = holds(&f.requires, &args, &predicates(f, &args));
        match column::sample_result(valid, guards) {
            1 => return Ok(args),
            2 => {
                guards = 0;
                state = &mut saved;
            }
            _ => return Err("PROOF_GAP: sampling failed".into()),
        }
    }
}
