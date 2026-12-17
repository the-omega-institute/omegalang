//! Independent integer evaluator and checked native code for the same typed IR.
use crate::{
    Result,
    column::{self, Interval, RustFile, file_plan, function_plan, generated_rust::*},
    emit::{
        Layout, append, decimal, expand, omega_native_stmt, omega_operand, omega_verus_stmt, omega_word_check,
        omega_word_expr, omega_word_flag, omega_word_low,
    },
    front::{Atom, Bound, Function, Node, Op},
    proof::{input_range, input_ranges},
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

// verus-boundary 045a4a0e3cb8407b9d0b513923b90ca04b50a5eefd2751e276e4d9782d13f3a6 Close pipes and join every started process even when a later startup or comparison fails.
pub fn with_drivers<W, R: std::io::BufRead, P, T>(
    programs: &[(&str, &Path)],
    mut launch: impl FnMut(&Path) -> Result<(W, R, P)>,
    mut wait: impl FnMut(P) -> Result<()>,
    compare: impl FnOnce(&mut [(&str, W, R)]) -> Result<T>,
) -> Result<T> {
    if programs.is_empty() {
        return Err("NATIVE_RUN: missing driver".into());
    }
    let mut processes = Vec::new();
    let mut pipes = Vec::new();
    let mut result = (|| {
        for &(name, path) in programs {
            let (input, output, child) = launch(path)?;
            processes.push((name, child));
            pipes.push((name, input, output));
        }
        compare(&mut pipes)
    })();
    for (name, input, mut output) in pipes {
        drop(input);
        if result.is_ok() {
            match output.fill_buf() {
                Ok([]) => {}
                Ok(_) => result = Err(format!("DIFF_MISMATCH: extra output from {name}")),
                Err(e) => result = Err(format!("NATIVE_RUN: {name}: {e}")),
            }
        }
    }
    for (name, child) in processes {
        if let Err(e) = wait(child)
            && result.is_ok()
        {
            result = Err(format!("NATIVE_RUN: {name}: {e}"));
        }
    }
    result
}

// verus-boundary 887cd5a5d85ec4bc4f48ecb631516bdf9be4f6c370007b51f1bb616774f7a9ca Send one case to the standalone and optional module processes and check both replies.
pub fn exchange(
    drivers: &mut [(&str, impl std::io::Write, impl std::io::BufRead)],
    id: usize,
    case: usize,
    args: &[u64],
    expected: &str,
) -> Result<()> {
    use std::io::{BufRead, Read};
    for (name, input, _) in drivers.iter_mut() {
        let io = |e| format!("NATIVE_RUN: {name} case {case}: {e}");
        write!(input, "{id}").map_err(io)?;
        for arg in args {
            write!(input, " {arg}").map_err(io)?;
        }
        writeln!(input).map_err(io)?;
        input.flush().map_err(io)?;
    }
    let mut actual = String::new();
    for (name, _, output) in drivers {
        actual.clear();
        output
            .take(expected.len() as u64 + 1)
            .read_line(&mut actual)
            .map_err(|e| format!("NATIVE_RUN: {name} case {case}: {e}"))?;
        if actual.strip_suffix('\n') != Some(expected) {
            return Err(format!(
                "DIFF_MISMATCH: {name} case {case}, expected {expected}, got {actual:?}"
            ));
        }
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
// verus-boundary db68e53392b4ac06a7004110a9caee677b4f3aeec1146ff8987ee12d31620954 Decode a conjunction of SSA comparisons in an input record.
fn failed_bound(bounds: &[Bound], args: &[u64], vals: &[u64]) -> Option<(u64, u64)> {
    bounds
        .iter()
        .map(|&(a, b)| (read(a, args, vals), read(b, args, vals)))
        .find(|(x, y)| x > y)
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
// verus-boundary 2f168e6c7bcec7a520fd05de06d79a188417c72e7f1046be4d998649bc002b9c Translate the SSA record into the reference row using the verified arithmetic evaluator.
pub fn interpret(f: &Function, args: &[u64]) -> Result<(bool, Vec<u64>)> {
    if args.len() != f.inputs {
        return Err("INVALID_INPUT: wrong arity".into());
    }
    let mut vals = predicates(f, args);
    if let Some((x, y)) = failed_bound(&f.requires, args, &vals) {
        return Err(format!("INVALID_INPUT: requires ({x} > {y})"));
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
    let active = failed_bound(&f.guard, args, &vals).is_none();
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
// verus-boundary 0f6ca03803f8b876513e52ece6fb49b4e90906a6a8b6704fda6a0d0834d65a79 Render an SSA atom in Rust syntax.
fn rust(a: Atom) -> String {
    let (kind, value) = column::key(a);
    expand(omega_operand, kind, &[&decimal(value.into())])
}

// verus-boundary 558b76544fa478c280419a77521b71fe40c6d0fc8ef5424a26c39f844f04ab61 Bind generated template numbers to byte layouts and write the selected fields in order.
fn statements(code: &mut Vec<u8>, nodes: &[Node], start: usize, spec: bool) {
    const TEMPLATES: [Layout; 6] = [
        omega_native_stmt, omega_verus_stmt, omega_word_check,
        omega_word_expr, omega_word_low, omega_word_flag,
    ];
    for (k, node) in nodes.iter().copied().enumerate() {
        let plan = node.statements(spec);
        let id = decimal((k + start) as u128);
        let operands: [std::cell::OnceCell<String>; 4] = Default::default();
        for &[template, variant, first, end] in &plan.rows[plan.first..plan.end] {
            let sources = &plan.sources[first as usize..end as usize];
            let mut fields = [""; 5];
            let args = &mut fields[..sources.len()];
            for (field, &source) in args.iter_mut().zip(sources) {
                *field = if source == 0 {
                    &id
                } else {
                    let i = source as usize - 1;
                    operands[i].get_or_init(|| rust(plan.args[i]))
                };
            }
            append(code, TEMPLATES[template as usize], variant, args);
        }
    }
}
// verus-boundary 1576385f5e8d254dfe4c542195a7f3998c59419cd6ae4db3eef46d2bc3e24495 Resolve the nonzero argument slots of a generated template.
fn fill<const N: usize, S: AsRef<str> + Default>(
    out: &mut Vec<u8>, layout: Layout, variant: u64, sources: [u64; N], read: impl Fn(u64) -> S,
) {
    let count = sources.iter().position(|&s| s == 0).unwrap_or(N);
    let values = sources.map(|s| if s == 0 { S::default() } else { read(s) });
    let args = values.each_ref().map(AsRef::as_ref);
    append(out, layout, variant, &args[..count]);
}

// verus-boundary b2f4caa793513054e6f50afa62327e0f05c6579f608ae7d93872f747327793b9 Walk the selected input list and bind individual fields, separators and wrapper sources.
fn list(f: &Function, field: u64, prefix: &std::cell::OnceCell<String>, native: bool) -> Option<String> {
    let [data, separator, item, x, y, wrapper, a, b] = column::list_fields(field);
    let (bounds, values): (&[Bound], &[Atom]) = match data {
        0 => (&f.requires, &[]),
        1 => (&f.guard, &[]),
        2 => (&[], &f.result),
        3 => (&[], &f.fallback),
        _ => unreachable!(),
    };
    let mut text = Vec::new();
    let sep = expand(omega_fields, separator, &[]);
    let mut cursor = 0;
    let size = bounds.len() + values.len();
    loop {
        let (i, separate) = match column::list_next(bounds, size, &mut cursor, native) {
            column::ListRow::Item(i, separate) => (i, separate),
            column::ListRow::Done => break,
            column::ListRow::Omit => return None,
        };
        if separate { text.extend_from_slice(sep.as_bytes()); }
        let read = |slot| match slot {
            1 => rust(if bounds.is_empty() { values[i] } else { bounds[i].0 }),
            2 => rust(bounds[i].1),
            3 => decimal(i as u128),
            _ => unreachable!(),
        };
        if item == 0 {
            text.extend_from_slice(read(x).as_bytes());
        } else {
            fill(&mut text, omega_fields, item, [x, y], read);
        }
    }
    let text = String::from_utf8(text).expect("invalid list");
    if wrapper == 0 {
        return Some(text);
    }
    let layouts: [Layout; 2] = [omega_precondition, omega_fields];
    let mut wrapped = Vec::new();
    fill(&mut wrapped, layouts[wrapper as usize - 1], wrapper, [a, b], |slot| match slot {
        1 => text.as_str(),
        2 => prefix.get_or_init(|| {
            let mut code = Vec::new();
            statements(&mut code, &f.nodes[..f.predicate_len], 0, true);
            String::from_utf8(code).expect("invalid predicate")
        }).as_str(),
        _ => unreachable!(),
    });
    Some(String::from_utf8(wrapped).expect("invalid wrapper"))
}

// verus-boundary 603087f2ad296f7aba15dd4ddf086db70eb0a9a1b2e24ed683c55c258e204b77 Resolve function values and traverse the generated node ranges and local checks.
fn function(code: &mut Vec<u8>, f: &Function, module: bool) {
    const TEMPLATES: [Layout; 6] = [
        omega_precondition, omega_guarantee, omega_postamble,
        omega_signature, omega_countdown, omega_outcome,
    ];
    let cuts = [0, f.predicate_len, f.nodes.len()];
    let prefix = std::cell::OnceCell::new();
    let plan = function_plan(module, f.countdown.is_some(), !f.guard.is_empty(), f.predicate_len != 0);
    for action in plan.into_iter().filter(|&a| a != 0) {
        let [repeat, template, variant, a, b, c] = column::function_fields(action);
        let piece = |out: &mut Vec<u8>, bound: Option<Bound>| {
            fill(out, TEMPLATES[template as usize], variant, [a, b, c], |slot| match slot {
                1 => f.name.clone(),
                2 => decimal(f.inputs as u128),
                3 => decimal(f.result.len() as u128),
                4 => decimal(f.countdown.unwrap().exit.into()),
                5 => decimal(f.countdown.unwrap().invariant.into()),
                6 => decimal(f.countdown.unwrap().guard.into()),
                7 => decimal(f.countdown.unwrap().step.into()),
                8 => rust(bound.unwrap().0),
                9 => rust(bound.unwrap().1),
                10..=17 => list(f, slot, &prefix, false).unwrap(),
                _ => unreachable!(),
            })
        };
        match repeat {
            0 => piece(code, None),
            1 => {
                for &bound in f.checks.keys() {
                    if !column::always_le(true, bound.0, bound.1) {
                        piece(code, Some(bound));
                    }
                }
            }
            2 => {
                let start = cuts[variant as usize];
                statements(code, &f.nodes[start..cuts[a as usize]], start, template != 0);
            }
            3 => {
                if let Some(condition) = list(f, a, &prefix, true) {
                    let fallback = std::cell::OnceCell::new();
                    fill(code, TEMPLATES[template as usize], variant, [a, b], |slot| {
                        if slot == a { condition.as_str() }
                        else { fallback.get_or_init(|| list(f, slot, &prefix, false).unwrap()).as_str() }
                    });
                }
            }
            _ => unreachable!(),
        }
    }
}

// verus-boundary 11da80a99719230067329ba4663da41b129abbf08f4ae7eb8347f35e57249e03 Bind file templates and traverse definitions or driver entries in source order.
fn file(functions: &[Function], mode: RustFile) -> String {
    const TEMPLATES: [Layout; 4] = [omega_heading, omega_input_line, omega_numbers, omega_dispatch];
    let mut code = Vec::new();
    let loops = functions.iter().any(|f| f.countdown.is_some());
    for action in file_plan(mode, loops).into_iter().filter(|&a| a != 0) {
        let [repeat, template, variant, a, b] = column::file_fields(action, mode);
        let layout = TEMPLATES[template as usize];
        match repeat {
            0 => append(&mut code, layout, variant, &[]),
            1 | 2 => {
                for f in functions {
                    function(&mut code, f, repeat == 2);
                }
            }
            3 => {
                for (i, f) in functions.iter().enumerate() {
                    fill(&mut code, layout, variant, [a, b], |slot| match slot {
                        1 => decimal(i as u128),
                        2 => f.name.clone(),
                        _ => unreachable!(),
                    });
                }
            }
            _ => unreachable!(),
        }
    }
    String::from_utf8(code).expect("invalid Rust file")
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

// verus-boundary 3b07b15618d9085ec3a3668569dcb65f39afae8df0d6ce74f3ee8ea6e89f7100 Traverse constraints and predicate borrow links, writing only parameter lanes.
fn constrain(f: &Function, guards: usize, inputs: &[Interval], args: &mut [u64]) {
    for _ in 0..f.inputs {
        let mut changed = false;
        for &(a, b) in f.requires.iter().chain(&f.guard[..guards]) {
            match column::sample_path(a, b).0 {
                1 => {
                    let Atom::Param(i) = a else { unreachable!() };
                    let new = column::sample_clip(args[i], read(b, args, &[]), inputs[i].lo, false);
                    changed |= args[i] != new;
                    args[i] = new;
                }
                2 => {
                    let mut next = a;
                    while let Atom::Temp(i) = next {
                        let Node::Limb { x, y, carry, .. } = f.nodes[i] else { break };
                        let (left, right, descend) = column::sample_word(
                            read(x, args, &[]), read(y, args, &[]),
                            input_range(x, inputs).hi, input_range(y, inputs).lo,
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

// verus-boundary 3089cf607ee33782e83ad69537173b5a75f69b7c02f88f4794e2e5e5c8eb453b Bind the immutable input bounds to this function for a single differential batch.
pub fn sampler(f: &Function) -> impl Fn(usize, &mut u64) -> Result<Vec<u64>> + '_ {
    let inputs = input_ranges(f);
    move |k, seed| sample(f, &inputs, k, seed)
}

// verus-boundary 9e0358116c263d508c70f543f4d323b5659c98896e8ad3dd55130f7631c94fc8 Advance the fixed stream, reuse the input buffer and independently evaluate the required predicates.
fn sample(f: &Function, inputs: &[Interval], k: usize, seed: &mut u64) -> Result<Vec<u64>> {
    let (mode, mut guards) = column::sample_plan(k, f.guard.len());
    if mode == 0 {
        return Ok(f.witness.clone());
    }
    let mut args = Vec::with_capacity(f.inputs);
    // Only a failed guarded attempt redraws this row from its starting
    // state. The caller's stream advances exactly once per input lane.
    let mut saved = *seed;
    let mut state = seed;
    loop {
        args.clear();
        for &Interval { lo: l, hi: h } in inputs {
            let (random, point) = column::sample_pick(mode, l, h)
                .ok_or("VACUOUS_PRECONDITION: conflicting bounds")?;
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            args.push(if random { crate::limits::choose(l, h, *state) } else { point });
        }
        constrain(f, guards, inputs, &mut args);
        let valid = failed_bound(&f.requires, &args, &predicates(f, &args)).is_none();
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
