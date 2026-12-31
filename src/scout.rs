//! Bitwuzla is a source of candidate inputs. Only a replay can report a bug.
use crate::{
    Result,
    column::{self, generated_scout::*},
    emit::{decimal, expand},
    front::{Atom, Function, Node, Op},
    limits, proof,
};
use std::time::Duration;
use std::{
    io::{Read, Seek, Write},
    process::{Command, Stdio},
    time::Instant,
};
use wait_timeout::ChildExt;

const DEADLINE: Duration = Duration::from_millis(200);
const TIMEOUT: &str = "SOLVER_TIMEOUT: 200 ms budget exhausted";

pub struct Reply {
    pub status: Option<i32>,
    pub stdout: String,
    pub stderr: String,
}

// verus-boundary a36a3ef1bbda614398d078570b42d02b4895c6b6d51e98f5fb02ebc996872f9c Invoke Bitwuzla with bounded wait and collect both output streams.
pub fn run(program: &str, args: &[&str], text: &str, limit: Duration) -> Result<Reply> {
    let io = |e: std::io::Error| format!("SOLVER_ERROR: {e}");
    let mut stdin = tempfile::tempfile().map_err(io)?;
    stdin.write_all(text.as_bytes()).map_err(io)?;
    stdin.rewind().map_err(io)?;
    let mut stdout = tempfile::tempfile().map_err(io)?;
    let mut stderr = tempfile::tempfile().map_err(io)?;
    let started = Instant::now();
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::from(stdin))
        .stdout(Stdio::from(stdout.try_clone().map_err(io)?))
        .stderr(Stdio::from(stderr.try_clone().map_err(io)?))
        .spawn()
        .map_err(io)?;
    let waiting = Instant::now();
    let launch = waiting.duration_since(started);
    let status = match child.wait_timeout(limit.saturating_sub(launch)) {
        Ok(Some(s)) => s,
        expired => {
            let wait = waiting.elapsed();
            let _ = child.kill();
            child.wait().map_err(io)?;
            expired.map_err(io)?;
            return Err(format!("{TIMEOUT} launch_us={} wait_us={}", launch.as_micros(), wait.as_micros()));
        }
    };
    let mut reply = Reply {
        status: status.code(),
        stdout: String::new(),
        stderr: String::new(),
    };
    stdout.rewind().map_err(io)?;
    stderr.rewind().map_err(io)?;
    stdout.read_to_string(&mut reply.stdout).map_err(io)?;
    stderr.read_to_string(&mut reply.stderr).map_err(io)?;
    Ok(reply)
}

// verus-boundary cab2d973a7f506e4203366c094a19995e335d29074217aebfa9920cd734b08be Render the typed operand using the shared tag and exact decimal value.
fn term(a: Atom) -> String {
    let (kind, value) = column::key(a);
    expand(omega_smt_atom, kind, &[&decimal(value.into())])
}

// verus-boundary 0e7cf958085c909eb3de4835dc78f239e753a5c32b8a262989d968788c2bbc2a Read ordered SSA arguments and expand the selected bit-vector definition and failure.
fn define(i: usize, node: Node, pred: bool, text: &mut String, failures: &mut Vec<String>) {
    let (args, [form, count, wide, failure]) = column::smt_node(node, pred);
    let (wrap, first, second) = column::smt_fields(wide, failure);
    let mut terms = Vec::with_capacity(count as usize);
    let mut cursor = 0;
    while let Some((slot,_,_,next)) = column::node_step(0,cursor,count as usize,0) {
        terms.push(term(args[slot]));
        cursor = next;
    }
    let fields: Vec<_> = terms.iter().map(String::as_str).collect();
    let expr = if wrap {
        let raw = expand(omega_smt_wide, wide, &fields);
        expand(omega_smt_expr, form, &[&raw])
    } else {
        expand(omega_smt_expr, form, &fields)
    };
    let name = term(Atom::Temp(i));
    text.push_str(&expand(omega_smt_line, 2, &[&name, &expr]));
    if failure != 0 {
        let pair = [name.as_str(), fields[0], fields[1]];
        failures.push(expand(omega_smt_clause, failure, &[pair[first],pair[second]]));
    }
}

// verus-boundary 8ff81ac7af54b07c017889b707c962c7405a5b32c83e678597659b135c4af97f Traverse the selected query sections, collecting terms in SSA order.
fn query(f: &Function, bug: bool) -> String {
    let mut text = String::new();
    let mut failures = Vec::new();
    let mut guard = String::new();
    let phases = column::smt_steps(bug);
    let mut at = 0;
    while let Some((slot,_,_,next_phase)) = column::node_step(0,at,phases.len(),0) {
        at = next_phase;
        let phase = phases[slot];
        let (start, end) = column::query_range(f, phase);
        let mut cursor = start;
        while let Some((op, i, next)) = column::query_row(phase, cursor, start, end) {
            match op {
                1 => text.push_str(&expand(omega_smt_line, 1, &[&term(Atom::Param(i))])),
                2 | 5 => define(i, f.nodes[i], op == 2, &mut text, &mut failures),
                3 => {
                    let (a, b) = f.requires[i];
                    text.push_str(&expand(omega_smt_clause, op, &[&term(a), &term(b)]));
                }
                4 => {
                    let (a, b) = f.guard[i];
                    guard = expand(omega_smt_clause, op, &[&guard, &term(a), &term(b)]);
                }
                6..=8 => {
                    let (a, b) = match op {
                        6 => f.checks[i].0,
                        7 => f.post[i],
                        _ => f.otherwise[i],
                    };
                    failures.push(expand(omega_smt_clause, op, &[&term(a), &term(b)]));
                }
                9 => text.push_str(&expand(omega_smt_line, 4, &[&failures.join(" ")])),
                10 => text.push_str(&expand(omega_smt_line, 5, &[])),
                11 => text.push_str(&expand(omega_smt_line, 0, &[])),
                12 => guard = expand(omega_smt_line, 6, &[]),
                13 => text.push_str(&expand(omega_smt_line, 3, &[&guard])),
                _ => unreachable!(),
            }
            cursor = next;
        }
    }
    text
}

// verus-boundary 6b5815f81684c9c953775aef3d36629506afdee46bf2fe6c0b592e025a582f74 Match generated model delimiters and store exactly one checked word per input.
fn model(reply: Reply, inputs: usize) -> Result<Option<Vec<u64>>> {
    let bad = "SOLVER_MODEL: malformed or incomplete output";
    let tokens = [1, 2, 3, 4, 5, 6, 7].map(|k| expand(omega_model_text, k, &[]));
    let mut lines = reply.stdout.lines().map(str::trim).peekable();
    let mut values = vec![None; inputs];
    let mut filled = 0;
    let mut state = 0;
    loop {
        let line = lines.next().unwrap_or_default();
        let field = line.strip_prefix(&tokens[5]);
        let token = if field.is_some() {
            6
        } else {
            tokens[..5].iter().position(|s| s == line).map_or(0, |i| i as u64 + 1)
        };
        let more = lines.peek().is_some();
        match column::model_line(state, token, reply.status == Some(0), more, filled == inputs) {
            next @ (1 | 2) => state = next,
            3 => {
                let (name, bits) = field.and_then(|s| s.strip_suffix(&tokens[4]))
                    .and_then(|s| s.split_once(&tokens[6])).ok_or(bad)?;
                let number = column::read_decimal(name.as_bytes()).ok_or(bad)?;
                let first = name.as_bytes().first().copied().unwrap_or_default();
                let index = column::model_slot(name.len(), first, number, inputs).ok_or(bad)?;
                let slot = &mut values[index];
                if !column::model_value(slot.is_some(), bits.len()) {
                    return Err(bad.into());
                }
                let (_, _, _, next) = column::node_step(0, filled, inputs, 0).ok_or(bad)?;
                *slot = Some(column::model_word(bits.as_bytes()).ok_or(bad)?);
                filled = next;
            }
            4 => return values.into_iter().collect::<Option<Vec<_>>>().map(Some).ok_or_else(|| bad.into()),
            5 => return Ok(None),
            6 => return Err("SOLVER_UNKNOWN: no decision".into()),
            7 => return Err(format!("SOLVER_ERROR: {:?}: {} {}", reply.status, reply.stderr, reply.stdout)),
            _ => return Err(bad.into()),
        }
    }
}

// Replay inputs with widened arithmetic and stop at the first concrete failure.
// verus-boundary da03617b1c096dc6492953929e2a3353c5cfa8f024cfd8c0824ac800f2ae1373 Translate a solver model to an SSA diagnostic using the widened Verus reference evaluator.
fn replay(f: &Function, args: &[u64]) -> Result<Option<String>> {
    let read = |a: Atom, t: &[u64]| match a {
        Atom::Param(i) => args[i],
        Atom::Const(n) => n,
        Atom::Temp(i) => t[i],
    };
    let mut values = crate::native::predicates(f, args);
    let holds = |(a, b): &(Atom, Atom)| read(*a, &values) <= read(*b, &values);
    if !f.requires.iter().all(holds) {
        return Err("SOLVER_MODEL: input violates requires".into());
    }
    let active = f.guard.iter().all(holds);
    if active {
        for (i, &node) in f.nodes.iter().enumerate().skip(f.predicate_len) {
            let v = |a| read(a, &values);
            let (op, a, b) = match node {
                Node::Limb {
                    op,
                    x,
                    y,
                    carry,
                    high,
                } => {
                    values.push(limits::limb(op == Op::Add, v(x), v(y), v(carry), high));
                    continue;
                }
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => {
                    values.push(limits::select(v(left), v(right), v(yes), v(no)));
                    continue;
                }
                Node::Binary(op, a, b) => (op, a, b),
            };
            match limits::reference(op == Op::Add, v(a), v(b)) {
                Some(v) => values.push(v),
                None => return Ok(Some(format!("{op:?} node {i}"))),
            }
        }
    }
    if active {
        for &((a, b), reason) in &f.checks {
            if read(a, &values) > read(b, &values) {
                return Ok(Some(reason.text().into()));
            }
        }
    }
    let post = if active { &f.post } else { &f.otherwise };
    if post
        .iter()
        .any(|&(a, b)| read(a, &values) != read(b, &values))
    {
        return Ok(Some("postcondition".into()));
    }
    Ok(None)
}

// verus-boundary c7add6c7cc7c946461405cb62f7585bf791dda1f97c9ffe02deb78cce82d11dc Dispatch the solver and convert its replies to a candidate witness or CLI diagnostics while borrowing the original SSA.
pub(crate) fn prepare_witness(
    f: &Function,
    replacement: &mut Option<Vec<u64>>,
    mut execute: impl FnMut(&str, &[&str], &str, Duration) -> Result<Reply>,
) -> Result<()> {
    let mut solve = |f: &Function, bug: bool| {
        model(
            execute(
                "bitwuzla",
                &["--print-model", "-t", "200"],
                &query(f, bug),
                DEADLINE,
            )?,
            f.inputs,
        )
    };
    let mut state = 0;
    let mut gap = None;
    let mut counterexample = None;
    let mut failure = None;
    loop {
        let witness = replacement.as_deref().unwrap_or(&f.witness);
        let ok = match state {
            0 => true,
            1 => {
                if let Some(values) = solve(f, false)? {
                    replay(f, &values)?;
                    *replacement = Some(values);
                    true
                } else {
                    false
                }
            }
            2 => {
                gap = proof::validate_count(f, witness.len()).err();
                gap.is_none()
            }
            3 => {
                failure = replay(f, witness).ok().flatten();
                true
            }
            4 => {
                counterexample = solve(f, true)?;
                if let Some(values) = &counterexample {
                    failure = replay(f, values)?;
                }
                counterexample.is_some()
            }
            5 => return Ok(()),
            6 => return Err("VACUOUS_PRECONDITION: solver found no witness".into()),
            7 => return Err(gap.unwrap()),
            8 => {
                let values = counterexample.as_deref().unwrap_or(witness);
                return Err(format!(
                    "COUNTEREXAMPLE:{}",
                    serde_json::json!({"function":f.name,"args":values,"failure":failure.unwrap()})
                ));
            }
            9 => return Err("SOLVER_MODEL: counterexample does not reproduce".into()),
            _ => unreachable!(),
        };
        state = column::scout_step(
            state, replacement.as_deref().unwrap_or(&f.witness).len(), f.inputs,
            f.countdown.is_some(), ok, failure.is_some(),
        );
    }
}

#[cfg(test)]
pub fn prepare(
    f: &mut Function,
    execute: impl FnMut(&str, &[&str], &str, Duration) -> Result<Reply>,
) -> Result<()> {
    let mut replacement = None;
    let result = prepare_witness(f, &mut replacement, execute);
    if let Some(witness) = replacement {
        f.witness = witness;
    }
    result
}
