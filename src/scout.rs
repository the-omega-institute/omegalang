//! Bitwuzla is a source of candidate inputs. Only a replay can report a bug.
use crate::{
    Result,
    front::{Atom, Function, Node, Op},
    limits, proof,
};
use std::{fmt::Write as _, time::Duration};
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

// verus-boundary 5accd18d57263fe765854aff9f4c5c47b9c6819f254e1754bd0e909fb2f83f87 Invoke Bitwuzla with bounded wait and collect both output streams.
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
    let status = match child.wait_timeout(limit.saturating_sub(started.elapsed())) {
        Ok(Some(s)) => s,
        expired => {
            let _ = child.kill();
            child.wait().map_err(io)?;
            expired.map_err(io)?;
            return Err(TIMEOUT.into());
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

// verus-boundary a63e36113f0e756c43bcd5917776a8d8aeab2bc960724b88789ab2f87295df41 Encode a scalar SSA operand in SMT-LIB.
fn term(a: Atom) -> String {
    match a {
        Atom::Const(n) => format!("(_ bv{n} 64)"),
        Atom::Temp(i) => format!("t{i}"),
        Atom::Param(i) => format!("x{i}"),
    }
}

// verus-boundary 689d0ea5808db9bc293fc28c300edd9ed8707ec8783102b54ccc8d7f12807912 Render the precondition or violation query in SMT-LIB.
fn query(f: &Function, bug: bool) -> String {
    let mut s = "(set-logic QF_BV)\n".to_string();
    for i in 0..f.inputs {
        writeln!(s, "(declare-fun x{i} () (_ BitVec 64))").unwrap();
    }
    for (i, node) in f.nodes[..f.predicate_len].iter().enumerate() {
        let Node::Limb { x, y, carry, .. } = *node else { unreachable!() };
        let wide = |a| format!("((_ zero_extend 1) {})", term(a));
        writeln!(s, "(define-fun t{i} () (_ BitVec 64) (ite (bvult {} (bvadd {} {})) (_ bv1 64) (_ bv0 64)))",
            wide(x), wide(y), wide(carry)).unwrap();
    }
    for &(a, b) in &f.requires {
        writeln!(s, "(assert (bvule {} {}))", term(a), term(b)).unwrap();
    }
    if bug {
        let mut guard = "true".to_owned();
        for &(a, b) in &f.guard {
            guard = format!("(and {guard} (bvule {} {}))", term(a), term(b));
        }
        writeln!(s, "(define-fun active () Bool {guard})").unwrap();
        let mut failures = vec![];
        for (i, &node) in f.nodes.iter().enumerate().skip(f.predicate_len) {
            let (op, x, y) = match node {
                Node::Limb {
                    op,
                    x,
                    y,
                    carry,
                    high,
                } => {
                    // The 65th bit holds the carry (sum) or borrow (difference).
                    // Only f.checks decides whether it escapes the declared width.
                    let wide = |a| format!("((_ zero_extend 1) {})", term(a));
                    let op = if op == Op::Add { "bvadd" } else { "bvsub" };
                    let raw = format!("({op} ({op} {} {}) {})", wide(x), wide(y), wide(carry));
                    let result = if high {
                        format!("((_ zero_extend 63) ((_ extract 64 64) {raw}))")
                    } else {
                        format!("((_ extract 63 0) {raw})")
                    };
                    writeln!(s, "(define-fun t{i} () (_ BitVec 64) {result})").unwrap();
                    continue;
                }
                Node::Select {
                    left,
                    right,
                    yes,
                    no,
                } => {
                    writeln!(
                        s,
                        "(define-fun t{i} () (_ BitVec 64) (ite (bvule {} {}) {} {}))",
                        term(left),
                        term(right),
                        term(yes),
                        term(no)
                    )
                    .unwrap();
                    continue;
                }
                Node::Binary(op, x, y) => (op, x, y),
            };
            let (x, y) = (term(x), term(y));
            let operator = if op == Op::Add { "bvadd" } else { "bvsub" };
            writeln!(s, "(define-fun t{i} () (_ BitVec 64) ({operator} {x} {y}))").unwrap();
            let bad = match op {
                Op::Add => format!("(bvult t{i} {x})"),
                Op::Sub => format!("(bvult {x} {y})"),
            };
            failures.push(format!("(and active {bad})"));
        }
        for &(a, b) in f.checks.keys() {
            failures.push(format!("(and active (bvugt {} {}))", term(a), term(b)));
        }
        for (condition, bounds) in [("active", &f.post), ("(not active)", &f.otherwise)] {
            for &(a, b) in bounds {
                failures.push(format!(
                    "(and {condition} (distinct {} {}))",
                    term(a),
                    term(b)
                ));
            }
        }
        writeln!(s, "(assert (or false {}))", failures.join(" ")).unwrap();
    }
    s.push_str("(check-sat)\n");
    s
}

// verus-boundary 9faeef2c9996a70150561ad401b31a0c608c26547e0f61304cd6de5d0623fdaa Decode one named Bitwuzla value for every input lane.
fn model(reply: Reply, inputs: usize) -> Result<Option<Vec<u64>>> {
    if reply.status != Some(0) {
        return Err(format!(
            "SOLVER_ERROR: {:?}: {} {}",
            reply.status, reply.stderr, reply.stdout
        ));
    }
    let mut lines = reply.stdout.lines().map(str::trim);
    let bad = "SOLVER_MODEL: malformed or incomplete output";
    match lines.next() {
        Some("unsat") if lines.next().is_none() => return Ok(None),
        Some("unknown") => return Err("SOLVER_UNKNOWN: no decision".into()),
        Some("sat") if lines.next() == Some("(") => {}
        _ => return Err(bad.into()),
    }
    let mut values = vec![None; inputs];
    for line in lines.by_ref() {
        if line == ")" {
            if lines.next().is_some() {
                return Err(bad.into());
            }
            return values
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .map(Some)
                .ok_or_else(|| bad.into());
        }
        let (name, bits) = line
            .strip_prefix("(define-fun x")
            .and_then(|s| s.strip_suffix(')'))
            .and_then(|s| s.split_once(" () (_ BitVec 64) #b"))
            .ok_or(bad)?;
        let index = name.parse::<usize>().map_err(|_| bad)?;
        let slot = values.get_mut(index).ok_or(bad)?;
        if slot.is_some() || bits.len() != 64 || !bits.bytes().all(|b| matches!(b, b'0' | b'1')) {
            return Err(bad.into());
        }
        *slot = Some(u64::from_str_radix(bits, 2).map_err(|_| bad)?);
    }
    Err(bad.into())
}

// Replay inputs with widened arithmetic and stop at the first concrete failure.
// verus-boundary e99988b59ef2f5962dd9157ccd66b9564c31f654ac84a6f84a6d7befb526c2f7 Translate a solver model to an SSA diagnostic using the widened Verus reference evaluator.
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
        for (&(a, b), &reason) in &f.checks {
            if read(a, &values) > read(b, &values) {
                return Ok(Some(reason.into()));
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

// verus-boundary b6e2f739c0b67f1d97dc28684815f6ea6d2b41db9d816986ab3933cde21ff52c Dispatch the solver and convert its replies to witness inputs or CLI diagnostics.
pub fn prepare(
    f: &mut Function,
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
    if f.witness.is_empty() {
        let values = solve(f, false)?.ok_or("VACUOUS_PRECONDITION: solver found no witness")?;
        replay(f, &values)?;
        f.witness = values;
    }
    if let Err(gap) = proof::validate(f) {
        if f.countdown.is_some() {
            return Err(gap);
        }
        // A complete witness may already demonstrate the failed obligation.
        // Only report it if it passes the filter and fails during replay.
        let (values, failed) = if f.witness.len() == f.inputs
            && let Ok(Some(failure)) = replay(f, &f.witness)
        {
            (f.witness.clone(), failure)
        } else {
            let Some(values) = solve(f, true)? else {
                return Err(gap);
            };
            let failure =
                replay(f, &values)?.ok_or("SOLVER_MODEL: counterexample does not reproduce")?;
            (values, failure)
        };
        return Err(format!(
            "COUNTEREXAMPLE:{}",
            serde_json::json!({"function":f.name,"args":values,"failure":failed})
        ));
    }
    Ok(())
}
