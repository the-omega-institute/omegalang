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

// verus-boundary 6d2f4be97c7c32b25f7e20e5e144ec3f4154b8f76f455eb0fcebf5ad4c50d856 Render the precondition or violation query in SMT-LIB.
fn query(f: &Function, bug: bool) -> String {
    let mut s = "(set-logic QF_BV)\n".to_string();
    for i in 0..f.inputs {
        writeln!(s, "(declare-fun x{i} () (_ BitVec 64))").unwrap();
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
        for (i, &node) in f.nodes.iter().enumerate() {
            let (op, x, y) = match node {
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
// verus-boundary f6f9062845ab868441aa7f8d21bcff4f0f73505cff848122d8e6c2511330700e Translate a solver model to an SSA diagnostic using the widened Verus reference evaluator.
fn replay(f: &Function, args: &[u64]) -> Result<Option<String>> {
    let read = |a: Atom, t: &[u64]| match a {
        Atom::Param(i) => args[i],
        Atom::Const(n) => n,
        Atom::Temp(i) => t[i],
    };
    let holds = |(a, b): &(Atom, Atom)| read(*a, &[]) <= read(*b, &[]);
    if !f.requires.iter().all(holds) {
        return Err("SOLVER_MODEL: input violates requires".into());
    }
    let active = f.guard.iter().all(holds);
    let mut values = vec![];
    if active {
        for (i, &node) in f.nodes.iter().enumerate() {
            let v = |a| read(a, &values);
            let (op, a, b) = match node {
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

// verus-boundary 88819e9f0f99daf9c8da7f0515df8b9dac28f4ab23c8284d624d47f101e6671d Dispatch the solver and convert its replies to witness inputs or CLI diagnostics.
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
        let Some(values) = solve(f, true)? else {
            return Err(gap);
        };
        let failed =
            replay(f, &values)?.ok_or("SOLVER_MODEL: counterexample does not reproduce")?;
        return Err(format!(
            "COUNTEREXAMPLE:{}",
            serde_json::json!({"function":f.name,"args":values,"failure":failed})
        ));
    }
    Ok(())
}
