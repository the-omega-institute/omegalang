#![forbid(unsafe_code)]

#[rustfmt::skip]
mod column;
mod emit;
mod finite;
mod front;
mod limits;
mod native;
mod proof;
mod scout;

use serde_json::{Value, json};
use std::{
    env, fs,
    io::{BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, String>;

struct Options {
    source: PathBuf,
    out: PathBuf,
    genesis: Option<PathBuf>,
    count: usize,
    module: bool,
    finite: bool,
    replay: Option<PathBuf>,
}
// verus-boundary 901ef84d49996a2f81617b0ea2ec9c5fc019e3ea73287a02e496e8ec8bc4c12f Parse command line flags and paths.
fn options(args: impl IntoIterator<Item = String>) -> Result<Options> {
    let mut args = args.into_iter();
    if args.next().as_deref() != Some("build") {
        return Err("USAGE: omegalang build FILE|--workspace [--diff-test=N] [--genesis=PATH] [--out-dir=DIR] [--emit-module] [--finite [--replay=FILE]]".into());
    }
    let mut source = None;
    let mut out = PathBuf::from("target_universe");
    let mut count = 1000;
    let mut module = false;
    let mut finite = false;
    let mut genesis = None;
    let mut replay = None;
    for arg in args {
        if arg == "--emit-module" && !module {
            module = true;
        } else if arg == "--finite" && !finite {
            finite = true;
        } else if let Some(v) = arg.strip_prefix("--replay=")
            && replay.is_none()
            && !v.is_empty()
        {
            replay = Some(PathBuf::from(v));
        } else if let Some(v) = arg.strip_prefix("--diff-test=") {
            count = v.parse().map_err(|_| "USAGE: invalid diff count")?;
            if count < 1000 {
                return Err("USAGE: minimum 1000 tests".into());
            }
        } else if let Some(v) = arg.strip_prefix("--out-dir=") {
            out = PathBuf::from(v)
        } else if let Some(v) = arg.strip_prefix("--genesis=") {
            genesis = Some(PathBuf::from(v))
        } else if source.is_none() && (arg == "--workspace" || !arg.starts_with('-')) {
            source = Some(PathBuf::from(if arg == "--workspace" {
                "workspace.omega"
            } else {
                &arg
            }))
        } else {
            return Err(format!("USAGE: unexpected argument {arg}"));
        }
    }
    Ok(Options {
        source: source.ok_or("USAGE: missing input")?,
        out,
        genesis,
        count,
        module,
        finite,
        replay,
    })
}
// verus-boundary 7468a2c58e995886e1f1bbe4a48c106ebc0b9a734ba478a2d320e9833affc763 Format OS errors in the CLI protocol.
fn io(e: std::io::Error) -> String {
    format!("IO_ERROR: {e}")
}
// verus-boundary d578e5a8ecb9611715af78f98d06bf0a3c44853ef19667216559fd6547b84bc7 Execute an external compiler or native executable, reading its status and streams.
fn run(cmd: &mut Command, kind: &str) -> Result<Vec<u8>> {
    let child = cmd.output().map_err(io)?;
    if child.status.success() {
        return Ok(child.stdout);
    }
    Err(format!(
        "{kind}: {:?} exited {}: {}{}",
        cmd.get_program(),
        child.status,
        String::from_utf8_lossy(&child.stdout),
        String::from_utf8_lossy(&child.stderr)
    ))
}

// verus-boundary 1df828a6c1faadfe39fc0dfb586e2ee082e8a7826c7472b023ef6d4e5aa65457 Exchange cases with the release executable and compare its stdout to reference values.
fn differential(
    functions: &[front::Function],
    n: usize,
    out: &Path,
    finite: bool,
    replay: &[Vec<u64>],
) -> Result<Value> {
    let src = out.join("impl.rs");
    let bin = out.join("native");
    let rust = native::source(functions);
    if rust.len() > proof::OUTPUT_BYTES {
        return Err(format!("CAPACITY: impl.rs byte {}", proof::OUTPUT_BYTES));
    }
    fs::write(&src, rust).map_err(io)?;
    run(
        Command::new("rustc")
            .args(["--edition", "2024", "--crate-name", "omega_native", "-O"])
            .arg(&src)
            .arg("-o")
            .arg(&bin),
        "NATIVE_BUILD",
    )?;
    let inputs = out.join("inputs.txt");
    let mut cases = BufWriter::new(fs::File::create(&inputs).map_err(io)?);
    let mut expected = vec![];
    let mut stats = vec![];
    let mut seed = 0x6a09e667f3bcc909;
    let dest = out.join("finite");
    let mut rule_written = false;
    if finite {
        fs::create_dir(&dest).map_err(io)?;
    }
    for (id, f) in functions.iter().enumerate() {
        let bundle = if finite {
            let b = finite::encode(f).map_err(|e| format!("{e} ({})", f.name))?;
            omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat)
                .map_err(|e| format!("L0_REJECTED: {} finite {e:?}", f.name))?;
            if let Some(s) = &b.substitution {
                fs::write(dest.join(format!("{}.before.ocirc", f.name)), &s.before).map_err(io)?;
                fs::write(dest.join(format!("{}.os01", f.name)), &s.plan).map_err(io)?;
                if !rule_written {
                    fs::write(dest.join("xor-self.ocirc"), &s.lemma).map_err(io)?;
                    fs::write(dest.join("xor-self.witness"), finite::LEMMA_WITNESS).map_err(io)?;
                    fs::write(dest.join("xor-self.lrat"), &s.lrat).map_err(io)?;
                    rule_written = true;
                }
            }
            for (ext, data) in [
                ("ocirc", &b.ocirc),
                ("lrat", &b.lrat),
                ("witness", &b.witness),
            ] {
                fs::write(dest.join(format!("{}.{ext}", f.name)), data).map_err(io)?;
            }
            Some(b)
        } else {
            None
        };
        let mut active = 0;
        let samples = (0..n).map(|k| native::sample(f, k, &mut seed));
        for (k, args) in samples.chain(replay.iter().cloned().map(Ok)).enumerate() {
            let args = args?;
            let (taken, values) = native::interpret(f, &args)?;
            if let Some(b) = &bundle {
                let (branch, returned) = b.observe(&args)?;
                if branch != taken || returned != values {
                    return Err(format!("DIFF_MISMATCH: {} circuit case {k}", f.name));
                }
            }
            if k < n {
                active += usize::from(taken);
            }
            writeln!(
                cases,
                "{id} {}",
                args.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            )
            .map_err(io)?;
            expected.push(format!("{taken} {values:?}"));
        }
        if !f.nodes.is_empty() && active == 0 {
            return Err(format!(
                "DIFF_COVERAGE: {} did not execute its arithmetic",
                f.name
            ));
        }
        let nodes = f.nodes.len() + usize::from(f.countdown.is_some());
        stats.push(json!({"name":f.name,"witness":f.witness,"nodes":nodes,"obligations":nodes+f.checks.len(),"cases":n,"active":active,"fallback":n-active}));
        if let Some(b) = bundle {
            stats[id]["finite"] = json!({
                "format":"OC01","prefix":format!("finite/{}",f.name),
                "input_bits":b.witness.len()*8,"active":b.active,"result":b.result,"fallback":b.fallback
            });
            if let Some(bound) = b.countdown_bound {
                stats[id]["finite"]["countdown_bound"] = json!(bound);
            }
            if let Some(s) = b.substitution {
                stats[id]["finite"]["substitution"] = json!({
                    "format":"OS01","lemma":"finite/xor-self","sites":s.sites,
                    "before":{"active":s.active,"result":s.result,"fallback":s.fallback}
                });
            }
        }
    }
    cases.flush().map_err(io)?;
    drop(cases);
    let result = run(
        Command::new(bin).stdin(Stdio::from(fs::File::open(&inputs).map_err(io)?)),
        "NATIVE_RUN",
    )?;
    let text = String::from_utf8(result).map_err(|_| "DIFF_MISMATCH: invalid output encoding")?;
    let mut output = text.lines();
    for (i, line) in expected.iter().enumerate() {
        let actual = output.next();
        if actual != Some(line.as_str()) {
            return Err(format!(
                "DIFF_MISMATCH: case {i}, expected {line}, got {actual:?}"
            ));
        }
    }
    if output.next().is_some() {
        return Err("DIFF_MISMATCH: extra output".into());
    }
    let mut report = json!({"functions":stats,"diff_test":n});
    if !replay.is_empty() {
        report["replayed"] = json!(replay.len());
    }
    Ok(report)
}

// verus-boundary b79af15e3c4e3de0f41a48d1ac9edabf2f28a6aa57088ed1ebfa36a66e7fe45b Read a bounded JSON sequence of concrete machine-word inputs for a single function
fn read_replay(path: &Path) -> Result<Vec<Vec<u64>>> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .map_err(io)?
        .take(proof::OUTPUT_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(io)?;
    if bytes.len() > proof::OUTPUT_BYTES {
        return Err("CAPACITY: replay input exceeds 8 MiB".into());
    }
    let rows: Vec<Vec<u64>> =
        serde_json::from_slice(&bytes).map_err(|e| format!("INVALID_INPUT: replay {e}"))?;
    if rows.is_empty() {
        return Err("INVALID_INPUT: empty replay".into());
    }
    Ok(rows)
}

// verus-boundary 3e7608e958bc2cef6eddbb295a029436bb86495e05e8d0baaa4abb99134f84ec Read sources, dispatch tools, verify through L0 and publish files.
fn build(o: Options) -> Result<Value> {
    if o.out.join("finite").try_exists().map_err(io)?
        || o.out.join("replay").try_exists().map_err(io)?
    {
        return Err(
            "OUTPUT_EXISTS: choose an output path without a finite or replay directory".into(),
        );
    }
    let genesis = omegamm0_core::GENESIS;
    if let Some(path) = o.genesis
        && fs::read(path).map_err(io)? != genesis
    {
        return Err("GENESIS_MISMATCH: expected pinned L0".into());
    }
    let mut source = Vec::new();
    fs::File::open(o.source)
        .map_err(io)?
        .take(front::SOURCE_BYTES as u64 + 1)
        .read_to_end(&mut source)
        .map_err(io)?;
    if source.len() > front::SOURCE_BYTES {
        return Err(format!("CAPACITY: source byte {}", front::SOURCE_BYTES));
    }
    let text = std::str::from_utf8(&source)
        .map_err(|e| format!("PARSE_ERROR: UTF-8 at byte {}", e.valid_up_to()))?;
    let mut funcs = front::parse(text)?;
    let rows = match o.replay {
        Some(file) if o.finite && funcs.len() == 1 => read_replay(&file)?,
        Some(_) => return Err("USAGE: replay requires --finite and one function".into()),
        None => Vec::new(),
    };
    for f in &mut funcs {
        scout::prepare(f, scout::run).map_err(|err| {
            if err.starts_with("COUNTEREXAMPLE:") {
                err
            } else {
                format!("{err} ({})", f.name)
            }
        })?;
    }
    let prefix = std::str::from_utf8(genesis).map_err(|_| "GENESIS_MISMATCH: invalid UTF-8")?;
    let initial = proof::emit(prefix, &funcs)?;
    let parent = o
        .out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(io)?;
    let stage = tempfile::Builder::new()
        .prefix("omega-")
        .tempdir_in(parent)
        .map_err(io)?;
    let dir = stage.path();
    compile_proof(dir, initial)?;
    let report = differential(&funcs, o.count, dir, o.finite, &rows)?;
    let mut start = 0;
    while let Some(end) = limits::replay_end(start, rows.len()) {
        let part = dir.join("replay").join(start.to_string());
        fs::create_dir_all(&part).map_err(io)?;
        compile_proof(&part, proof::replay(prefix, &funcs[0], &rows, start)?)?;
        start = end;
    }
    fs::write(dir.join("report.json"), report.to_string()).map_err(io)?;
    if o.module {
        for (name, body) in [
            ("module.rs", native::render(&funcs, true)),
            ("driver.rs", native::driver(&funcs)),
        ] {
            if body.len() > proof::OUTPUT_BYTES {
                return Err(format!("CAPACITY: {name} byte {}", proof::OUTPUT_BYTES));
            }
            fs::write(dir.join(name), body).map_err(io)?;
        }
    }
    fs::create_dir_all(&o.out).map_err(io)?;
    if !rows.is_empty() {
        fs::rename(dir.join("replay"), o.out.join("replay")).map_err(io)?;
    }
    if o.finite {
        fs::rename(dir.join("finite"), o.out.join("finite")).map_err(io)?;
    }
    if o.module {
        for name in ["module.rs", "driver.rs"] {
            fs::rename(dir.join(name), o.out.join(name)).map_err(io)?;
        }
    }
    for name in [
        "target.mm0",
        "proof.mm1",
        "proof.mmb",
        "impl.rs",
        "native",
        "report.json",
    ] {
        fs::rename(dir.join(name), o.out.join(name)).map_err(io)?;
    }
    Ok(report)
}

// verus-boundary 5a110d19a76b7dcf74342fe133e994f14c2877f8fc7e7397ef20a1e76a125970 Invoke the proof compiler and check the resulting bytes against the exact emitted specification
fn compile_proof(dir: &Path, (target, mm1): (String, String)) -> Result<()> {
    fs::write(dir.join("proof.mm1"), mm1).map_err(io)?;
    fs::write(dir.join("target.mm0"), &target).map_err(io)?;
    run(
        Command::new("mm0-rs")
            .args(["compile", "-W", "-s"])
            .arg(dir.join("proof.mm1"))
            .arg(dir.join("proof.mmb")),
        "PROOF_GAP",
    )?;
    let mut certificate = Vec::new();
    fs::File::open(dir.join("proof.mmb"))
        .map_err(io)?
        .take(proof::OUTPUT_BYTES as u64 + 1)
        .read_to_end(&mut certificate)
        .map_err(io)?;
    if certificate.len() > proof::OUTPUT_BYTES {
        return Err(format!("CAPACITY: proof.mmb byte {}", proof::OUTPUT_BYTES));
    }
    omegamm0_core::verify_strict(omegamm0_core::GENESIS, target.as_bytes(), &certificate)
        .map_err(|e| format!("L0_REJECTED: {e:?}"))
}
// verus-boundary e8160f111612389079c4f8a6c6a7f04ce03c344b52fbca0566fcb023ff0e9d49 CLI process entry and JSON output.
fn main() {
    match options(env::args().skip(1)).and_then(build) {
        Ok(r) => println!("{r}"),
        Err(e) => {
            let code = e.split(':').next().unwrap_or("ERROR");
            let mut result = json!({"code":code,"message":e});
            if let Some(data) = e.strip_prefix("COUNTEREXAMPLE:") {
                if let Ok(inputs) = serde_json::from_str::<Value>(data) {
                    result["counterexample"] = inputs;
                }
            }
            eprintln!("{result}");
            std::process::exit(1)
        }
    }
}
