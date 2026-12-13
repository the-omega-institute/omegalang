#![forbid(unsafe_code)]

#[rustfmt::skip]
mod column;
mod front;
mod limits;
mod native;
mod proof;

use serde_json::{Value, json};
use std::{
    env, fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, String>;

struct Options {
    source: PathBuf,
    out: PathBuf,
    genesis: Option<PathBuf>,
    count: usize,
}
// verus-boundary 3e28a0ced38735df14f118721cd9a998d3819bb1a7ade1af186691773a913168 Parse command line flags and paths.
fn options(args: impl IntoIterator<Item = String>) -> Result<Options> {
    let mut args = args.into_iter();
    if args.next().as_deref() != Some("build") {
        return Err("USAGE: omegalang build FILE|--workspace [--diff-test=N] [--genesis=PATH] [--out-dir=DIR]".into());
    }
    let mut source = None;
    let mut out = PathBuf::from("target_universe");
    let mut count = 1000;
    let mut genesis = None;
    for arg in args {
        if let Some(v) = arg.strip_prefix("--diff-test=") {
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

// verus-boundary f90f226e92dce514c653ef3dddaf7885eecb658f2ec8b793b21829b462f0d9a8 Exchange cases with the release executable and compare its stdout to reference values.
fn differential(functions: &[front::Function], n: usize, out: &Path) -> Result<Value> {
    let src = out.join("impl.rs");
    let bin = out.join("native");
    fs::write(&src, native::source(functions)).map_err(io)?;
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
    for (id, f) in functions.iter().enumerate() {
        let mut active = 0;
        for k in 0..n {
            let args = native::sample(f, k, &mut seed)?;
            let (taken, values) = native::interpret(f, &args)?;
            active += usize::from(taken);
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
        stats.push(json!({"name":f.name,"nodes":f.nodes.len(),"obligations":f.nodes.len(),"cases":n,"active":active,"fallback":n-active}));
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
    Ok(json!({"functions":stats,"diff_test":n}))
}

// verus-boundary f5845df4a0cf748910abc9d317a90c4bb5cb05c83627c886a2dac0784810e299 Read sources, dispatch tools, verify through L0 and publish files.
fn build(o: Options) -> Result<Value> {
    let genesis = omegamm0_core::GENESIS;
    if let Some(path) = o.genesis
        && fs::read(path).map_err(io)? != genesis
    {
        return Err("GENESIS_MISMATCH: expected pinned L0".into());
    }
    let mut funcs = front::parse(&fs::read_to_string(o.source).map_err(io)?)?;
    for f in &mut funcs {
        if f.witness.is_empty() {
            return Err(format!("PROOF_GAP: {} requires a witness", f.name));
        }
    }
    let (target, mm1) = proof::emit(
        std::str::from_utf8(genesis).map_err(|_| "GENESIS_MISMATCH: invalid UTF-8")?,
        &funcs,
    )?;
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
    fs::write(dir.join("proof.mm1"), mm1).map_err(io)?;
    fs::write(dir.join("target.mm0"), &target).map_err(io)?;
    run(
        Command::new("mm0-rs")
            .args(["compile", "-W", "-s"])
            .arg(dir.join("proof.mm1"))
            .arg(dir.join("proof.mmb")),
        "PROOF_GAP",
    )?;
    let certificate = fs::read(dir.join("proof.mmb")).map_err(io)?;
    omegamm0_core::verify_strict(genesis, target.as_bytes(), &certificate)
        .map_err(|e| format!("L0_REJECTED: {e:?}"))?;
    let report = differential(&funcs, o.count, dir)?;
    fs::write(dir.join("report.json"), report.to_string()).map_err(io)?;
    fs::create_dir_all(&o.out).map_err(io)?;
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
// verus-boundary 49279f6cf1a038cde633934dacc499eddcbc64389a048ac579d7c6f442ec6a9d CLI process entry and JSON output.
fn main() {
    match options(env::args().skip(1)).and_then(build) {
        Ok(r) => println!("{r}"),
        Err(e) => {
            let code = e.split(':').next().unwrap_or("ERROR");
            eprintln!("{}", json!({"code":code,"message":e}));
            std::process::exit(1)
        }
    }
}
