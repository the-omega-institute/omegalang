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
    io::{BufRead, BufReader, BufWriter, Read},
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
// verus-boundary 73adf6a3842a2698cc6826024712ff51489d2ac18080259dd7de22ec9d8d93a8 Parse command line flags and paths.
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
        let (kind, value) = match arg.as_str() {
            "--emit-module" => (1, ""),
            "--finite" => (2, ""),
            "--workspace" => (7, "workspace.omega"),
            text if !text.starts_with('-') => (8, text),
            text => match text.split_once('=') {
                Some(("--replay", v)) => (3, v),
                Some(("--diff-test", v)) => (4, v),
                Some(("--out-dir", v)) => (5, v),
                Some(("--genesis", v)) => (6, v),
                _ => (0, ""),
            },
        };
        let parsed = if kind == 4 { value.parse().ok() } else { None };
        let state = [module, finite, replay.is_some(), source.is_some()];
        match column::option_step(kind, state, !value.is_empty(), parsed) {
            1 => module = true,
            2 => finite = true,
            3 => replay = Some(PathBuf::from(value)),
            4 => count = parsed.ok_or("USAGE: invalid diff count")?,
            5 => out = PathBuf::from(value),
            6 => genesis = Some(PathBuf::from(value)),
            7 | 8 => source = Some(PathBuf::from(value)),
            9 => return Err("USAGE: invalid diff count".into()),
            10 => return Err("USAGE: minimum 1000 tests".into()),
            _ => return Err(format!("USAGE: unexpected argument {arg}")),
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

// verus-boundary dd5273b0591431b5cb9772d019142ff1ee74807b9c3f7d88d155a89251838411 Exchange cases with the release executable and compare its stdout to reference values.
fn differential(
    functions: &[column::Compiled],
    n: usize,
    out: &Path,
    plan: &column::OutputPlan,
    replay: Option<fs::File>,
) -> Result<Value> {
    let src = out.join(&OUTPUTS[IMPL_FILE]);
    let bin = out.join(&OUTPUTS[NATIVE_FILE]);
    native::compile(&src, &bin, run)?;
    let mut programs = vec![("native", bin.as_path())];
    let linked = out.join("linked");
    if plan.slots[MODULE_FILE] {
        let consumer = out.join("consumer.rs");
        fs::write(
            &consumer,
            format!(
                "#![forbid(unsafe_code)]\n#[path = {:?}]\nmod module;\nuse module::*;\ninclude!({:?});\n",
                OUTPUTS[MODULE_FILE], OUTPUTS[DRIVER_FILE],
            ),
        )
        .map_err(io)?;
        native::compile(&consumer, &linked, run)?;
        programs.push(("module", linked.as_path()));
    }
    native::with_drivers(
        &programs,
        |path| {
            let mut child = Command::new(path)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(io)?;
            Ok((
                BufWriter::new(child.stdin.take().unwrap()),
                BufReader::new(child.stdout.take().unwrap()),
                child,
            ))
        },
        |mut child| {
            let status = child.wait().map_err(io)?;
            status.success().then_some(()).ok_or_else(|| format!("driver exited {status}"))
        },
        |drivers| compare(functions, n, out, plan, replay, drivers),
    )
}

// verus-boundary 10081995bf75223a6f72601a7223f2a77f6bb4eda7d224140705682bb6f2545c Verify a finite certificate through L0 and stage its planned files.
fn checked_bundle(
    f: &column::Compiled,
    dest: &Path,
    rule_written: &mut bool,
) -> Result<finite::Bundle> {
    let b = finite::encode(f).map_err(|e| format!("{e} ({})", f.name))?;
    omegamm0_core::verify_finite(&b.ocirc, &b.witness, &b.lrat)
        .map_err(|e| format!("L0_REJECTED: {} finite {e:?}", f.name))?;
    let (seen, files) = column::finite_files(b.substitution.is_some(), *rule_written);
    let mut cursor = 0;
    while let Some((index,_,_,next)) = column::node_step(0,cursor,files.len(),0) {
        cursor = next;
        let slot = files[index];
        let substitution = || b.substitution.as_ref().ok_or("PROOF_GAP: missing OS01 substitution");
        let data: &[u8] = match slot {
            0 => continue,
            1 => &substitution()?.before,
            2 => &substitution()?.plan,
            3 => &substitution()?.lemma,
            4 => finite::LEMMA_WITNESS,
            5 => &substitution()?.lrat,
            6 => &b.ocirc,
            7 => &b.lrat,
            8 => &b.witness,
            _ => return Err("PROOF_GAP: invalid finite file slot".into()),
        };
        let fields = [f.name.as_str()];
        let named = column::finite_path([slot, 0]).1[0] == u64::from(b'@');
        let name = emit::expand(column::finite_path, slot, &fields[..usize::from(named)]);
        fs::write(dest.join(name), data).map_err(io)?;
    }
    *rule_written = seen;
    Ok(b)
}

// verus-boundary 6b2a49a4ce19b110278854eadd53fc8c885d0cc2ff4e79ac6ac7bd41b30b37d7 Compare observations through the live driver, consume checked circuits as requested, and stage replay segments.
fn compare(
    functions: &[column::Compiled],
    n: usize,
    out: &Path,
    plan: &column::OutputPlan,
    mut replay: Option<fs::File>,
    drivers: &mut [(&str, impl std::io::Write, impl BufRead)],
) -> Result<Value> {
    let mut stats = vec![];
    let mut replayed = 0;
    let mut case = 0usize;
    let mut seed = 0x6a09e667f3bcc909;
    let dest = out.join(&OUTPUTS[FINITE_DIR]);
    let mut rule_written = false;
    if plan.slots[FINITE_DIR] {
        fs::create_dir(&dest).map_err(io)?;
    }
    const MISSING_CIRCUIT: &str = "PROOF_GAP: missing checked circuit";
    let mut at = 0;
    while let Some(id) = column::next_function(&mut at, functions.len()) {
        let f = &functions[id];
        let mut bundle = None;
        let mut active = 0;
        let mut compare_case = |args: &[u64], bundle: Option<&finite::Bundle>| -> Result<bool> {
            let (taken, values) = native::interpret(f, args)?;
            if let Some(b) = bundle {
                let (branch, returned) = b.observe(args)?;
                if branch != taken || returned != values {
                    return Err(format!("DIFF_MISMATCH: {} circuit case {case}", f.name));
                }
            }
            native::exchange(drivers, id, case, args, &format!("{taken} {values:?}"))?;
            let (_, _, _, next) = column::node_step(0, case, usize::MAX, 0)
                .ok_or("CAPACITY: case index overflow")?;
            case = next;
            Ok(taken)
        };
        let mut check_at = 0;
        while let Some(stage) = plan.next_check(&mut check_at) {
            match stage {
                column::CheckStage::Circuit => {
                    bundle = Some(checked_bundle(f, &dest, &mut rule_written)?);
                }
                column::CheckStage::Sample(circuit) => {
                    let checked = if circuit {
                        Some(bundle.as_ref().ok_or(MISSING_CIRCUIT)?)
                    } else {
                        None
                    };
                    let sample = native::sampler(f);
                    let mut cursor = 0;
                    while let Some((k, _, _, next)) = column::node_step(0, cursor, n, 0) {
                        let args = sample(k, &mut seed)?;
                        active += usize::from(compare_case(&args, checked)?);
                        cursor = next;
                    }
                }
                column::CheckStage::Replay(slots) => {
                    let checked = bundle.as_ref().ok_or(MISSING_CIRCUIT)?;
                    let file = replay.take().ok_or("USAGE: missing replay path")?;
                    let prefix = std::str::from_utf8(omegamm0_core::GENESIS)
                        .map_err(|_| "GENESIS_MISMATCH: invalid UTF-8")?;
                    replayed = proof::read_replay(file, f.inputs, |start, rows| {
                        let end = column::replay_next(start, rows.len())
                            .ok_or("INVALID_INPUT: invalid replay range")?;
                        let mut cursor = start;
                        while let Some((offset, label, _, next)) = column::node_step(start, cursor, end, 0) {
                            compare_case(&rows[offset], Some(checked))
                                .map_err(|e| format!("{e} (replay{label})"))?;
                            cursor = next;
                        }
                        proof::replay(prefix, f, rows, start, |first, pair| {
                            let part = out.join(&OUTPUTS[REPLAY_DIR]).join(emit::decimal(first as u128));
                            fs::create_dir_all(&part).map_err(io)?;
                            compile_proof(&part, slots, pair)
                        })
                    })?;
                }
                column::CheckStage::Report(circuit) => {
                    let (nodes, obligations, fallback) = column::coverage(
                        f.nodes.len(), f.countdown.is_some(), f.checks.len(), n, active,
                    ).ok_or_else(|| format!("DIFF_COVERAGE: {} did not execute its arithmetic", f.name))?;
                    stats.push(json!({"name":f.name,"witness":f.witness,"nodes":nodes,"obligations":obligations,"cases":n,"active":active,"fallback":fallback}));
                    if circuit {
                        let b = bundle.as_ref().ok_or(MISSING_CIRCUIT)?;
                        stats[id]["finite"] = json!({
                            "format":"OC01","prefix":format!("{}/{}",OUTPUTS[FINITE_DIR],f.name),
                            "input_bits":b.witness.len()*8,"active":b.active,"result":b.result,"fallback":b.fallback
                        });
                        if let Some(bound) = b.countdown_bound {
                            stats[id]["finite"]["countdown_bound"] = json!(bound);
                        }
                        if let Some(s) = &b.substitution {
                            stats[id]["finite"]["substitution"] = json!({
                                "format":"OS01","lemma":format!("{}/xor-self",OUTPUTS[FINITE_DIR]),"sites":s.sites,
                                "before":{"active":s.active,"result":s.result,"fallback":s.fallback}
                            });
                        }
                    }
                }
            }
        }
    }
    let mut report = json!({"functions":stats,"diff_test":n});
    if replayed != 0 {
        report["replayed"] = json!(replayed);
    }
    Ok(report)
}

use column::{
    DRIVER_FILE, FINITE_DIR, IMPL_FILE, MODULE_FILE, NATIVE_FILE, OUTPUTS, REPLAY_DIR, REPORT_FILE,
    SourceHost, SourceMode, SourceOutput, SourcePreparation, TranslationError, WriterReceipt,
};

// verus-boundary f9bcfd56defc7afc16c284435af9df45aec4d9e89a294a44a823fbe798740680 Move the planned files and restore previous outputs on a failed rename.
fn publish(stage: tempfile::TempDir, out: &Path, plan: [bool; 10]) -> Result<()> {
    let entries = OUTPUTS.iter().zip(plan).enumerate();
    if !out.try_exists().map_err(io)? {
        let ready = stage.path().join("ready");
        fs::create_dir(&ready).map_err(io)?;
        for (_, (name, enabled)) in entries {
            if enabled {
                fs::rename(stage.path().join(name), ready.join(name)).map_err(io)?;
            }
        }
        return fs::rename(ready, out).map_err(io);
    }

    // Retain unrelated entries and directory permissions. Inspect every slot before moving any.
    let previous = stage.path().join("previous");
    fs::create_dir(&previous).map_err(io)?;
    let mut moves = Vec::new();
    for (slot, (name, enabled)) in entries {
        let path = out.join(name);
        match path.symlink_metadata() {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(io(e)),
            Ok(meta) if enabled && meta.is_file() && !matches!(slot, FINITE_DIR | REPLAY_DIR) => {
                moves.push((path.clone(), previous.join(name)));
            }
            Ok(_) => return Err(format!("OUTPUT_EXISTS: conflicting output {name}")),
        }
        if enabled {
            moves.push((stage.path().join(name), path));
        }
    }
    for (i, (from, to)) in moves.iter().enumerate() {
        if let Err(e) = fs::rename(from, to) {
            for (src, dst) in moves[..i].iter().rev() {
                if let Err(restore) = fs::rename(dst, src) {
                    let saved = stage.keep();
                    return Err(format!(
                        "IO_ERROR: {e}, restoring {} failed ({restore}), retained {}",
                        src.display(),
                        saved.display()
                    ));
                }
            }
            return Err(io(e));
        }
    }
    Ok(())
}

struct FileSink<'a> {
    out: &'a Path,
    stage: Option<tempfile::TempDir>,
    replay_path: Option<PathBuf>,
    replay: Option<fs::File>,
}

impl SourceHost for FileSink<'_> {
    // verus-boundary 79ebb0589e9fda3a4682566e26b2882362af18910c02a3a5b653c29c75bf5931 Store the requested text in staging and verify the initial proof before acknowledging its pair.
    fn receive(&mut self, output: SourceOutput) -> std::result::Result<WriterReceipt, TranslationError> {
        let store = TranslationError::Storage;
        match output {
            SourceOutput::Proof(slots, pair) => {
                let initial = proof::proof_text(pair).map_err(store)?;
                let parent = self.out.parent()
                    .filter(|p| !p.as_os_str().is_empty())
                    .unwrap_or(Path::new("."));
                fs::create_dir_all(parent).map_err(|e| store(io(e)))?;
                let temp = tempfile::Builder::new()
                    .prefix("omega-")
                    .tempdir_in(parent)
                    .map_err(|e| store(io(e)))?;
                compile_proof(temp.path(), slots, initial).map_err(store)?;
                self.stage = Some(temp);
                Ok(WriterReceipt { first: slots.target, second: slots.script, count: 2 })
            }
            SourceOutput::Rust(slot, bytes) => {
                let dir = self.stage.as_ref()
                    .ok_or_else(|| store("PROOF_GAP: missing proof stage".into()))?.path();
                let body = String::from_utf8(bytes).expect("invalid Rust file");
                fs::write(dir.join(&OUTPUTS[slot]), body).map_err(|e| store(io(e)))?;
                Ok(WriterReceipt { first: slot, second: 0, count: 1 })
            }
        }
    }
}

impl SourcePreparation for FileSink<'_> {
    // verus-boundary 80bda488952185c0654a7004cf3fd9c3dc28f1933bdc3f2671e7939c28cac14c Open the planned replay input and return optional witnesses in declaration order through the solver interface.
    fn prepare_source(&mut self, plan: &column::OutputPlan, functions: &[column::Compiled])
        -> std::result::Result<Vec<Option<Vec<u64>>>, TranslationError>
    {
        let failed = TranslationError::Storage;
        if plan.slots[REPLAY_DIR] {
            let path = self.replay_path.take().ok_or_else(|| failed("USAGE: missing replay path".into()))?;
            self.replay = Some(fs::File::open(path).map_err(|e| failed(io(e)))?);
        }
        let mut at = 0;
        let mut replacements = Vec::with_capacity(functions.len());
        while let Some(id) = column::next_function(&mut at, functions.len()) {
            let f = &functions[id];
            let mut witness = None;
            scout::prepare_witness(f, &mut witness, scout::run).map_err(|err| {
                failed(if err.starts_with("COUNTEREXAMPLE:") { err } else { format!("{err} ({})", f.name) })
            })?;
            replacements.push(witness);
        }
        std::str::from_utf8(omegamm0_core::GENESIS)
            .map_err(|_| failed("GENESIS_MISMATCH: invalid UTF-8".into()))?;
        Ok(replacements)
    }
}

// verus-boundary fbe70fffe04f6f4508e04788f7079251682624a9a9e1541ed50969f3fb4b3ebe Read sources, dispatch tools, verify through L0 and publish files.
fn build(o: Options) -> Result<Value> {
    if o.out.join(&OUTPUTS[FINITE_DIR]).try_exists().map_err(io)?
        || o.out.join(&OUTPUTS[REPLAY_DIR]).try_exists().map_err(io)?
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
    let source = front::read_source(fs::File::open(o.source).map_err(io)?).map_err(io)?;
    let text = front::source_text(&source)?;
    let mode = SourceMode { module: o.module, finite: o.finite, replay: o.replay.is_some() };
    let mut funcs = Vec::new();
    let mut sink = FileSink { out: &o.out, stage: None, replay_path: o.replay, replay: None };
    let plan = match column::translate_into(text, &front::WORDS, front::Messages, mode,
        genesis, proof::TACTIC, &mut funcs, &mut sink)
    {
        Ok(plan) => plan,
        Err(TranslationError::Proof(e)) => return Err(proof::unit_error(&funcs,e)),
        Err(TranslationError::Capacity(slot)) => {
            return Err(format!("CAPACITY: {} byte {}", OUTPUTS[slot], proof::OUTPUT_BYTES));
        }
        Err(TranslationError::Layout(_, e)) => {
            emit::check_layout(Err(e));
            unreachable!();
        }
        Err(TranslationError::Parse(e) | TranslationError::Storage(e)) => return Err(e),
        Err(TranslationError::Receipt) => return Err("PROOF_GAP: writer receipt does not match the current output".into()),
    };
    let stage = sink.stage.ok_or("PROOF_GAP: missing proof stage")?;
    let dir = stage.path();
    let report = differential(&funcs, o.count, dir, &plan, sink.replay)?;
    fs::write(dir.join(&OUTPUTS[REPORT_FILE]), report.to_string()).map_err(io)?;
    publish(stage, &o.out, plan.slots)?;
    Ok(report)
}

// verus-boundary a495b4ab6e6c2793423dea550d1f1a236ab6737b2f2c539e528c621a363eeae2 Invoke the proof compiler and check the resulting bytes against the exact emitted specification
fn compile_proof(dir: &Path, slots: column::ProofFiles, (target, mm1): (String, String)) -> Result<()> {
    let spec = dir.join(&OUTPUTS[slots.target]);
    let script = dir.join(&OUTPUTS[slots.script]);
    let binary = dir.join(&OUTPUTS[slots.certificate]);
    fs::write(&script, mm1).map_err(io)?;
    fs::write(spec, &target).map_err(io)?;
    run(
        Command::new("mm0-rs")
            .args(["compile", "-W", "-s"])
            .arg(script)
            .arg(&binary),
        "PROOF_GAP",
    )?;
    let mut certificate = Vec::new();
    fs::File::open(binary)
        .map_err(io)?
        .take(proof::OUTPUT_BYTES as u64 + 1)
        .read_to_end(&mut certificate)
        .map_err(io)?;
    if certificate.len() > proof::OUTPUT_BYTES {
        return Err(format!("CAPACITY: {} byte {}", OUTPUTS[slots.certificate], proof::OUTPUT_BYTES));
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

#[cfg(test)]
mod publication {
    use super::*;

    #[test]
    fn option_order_controls_writes_and_the_first_error() {
        let parse = |args: &[&str]| options(args.iter().map(|s| s.to_string()));
        let mode = parse(&[
            "build", "--finite", "--workspace", "--emit-module", "--replay=rows=a",
            "--diff-test=1002", "--diff-test=+1000", "--out-dir=first", "--out-dir=last",
            "--genesis=old", "--genesis=",
        ]).unwrap();
        assert_eq!(mode.source, Path::new("workspace.omega"));
        assert_eq!(mode.out, Path::new("last"));
        assert_eq!(mode.genesis, Some(PathBuf::new()));
        assert_eq!(mode.replay, Some(PathBuf::from("rows=a")));
        assert!(mode.module && mode.finite);
        assert_eq!(mode.count, 1000);

        for (args, expected) in [
            (&["build", "--finite", "--finite"][..], "USAGE: unexpected argument --finite"),
            (&["build", "--replay="], "USAGE: unexpected argument --replay="),
            (&["build", "one", "--workspace"], "USAGE: unexpected argument --workspace"),
            (&["build", "--diff-test=999", "--diff-test=5000"], "USAGE: minimum 1000 tests"),
            (&["build", "--diff-test=18446744073709551616"], "USAGE: invalid diff count"),
        ] {
            assert_eq!(parse(args).err().as_deref(), Some(expected));
        }
    }

    #[test]
    fn comparison_follows_the_ordered_ssa_definitions() {
        let mut functions = front::parse(
            "module m::n;\n\
             fn plus_one(x: U64) -> U64 witness(x=3) requires x <= 7\n\
                 ensures result == x + 1 { return x + 1; }\n\
             fn plus_two(x: U64) -> U64 witness(x=3) requires x <= 7\n\
                 ensures result == x + 2 { return x + 2; }",
        )
        .unwrap();
        functions.reverse();
        let root = tempfile::tempdir().unwrap();
        let mut drivers = [("native", Vec::new(), &b"true [5]\ntrue [4]\n"[..])];
        let plan = column::outputs(false, false, false, functions.len()).unwrap();
        let report = compare(&functions, 1, root.path(), &plan, None, &mut drivers).unwrap();
        assert_eq!(report["functions"][0]["name"], "plus_two");
        assert_eq!(report["functions"][1]["name"], "plus_one");
        assert_eq!(drivers[0].1, b"0 3\n1 3\n");

        let mut stale = [("native", Vec::new(), &b"true [4]\ntrue [5]\n"[..])];
        let error = compare(&functions, 1, root.path(), &plan, None, &mut stale).unwrap_err();
        assert!(error.starts_with("DIFF_MISMATCH: native case 0, expected true [5]"));
        assert_eq!(stale[0].1, b"0 3\n");

        let finite = column::outputs(false, true, false, functions.len()).unwrap();
        let mut stale = [("native", Vec::new(), &b"true [4]\ntrue [5]\n"[..])];
        let error = compare(&functions, 1, root.path(), &finite, None, &mut stale).unwrap_err();
        assert!(error.starts_with("DIFF_MISMATCH: native case 0, expected true [5]"));
        assert_eq!(stale[0].1, b"0 3\n");
        let staged = root.path().join("finite");
        for ext in ["ocirc", "witness", "lrat"] {
            assert!(staged.join(format!("plus_two.{ext}")).is_file());
            assert!(!staged.join(format!("plus_one.{ext}")).exists());
        }

        let mut missing = finite;
        missing.stages[0] = Some(column::CheckStage::Sample(true));
        let root = tempfile::tempdir().unwrap();
        let mut drivers = [("native", Vec::new(), &b"true [5]\ntrue [4]\n"[..])];
        let error = compare(&functions, 1, root.path(), &missing, None, &mut drivers).unwrap_err();
        assert_eq!(error, "PROOF_GAP: missing checked circuit");
        assert!(drivers[0].1.is_empty());
    }

    fn staged(root: &Path) -> tempfile::TempDir {
        let stage = tempfile::tempdir_in(root).unwrap();
        for (slot, name) in OUTPUTS.iter().enumerate() {
            if matches!(slot, FINITE_DIR | REPLAY_DIR) {
                fs::create_dir(stage.path().join(name)).unwrap();
            } else {
                fs::write(stage.path().join(name), "new").unwrap();
            }
        }
        fs::write(stage.path().join("consumer.rs"), "private").unwrap();
        stage
    }

    #[test]
    fn late_conflict_leaves_every_target_untouched() {
        let root = tempfile::tempdir().unwrap();
        let out = root.path().join("out");
        fs::create_dir_all(out.join("report.json")).unwrap();
        fs::write(out.join("impl.rs"), "old").unwrap();
        let error = publish(staged(root.path()), &out, [true; 10]).unwrap_err();
        assert!(error.starts_with("OUTPUT_EXISTS"));
        assert_eq!(fs::read_to_string(out.join("impl.rs")).unwrap(), "old");
        assert!(out.join("report.json").is_dir());
        assert_eq!(out.read_dir().unwrap().count(), 2);
    }

    #[test]
    fn missing_last_source_rolls_back_files_and_directories() {
        let root = tempfile::tempdir().unwrap();
        let out = root.path().join("out");
        let default = column::outputs(false, false, false, 1).unwrap().slots;
        publish(staged(root.path()), &out, default).unwrap();
        assert_eq!(out.read_dir().unwrap().count(), 6);
        for name in &OUTPUTS[4..] {
            fs::write(out.join(name), "old").unwrap();
        }
        fs::write(out.join("notes"), "mine").unwrap();
        let stage = staged(root.path());
        fs::remove_file(stage.path().join("report.json")).unwrap();
        assert!(
            publish(stage, &out, [true; 10])
                .unwrap_err()
                .starts_with("IO_ERROR")
        );
        assert_eq!(out.read_dir().unwrap().count(), 7);
        for name in &OUTPUTS[4..] {
            assert_eq!(fs::read_to_string(out.join(name)).unwrap(), "old");
        }
        publish(staged(root.path()), &out, default).unwrap();
        assert_eq!(fs::read_to_string(out.join("notes")).unwrap(), "mine");
        assert_eq!(fs::read_to_string(out.join("report.json")).unwrap(), "new");
        assert_eq!(out.read_dir().unwrap().count(), 7);
    }

    #[test]
    fn plain_build_cannot_mix_in_previous_module_files() {
        let root = tempfile::tempdir().unwrap();
        let out = root.path().join("existing");
        fs::create_dir(&out).unwrap();
        publish(
            staged(root.path()),
            &out,
            column::outputs(true, false, false, 1).unwrap().slots,
        )
        .unwrap();
        assert_eq!(out.read_dir().unwrap().count(), 8);
        fs::write(out.join("report.json"), "old").unwrap();
        let plan = column::outputs(false, false, false, 1).unwrap().slots;
        assert!(
            publish(staged(root.path()), &out, plan)
                .unwrap_err()
                .starts_with("OUTPUT_EXISTS")
        );
        assert_eq!(fs::read_to_string(out.join("report.json")).unwrap(), "old");
    }
}
