//! Private bootstrap producer. Every input supplies its own concrete witnesses.
#![forbid(unsafe_code)]

#[rustfmt::skip]
pub mod column;
pub mod front;

use column::{OUTPUTS, Writer};
use std::{env, fs, io::Read, path::PathBuf};

type Result<T> = std::result::Result<T, String>;

// verus-boundary 26b9d109565e6ae058230b3bbd31a313398ab25e08ed13507cb2b46a47d2e13f Supply the frozen inputs, translate once, and stage the selected texts for comparison with the full compiler.
fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let (Some(source), Some(out), None) = (args.next(), args.next(), args.next()) else {
        return Err("expected a bootstrap source and a fresh directory".into());
    };
    let mut text = String::new();
    fs::File::open(source)?
        .take(front::SOURCE_BYTES as u64 + 1)
        .read_to_string(&mut text)?;
    let functions = front::parse(&text)?;
    let plan = column::outputs(true, false, false, functions.len()).ok_or("invalid module plan")?;
    let units = column::backend_functions(&functions);
    let templates = column::rust_templates();
    let mut files = Vec::new();
    for writer in plan.writers.into_iter().flatten() {
        match writer {
            Writer::Proof => {
                let (target, script) = column::write_proofs(
                    &column::proof_templates(),
                    include_bytes!("../genesis.mm0"),
                    include_bytes!("../tactics/omega_norm.mm1"),
                    &units,
                )
                .map_err(|err| format!("bootstrap proof: {err:?}"))?;
                let [spec, proof, _] = plan.proof;
                files.push((OUTPUTS[spec], target));
                files.push((OUTPUTS[proof], script));
            }
            Writer::Rust(slot, mode) => {
                let mut bytes = Vec::new();
                column::write_file(&mut bytes, &templates, &units, mode)
                    .map_err(|err| format!("bootstrap {}: {err:?}", OUTPUTS[slot]))?;
                files.push((OUTPUTS[slot], bytes));
            }
        }
    }
    let out = PathBuf::from(out);
    fs::create_dir(&out)?;
    for (name, bytes) in files {
        fs::write(out.join(name), bytes)?;
    }
    Ok(())
}
