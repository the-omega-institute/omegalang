//! Private bootstrap producer. Every input supplies its own concrete witnesses.
#![forbid(unsafe_code)]

#[rustfmt::skip]
pub mod column;
pub mod front;

use column::{OUTPUTS, OUTPUT_BYTES, TranslationError};
use std::{env, fs, io::Read, path::PathBuf};

type Result<T> = std::result::Result<T, String>;

// verus-boundary fb8ff55f20ef4919d4f7caabda12721b37e01e18a6995cd340206b012c0c6671 Read bounded input and frozen resources, format failures and write the five checked text slots using generated names to a fresh directory.
fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let (Some(source), Some(out), None) = (args.next(), args.next(), args.next()) else {
        return Err("expected a bootstrap source and a fresh directory".into());
    };
    let mut text = String::new();
    fs::File::open(source)?
        .take(front::SOURCE_BYTES as u64 + 1)
        .read_to_string(&mut text)?;
    let files = column::translate_module(
        &text,
        &front::WORDS,
        front::Messages,
        include_bytes!("../genesis.mm0"),
        include_bytes!("../tactics/omega_norm.mm1"),
    )
    .map_err(|err| match err {
        TranslationError::Parse(e) => e,
        TranslationError::Proof(e) => format!("bootstrap proof: {e:?}"),
        TranslationError::Layout(slot, e) => format!("bootstrap {}: {e:?}", OUTPUTS[slot]),
        TranslationError::Capacity(slot) => format!("CAPACITY: {} byte {OUTPUT_BYTES}", OUTPUTS[slot]),
    })?;
    let out = PathBuf::from(out);
    fs::create_dir(&out)?;
    for (slot, bytes) in files {
        fs::write(out.join(&OUTPUTS[slot]), bytes)?;
    }
    Ok(())
}
