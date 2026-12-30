//! Private bootstrap producer. Every input supplies its own concrete witnesses.
#![forbid(unsafe_code)]

#[rustfmt::skip]
pub mod column;
pub mod front;

use column::{OUTPUTS, OUTPUT_BYTES, TranslationError};
use std::{env, fs, path::PathBuf};

type Result<T> = std::result::Result<T, String>;

// verus-boundary ca94c5b8810e17af9a5cbb3fad0687d0ea508b123d37b2fd2d7e1bdcca38ce9f Read bounded input and frozen resources, format failures and write the five checked text slots using generated names to a fresh directory.
fn main() -> std::result::Result<(), Box<dyn std::error::Error>> {
    let mut args = env::args_os().skip(1);
    let (Some(source), Some(out), None) = (args.next(), args.next(), args.next()) else {
        return Err("expected a bootstrap source and a fresh directory".into());
    };
    let bytes = front::read_source(fs::File::open(source)?)?;
    let text = front::source_text(&bytes)?;
    let files = column::translate_module(
        text,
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
        TranslationError::Storage(e) => e,
        TranslationError::Receipt => "PROOF_GAP: writer receipt does not match the current output".into(),
    })?;
    let out = PathBuf::from(out);
    fs::create_dir(&out)?;
    for (slot, bytes) in files {
        fs::write(out.join(&OUTPUTS[slot]), bytes)?;
    }
    Ok(())
}
