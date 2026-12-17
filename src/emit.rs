//! Render the compiler's fixed Omega layouts. Only template bytes expand
//! placeholders. A field containing '@' is copied literally.
pub use crate::column::generated_emit::*;
pub use crate::column::generated_word::{omega_word_check, omega_word_expr, omega_word_flag, omega_word_low};

pub type Layout = fn([u64; 2]) -> (bool, [u64; 1]);

// verus-boundary 81712244f63e7b4bdf918b126c641b8bea783f1cba11d80a46591f5c79b28518 Append the verified decimal suffix to the caller's output buffer.
pub fn push_decimal(out: &mut String, magnitude: u128, negative: bool) {
    let (bytes, start) = crate::column::decimal(magnitude, negative);
    out.push_str(std::str::from_utf8(&bytes[start..]).expect("ASCII decimal"));
}

// verus-boundary f82f90865a1c8ca0e011fe33dc86507348dee71520fa7d76ba635013ac6bc9e2 Own an unsigned field for a template or output path.
pub fn decimal(value: u128) -> String {
    let mut out = String::new();
    push_decimal(&mut out, value, false);
    out
}

// verus-boundary 87aaa05327242c9356a6c073259b6f72343837b15ca6eb8f4746aecc63ffbe6d Bind the selected template and fields to the verified output cursor.
pub fn append(out: &mut Vec<u8>, layout: Layout, kind: u64, args: &[&str]) {
    match crate::column::render(out, layout, kind, args) {
        Ok(()) => {}
        Err((_, _, true)) => panic!("non-byte in compiler layout"),
        Err((pos, slot, false)) => panic!("invalid compiler layout at byte {pos}, field {slot}"),
    }
}

// verus-boundary db99d22e7fb7eea2147165280014b5dc9c3b89060452bf54b07d9e4becdb3338 Check the rendered UTF-8 of a standalone field.
pub fn expand(layout: Layout, kind: u64, args: &[&str]) -> String {
    let mut out = Vec::new();
    append(&mut out, layout, kind, args);
    String::from_utf8(out).expect("invalid compiler layout")
}
