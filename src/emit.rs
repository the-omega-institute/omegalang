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

// verus-boundary 9fe634cc0b73836c59aea8c1756c17a7ad92ec565ff993540b9580a1d9d8f1f6 Supply the linked byte layout and ordered arguments and check the rendered UTF-8.
pub fn expand(layout: Layout, kind: u64, args: &[&str]) -> String {
    match crate::column::render(layout, kind, args) {
        Ok(out) => String::from_utf8(out).expect("invalid compiler layout"),
        Err((_, _, true)) => panic!("non-byte in compiler layout"),
        Err((pos, slot, false)) => panic!("invalid compiler layout at byte {pos}, field {slot}"),
    }
}
