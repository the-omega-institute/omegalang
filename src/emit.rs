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

// verus-boundary c7497e1becdc002ff733176e1497f4c10d0b1246db293de7ef73b01891c756d9 Copy the linked layout's byte stream and checked argument slots into UTF-8 output.
pub fn expand(layout: Layout, kind: u64, args: &[&str]) -> String {
    let mut out = Vec::new();
    let (mut pos, mut slot) = (0, 0);
    loop {
        let (_, [raw]) = layout([kind, pos as u64]);
        let byte = u8::try_from(raw).expect("non-byte in compiler layout");
        let (event, next, field) = crate::column::render_step(pos, slot, args.len(), byte);
        match event {
            1 => out.push(byte),
            2 => out.extend_from_slice(args[slot].as_bytes()),
            3 => return String::from_utf8(out).expect("invalid compiler layout"),
            _ => panic!("invalid compiler layout at byte {pos}, field {slot}"),
        }
        (pos, slot) = (next, field);
    }
}
