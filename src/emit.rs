//! Render the compiler's fixed Omega layouts. Only template bytes expand
//! placeholders. A field containing '@' is copied literally.
pub use crate::column::generated_emit::*;

pub type Layout = fn([u64; 2]) -> (bool, [u64; 1]);

// verus-boundary 10041e4ba5bb74b75726ae8a6d3d83c2e3366f4c4f1a028da281d72e105d4209 Copy the linked layout's byte stream and checked argument slots into UTF-8 output.
pub fn expand(layout: Layout, kind: u64, args: &[&str]) -> String {
    let mut out = Vec::new();
    let mut args = args.iter();
    for i in 0..=128 {
        let (_, [raw]) = layout([kind, i]);
        match u8::try_from(raw).expect("non-byte in compiler layout") {
            0 => {
                assert!(args.next().is_none(), "unused compiler layout field");
                return String::from_utf8(out).expect("invalid compiler layout");
            }
            b'@' => out.extend_from_slice(
                args.next()
                    .expect("missing compiler layout field")
                    .as_bytes(),
            ),
            b => out.push(b),
        }
    }
    unreachable!("unterminated compiler layout")
}
