//! Composition is specified independently of the generated arithmetic.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[path = "generated.rs"]
mod generated;
#[path = "generated_emit.rs"]
pub mod generated_emit;
#[path = "generated_expr.rs"]
mod generated_expr;
pub use self::generated_expr::{omega_intern, omega_parse};
#[path = "generated_text.rs"]
pub mod generated_text;
#[path = "generated_tokens.rs"]
mod generated_tokens;
pub use self::generated_tokens::{omega_advance, omega_ascii_run, omega_kind};
#[cfg(test)]
pub use self::generated_tokens::{omega_action, omega_compound, omega_scan};
use self::generated::{omega_reduce, omega_total};
pub use self::generated::omega_take;

/// Convert the generated one-based decision to a zero-based storage index.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (slot <= 4096 && first <= 4096 && limit <= 4096 &&
            if bind { slot == 0 && limit < 4096 } else { first < slot <= limit }),
        r.is_some() && bind ==> r.unwrap() == limit,
        r.is_some() && !bind ==> first <= r.unwrap() < limit && r.unwrap() + 1 == slot,
))]
pub fn symbol_slot(slot: usize, first: usize, limit: usize, bind: bool) -> Option<usize> {
    if slot > 4096 || first > 4096 || limit > 4096 { return None; }
    let (_, [id]) = generated_expr::omega_symbol([
        slot as u64, first as u64, limit as u64, if bind {1} else {0},
    ]);
    if id == 0 { None } else { Some((id - 1) as usize) }
}

/// Return zero for an invalid declaration, before narrowing either dimension.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r != 0) == (1 <= bits && (if reg { 1 <= slots <= 64 && bits <= 64 } else { bits <= 4096 })),
        r != 0 ==> r == bits,
))]
pub fn declared_width(reg: bool, slots: u64, bits: u64) -> u16 {
    let (_, [width]) = generated_expr::omega_extent([if reg {1} else {0}, slots, bits]);
    width as u16
}

/// Two known widths must agree. An unsized literal inherits the other width.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        left == 0 && right == 0 ==> r == fallback,
        left != 0 && right != 0 && left != right ==> r == 0,
        left != 0 && (right == 0 || right == left) ==> r == left,
        left == 0 && right != 0 ==> r == right,
))]
pub fn common_width(left: u16, right: u16, fallback: u16) -> u16 {
    let (_, [width]) = generated_expr::omega_common([left as u64, right as u64, fallback as u64]);
    width as u16
}

/// Scalar-only contexts still allow multiple words of a single integer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (lreg == rreg && left == right && 1 <= left <= 64 && (!scalar || !lreg)),
))]
pub fn same_shape(lreg: bool, left: usize, rreg: bool, right: usize, scalar: bool) -> bool {
    let (_, [count]) = generated_expr::omega_lanes([
        if lreg {1} else {0}, left as u64, if rreg {1} else {0}, right as u64, if scalar {1} else {0},
    ]);
    count != 0
}

/// Complement both subtrahend bits. Crossing two means no borrow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires a<=1, b<=1, c<=1,
    ensures
        r.1 <= 1,
        sub ==> (r.0 == (a < b + c)),
        sub ==> a + (if r.0 { 2u64 } else { 0u64 }) == r.1 + b + c,
        !sub ==> (r.0 == (a + b + c >= 2)),
        !sub ==> a + b + c == r.1 + (if r.0 { 2u64 } else { 0u64 }),
))]
pub fn column(sub: bool, a: u64, b: u64, c: u64) -> (bool,u64) {
    let (_, [sum]) = omega_total([a, if sub {1-b} else {b}, if sub {1-c} else {c}]);
    let (high, [digit]) = omega_reduce([sum,2]);
    (high != sub,digit)
}

/// Append one ASCII digit exactly when the whole decimal value fits.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (48 <= c <= 57 && 10 * prefix + c - 48 <= u64::MAX),
        r.is_some() ==> r.unwrap() == 10 * prefix + c - 48,
))]
pub fn decimal_step(prefix: u64, c: u8) -> Option<u64> {
    use self::generated_tokens::{
        omega_decimal_append, omega_decimal_digit, omega_decimal_last, omega_decimal_path,
    };
    let (_, [path]) = omega_decimal_path([prefix, c as u64]);
    if path == 0 {
        return None;
    }
    let (_, [digit]) = omega_decimal_digit([c as u64]);
    let (_, [value]) = if path == 1 {
        omega_decimal_append([prefix, digit])
    } else {
        omega_decimal_last([digit])
    };
    Some(value)
}
