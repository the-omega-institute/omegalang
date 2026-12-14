//! Composition is specified independently of the generated arithmetic.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[path = "generated.rs"]
mod generated;
#[path = "generated_emit.rs"]
pub mod generated_emit;
#[path = "generated_expr.rs"]
mod generated_expr;
pub use self::generated_expr::{omega_extent, omega_intern, omega_lanes, omega_parse};
#[path = "generated_text.rs"]
pub mod generated_text;
#[path = "generated_tokens.rs"]
mod generated_tokens;
pub use self::generated_tokens::{omega_advance, omega_ascii_run, omega_kind};
#[cfg(test)]
pub use self::generated_tokens::{omega_action, omega_compound, omega_scan};
use self::generated::{omega_reduce, omega_total};
pub use self::generated::omega_take;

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
