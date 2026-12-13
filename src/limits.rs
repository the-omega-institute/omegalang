//! Shared safety checks at the boundary between mathematical and machine integers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (a + b <= u64::MAX),
        r.is_some() ==> r.unwrap() == a + b,
))]
pub fn sum_limit(a: u64, b: u64) -> Option<u64> {
    if b <= u64::MAX - a { Some(a + b) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (y <= x),
        r.is_some() ==> r.unwrap() + y == x,
))]
pub fn exact(x: u64, y: u64) -> Option<u64> {
    if y <= x { Some(x - y) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        add ==> r == x + y,
        !add ==> r == x - y,
))]
pub fn signed(add: bool, x: u64, y: u64) -> i128 {
    if add {
        x as i128 + y as i128
    } else {
        x as i128 - y as i128
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == (same || zero || premise || guard || literal),
))]
pub fn enough(same: bool, zero: bool, premise: bool, guard: bool, literal: bool) -> bool {
    same || zero || premise || guard || literal
}
