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

/// Independent arithmetic for the reference evaluator. Widen before operating.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        add ==> (r.is_some() == (a + b <= u64::MAX)),
        !add ==> (r.is_some() == (b <= a)),
        add && r.is_some() ==> r.unwrap() == a + b,
        !add && r.is_some() ==> r.unwrap() + b == a,
))]
pub fn reference(add: bool, a: u64, b: u64) -> Option<u64> {
    if add {
        let s = a as u128 + b as u128;
        if s <= u64::MAX as u128 {
            Some(s as u64)
        } else {
            None
        }
    } else if b <= a {
        Some(((a as u128) - (b as u128)) as u64)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires l<=h,
    ensures l<=r && r<=h,
))]
pub fn choose(l: u64, h: u64, seed: u64) -> u64 {
    let span = (h - l) as u128 + 1;
    let sample = (seed as u128) % span;
    l + sample as u64
}
