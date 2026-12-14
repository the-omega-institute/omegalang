//! Shared safety checks at the boundary between mathematical and machine integers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The three-slot transfer needs at most 15 conversions per attempt.
pub const REPLAY_ROWS: usize = 256;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (start < total),
        r.is_some() ==> start < r.unwrap() <= total,
        r.is_some() ==> r.unwrap() <= start + REPLAY_ROWS,
        r.is_some() ==> r.unwrap() == total || r.unwrap() == start + REPLAY_ROWS,
))]
pub fn replay_end(start: usize, total: usize) -> Option<usize> {
    if start >= total { None }
    else if total - start > REPLAY_ROWS { Some(start + REPLAY_ROWS) }
    else { Some(total) }
}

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

/// One word of a little-endian sum or difference. Use signed arithmetic
/// here so borrow handling is independent of the generated unsigned code.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires carry <= 1,
    ensures
        high ==> r <= 1,
        high && add ==> (r == 1) == (x + y + carry > u64::MAX),
        high && !add ==> (r == 1) == (x < y + carry),
        !high && add ==> r == x + y + carry
            - (if x + y + carry > u64::MAX { 18446744073709551616int } else { 0int }),
        !high && !add ==> r == x - y - carry
            + (if x < y + carry { 18446744073709551616int } else { 0int }),
))]
pub fn limb(add: bool, x: u64, y: u64, carry: u64, high: bool) -> u64 {
    let radix = u64::MAX as i128 + 1;
    let raw = signed(add, x, y) + if add { carry as i128 } else { -(carry as i128) };
    if high {
        (raw < 0 || raw >= radix) as u64
    } else if raw < 0 {
        (raw + radix) as u64
    } else if raw >= radix {
        (raw - radix) as u64
    } else {
        raw as u64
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

/// The input bound limits both trace size and the number of native iterations.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (high <= invariant && high <= 1024 && 0 < step <= guard <= exit),
))]
pub fn countdown_valid(high: u64, invariant: u64, guard: u64, step: u64, exit: u64) -> bool {
    high <= invariant && high <= 1024 && step > 0 && step <= guard && guard <= exit
}

/// Each accepted iteration preserves the invariant and decreases the measure.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (x <= invariant && 0 < step <= guard <= x),
        r.is_some() ==> r.unwrap() < x && r.unwrap() <= invariant,
        r.is_some() ==> r.unwrap() + step == x,
))]
pub fn countdown_step(x: u64, invariant: u64, guard: u64, step: u64) -> Option<u64> {
    if x <= invariant && step > 0 && step <= guard && guard <= x {
        Some(x - step)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (x <= invariant && x < guard && x < exit),
))]
pub fn countdown_exit(x: u64, invariant: u64, guard: u64, exit: u64) -> bool {
    x <= invariant && x < guard && x < exit
}

/// Both offsets and lengths are measured in bytes; the same predicate
/// handles table slots by using a count instead.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (used + extra <= limit),
))]
pub fn fits(used: usize, extra: usize, limit: usize) -> bool {
    used <= limit && extra <= limit - used
}

/// A selected value never exceeds the larger candidate bound.
#[cfg_attr(verus_keep_ghost, verus_spec(v =>
    ensures v == if left <= right {yes} else {no},
        v <= if yes <= no {no} else {yes},
))]
pub fn select(left: u64, right: u64, yes: u64, no: u64) -> u64 {
    if left <= right { yes } else { no }
}

/// Wires 1 and 2 are constants. Allocate after all inputs and earlier gates.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
       r.is_some() == (inputs + prior + 3 <= u16::MAX),
       r.is_some() ==> r.unwrap() == inputs + prior + 3,
))]
pub fn next_wire(inputs: u16, prior: usize) -> Option<u16> {
    if inputs <= u16::MAX - 3 && prior <= (u16::MAX - 3 - inputs) as usize {
        Some(inputs + prior as u16 + 3)
    } else {
        None
    }
}

/// Continue scanning a clause only while it could force one literal or fail.
/// Zero means no unassigned literal so far. A satisfied clause or a second
/// open literal cannot justify a hint at this point.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
       r.is_none() == (satisfied || (open && pending != 0)),
       r.is_some() && open ==> r.unwrap() == literal,
       r.is_some() && !open ==> r.unwrap() == pending,
))]
pub fn rup_literal(satisfied: bool, open: bool, literal: i32, pending: i32) -> Option<i32> {
    if satisfied || (open && pending != 0) {
        None
    } else if open {
        Some(literal)
    } else {
        Some(pending)
    }
}

/// OS01 site header followed by bindings for rule wires 3 through 6.
#[cfg_attr(verus_keep_ghost, verus_spec(s =>
    ensures
        s.is_some() == (a == b && 2 < a < neg < taut < out),
        s.is_some() ==> s.unwrap()[0] == out && s.unwrap()[1] == a &&
            s.unwrap()[1] == b && s.unwrap()[2] == neg &&
            s.unwrap()[3] == taut && s.unwrap()[4] == out,
))]
pub fn xor_site(a: u16, b: u16, neg: u16, taut: u16, out: u16) -> Option<[u16; 5]> {
    if a == b && 2 < a && a < neg && neg < taut && taut < out {
        Some([out, a, neg, taut, out])
    } else {
        None
    }
}

/// Maximum legal value in a lane. Zero marks an invalid bit count.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (bits == 0 || bits > 64) ==> r == 0,
        1 <= bits <= 64 ==> r == u64::MAX >> (64u8 - bits),
))]
pub fn limit(bits: u8) -> u64 {
    if bits == 0 || bits > 64 {
        0
    } else {
        u64::MAX >> (64 - bits)
    }
}
