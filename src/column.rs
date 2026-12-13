//! The two function bodies come from bootstrap/column.omega.
//! Only the specification attributes are hand-written.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 1, x[1] <= 1, x[2] <= 1,
    ensures r.0, r.1[0] == x[0] + x[1] + x[2],
))]
pub fn omega_total(x: [u64; 3]) -> (bool, [u64; 1]) {
    assert!(x[0] <= 1u64 && x[1] <= 1u64 && x[2] <= 1u64);
    let t0 = x[0].checked_add(x[1]).unwrap();
    let t1 = t0.checked_add(x[2]).unwrap();
    (true, [t1])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires x[0] <= 3, x[1] <= 2,
    ensures r.0 == (x[1] <= x[0]),
            r.0 ==> r.1[0] + x[1] == x[0],
            !r.0 ==> r.1[0] == x[0],
))]
pub fn omega_reduce(x: [u64; 2]) -> (bool, [u64; 1]) {
    assert!(x[0] <= 3u64 && x[1] <= 2u64);
    if !(x[1] <= x[0]) { return (false, [x[0]]); }
    let t0 = x[0].checked_sub(x[1]).unwrap();
    (true, [t0])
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
