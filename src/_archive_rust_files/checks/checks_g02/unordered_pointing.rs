//! Finite census of unordered endomorphisms of the two Bool objects of DER-102.
//!
//! A code in `0..4` is a map `Bool → Bool`: bit 0 is `f(false)`, bit 1 is `f(true)`.
//! The identity is `0b10` and the swap is `0b01`. An unordered endomorphism preserves
//! the designated edge and may exchange the two designated points.

/// `(s2 codes, d2 codes)` in increasing code order.
pub fn unordered_endo_census() -> (Vec<u8>, Vec<u8>) {
    let mut s2 = Vec::new();
    let mut d2 = Vec::new();
    for code in 0u8..4 {
        let f = |x: bool| if x { code & 0b10 != 0 } else { code & 0b01 != 0 };
        if preserves_s2(f) && unordered_points(f) {
            s2.push(code);
        }
        if preserves_d2(f) && unordered_points(f) {
            d2.push(code);
        }
    }
    (s2, d2)
}

fn unordered_points(f: impl Fn(bool) -> bool) -> bool {
    let (a, b) = (f(false), f(true));
    (a, b) == (false, true) || (a, b) == (true, false)
}

/// `S2` is the two orientations of the single edge between `false` and `true`.
fn preserves_s2(f: impl Fn(bool) -> bool) -> bool {
    for x in [false, true] {
        for y in [false, true] {
            if s2(x, y) && !s2(f(x), f(y)) {
                return false;
            }
        }
    }
    true
}

/// `D2` is the single edge `false → true`.
fn preserves_d2(f: impl Fn(bool) -> bool) -> bool {
    for x in [false, true] {
        for y in [false, true] {
            if d2(x, y) && !d2(f(x), f(y)) {
                return false;
            }
        }
    }
    true
}

fn s2(x: bool, y: bool) -> bool {
    (x == false && y == true) || (x == true && y == false)
}

fn d2(x: bool, y: bool) -> bool {
    x == false && y == true
}
