//! DER-16214 (`PEELCANDIDATEBOUNDS`).
//!
//! Finite census of `lean4/Computation/PeelCandidateBounds.lean`.
//! The Lean file is not changed. No floating value is formed.
//! Products are `u128` values, wide enough for `7059362625`.
//! Overflow is a failed check, not a wrapped success.
//! This census does not range over every codimension and does not
//! range over every count list.
//!
//! A bit vector of width `n` is an integer below `2^n`. `plus` is the
//! coordinate sum from the Lean definition. `encode` and `unpack` use
//! the same high-bit-first cons order. A coordinate pair `(h, k)` is a
//! point of `Bits h × Bits k`. `K` is the set of points whose second
//! coordinate is zero. A window is a linear map `Bits (k+1) →` that
//! product. A Boolean cube is a function of three points. A count list
//! is admissible when its length is at most `(2^(j+2)-1)*(2^(2(j+1))-1)`
//! and each entry is at most `branches j`.
//!
//! Task: on widths `0` through `4`, `plus` with zero is the identity
//! from either side, `plus` is zero exactly on equals, and `encode`
//! and `unpack` are inverses below `2^n`. The additive truth tables on
//! those widths satisfy the coefficient readout used by the row code.
//! Branch indices `1` through `4` equal `9`, `945`, `893025`, and
//! `7059362625`. On pairs `(0, 0)`, `(0, 1)`, and `(1, 0)` only, every
//! linear window has a nonzero vector whose image lies in `K`, and
//! every trilinear Boolean cube is checked for `low_rank` and
//! `contraction_rows`. At `j = 0` every admissible count list has sum
//! at most `branches 1`. At `j = 1` that bound is checked only for
//! lists of length `0` through `2`.
//! Comparison class: widths `0` through `4`; branch indices `1` through
//! `4`; the three coordinate pairs; the linear windows on those pairs;
//! the Boolean cubes on those pairs; every admissible list at `j = 0`;
//! and, at `j = 1`, only lengths `0` through `2` with entries at most
//! `9`. There are `31` vectors, `341` pairs, `7` windows, `514` cubes,
//! `5` trilinear forms, `1023` lists at `j = 0`, and `111` lists at
//! `j = 1`.
//! Cost measure: one pair of width-n vectors, at most `16 * 16`, and
//! the class has `341` of them; one basis image of a window, and the
//! class has `11`; one bit of a cube on at most two points, and the
//! class has `4098`; one list entry, at most nine entries of `0` or
//! `1` at `j = 0` or two entries at most `9` at `j = 1`, and the class
//! has `8404`. A fifth bit is not a row. A pair `(1, 1)` is not a row.
//! A branch index of `5` is not a row. A `j = 1` list of length `3` is
//! not a row. The checks do not claim every codimension or every list.

/// Greatest width in the comparison class. The widths are `0` through `4`.
pub const WIDTH_MAX: u32 = 4;

/// Widths `0` through `4`.
pub const WIDTHS: u32 = 5;

/// Vectors across those widths: `1 + 2 + 4 + 8 + 16`.
pub const VECTORS: u32 = 31;

/// Pairs across those widths: `1 + 4 + 16 + 64 + 256`.
pub const PLUS_PAIRS: u32 = 341;

/// Additive truth tables on those widths: `1 + 2 + 4 + 8 + 16`.
pub const ADDITIVE_FORMS: u32 = 31;

/// Branch products `branches 1` through `branches 4`.
pub const BRANCH_PRODUCTS: [u128; 4] = [9, 945, 893_025, 7_059_362_625];

/// Coordinate pairs in the comparison class.
pub const PAIRS: [(u32, u32); 3] = [(0, 0), (0, 1), (1, 0)];

/// Linear windows on `PAIRS`: `1 + 4 + 2`.
pub const WINDOWS: u32 = 7;

/// Basis images of those windows: `1 + 8 + 2`.
pub const WINDOW_SLOTS: u32 = 11;

/// Boolean cubes on `PAIRS`: `2 + 256 + 256`.
pub const CUBES: u32 = 514;

/// Bits stored by those cubes: `2 + 2048 + 2048`.
pub const CUBE_BITS: u32 = 4098;

/// Trilinear cubes on `PAIRS`.
pub const TRILINEAR_FORMS: u32 = 5;

/// Trilinear cubes that vanish on `K`.
pub const NULL_FORMS: u32 = 4;

/// Contractions of trilinear cubes by a point of `K`.
pub const CONTRACTIONS: u32 = 7;

/// Those contractions whose `K × K` block vanishes, so `low_rank` applies.
pub const LOW_RANK_ROWS: u32 = 6;

/// The remaining contraction, where the `K × K` block does not vanish.
pub const LOW_RANK_OUTSIDE: u32 = 1;

/// Null contractions, one for each point of `Bits h`.
pub const CONTRACTION_ROWS: u32 = 5;

/// Admissible count lists at `j = 0`.
pub const TREE_J0: u32 = 1023;

/// Count lists at `j = 1` of length `0` through `2`.
pub const TREE_J1: u32 = 111;

/// List entries visited: `8194` at `j = 0` and `210` at `j = 1`.
pub const TREE_ENTRIES: u32 = 8404;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub widths: u32,
    pub vectors: u32,
    pub plus_pairs: u32,
    pub plus_zero: u32,
    pub zero_plus: u32,
    pub plus_zero_iff: u32,
    pub encode_unpack: u32,
    pub unpack_encode: u32,
    pub additive_forms: u32,
    pub read_coeff: u32,
    pub branch_rows: u32,
    pub windows: u32,
    pub null_points: u32,
    pub window_slots: u32,
    pub cubes: u32,
    pub cube_bits: u32,
    pub trilinear: u32,
    pub null_forms: u32,
    pub contractions: u32,
    pub bilinear_contractions: u32,
    pub low_rank_holds: u32,
    pub low_rank_hypothesis_fails: u32,
    pub contraction_rows: u32,
    pub tree_j0: u32,
    pub tree_j1: u32,
    pub tree_bounds: u32,
    pub tree_entries: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    h: u32,
    k: u32,
}

fn bump(slot: &mut u32) {
    *slot = slot.checked_add(1).expect("exact census count");
}

fn add_u32(slot: &mut u32, n: u32) {
    *slot = slot.checked_add(n).expect("exact census count");
}

/// `true` when `n` is a width `0` through `4`.
pub fn width_in_census(n: u32) -> bool {
    n <= WIDTH_MAX
}

/// `true` when `(h, k)` is one of the three coordinate pairs.
pub fn pair_in_census(h: u32, k: u32) -> bool {
    PAIRS.contains(&(h, k))
}

/// `true` when the branch index is `1` through `4`.
pub fn branch_in_census(j: u32) -> bool {
    (1..=4).contains(&j)
}

fn pow2_u32(exp: u32) -> Option<u32> {
    1u32.checked_shl(exp)
}

fn pow2_u128(exp: u32) -> Option<u128> {
    1u128.checked_shl(exp)
}

/// Lean `plus` on the integer encoding. The high bit has weight `2^(n-1)`.
pub fn plus(n: u32, u: u32, v: u32) -> Option<u32> {
    if !width_in_census(n) {
        return None;
    }
    let size = pow2_u32(n)?;
    if u >= size || v >= size {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    let half = pow2_u32(n - 1)?;
    let head = u32::from((u >= half) ^ (v >= half));
    let tail = plus(n - 1, u % half, v % half)?;
    let head_value = head.checked_mul(half)?;
    tail.checked_add(head_value)
}

fn unpack_bits(n: u32, j: u32) -> Option<Vec<bool>> {
    if !width_in_census(n) {
        return None;
    }
    let size = pow2_u32(n)?;
    if j >= size {
        return None;
    }
    if n == 0 {
        return Some(Vec::new());
    }
    let half = pow2_u32(n - 1)?;
    let (head, rest) = if j < half {
        (false, j)
    } else {
        (true, j.checked_sub(half)?)
    };
    let mut bits = unpack_bits(n - 1, rest)?;
    bits.insert(0, head);
    Some(bits)
}

fn encode_bits(bits: &[bool]) -> Option<u32> {
    let n = u32::try_from(bits.len()).ok()?;
    if n == 0 {
        return Some(0);
    }
    let half = pow2_u32(n - 1)?;
    let head = if bits[0] { half } else { 0 };
    let tail = encode_bits(&bits[1..])?;
    head.checked_add(tail)
}

fn plus_bits(left: &[bool], right: &[bool]) -> Option<Vec<bool>> {
    if left.len() != right.len() {
        return None;
    }
    Some(left.iter().zip(right.iter()).map(|(a, b)| a ^ b).collect())
}

/// Lean `dot`. The high bit is the first cons.
pub fn dot(n: u32, u: u32, v: u32) -> Option<bool> {
    if !width_in_census(n) {
        return None;
    }
    let size = pow2_u32(n)?;
    if u >= size || v >= size {
        return None;
    }
    if n == 0 {
        return Some(false);
    }
    let half = pow2_u32(n - 1)?;
    let head = u >= half && v >= half;
    let tail = dot(n - 1, u % half, v % half)?;
    Some(head ^ tail)
}

/// Lean `coeff` of a truth table on `0 .. 2^n`.
pub fn coeff(n: u32, f: &impl Fn(u32) -> bool) -> Option<u32> {
    if !width_in_census(n) {
        return None;
    }
    if n == 0 {
        return Some(0);
    }
    let half = pow2_u32(n - 1)?;
    let head = if f(half) { half } else { 0 };
    let tail = coeff(n - 1, f)?;
    head.checked_add(tail)
}

fn table_bit(table: u32, v: u32) -> bool {
    ((table >> v) & 1) == 1
}

fn additive_table(n: u32, table: u32) -> bool {
    let Some(size) = pow2_u32(n) else {
        return false;
    };
    let f = |v| table_bit(table, v);
    for x in 0..size {
        for y in 0..size {
            let Some(sum) = plus(n, x, y) else {
                return false;
            };
            if f(sum) != (f(x) ^ f(y)) {
                return false;
            }
        }
    }
    true
}

/// `branches j` from the Lean recurrence. `branches 0 = 1`.
pub fn branches(j: u32) -> Option<u128> {
    let mut value = 1u128;
    for i in 0..j {
        let left = pow2_u128(i.checked_add(2)?)?.checked_sub(1)?;
        let right = pow2_u128(2u32.checked_mul(i.checked_add(1)?)?)?.checked_sub(1)?;
        value = value.checked_mul(left)?.checked_mul(right)?;
    }
    Some(value)
}

/// `(2^(j+2)-1)*(2^(2(j+1))-1)`, the list-length bound in `tree_bound`.
pub fn arity_max(j: u32) -> Option<u128> {
    let left = pow2_u128(j.checked_add(2)?)?.checked_sub(1)?;
    let right = pow2_u128(2u32.checked_mul(j.checked_add(1)?)?)?.checked_sub(1)?;
    left.checked_mul(right)
}

fn len_fits(len: usize, cap: u128) -> bool {
    u128::try_from(len).is_ok_and(|n| n <= cap)
}

/// Lean hypotheses of `tree_bound`, not census membership.
pub fn admissible(j: u32, counts: &[u128]) -> Option<bool> {
    let cap_len = arity_max(j)?;
    let cap_entry = branches(j)?;
    if !len_fits(counts.len(), cap_len) {
        return Some(false);
    }
    Some(counts.iter().all(|v| *v <= cap_entry))
}

/// Census membership. At `j = 1` a longer admissible list is still outside.
pub fn list_in_census(j: u32, counts: &[u128]) -> bool {
    if j == 0 {
        return counts.len() <= 9 && counts.iter().all(|v| *v <= 1);
    }
    if j == 1 {
        return counts.len() <= 2 && counts.iter().all(|v| *v <= 9);
    }
    false
}

fn list_sum(counts: &[u128]) -> Option<u128> {
    let mut sum = 0u128;
    for entry in counts {
        sum = sum.checked_add(*entry)?;
    }
    Some(sum)
}

/// Conclusion of `tree_bound` for one list. The caller supplies the hypotheses.
pub fn tree_bound_holds(j: u32, counts: &[u128]) -> Option<bool> {
    let cap = branches(j.checked_add(1)?)?;
    let sum = list_sum(counts)?;
    Some(sum <= cap)
}

fn points(h: u32, k: u32) -> Option<Vec<Point>> {
    if !pair_in_census(h, k) {
        return None;
    }
    let hn = pow2_u32(h)?;
    let kn = pow2_u32(k)?;
    let mut out = Vec::new();
    for hi in 0..hn {
        for ki in 0..kn {
            out.push(Point { h: hi, k: ki });
        }
    }
    Some(out)
}

fn index_of(pts: &[Point], p: Point) -> Option<usize> {
    pts.iter().position(|q| *q == p)
}

fn form_bit(form: u32, n: usize, a: usize, b: usize, c: usize) -> Option<bool> {
    let n_u = u32::try_from(n).ok()?;
    let a_u = u32::try_from(a).ok()?;
    let b_u = u32::try_from(b).ok()?;
    let c_u = u32::try_from(c).ok()?;
    let i = a_u.checked_mul(n_u)?.checked_add(b_u)?.checked_mul(n_u)?.checked_add(c_u)?;
    let bit = 1u32.checked_shl(i)?;
    Some(form & bit != 0)
}

fn cube_count(h: u32, k: u32) -> Option<u32> {
    let pts = points(h, k)?;
    let n = u32::try_from(pts.len()).ok()?;
    let bits = n.checked_mul(n)?.checked_mul(n)?;
    pow2_u32(bits)
}

/// `true` when `form` is swap-invariant in the first two slots, swap-invariant
/// in the last two slots, and additive in the last slot.
pub fn form_is_trilinear(h: u32, k: u32, form: u32) -> bool {
    let Some(pts) = points(h, k) else {
        return false;
    };
    let n = pts.len();
    let Some(total) = cube_count(h, k) else {
        return false;
    };
    if form >= total {
        return false;
    }
    let t = |a, b, c| form_bit(form, n, a, b, c).unwrap_or(false);
    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                if t(a, b, c) != t(b, a, c) || t(a, b, c) != t(a, c, b) {
                    return false;
                }
            }
        }
    }
    for a in 0..n {
        for b in 0..n {
            for x in 0..n {
                for y in 0..n {
                    let Some(sum) = index_of(
                        &pts,
                        Point {
                            h: pts[x].h ^ pts[y].h,
                            k: pts[x].k ^ pts[y].k,
                        },
                    ) else {
                        return false;
                    };
                    if t(a, b, sum) != (t(a, b, x) ^ t(a, b, y)) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// `true` when `T` is false on every triple from `K`.
pub fn form_is_null(h: u32, k: u32, form: u32) -> bool {
    let Some(pts) = points(h, k) else {
        return false;
    };
    let n = pts.len();
    for a in 0..n {
        if pts[a].k != 0 {
            continue;
        }
        for b in 0..n {
            if pts[b].k != 0 {
                continue;
            }
            for c in 0..n {
                if pts[c].k != 0 {
                    continue;
                }
                if form_bit(form, n, a, b, c).unwrap_or(true) {
                    return false;
                }
            }
        }
    }
    true
}

fn contraction_at(pts: &[Point], form: u32, u_h: u32, x: Point, y: Point) -> Option<bool> {
    let p = Point { h: u_h, k: 0 };
    let n = pts.len();
    let ip = index_of(pts, p)?;
    let ix = index_of(pts, x)?;
    let iy = index_of(pts, y)?;
    form_bit(form, n, ip, ix, iy)
}

fn contraction_bilinear(h: u32, k: u32, form: u32, u_h: u32) -> bool {
    let Some(pts) = points(h, k) else {
        return false;
    };
    for x in &pts {
        for y in &pts {
            for z in &pts {
                let xy = Point {
                    h: x.h ^ y.h,
                    k: x.k ^ y.k,
                };
                let yz = Point {
                    h: y.h ^ z.h,
                    k: y.k ^ z.k,
                };
                let Some(left_add) = contraction_at(&pts, form, u_h, xy, *z) else {
                    return false;
                };
                let Some(left_x) = contraction_at(&pts, form, u_h, *x, *z) else {
                    return false;
                };
                let Some(left_y) = contraction_at(&pts, form, u_h, *y, *z) else {
                    return false;
                };
                let Some(right_add) = contraction_at(&pts, form, u_h, *x, yz) else {
                    return false;
                };
                let Some(right_y) = contraction_at(&pts, form, u_h, *x, *y) else {
                    return false;
                };
                let Some(right_z) = contraction_at(&pts, form, u_h, *x, *z) else {
                    return false;
                };
                if left_add != (left_x ^ left_y) || right_add != (right_y ^ right_z) {
                    return false;
                }
            }
        }
    }
    true
}

/// `true` when the contraction by `(u_h, 0)` vanishes on `K × K`.
pub fn contraction_vanishes(h: u32, k: u32, form: u32, u_h: u32) -> bool {
    let Some(hn) = pow2_u32(h) else {
        return false;
    };
    if u_h >= hn || !pair_in_census(h, k) {
        return false;
    }
    let Some(pts) = points(h, k) else {
        return false;
    };
    for v in 0..hn {
        for w in 0..hn {
            let left = Point { h: v, k: 0 };
            let right = Point { h: w, k: 0 };
            match contraction_at(&pts, form, u_h, left, right) {
                Some(false) => {}
                _ => return false,
            }
        }
    }
    true
}

/// Distinct rows of the contraction. `None` when the pair is outside the class.
pub fn distinct_rows(h: u32, k: u32, form: u32, u_h: u32) -> Option<u32> {
    let pts = points(h, k)?;
    let hn = pow2_u32(h)?;
    if u_h >= hn {
        return None;
    }
    let mut seen = [false; 4];
    let mut count = 0u32;
    for x in &pts {
        let mut mask = 0u32;
        for (i, y) in pts.iter().enumerate() {
            if contraction_at(&pts, form, u_h, *x, *y)? {
                let bit = 1u32.checked_shl(u32::try_from(i).ok()?)?;
                mask = mask.checked_add(bit)?;
            }
        }
        let slot = usize::try_from(mask).ok()?;
        if slot >= seen.len() {
            return None;
        }
        if !seen[slot] {
            seen[slot] = true;
            count = count.checked_add(1)?;
        }
    }
    Some(count)
}

/// Explicit two-coordinate row code from the proof of `low_rank`.
pub fn contraction_reconstructs(h: u32, k: u32, form: u32, u_h: u32) -> bool {
    let Some(pts) = points(h, k) else {
        return false;
    };
    let Some(hn) = pow2_u32(h) else {
        return false;
    };
    let Some(kn) = pow2_u32(k) else {
        return false;
    };
    if u_h >= hn {
        return false;
    }
    let Some(width) = k.checked_mul(2) else {
        return false;
    };
    let Some(limit) = pow2_u32(width) else {
        return false;
    };
    let Some(rows) = distinct_rows(h, k, form, u_h) else {
        return false;
    };
    if rows > limit {
        return false;
    }
    for x in &pts {
        let f = |z: u32| {
            contraction_at(
                &pts,
                form,
                u_h,
                Point { h: x.h, k: 0 },
                Point { h: 0, k: z },
            )
            .unwrap_or(true)
        };
        let Some(code) = coeff(k, &f) else {
            return false;
        };
        for y in &pts {
            let Some(left) = contraction_at(&pts, form, u_h, *x, *y) else {
                return false;
            };
            let Some(dot_bit) = dot(k, code, y.k) else {
                return false;
            };
            let Some(carried) = contraction_at(
                &pts,
                form,
                u_h,
                Point { h: 0, k: x.k },
                *y,
            ) else {
                return false;
            };
            if left != (dot_bit ^ carried) {
                return false;
            }
        }
        if x.k >= kn {
            return false;
        }
    }
    true
}

/// Image of one linear window. `gens[i]` is the image of the `i`-th low bit.
pub fn window_image(gens: &[(u32, u32)], x: u32) -> Option<(u32, u32)> {
    let mut h = 0u32;
    let mut k = 0u32;
    for (i, image) in gens.iter().enumerate() {
        let bit = 1u32.checked_shl(u32::try_from(i).ok()?)?;
        if x & bit != 0 {
            h ^= image.0;
            k ^= image.1;
        }
    }
    Some((h, k))
}

/// `true` when some nonzero domain vector lands in `K`.
pub fn window_has_null_point(k: u32, gens: &[(u32, u32)]) -> Option<bool> {
    let basis = k.checked_add(1)?;
    if gens.len() != usize::try_from(basis).ok()? {
        return None;
    }
    let dom = pow2_u32(basis)?;
    for x in 1..dom {
        let image = window_image(gens, x)?;
        if image.1 == 0 {
            return Some(true);
        }
    }
    Some(false)
}

fn each_window(h: u32, k: u32, mut visit: impl FnMut(&[(u32, u32)])) -> Option<u32> {
    if !pair_in_census(h, k) {
        return None;
    }
    let basis = k.checked_add(1)?;
    let h_count = pow2_u32(h)?;
    let k_count = pow2_u32(k)?;
    let images = h_count.checked_mul(k_count)?;
    let total = images.checked_pow(basis)?;
    let mut gens = vec![(0u32, 0u32); usize::try_from(basis).ok()?];
    for code in 0..total {
        let mut rest = code;
        for slot in 0..gens.len() {
            let image = rest % images;
            rest /= images;
            gens[slot] = (image % h_count, image / h_count);
        }
        visit(&gens);
    }
    Some(total)
}

fn check_widths(census: &mut Census) {
    for n in 0..=WIDTH_MAX {
        let size = pow2_u32(n).expect("width");
        bump(&mut census.widths);
        let tables = pow2_u32(size).expect("truth tables");
        for table in 0..tables {
            if !additive_table(n, table) {
                continue;
            }
            bump(&mut census.additive_forms);
            let f = |v| table_bit(table, v);
            let code = coeff(n, &f).expect("coeff");
            let mut readout = true;
            for v in 0..size {
                if f(v) != dot(n, code, v).expect("dot") {
                    readout = false;
                }
            }
            if readout {
                bump(&mut census.read_coeff);
            }
        }
        for u in 0..size {
            bump(&mut census.vectors);
            let bits_u = unpack_bits(n, u).expect("unpack");
            if encode_bits(&bits_u) == Some(u) {
                bump(&mut census.encode_unpack);
                bump(&mut census.unpack_encode);
            }
            if plus(n, u, 0) == Some(u) {
                bump(&mut census.plus_zero);
            }
            if plus(n, 0, u) == Some(u) {
                bump(&mut census.zero_plus);
            }
            for v in 0..size {
                bump(&mut census.plus_pairs);
                let Some(sum) = plus(n, u, v) else {
                    continue;
                };
                let bits_v = unpack_bits(n, v).expect("unpack");
                let bits_sum = plus_bits(&bits_u, &bits_v).expect("plus bits");
                if (sum == 0) == (u == v) && encode_bits(&bits_sum) == Some(sum) {
                    bump(&mut census.plus_zero_iff);
                }
            }
        }
    }
}

fn check_windows(census: &mut Census) {
    for (h, k) in PAIRS {
        let found = each_window(h, k, |gens| {
            bump(&mut census.windows);
            add_u32(&mut census.window_slots, u32::try_from(gens.len()).expect("basis"));
            if window_has_null_point(k, gens) == Some(true) {
                let basis = u32::try_from(gens.len()).expect("basis");
                let dom = pow2_u32(basis).expect("domain");
                let mut linear = true;
                for a in 0..dom {
                    for b in 0..dom {
                        let Some(sum) = plus(basis, a, b) else {
                            linear = false;
                            continue;
                        };
                        let left = window_image(gens, a);
                        let right = window_image(gens, b);
                        let both = window_image(gens, sum);
                        let Some((lh, lk)) = left else {
                            linear = false;
                            continue;
                        };
                        let Some((rh, rk)) = right else {
                            linear = false;
                            continue;
                        };
                        if both != Some((lh ^ rh, lk ^ rk)) {
                            linear = false;
                        }
                    }
                }
                if linear {
                    bump(&mut census.null_points);
                }
            }
        });
        assert!(found.is_some(), "window class");
    }
}

fn check_forms(census: &mut Census) {
    for (h, k) in PAIRS {
        let total = cube_count(h, k).expect("cubes");
        let pts = points(h, k).expect("points");
        let bits = u32::try_from(pts.len())
            .expect("points")
            .checked_mul(u32::try_from(pts.len()).expect("points"))
            .and_then(|n2| n2.checked_mul(u32::try_from(pts.len()).expect("points")))
            .expect("cube bits");
        for form in 0..total {
            bump(&mut census.cubes);
            add_u32(&mut census.cube_bits, bits);
            if !form_is_trilinear(h, k, form) {
                continue;
            }
            bump(&mut census.trilinear);
            let null = form_is_null(h, k, form);
            if null {
                bump(&mut census.null_forms);
            }
            let hn = pow2_u32(h).expect("h");
            for u_h in 0..hn {
                bump(&mut census.contractions);
                if contraction_bilinear(h, k, form, u_h) {
                    bump(&mut census.bilinear_contractions);
                }
                if contraction_vanishes(h, k, form, u_h) {
                    if contraction_reconstructs(h, k, form, u_h) {
                        bump(&mut census.low_rank_holds);
                        if null {
                            bump(&mut census.contraction_rows);
                        }
                    }
                } else {
                    bump(&mut census.low_rank_hypothesis_fails);
                }
            }
        }
    }
}

fn record_tree(census: &mut Census, j: u32, counts: &[u128], j0: bool) {
    if j0 {
        bump(&mut census.tree_j0);
    } else {
        bump(&mut census.tree_j1);
    }
    add_u32(
        &mut census.tree_entries,
        u32::try_from(counts.len()).expect("list length"),
    );
    if admissible(j, counts) == Some(true) && tree_bound_holds(j, counts) == Some(true) {
        bump(&mut census.tree_bounds);
    }
}

fn check_trees(census: &mut Census) {
    for len in 0u32..=9 {
        let rows = pow2_u32(len).expect("lists");
        for mask in 0..rows {
            let mut counts = Vec::with_capacity(usize::try_from(len).expect("len"));
            for i in 0..len {
                let bit = (mask >> i) & 1;
                counts.push(u128::from(bit));
            }
            record_tree(census, 0, &counts, true);
        }
    }
    record_tree(census, 1, &[], false);
    for a in 0u128..=9 {
        record_tree(census, 1, &[a], false);
    }
    for a in 0u128..=9 {
        for b in 0u128..=9 {
            record_tree(census, 1, &[a, b], false);
        }
    }
}

/// One pass over the comparison class.
pub fn peel_candidate_census() -> Census {
    let mut census = Census {
        widths: 0,
        vectors: 0,
        plus_pairs: 0,
        plus_zero: 0,
        zero_plus: 0,
        plus_zero_iff: 0,
        encode_unpack: 0,
        unpack_encode: 0,
        additive_forms: 0,
        read_coeff: 0,
        branch_rows: 0,
        windows: 0,
        null_points: 0,
        window_slots: 0,
        cubes: 0,
        cube_bits: 0,
        trilinear: 0,
        null_forms: 0,
        contractions: 0,
        bilinear_contractions: 0,
        low_rank_holds: 0,
        low_rank_hypothesis_fails: 0,
        contraction_rows: 0,
        tree_j0: 0,
        tree_j1: 0,
        tree_bounds: 0,
        tree_entries: 0,
    };
    check_widths(&mut census);
    for (index, expected) in BRANCH_PRODUCTS.iter().enumerate() {
        let j = u32::try_from(index).expect("index").checked_add(1).expect("branch");
        if branches(j) == Some(*expected) {
            bump(&mut census.branch_rows);
        }
    }
    check_windows(&mut census);
    check_forms(&mut census);
    check_trees(&mut census);
    census
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peel_candidate_bounds_census_counts() {
        assert_eq!(branches(0), Some(1));
        assert_eq!(branches(1), Some(BRANCH_PRODUCTS[0]));
        assert_eq!(branches(2), Some(BRANCH_PRODUCTS[1]));
        assert_eq!(branches(3), Some(BRANCH_PRODUCTS[2]));
        assert_eq!(branches(4), Some(BRANCH_PRODUCTS[3]));
        assert_eq!(arity_max(0), Some(9));
        assert_eq!(arity_max(1), Some(105));

        let census = peel_candidate_census();
        assert_eq!(census.widths, WIDTHS);
        assert_eq!(census.vectors, VECTORS);
        assert_eq!(census.plus_pairs, PLUS_PAIRS);
        assert_eq!(census.plus_zero, VECTORS);
        assert_eq!(census.zero_plus, VECTORS);
        assert_eq!(census.plus_zero_iff, PLUS_PAIRS);
        assert_eq!(census.encode_unpack, VECTORS);
        assert_eq!(census.unpack_encode, VECTORS);
        assert_eq!(census.additive_forms, ADDITIVE_FORMS);
        assert_eq!(census.read_coeff, ADDITIVE_FORMS);
        assert_eq!(census.branch_rows, 4);
        assert_eq!(census.windows, WINDOWS);
        assert_eq!(census.null_points, WINDOWS);
        assert_eq!(census.window_slots, WINDOW_SLOTS);
        assert_eq!(census.cubes, CUBES);
        assert_eq!(census.cube_bits, CUBE_BITS);
        assert_eq!(census.trilinear, TRILINEAR_FORMS);
        assert_eq!(census.null_forms, NULL_FORMS);
        assert_eq!(census.trilinear - census.null_forms, 1);
        assert_eq!(census.contractions, CONTRACTIONS);
        assert_eq!(census.bilinear_contractions, CONTRACTIONS);
        assert_eq!(census.low_rank_holds, LOW_RANK_ROWS);
        assert_eq!(census.low_rank_hypothesis_fails, LOW_RANK_OUTSIDE);
        assert_eq!(
            census.low_rank_holds + census.low_rank_hypothesis_fails,
            census.contractions
        );
        assert_eq!(census.contraction_rows, CONTRACTION_ROWS);
        assert_eq!(census.tree_j0, TREE_J0);
        assert_eq!(census.tree_j1, TREE_J1);
        assert_eq!(census.tree_bounds, TREE_J0 + TREE_J1);
        assert_eq!(census.tree_entries, TREE_ENTRIES);

        let gens = [(0u32, 1u32), (0u32, 1u32)];
        assert_eq!(window_has_null_point(1, &gens), Some(true));
        assert_eq!(window_image(&gens, 3), Some((0, 0)));
        assert_ne!(plus(2, 1, 2), Some(0));

        let mut nonzero = None;
        for form in 1..256 {
            if form_is_trilinear(1, 0, form) {
                assert!(nonzero.is_none());
                nonzero = Some(form);
            }
        }
        let form = nonzero.expect("one nonzero trilinear form");
        assert!(form_is_trilinear(1, 0, 0));
        assert!(form_is_null(1, 0, 0));
        assert!(!form_is_null(1, 0, form));
        assert!(contraction_vanishes(1, 0, form, 0));
        assert!(contraction_reconstructs(1, 0, form, 0));
        assert!(!contraction_vanishes(1, 0, form, 1));
        assert!(!contraction_reconstructs(1, 0, form, 1));
        assert_eq!(distinct_rows(1, 0, form, 1), Some(2));
    }

    /// A fifth width, a pair `(1, 1)`, a fifth branch, and a length-3 list are not rows.
    #[test]
    fn peel_candidate_bounds_outside_rows_are_not_counted() {
        assert!(!width_in_census(5));
        assert!(plus(5, 0, 0).is_none());
        assert!(!pair_in_census(1, 1));
        assert!(!pair_in_census(2, 0));
        assert!(form_is_trilinear(1, 1, 0) == false);
        assert_eq!(window_has_null_point(1, &[(0, 1)]), None);
        assert!(!branch_in_census(0));
        assert!(!branch_in_census(5));
        let long = [9u128, 9, 9];
        assert_eq!(admissible(1, &long), Some(true));
        assert_eq!(tree_bound_holds(1, &long), Some(true));
        assert!(!list_in_census(1, &long));
        let past_arity = [0u128; 10];
        assert_eq!(admissible(0, &past_arity), Some(false));
        assert!(!list_in_census(0, &past_arity));
        assert_eq!(admissible(0, &[2]), Some(false));
        assert!(!list_in_census(0, &[2]));
        assert!(list_in_census(0, &[1, 1, 1, 1, 1, 1, 1, 1, 1]));
        assert_eq!(
            tree_bound_holds(0, &[1, 1, 1, 1, 1, 1, 1, 1, 1]),
            Some(true)
        );
    }
}
