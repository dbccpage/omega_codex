//! DER-15030, DER-15031, DER-15032, and DER-15033. Exact finite Rust replay for
//! Lorentz boost-closure obstruction, ray-dependent box escape and exact `2^(m+1)`
//! reduced denominator law, uniform `A x B` grid sprinkling U-statistic moments,
//! and exact Random 2D Order enumeration on uniform `S_N x S_N`.
//!
//! Lean module mirrored:
//! - `WitnessedDifference.LorentzSprinklingObstruction`
//!   (`fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`)
//!
//! Coordinate convention: every `(t, x)` event uses `WitnessedDifference.CausalOrder`
//! conventions `u = t - x`, `v = t + x`, `boost(a, b, t, x) = (a*t - b*x, a*x - b*t)`,
//! `Normalized(a, b) <=> a^2 - b^2 = 1`, `doppler(a, b) = a + b`.
//!
//! Integers only; zero floating-point types; 100% checked arithmetic (`checked_*`), `try_from`
//! conversions, and bounds-checked slice lookups returning typed [`Refused`] values.

use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Maximum tuple count allowed in exhaustive `(Fin A x Fin B)^N` enumeration.
pub const MAX_GRID_TUPLES: usize = 500_000;
/// Maximum sample size `N` accepted by exhaustive grid-tuple moment enumeration.
pub const MAX_GRID_SAMPLE_N: usize = 32;
/// Maximum total pair comparisons `(A * B)^N * N * (N - 1) / 2` in grid-tuple enumeration.
pub const MAX_GRID_PAIR_WORK: usize = 5_000_000;
/// Maximum `N` allowed in exhaustive `S_N x S_N` enumeration (`5!^2 = 14,400`).
pub const MAX_RANDOM_2D_N: usize = 5;
/// Maximum step exponent `m` for `2^(2m) + 1` in `i128` (`2^100 < 2^127`).
pub const MAX_BOOST_ITER_M: usize = 50;

/// Typed refusal returned whenever arithmetic overflows, a division by zero is
/// requested, a conversion leaves its target width, a bounded enumeration exceeds
/// its declared cap, or a model violates structural invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DivisionByZero { op: &'static str },
    DomainBound { param: &'static str, given: usize, max: usize },
    InvalidModel { reason: &'static str },
}

pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_div_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    if b == 0 {
        return Err(Refused::DivisionByZero { op });
    }
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

pub fn ck_abs_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_abs().ok_or(Refused::Overflow { op })
}

pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_sub_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

pub fn ck_mul_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

pub fn ck_i128_from_usize(v: usize, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(v).map_err(|_| Refused::Overflow { op })
}

pub fn ck_usize_from_i128(v: i128, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(v).map_err(|_| Refused::Overflow { op })
}

pub fn ck_pow_usize(base: usize, exp: usize, op: &'static str) -> Result<usize, Refused> {
    let mut acc: usize = 1;
    for _ in 0..exp {
        acc = ck_mul_usize(acc, base, op)?;
    }
    Ok(acc)
}

pub fn ck_pow2_i128(exp: usize, op: &'static str) -> Result<i128, Refused> {
    let mut acc: i128 = 1;
    for _ in 0..exp {
        acc = ck_mul_i128(acc, 2, op)?;
    }
    Ok(acc)
}

pub fn ck_gcd_i128(a: i128, b: i128) -> Result<i128, Refused> {
    let mut x = ck_abs_i128(a, "gcd_abs_a")?;
    let mut y = ck_abs_i128(b, "gcd_abs_b")?;
    while y != 0 {
        let r = x.checked_rem(y).ok_or(Refused::Overflow { op: "gcd_rem" })?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// Reduced exact rational over `i128` (`den > 0`, `gcd(|num|, den) == 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CheckedRat {
    num: i128,
    den: i128,
}

impl CheckedRat {
    pub fn new(num: i128, den: i128) -> Result<Self, Refused> {
        if den == 0 {
            return Err(Refused::DivisionByZero { op: "CheckedRat::new" });
        }
        let (n, d) = if den < 0 {
            (ck_neg_i128(num, "rat_neg_num")?, ck_neg_i128(den, "rat_neg_den")?)
        } else {
            (num, den)
        };
        if n == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let g = ck_gcd_i128(n, d)?;
        Ok(Self {
            num: ck_div_i128(n, g, "rat_red_num")?,
            den: ck_div_i128(d, g, "rat_red_den")?,
        })
    }

    pub fn from_i128(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    pub fn from_usize(n: usize) -> Result<Self, Refused> {
        Ok(Self::from_i128(ck_i128_from_usize(n, "rat_from_usize")?))
    }

    pub fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    pub fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> i128 {
        self.den
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_positive(self) -> bool {
        self.num > 0
    }

    pub fn abs(self) -> Result<Self, Refused> {
        Ok(Self {
            num: ck_abs_i128(self.num, "rat_abs")?,
            den: self.den,
        })
    }

    pub fn neg(self) -> Result<Self, Refused> {
        Ok(Self {
            num: ck_neg_i128(self.num, "rat_neg")?,
            den: self.den,
        })
    }

    pub fn add(self, other: Self) -> Result<Self, Refused> {
        let g = ck_gcd_i128(self.den, other.den)?;
        let d1 = ck_div_i128(self.den, g, "rat_add_d1")?;
        let d2 = ck_div_i128(other.den, g, "rat_add_d2")?;
        let t1 = ck_mul_i128(self.num, d2, "rat_add_t1")?;
        let t2 = ck_mul_i128(other.num, d1, "rat_add_t2")?;
        let num = ck_add_i128(t1, t2, "rat_add_num")?;
        let den = ck_mul_i128(self.den, d2, "rat_add_den")?;
        Self::new(num, den)
    }

    pub fn sub(self, other: Self) -> Result<Self, Refused> {
        self.add(other.neg()?)
    }

    pub fn mul(self, other: Self) -> Result<Self, Refused> {
        let g1 = ck_gcd_i128(self.num, other.den)?;
        let g2 = ck_gcd_i128(other.num, self.den)?;
        let n1 = ck_div_i128(self.num, g1, "rat_mul_n1")?;
        let d2 = ck_div_i128(other.den, g1, "rat_mul_d2")?;
        let n2 = ck_div_i128(other.num, g2, "rat_mul_n2")?;
        let d1 = ck_div_i128(self.den, g2, "rat_mul_d1")?;
        let num = ck_mul_i128(n1, n2, "rat_mul_num")?;
        let den = ck_mul_i128(d1, d2, "rat_mul_den")?;
        Self::new(num, den)
    }

    pub fn div(self, other: Self) -> Result<Self, Refused> {
        if other.num == 0 {
            return Err(Refused::DivisionByZero { op: "CheckedRat::div" });
        }
        let inv = Self::new(other.den, other.num)?;
        self.mul(inv)
    }

    pub fn cmp_checked(self, other: Self) -> Result<Ordering, Refused> {
        let g = ck_gcd_i128(self.den, other.den)?;
        let d1 = ck_div_i128(self.den, g, "rat_cmp_d1")?;
        let d2 = ck_div_i128(other.den, g, "rat_cmp_d2")?;
        let lhs = ck_mul_i128(self.num, d2, "rat_cmp_lhs")?;
        let rhs = ck_mul_i128(other.num, d1, "rat_cmp_rhs")?;
        Ok(lhs.cmp(&rhs))
    }

    pub fn le_checked(self, other: Self) -> Result<bool, Refused> {
        Ok(self.cmp_checked(other)? != Ordering::Greater)
    }

    pub fn lt_checked(self, other: Self) -> Result<bool, Refused> {
        Ok(self.cmp_checked(other)? == Ordering::Less)
    }

    pub fn min_checked(self, other: Self) -> Result<Self, Refused> {
        if self.le_checked(other)? {
            Ok(self)
        } else {
            Ok(other)
        }
    }

    /// Constructive nonnegative floor `floor(q)` (`0` for negative `q`).
    pub fn floor_nat(self) -> Result<usize, Refused> {
        if self.num <= 0 {
            return Ok(0);
        }
        let q = ck_div_i128(self.num, self.den, "rat_floor_nat")?;
        ck_usize_from_i128(q, "rat_floor_nat_usize")
    }
}

/// Rational event in explicit `(t, x)` coordinates matching `WitnessedDifference.CausalOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EventTx {
    pub t: CheckedRat,
    pub x: CheckedRat,
}

impl EventTx {
    pub fn new(t: CheckedRat, x: CheckedRat) -> Self {
        Self { t, x }
    }

    pub fn origin() -> Self {
        Self { t: CheckedRat::zero(), x: CheckedRat::zero() }
    }

    /// Null coordinate `u = t - x` (scales by `k = a + b`).
    pub fn u_coord(self) -> Result<CheckedRat, Refused> {
        self.t.sub(self.x)
    }

    /// Null coordinate `v = t + x` (scales by `k^-1 = a - b`).
    pub fn v_coord(self) -> Result<CheckedRat, Refused> {
        self.t.add(self.x)
    }

    /// Inverse coordinate map `(u, v) -> (t, x) = ((u + v) / 2, (v - u) / 2)`.
    pub fn from_null(u: CheckedRat, v: CheckedRat) -> Result<Self, Refused> {
        let two = CheckedRat::from_i128(2);
        let t = u.add(v)?.div(two)?;
        let x = v.sub(u)?.div(two)?;
        Ok(Self { t, x })
    }

    /// `L^1` box norm `|t| + |x|` in `(t, x)` coordinates.
    pub fn l1_norm(self) -> Result<CheckedRat, Refused> {
        self.t.abs()?.add(self.x.abs()?)
    }
}

/// Check `a^2 - b^2 == 1`.
pub fn is_normalized_boost(a: CheckedRat, b: CheckedRat) -> Result<bool, Refused> {
    let diff = a.mul(a)?.sub(b.mul(b)?)?;
    Ok(diff == CheckedRat::one())
}

/// Doppler factor `k = a + b`.
pub fn doppler(a: CheckedRat, b: CheckedRat) -> Result<CheckedRat, Refused> {
    a.add(b)
}

/// `boostEvent a b (t, x) = (a*t - b*x, a*x - b*t)` in `(t, x)` coordinates.
pub fn boost_event(a: CheckedRat, b: CheckedRat, e: EventTx) -> Result<EventTx, Refused> {
    let t1 = a.mul(e.t)?.sub(b.mul(e.x)?)?;
    let x1 = a.mul(e.x)?.sub(b.mul(e.t)?)?;
    Ok(EventTx { t: t1, x: x1 })
}

/// `m`-fold iteration of `boost_event` in `(t, x)` coordinates.
pub fn iter_boost(
    a: CheckedRat,
    b: CheckedRat,
    e: EventTx,
    m: usize,
) -> Result<EventTx, Refused> {
    if m > MAX_BOOST_ITER_M {
        return Err(Refused::DomainBound {
            param: "m",
            given: m,
            max: MAX_BOOST_ITER_M,
        });
    }
    let mut cur = e;
    for _ in 0..m {
        cur = boost_event(a, b, cur)?;
    }
    Ok(cur)
}

/// Step bound `floor(R / (c * (k - 1))) + 1` for box escape (`k > 1, c > 0, R > 0`).
pub fn escape_step_bound(
    r: CheckedRat,
    c: CheckedRat,
    k: CheckedRat,
) -> Result<usize, Refused> {
    if !r.is_positive() {
        return Err(Refused::InvalidModel { reason: "r must be positive" });
    }
    if !c.is_positive() {
        return Err(Refused::InvalidModel { reason: "c must be positive" });
    }
    let km1 = k.sub(CheckedRat::one())?;
    if !km1.is_positive() {
        return Err(Refused::InvalidModel { reason: "doppler k must exceed 1" });
    }
    let q = r.div(c.mul(km1)?)?;
    ck_add_usize(q.floor_nat()?, 1, "escape_step_bound_add1")
}

/// Report for `DER-15030` finite boost-closure orbit distinctness check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteBoostOrbitReport {
    pub steps_checked: usize,
    pub distinct_points: usize,
    pub all_distinct: bool,
    pub is_forward_closed_on_prefix: bool,
}

/// Audit `DER-15030` on an event `e` under normalized nontrivial positive boost `(a, b)`.
pub fn audit_finite_boost_orbit(
    a: CheckedRat,
    b: CheckedRat,
    e: EventTx,
    steps: usize,
) -> Result<FiniteBoostOrbitReport, Refused> {
    if !is_normalized_boost(a, b)? {
        return Err(Refused::InvalidModel { reason: "boost must satisfy a^2 - b^2 == 1" });
    }
    let k = doppler(a, b)?;
    if !k.is_positive() || k == CheckedRat::one() {
        return Err(Refused::InvalidModel { reason: "doppler must be positive and != 1" });
    }
    if steps > MAX_BOOST_ITER_M {
        return Err(Refused::DomainBound {
            param: "steps",
            given: steps,
            max: MAX_BOOST_ITER_M,
        });
    }
    let mut seen: Vec<EventTx> = Vec::with_capacity(ck_add_usize(steps, 1, "orbit_cap")?);
    let mut cur = e;
    for _ in 0..=steps {
        seen.push(cur);
        cur = boost_event(a, b, cur)?;
    }
    let mut distinct_points: usize = 0;
    for (idx, item) in seen.iter().enumerate() {
        let mut earlier = false;
        for prev_idx in 0..idx {
            if let Some(prev) = seen.get(prev_idx) {
                if prev == item {
                    earlier = true;
                    break;
                }
            }
        }
        if !earlier {
            distinct_points = ck_add_usize(distinct_points, 1, "distinct_count")?;
        }
    }
    let expected = ck_add_usize(steps, 1, "orbit_expected")?;
    let next_in_prefix = seen.contains(&cur);
    Ok(FiniteBoostOrbitReport {
        steps_checked: steps,
        distinct_points,
        all_distinct: distinct_points == expected,
        is_forward_closed_on_prefix: next_in_prefix,
    })
}

/// Report for `DER-15031` contracting null ray vs inverse escape and `2^(m+1)` denominators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EscapeAndLatticeReport {
    pub contracting_steps_checked: usize,
    pub contracting_max_l1_le_2: bool,
    pub contracting_exact_formula_matches: bool,
    pub contracting_escapes_forward_at_r2: bool,
    pub inverse_escape_step: usize,
    pub inverse_escapes_at_bound: bool,
    pub lattice_one_step_not_int_multiple: bool,
    pub denominator_steps_checked: usize,
    pub exact_2_pow_m_plus_1_matches: bool,
    pub all_numerators_odd_and_coprime: bool,
}

/// Audit `DER-15031` in explicit `(t, x)` coordinates under `(5/4, 3/4)` (`doppler = 2`).
pub fn audit_escape_and_lattice(
    max_m: usize,
    escape_radius: CheckedRat,
) -> Result<EscapeAndLatticeReport, Refused> {
    if max_m == 0 || max_m > MAX_BOOST_ITER_M {
        return Err(Refused::DomainBound {
            param: "max_m",
            given: max_m,
            max: MAX_BOOST_ITER_M,
        });
    }
    if !escape_radius.is_positive() {
        return Err(Refused::InvalidModel { reason: "escape_radius must be positive" });
    }
    let a = CheckedRat::new(5, 4)?;
    let b = CheckedRat::new(3, 4)?;
    let neg_b = b.neg()?;
    let two = CheckedRat::from_i128(2);

    // Contracting null ray `e = (1, 1)` (`(u, v) = (0, 2)`)
    let e_null = EventTx::new(CheckedRat::one(), CheckedRat::one());
    let mut contracting_max_l1_le_2 = true;
    let mut contracting_exact_formula_matches = true;
    let mut contracting_escapes_forward_at_r2 = false;
    for m in 0..=max_m {
        let pt = iter_boost(a, b, e_null, m)?;
        let pow2 = ck_pow2_i128(m, "contracting_pow2")?;
        let expected_coord = CheckedRat::new(1, pow2)?;
        if pt.t != expected_coord || pt.x != expected_coord {
            contracting_exact_formula_matches = false;
        }
        let norm = pt.l1_norm()?;
        if !norm.le_checked(two)? {
            contracting_max_l1_le_2 = false;
            contracting_escapes_forward_at_r2 = true;
        }
    }

    // Inverse boost `(5/4, -3/4)` escapes along `v = 2`
    let inv_bound = escape_step_bound(escape_radius, two, two)?;
    let inv_pt = iter_boost(a, neg_b, e_null, inv_bound)?;
    let inverse_escapes_at_bound = escape_radius.lt_checked(inv_pt.l1_norm()?)?;

    // Lattice witness: `(5/4) * a` is not an integer multiple of `a` (ratio `5/4` has `den == 4 != 1`)
    let mut lattice_one_step_not_int_multiple = true;
    for num in 1i128..=5 {
        for den in 1i128..=3 {
            let spacing = CheckedRat::new(num, den)?;
            let boosted = boost_event(a, b, EventTx::new(spacing, CheckedRat::zero()))?;
            let ratio = boosted.t.div(spacing)?;
            if ratio.den() == 1 {
                lattice_one_step_not_int_multiple = false;
            }
        }
    }

    // Exact `2^(m+1)` reduced denominator law on `e = (1, 0)` (`(u, v) = (1, 1)`) for `1 <= m <= max_m`
    let e_unit = EventTx::new(CheckedRat::one(), CheckedRat::zero());
    let mut exact_2_pow_m_plus_1_matches = true;
    let mut all_numerators_odd_and_coprime = true;
    for m in 1..=max_m {
        let pt = iter_boost(a, b, e_unit, m)?;
        let p2m = ck_pow2_i128(ck_mul_usize(2, m, "two_m")?, "pow2_2m")?;
        let den_expected = ck_pow2_i128(ck_add_usize(m, 1, "m_plus_1")?, "pow2_m1")?;
        let t_num_expected = ck_add_i128(p2m, 1, "t_num_expected")?;
        let x_num_expected = ck_sub_i128(1, p2m, "x_num_expected")?;
        let t_expected = CheckedRat::new(t_num_expected, den_expected)?;
        let x_expected = CheckedRat::new(x_num_expected, den_expected)?;
        if pt.t != t_expected
            || pt.x != x_expected
            || pt.t.den() != den_expected
            || pt.x.den() != den_expected
        {
            exact_2_pow_m_plus_1_matches = false;
        }
        let odd_t = t_num_expected.checked_rem(2) == Some(1);
        let odd_x = ck_abs_i128(x_num_expected, "x_num_abs")?.checked_rem(2) == Some(1);
        let gcd_t = ck_gcd_i128(t_num_expected, den_expected)?;
        let gcd_x = ck_gcd_i128(x_num_expected, den_expected)?;
        if !odd_t || !odd_x || gcd_t != 1 || gcd_x != 1 {
            all_numerators_odd_and_coprime = false;
        }
    }

    Ok(EscapeAndLatticeReport {
        contracting_steps_checked: max_m,
        contracting_max_l1_le_2,
        contracting_exact_formula_matches,
        contracting_escapes_forward_at_r2,
        inverse_escape_step: inv_bound,
        inverse_escapes_at_bound,
        lattice_one_step_not_int_multiple,
        denominator_steps_checked: max_m,
        exact_2_pow_m_plus_1_matches,
        all_numerators_odd_and_coprime,
    })
}

/// Site comparability convention for `DER-15032` and its tie mutations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComparabilityMode {
    /// Canonical `DER-15032` rule: distinct sites weakly ordered in `(u, v)`; identical sites -> 0.
    DistinctWeak,
    /// Mutation 1: erroneously counts identical sites `(u, v) == (u', v')` as comparable (`-2` vs `-4`).
    IncludeIdenticalTie,
    /// Mutation 2: requires strict inequalities in BOTH `u` and `v` (`1/8` vs `5/8` on `2x2`).
    StrictBoth,
}

pub fn site_comparable(p: (usize, usize), q: (usize, usize), mode: ComparabilityMode) -> bool {
    match mode {
        ComparabilityMode::DistinctWeak => {
            p != q && ((p.0 <= q.0 && p.1 <= q.1) || (q.0 <= p.0 && q.1 <= p.1))
        }
        ComparabilityMode::IncludeIdenticalTie => {
            (p.0 <= q.0 && p.1 <= q.1) || (q.0 <= p.0 && q.1 <= p.1)
        }
        ComparabilityMode::StrictBoth => {
            (p.0 < q.0 && p.1 < q.1) || (q.0 < p.0 && q.1 < p.1)
        }
    }
}

/// Closed-form pair probability `p_{A,B} = ((A + 1)(B + 1) - 4) / (2 A B)`.
pub fn p_grid_closed(a: usize, b: usize) -> Result<CheckedRat, Refused> {
    if a == 0 || b == 0 {
        return Err(Refused::InvalidModel { reason: "grid dimensions must be positive" });
    }
    let a1 = ck_i128_from_usize(ck_add_usize(a, 1, "a_plus_1")?, "a1_i128")?;
    let b1 = ck_i128_from_usize(ck_add_usize(b, 1, "b_plus_1")?, "b1_i128")?;
    let num = ck_sub_i128(ck_mul_i128(a1, b1, "p_ab_prod")?, 4, "p_ab_sub4")?;
    let ab = ck_i128_from_usize(ck_mul_usize(a, b, "ab")?, "ab_i128")?;
    let den = ck_mul_i128(2, ab, "p_ab_den")?;
    CheckedRat::new(num, den)
}

/// Closed-form single-overlap covariance `gamma_{A,B} = (A^2 - 1)(B^2 - 1) / (36 A^2 B^2)`.
pub fn gamma_grid_closed(a: usize, b: usize) -> Result<CheckedRat, Refused> {
    if a == 0 || b == 0 {
        return Err(Refused::InvalidModel { reason: "grid dimensions must be positive" });
    }
    let ai = ck_i128_from_usize(a, "gamma_a")?;
    let bi = ck_i128_from_usize(b, "gamma_b")?;
    let a2 = ck_mul_i128(ai, ai, "gamma_a2")?;
    let b2 = ck_mul_i128(bi, bi, "gamma_b2")?;
    let num = ck_mul_i128(
        ck_sub_i128(a2, 1, "gamma_a2m1")?,
        ck_sub_i128(b2, 1, "gamma_b2m1")?,
        "gamma_num",
    )?;
    let den = ck_mul_i128(36, ck_mul_i128(a2, b2, "gamma_a2b2")?, "gamma_den")?;
    CheckedRat::new(num, den)
}

/// Closed-form U-statistic variance `V_{A,B,N} = (2 p(1 - p) + 4(N - 2) gamma) / (N (N - 1))`.
pub fn var_grid_closed(a: usize, b: usize, n: usize) -> Result<CheckedRat, Refused> {
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "sample size N must be >= 2" });
    }
    let p = p_grid_closed(a, b)?;
    let gamma = gamma_grid_closed(a, b)?;
    let one_minus_p = CheckedRat::one().sub(p)?;
    let diag = CheckedRat::from_i128(2).mul(p)?.mul(one_minus_p)?;
    let nm2 = CheckedRat::from_usize(ck_sub_usize(n, 2, "n_minus_2")?)?;
    let overlap = CheckedRat::from_i128(4).mul(nm2)?.mul(gamma)?;
    let denom = CheckedRat::from_usize(ck_mul_usize(n, ck_sub_usize(n, 1, "n_minus_1")?, "nn1")?)?;
    diag.add(overlap)?.div(denom)
}

/// Mutation 3: U-statistic variance erroneously dropping the `4(N - 2) gamma` overlap term.
pub fn var_grid_dropped_overlap_mutant(a: usize, b: usize, n: usize) -> Result<CheckedRat, Refused> {
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "sample size N must be >= 2" });
    }
    let p = p_grid_closed(a, b)?;
    let one_minus_p = CheckedRat::one().sub(p)?;
    let diag = CheckedRat::from_i128(2).mul(p)?.mul(one_minus_p)?;
    let denom = CheckedRat::from_usize(ck_mul_usize(n, ck_sub_usize(n, 1, "n_minus_1")?, "nn1")?)?;
    diag.div(denom)
}

/// Deterministic full-grid ordering fraction `r_{A,B} = ((A+1)(B+1) - 4) / (2 (A B - 1))`.
pub fn rect_grid_order_frac(a: usize, b: usize) -> Result<CheckedRat, Refused> {
    let ab = ck_mul_usize(a, b, "rect_ab")?;
    if ab < 2 {
        return Err(Refused::InvalidModel { reason: "A * B must be >= 2" });
    }
    let a1 = ck_i128_from_usize(ck_add_usize(a, 1, "rect_a1")?, "rect_a1_i")?;
    let b1 = ck_i128_from_usize(ck_add_usize(b, 1, "rect_b1")?, "rect_b1_i")?;
    let num = ck_sub_i128(ck_mul_i128(a1, b1, "rect_prod")?, 4, "rect_sub4")?;
    let abm1 = ck_i128_from_usize(ck_sub_usize(ab, 1, "rect_abm1")?, "rect_abm1_i")?;
    let den = ck_mul_i128(2, abm1, "rect_den")?;
    CheckedRat::new(num, den)
}

pub fn boosted_a(m: usize, k: CheckedRat) -> Result<usize, Refused> {
    let km = k.mul(CheckedRat::from_usize(m)?)?;
    Ok(1usize.max(km.floor_nat()?))
}

pub fn boosted_b(m: usize, k: CheckedRat) -> Result<usize, Refused> {
    let mk = CheckedRat::from_usize(m)?.div(k)?;
    Ok(1usize.max(mk.floor_nat()?))
}

/// Report from independent exhaustive enumeration of `(Fin A x Fin B)^N`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GridTupleMomentsReport {
    pub a: usize,
    pub b: usize,
    pub n: usize,
    pub mode: ComparabilityMode,
    pub total_tuples: usize,
    pub mean_r: CheckedRat,
    pub mean_sq_r: CheckedRat,
    pub var_r: CheckedRat,
    pub tail_count: usize,
    pub tail_frac: CheckedRat,
    pub chebyshev_bound: CheckedRat,
}

/// Exhaustively enumerate all `(A * B)^N` tuples on `{0..A-1} x {0..B-1}` with equal weights
/// `(A * B)^(-N)` and compute exact `mean_r`, `mean_sq_r`, `var_r`, and Chebyshev tail fraction.
pub fn enumerate_grid_tuples_moments(
    a: usize,
    b: usize,
    n: usize,
    mode: ComparabilityMode,
    eps: CheckedRat,
) -> Result<GridTupleMomentsReport, Refused> {
    if a == 0 || b == 0 {
        return Err(Refused::InvalidModel { reason: "grid dimensions must be positive" });
    }
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "sample size N must be >= 2" });
    }
    if n > MAX_GRID_SAMPLE_N {
        return Err(Refused::DomainBound {
            param: "sample_size_n",
            given: n,
            max: MAX_GRID_SAMPLE_N,
        });
    }
    if !eps.is_positive() {
        return Err(Refused::InvalidModel { reason: "eps must be positive" });
    }
    let d = ck_mul_usize(a, b, "grid_d")?;
    let total_tuples = ck_pow_usize(d, n, "grid_total_tuples")?;
    if total_tuples > MAX_GRID_TUPLES {
        return Err(Refused::DomainBound {
            param: "total_tuples",
            given: total_tuples,
            max: MAX_GRID_TUPLES,
        });
    }
    let pairs_count = ck_mul_usize(n, ck_sub_usize(n, 1, "n_sub_1")?, "nn1")? / 2;
    let total_pair_work = ck_mul_usize(total_tuples, pairs_count, "grid_total_pair_work")?;
    if total_pair_work > MAX_GRID_PAIR_WORK {
        return Err(Refused::DomainBound {
            param: "total_pair_work",
            given: total_pair_work,
            max: MAX_GRID_PAIR_WORK,
        });
    }
    let mut sites: Vec<(usize, usize)> = Vec::with_capacity(d);
    for u in 0..a {
        for v in 0..b {
            sites.push((u, v));
        }
    }
    let pairs_q = CheckedRat::from_usize(pairs_count)?;
    let total_q = CheckedRat::from_usize(total_tuples)?;

    // First pass: accumulate exact integer sums of `C(xs)` and `C(xs)^2`
    let mut sum_c: i128 = 0;
    let mut sum_c_sq: i128 = 0;
    let mut idxs: Vec<usize> = vec![0; n];
    let mut tuple_counts: Vec<usize> = Vec::with_capacity(total_tuples);

    for _ in 0..total_tuples {
        let mut c: usize = 0;
        for r in 0..n {
            let sr_idx = *idxs
                .get(r)
                .ok_or(Refused::InvalidModel { reason: "index r out of bounds" })?;
            let sr = *sites
                .get(sr_idx)
                .ok_or(Refused::InvalidModel { reason: "site r out of bounds" })?;
            for s in ck_add_usize(r, 1, "r_plus_1")?..n {
                let ss_idx = *idxs
                    .get(s)
                    .ok_or(Refused::InvalidModel { reason: "index s out of bounds" })?;
                let ss = *sites
                    .get(ss_idx)
                    .ok_or(Refused::InvalidModel { reason: "site s out of bounds" })?;
                if site_comparable(sr, ss, mode) {
                    c = ck_add_usize(c, 1, "tuple_rel_count")?;
                }
            }
        }
        tuple_counts.push(c);
        let ci = ck_i128_from_usize(c, "ci")?;
        sum_c = ck_add_i128(sum_c, ci, "sum_c")?;
        sum_c_sq = ck_add_i128(sum_c_sq, ck_mul_i128(ci, ci, "ci_sq")?, "sum_c_sq")?;

        // Advance odometer in base `d`
        for pos in (0..n).rev() {
            let digit = idxs
                .get_mut(pos)
                .ok_or(Refused::InvalidModel { reason: "odometer index out of bounds" })?;
            *digit = ck_add_usize(*digit, 1, "odometer_inc")?;
            if *digit < d {
                break;
            }
            *digit = 0;
        }
    }

    let mean_r = CheckedRat::from_i128(sum_c).div(pairs_q)?.div(total_q)?;
    let mean_sq_r = CheckedRat::from_i128(sum_c_sq)
        .div(pairs_q.mul(pairs_q)?)?
        .div(total_q)?;
    let var_r = mean_sq_r.sub(mean_r.mul(mean_r)?)?;

    // Second pass: count tail events `|R_hat - mean_r| >= eps`
    let mut tail_count: usize = 0;
    for &c in &tuple_counts {
        let r_hat = CheckedRat::from_usize(c)?.div(pairs_q)?;
        let diff = r_hat.sub(mean_r)?.abs()?;
        if eps.le_checked(diff)? {
            tail_count = ck_add_usize(tail_count, 1, "tail_count")?;
        }
    }
    let tail_frac = CheckedRat::from_usize(tail_count)?.div(total_q)?;
    let eps2 = eps.mul(eps)?;
    let chebyshev_bound = CheckedRat::one().min_checked(var_r.div(eps2)?)?;

    Ok(GridTupleMomentsReport {
        a,
        b,
        n,
        mode,
        total_tuples,
        mean_r,
        mean_sq_r,
        var_r,
        tail_count,
        tail_frac,
        chebyshev_bound,
    })
}

/// Event tuple comparability in `(t, x)` coordinates (`u = t - x, v = t + x`).
pub fn event_weak_comparable(e1: EventTx, e2: EventTx) -> Result<bool, Refused> {
    if e1 == e2 {
        return Ok(false);
    }
    let u1 = e1.u_coord()?;
    let v1 = e1.v_coord()?;
    let u2 = e2.u_coord()?;
    let v2 = e2.v_coord()?;
    let fwd = u1.le_checked(u2)? && v1.le_checked(v2)?;
    let rev = u2.le_checked(u1)? && v2.le_checked(v1)?;
    Ok(fwd || rev)
}

/// Ordering fraction `\hat{R}_N` on a finite slice of `(t, x)` events.
pub fn event_tuple_hat_r(events: &[EventTx]) -> Result<CheckedRat, Refused> {
    let n = events.len();
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "need at least 2 events" });
    }
    let mut c: usize = 0;
    for r in 0..n {
        let er = *events
            .get(r)
            .ok_or(Refused::InvalidModel { reason: "event r out of bounds" })?;
        for s in ck_add_usize(r, 1, "ev_r_plus_1")?..n {
            let es = *events
                .get(s)
                .ok_or(Refused::InvalidModel { reason: "event s out of bounds" })?;
            if event_weak_comparable(er, es)? {
                c = ck_add_usize(c, 1, "ev_rel_count")?;
            }
        }
    }
    let pairs = ck_mul_usize(n, ck_sub_usize(n, 1, "ev_nm1")?, "ev_nn1")? / 2;
    CheckedRat::from_usize(c)?.div(CheckedRat::from_usize(pairs)?)
}

/// Null-coordinate rank pair `(rank_u, rank_v)` on `(t, x)` events.
pub fn rank_pair_of_events(events: &[EventTx]) -> Result<(Vec<usize>, Vec<usize>), Refused> {
    let n = events.len();
    let mut ru = Vec::with_capacity(n);
    let mut rv = Vec::with_capacity(n);
    for i in 0..n {
        let ei = *events
            .get(i)
            .ok_or(Refused::InvalidModel { reason: "rank i out of bounds" })?;
        let ui = ei.u_coord()?;
        let vi = ei.v_coord()?;
        let mut cu: usize = 0;
        let mut cv: usize = 0;
        for j in 0..n {
            let ej = *events
                .get(j)
                .ok_or(Refused::InvalidModel { reason: "rank j out of bounds" })?;
            if ej.u_coord()?.lt_checked(ui)? {
                cu = ck_add_usize(cu, 1, "rank_u_cnt")?;
            }
            if ej.v_coord()?.lt_checked(vi)? {
                cv = ck_add_usize(cv, 1, "rank_v_cnt")?;
            }
        }
        ru.push(cu);
        rv.push(cv);
    }
    Ok((ru, rv))
}

/// Generate all `N!` permutations of `0..N` lexicographically.
pub fn generate_all_perms(n: usize) -> Result<Vec<Vec<usize>>, Refused> {
    if n > MAX_RANDOM_2D_N {
        return Err(Refused::DomainBound {
            param: "n",
            given: n,
            max: MAX_RANDOM_2D_N,
        });
    }
    fn backtrack(
        n: usize,
        used: &mut [bool],
        cur: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) -> Result<(), Refused> {
        if cur.len() == n {
            out.push(cur.clone());
            return Ok(());
        }
        for v in 0..n {
            let slot = *used
                .get(v)
                .ok_or(Refused::InvalidModel { reason: "perm used out of bounds" })?;
            if !slot {
                if let Some(u) = used.get_mut(v) {
                    *u = true;
                }
                cur.push(v);
                backtrack(n, used, cur, out)?;
                cur.pop();
                if let Some(u) = used.get_mut(v) {
                    *u = false;
                }
            }
        }
        Ok(())
    }
    let mut used = vec![false; n];
    let mut cur = Vec::with_capacity(n);
    let mut out = Vec::new();
    backtrack(n, &mut used, &mut cur, &mut out)?;
    Ok(out)
}

/// Compose permutations `(p o q)(i) = p[q[i]]`.
pub fn compose_perm(p: &[usize], q: &[usize]) -> Result<Vec<usize>, Refused> {
    if p.len() != q.len() {
        return Err(Refused::InvalidModel { reason: "perm length mismatch" });
    }
    let mut out = Vec::with_capacity(p.len());
    for &qi in q {
        let val = *p
            .get(qi)
            .ok_or(Refused::InvalidModel { reason: "perm index out of bounds" })?;
        out.push(val);
    }
    Ok(out)
}

/// Exact comparability count `C_N(sigma, tau)` for `(sigma, tau) in S_N x S_N`.
pub fn perm_rel_count(sigma: &[usize], tau: &[usize]) -> Result<usize, Refused> {
    let n = sigma.len();
    if n != tau.len() {
        return Err(Refused::InvalidModel { reason: "sigma/tau length mismatch" });
    }
    let mut c: usize = 0;
    for i in 0..n {
        let si = *sigma.get(i).ok_or(Refused::InvalidModel { reason: "si oob" })?;
        let ti = *tau.get(i).ok_or(Refused::InvalidModel { reason: "ti oob" })?;
        for j in ck_add_usize(i, 1, "perm_i_plus_1")?..n {
            let sj = *sigma.get(j).ok_or(Refused::InvalidModel { reason: "sj oob" })?;
            let tj = *tau.get(j).ok_or(Refused::InvalidModel { reason: "tj oob" })?;
            if (si < sj && ti < tj) || (sj < si && tj < ti) {
                c = ck_add_usize(c, 1, "perm_rel_c")?;
            }
        }
    }
    Ok(c)
}

/// Report from exhaustive `S_N x S_N` enumeration (`DER-15033`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Random2dOrderReport {
    pub n: usize,
    pub fact_n: usize,
    pub total_pairs: usize,
    pub mean_c: CheckedRat,
    pub mean_r: CheckedRat,
    pub var_c: CheckedRat,
    pub var_r: CheckedRat,
    pub expected_mean_c: CheckedRat,
    pub expected_var_c: CheckedRat,
    pub expected_var_r: CheckedRat,
    pub all_pairs_exact_half: bool,
    pub relabel_invariance_checked_perms: usize,
    pub relabel_invariance_holds: bool,
    pub histogram: BTreeMap<usize, usize>,
}

/// Exhaustively enumerate `S_N x S_N` (`2 <= N <= 5`) with equal weights `(N!)^(-2)`,
/// independently verifying `E[C_N] = N(N-1)/4`, `E[R_N] = 1/2`,
/// `Var(C_N) = N(N-1)(2N+5)/72`, `Var(R_N) = (2N+5)/(18 N(N-1))`,
/// exact half comparability on every unordered pair `{i, j}`, and point-relabelling invariance.
pub fn enumerate_random_2d_order(n: usize) -> Result<Random2dOrderReport, Refused> {
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "N must be >= 2" });
    }
    if n > MAX_RANDOM_2D_N {
        return Err(Refused::DomainBound {
            param: "n",
            given: n,
            max: MAX_RANDOM_2D_N,
        });
    }
    let perms = generate_all_perms(n)?;
    let fact_n = perms.len();
    let total_pairs = ck_mul_usize(fact_n, fact_n, "sn_total_pairs")?;
    let total_q = CheckedRat::from_usize(total_pairs)?;

    let mut pair_list: Vec<(usize, usize)> = Vec::new();
    for i in 0..n {
        for j in ck_add_usize(i, 1, "pl_i1")?..n {
            pair_list.push((i, j));
        }
    }
    let mut pair_hits: Vec<usize> = vec![0; pair_list.len()];
    let mut histogram: BTreeMap<usize, usize> = BTreeMap::new();
    let mut sum_c: i128 = 0;
    let mut sum_c_sq: i128 = 0;

    for sigma in &perms {
        for tau in &perms {
            let mut c: usize = 0;
            for (pidx, &(i, j)) in pair_list.iter().enumerate() {
                let si = *sigma.get(i).ok_or(Refused::InvalidModel { reason: "s i" })?;
                let sj = *sigma.get(j).ok_or(Refused::InvalidModel { reason: "s j" })?;
                let ti = *tau.get(i).ok_or(Refused::InvalidModel { reason: "t i" })?;
                let tj = *tau.get(j).ok_or(Refused::InvalidModel { reason: "t j" })?;
                if (si < sj && ti < tj) || (sj < si && tj < ti) {
                    c = ck_add_usize(c, 1, "sn_c")?;
                    let slot = pair_hits
                        .get_mut(pidx)
                        .ok_or(Refused::InvalidModel { reason: "pair_hits oob" })?;
                    *slot = ck_add_usize(*slot, 1, "pair_hit_inc")?;
                }
            }
            let entry = histogram.entry(c).or_insert(0);
            *entry = ck_add_usize(*entry, 1, "hist_inc")?;
            let ci = ck_i128_from_usize(c, "sn_ci")?;
            sum_c = ck_add_i128(sum_c, ci, "sn_sum_c")?;
            sum_c_sq = ck_add_i128(sum_c_sq, ck_mul_i128(ci, ci, "sn_ci_sq")?, "sn_sum_c_sq")?;
        }
    }

    let all_pairs_exact_half = pair_hits
        .iter()
        .all(|&h| ck_mul_usize(2, h, "half_chk").ok() == Some(total_pairs));

    let nn1 = ck_mul_usize(n, ck_sub_usize(n, 1, "sn_nm1")?, "sn_nn1")?;
    let pairs_q = CheckedRat::from_usize(nn1 / 2)?;
    let mean_c = CheckedRat::from_i128(sum_c).div(total_q)?;
    let mean_sq_c = CheckedRat::from_i128(sum_c_sq).div(total_q)?;
    let var_c = mean_sq_c.sub(mean_c.mul(mean_c)?)?;
    let mean_r = mean_c.div(pairs_q)?;
    let var_r = var_c.div(pairs_q.mul(pairs_q)?)?;

    let ni = ck_i128_from_usize(n, "exp_n")?;
    let nn1_i = ck_i128_from_usize(nn1, "exp_nn1")?;
    let two_n_plus_5 = ck_add_i128(ck_mul_i128(2, ni, "two_n")?, 5, "two_n_plus_5")?;
    let expected_mean_c = CheckedRat::new(nn1_i, 4)?;
    let expected_var_c = CheckedRat::new(ck_mul_i128(nn1_i, two_n_plus_5, "exp_var_c_num")?, 72)?;
    let expected_var_r = CheckedRat::new(two_n_plus_5, ck_mul_i128(18, nn1_i, "exp_var_r_den")?)?;

    // Verify point-relabelling invariance across all `pi` for `N <= 4`, and cyclic/swap generators for `N = 5`
    let mut relabel_invariance_holds = true;
    let pi_candidates: Vec<&Vec<usize>> = if n <= 4 {
        perms.iter().collect()
    } else {
        // Test 6 distinct permutations of S_5 (identity, swap(0,1), swap(2,4), 5-cycle, reversal, 3-cycle)
        let mut chosen = Vec::new();
        for idx in [0usize, 1, 5, 24, 60, 119] {
            if let Some(p) = perms.get(idx) {
                chosen.push(p);
            }
        }
        chosen
    };
    let relabel_invariance_checked_perms = pi_candidates.len();
    for pi in pi_candidates {
        let mut relab_hist: BTreeMap<usize, usize> = BTreeMap::new();
        for sigma in &perms {
            let s_pi = compose_perm(sigma, pi)?;
            for tau in &perms {
                let t_pi = compose_perm(tau, pi)?;
                let c_orig = perm_rel_count(sigma, tau)?;
                let c_rel = perm_rel_count(&s_pi, &t_pi)?;
                if c_orig != c_rel {
                    relabel_invariance_holds = false;
                }
                let entry = relab_hist.entry(c_rel).or_insert(0);
                *entry = ck_add_usize(*entry, 1, "relab_hist_inc")?;
            }
        }
        if relab_hist != histogram {
            relabel_invariance_holds = false;
        }
    }

    Ok(Random2dOrderReport {
        n,
        fact_n,
        total_pairs,
        mean_c,
        mean_r,
        var_c,
        var_r,
        expected_mean_c,
        expected_var_c,
        expected_var_r,
        all_pairs_exact_half,
        relabel_invariance_checked_perms,
        relabel_invariance_holds,
        histogram,
    })
}

/// Separate semantic counterexample when `doppler != 1` is omitted (`DER-15030` M01 control):
/// at `a = 1, b = 0` (`Normalized`), `S = [(1, 0)]` is forward-closed while `(1, 0) != (0, 0)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdentityBoostCounterexampleReport {
    pub is_normalized: bool,
    pub doppler_val: CheckedRat,
    pub point_nonzero: bool,
    pub forward_closed: bool,
}

pub fn audit_identity_boost_nonzero_closed_counterexample(
) -> Result<IdentityBoostCounterexampleReport, Refused> {
    let a = CheckedRat::one();
    let b = CheckedRat::zero();
    let is_normalized = is_normalized_boost(a, b)?;
    let doppler_val = doppler(a, b)?;
    let pt = EventTx::new(CheckedRat::one(), CheckedRat::zero());
    let point_nonzero = pt != EventTx::origin();
    let stepped = boost_event(a, b, pt)?;
    let forward_closed = stepped == pt;
    Ok(IdentityBoostCounterexampleReport {
        is_normalized,
        doppler_val,
        point_nonzero,
        forward_closed,
    })
}

fn ck_binom_usize(n: usize, k: usize, op: &'static str) -> Result<usize, Refused> {
    if k > n {
        return Ok(0);
    }
    let k_eff = k.min(n - k);
    let mut num: usize = 1;
    let mut den: usize = 1;
    for i in 0..k_eff {
        num = ck_mul_usize(num, ck_sub_usize(n, i, op)?, op)?;
        den = ck_mul_usize(den, ck_add_usize(i, 1, op)?, op)?;
    }
    Ok(num / den)
}

fn ck_falling_fact_usize(n: usize, k: usize, op: &'static str) -> Result<usize, Refused> {
    if k > n {
        return Ok(0);
    }
    let mut acc: usize = 1;
    for i in 0..k {
        acc = ck_mul_usize(acc, ck_sub_usize(n, i, op)?, op)?;
    }
    Ok(acc)
}

/// Finite bridge check between `DER-15032` grid tuples and `DER-15033` random 2D orders on
/// `(Fin A x Fin B)^N` restricted to tuples with no repeated first or second coordinate (`A, B >= N`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoTieGridToRankFibresReport {
    pub a: usize,
    pub b: usize,
    pub n: usize,
    pub total_tuples: usize,
    pub no_tie_tuples: usize,
    pub expected_fibre_size: usize,
    pub num_rank_pairs: usize,
    pub all_fibres_exact_size: bool,
    pub rel_count_matches_on_all_no_tie: bool,
    pub retained_fraction: CheckedRat,
    pub discarded_fraction: CheckedRat,
    pub union_discard_bound: CheckedRat,
    pub discard_bound_holds: bool,
    pub no_tie_mean_r: CheckedRat,
    pub no_tie_var_r: CheckedRat,
}

pub fn audit_no_tie_grid_to_rank_fibres(
    a: usize,
    b: usize,
    n: usize,
) -> Result<NoTieGridToRankFibresReport, Refused> {
    if n < 2 {
        return Err(Refused::InvalidModel { reason: "N must be >= 2" });
    }
    if n > MAX_RANDOM_2D_N {
        return Err(Refused::DomainBound {
            param: "n",
            given: n,
            max: MAX_RANDOM_2D_N,
        });
    }
    if a < n || b < n {
        return Err(Refused::InvalidModel { reason: "require A >= N and B >= N for no-tie tuples" });
    }
    let d = ck_mul_usize(a, b, "notie_d")?;
    let total_tuples = ck_pow_usize(d, n, "notie_total_tuples")?;
    if total_tuples > MAX_GRID_TUPLES {
        return Err(Refused::DomainBound {
            param: "total_tuples",
            given: total_tuples,
            max: MAX_GRID_TUPLES,
        });
    }

    let binom_a = ck_binom_usize(a, n, "binom_a_n")?;
    let binom_b = ck_binom_usize(b, n, "binom_b_n")?;
    let expected_fibre_size = ck_mul_usize(binom_a, binom_b, "fibre_binom_prod")?;
    let ff_a = ck_falling_fact_usize(a, n, "ff_a_n")?;
    let ff_b = ck_falling_fact_usize(b, n, "ff_b_n")?;
    let expected_no_tie = ck_mul_usize(ff_a, ff_b, "notie_expected")?;

    let mut sites: Vec<(usize, usize)> = Vec::with_capacity(d);
    for u in 0..a {
        for v in 0..b {
            sites.push((u, v));
        }
    }

    let perms = generate_all_perms(n)?;
    let num_rank_pairs = ck_mul_usize(perms.len(), perms.len(), "num_rank_pairs")?;
    let mut fibre_counts: BTreeMap<(Vec<usize>, Vec<usize>), usize> = BTreeMap::new();
    let mut no_tie_tuples: usize = 0;
    let mut rel_count_matches_on_all_no_tie = true;
    let mut sum_c: i128 = 0;
    let mut sum_c_sq: i128 = 0;
    let mut idxs: Vec<usize> = vec![0; n];

    for _ in 0..total_tuples {
        let mut tuple_pts: Vec<(usize, usize)> = Vec::with_capacity(n);
        let mut has_tie = false;
        for r in 0..n {
            let sidx = *idxs
                .get(r)
                .ok_or(Refused::InvalidModel { reason: "notie index oob" })?;
            let pt = *sites
                .get(sidx)
                .ok_or(Refused::InvalidModel { reason: "notie site oob" })?;
            for &(pu, pv) in &tuple_pts {
                if pu == pt.0 || pv == pt.1 {
                    has_tie = true;
                    break;
                }
            }
            if has_tie {
                break;
            }
            tuple_pts.push(pt);
        }

        if !has_tie {
            no_tie_tuples = ck_add_usize(no_tie_tuples, 1, "notie_count")?;
            let mut sigma = Vec::with_capacity(n);
            let mut tau = Vec::with_capacity(n);
            for i in 0..n {
                let pi = *tuple_pts.get(i).ok_or(Refused::InvalidModel { reason: "pt i oob" })?;
                let mut rk_u: usize = 0;
                let mut rk_v: usize = 0;
                for j in 0..n {
                    let pj = *tuple_pts.get(j).ok_or(Refused::InvalidModel { reason: "pt j oob" })?;
                    if pj.0 < pi.0 {
                        rk_u = ck_add_usize(rk_u, 1, "rk_u")?;
                    }
                    if pj.1 < pi.1 {
                        rk_v = ck_add_usize(rk_v, 1, "rk_v")?;
                    }
                }
                sigma.push(rk_u);
                tau.push(rk_v);
            }

            let mut c_site: usize = 0;
            for i in 0..n {
                let pi = *tuple_pts.get(i).ok_or(Refused::InvalidModel { reason: "c i oob" })?;
                for j in ck_add_usize(i, 1, "notie_j")?..n {
                    let pj = *tuple_pts.get(j).ok_or(Refused::InvalidModel { reason: "c j oob" })?;
                    if site_comparable(pi, pj, ComparabilityMode::DistinctWeak) {
                        c_site = ck_add_usize(c_site, 1, "c_site")?;
                    }
                }
            }
            let c_perm = perm_rel_count(&sigma, &tau)?;
            if c_site != c_perm {
                rel_count_matches_on_all_no_tie = false;
            }
            let entry = fibre_counts.entry((sigma, tau)).or_insert(0);
            *entry = ck_add_usize(*entry, 1, "fibre_inc")?;

            let ci = ck_i128_from_usize(c_site, "notie_ci")?;
            sum_c = ck_add_i128(sum_c, ci, "notie_sum_c")?;
            sum_c_sq = ck_add_i128(sum_c_sq, ck_mul_i128(ci, ci, "notie_ci_sq")?, "notie_sum_c_sq")?;
        }

        for pos in (0..n).rev() {
            let digit = idxs
                .get_mut(pos)
                .ok_or(Refused::InvalidModel { reason: "notie odometer oob" })?;
            *digit = ck_add_usize(*digit, 1, "notie_odometer_inc")?;
            if *digit < d {
                break;
            }
            *digit = 0;
        }
    }

    let all_fibres_exact_size = no_tie_tuples == expected_no_tie
        && fibre_counts.len() == num_rank_pairs
        && fibre_counts.values().all(|&cnt| cnt == expected_fibre_size);

    let total_q = CheckedRat::from_usize(total_tuples)?;
    let no_tie_q = CheckedRat::from_usize(no_tie_tuples)?;
    let retained_fraction = no_tie_q.div(total_q)?;
    let discarded_fraction = CheckedRat::one().sub(retained_fraction)?;

    let pairs_n = ck_mul_usize(n, ck_sub_usize(n, 1, "notie_nm1")?, "notie_nn1")? / 2;
    let inv_a_plus_inv_b = CheckedRat::one()
        .div(CheckedRat::from_usize(a)?)?
        .add(CheckedRat::one().div(CheckedRat::from_usize(b)?)?)?;
    let raw_union = CheckedRat::from_usize(pairs_n)?.mul(inv_a_plus_inv_b)?;
    let union_discard_bound = CheckedRat::one().min_checked(raw_union)?;
    let discard_bound_holds = discarded_fraction.le_checked(union_discard_bound)?;

    let pairs_q = CheckedRat::from_usize(pairs_n)?;
    let no_tie_mean_r = CheckedRat::from_i128(sum_c).div(pairs_q)?.div(no_tie_q)?;
    let no_tie_mean_sq_r = CheckedRat::from_i128(sum_c_sq)
        .div(pairs_q.mul(pairs_q)?)?
        .div(no_tie_q)?;
    let no_tie_var_r = no_tie_mean_sq_r.sub(no_tie_mean_r.mul(no_tie_mean_r)?)?;

    Ok(NoTieGridToRankFibresReport {
        a,
        b,
        n,
        total_tuples,
        no_tie_tuples,
        expected_fibre_size,
        num_rank_pairs,
        all_fibres_exact_size,
        rel_count_matches_on_all_no_tie,
        retained_fraction,
        discarded_fraction,
        union_discard_bound,
        discard_bound_holds,
        no_tie_mean_r,
        no_tie_var_r,
    })
}
