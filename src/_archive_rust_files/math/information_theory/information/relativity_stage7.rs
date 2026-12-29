//! DER-14700, DER-14701, DER-14702, and DER-14703. Stage 7 finite checks for
//! rational 1+1 cone-keeping linear maps and interval calibration price (`DER-14700`,
//! retiring `OWE-10600` via `NEEDED`), nonabelian frame-graph holonomy vs abelian
//! cohomological shadows (`DER-14701`, retiring `OWE-10707` via `NEEDED`), scalar vs
//! two-component spinor walk step-graph cohomology (`DER-14702`, retiring `OWE-10601`
//! via `NEEDED`), and dyadic dual thread selection and discrete-topology character
//! prices (`DER-14703`, retiring both `OWE-47` terms on `R5` via `NEEDED`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.ConeIntervalCalibration`
//!   (`fm/lean/Math/WitnessedDifference/ConeIntervalCalibration.lean`)
//! - `WitnessedDifference.NonabelianCurvatureShadow`
//!   (`fm/lean/Math/WitnessedDifference/NonabelianCurvatureShadow.lean`)
//! - `WitnessedDifference.ScalarWalkStepCohomology`
//!   (`fm/lean/Math/WitnessedDifference/ScalarWalkStepCohomology.lean`)
//! - `WitnessedDifference.DyadicThreadTopologyPrices`
//!   (`fm/lean/DyadicThreadTopologyPrices.lean`)
//!
//! Legacy source: none. Integers only; zero floats; 100% checked arithmetic,
//! bounds-checked slice indexing, and `try_from` conversions returning [`Refused`].

use std::cmp::Ordering;
use std::collections::BTreeSet;

use crate::spine::information::cohomology_stage5::{
    self, analyze_graph_cohomology, eval_h1_chord_class, eval_walk_tally, solve_exact_potential,
    DirectedGraph, GraphCohomologyAnalysis, GraphLink, WalkStep,
};
use crate::spine::information::quantum_stage6;
pub use crate::spine::information::quantum_stage6::CheckedGaussInt;

/// Maximum entry magnitude accepted by [`run_cone_matrix_6561_census`].
pub const MAX_CONE_MATRIX_BOUND: i64 = 6;
/// Maximum rational numerator magnitude accepted by Stage 7 cone grid checks.
pub const MAX_RAT_NUM_BOUND: i64 = 12;
/// Maximum rational denominator accepted by Stage 7 cone grid checks.
pub const MAX_RAT_DEN_BOUND: i64 = 8;
/// Maximum quadratic coefficient magnitude accepted by [`run_quad11_calibration_census`].
pub const MAX_QUAD11_COEFF_BOUND: i64 = 12;
/// Maximum permutation degree accepted by [`FinitePerm`].
pub const MAX_PERM_DEGREE: usize = 7;
/// Maximum spatial modulus `p` accepted by Stage 7 walk step-graph builders.
pub const MAX_WALK_MODULUS: usize = 12;
/// Maximum horizon `T` accepted by Stage 7 walk step-graph builders.
pub const MAX_WALK_STEPS: usize = 6;
/// Maximum dyadic tower level accepted by [`DyadicThreadPrefix`].
pub const MAX_DYADIC_LEVEL: usize = 20;
/// Maximum character modulus accepted by [`run_mod_char_census`].
pub const MAX_CHAR_MODULUS: usize = 64;
/// Maximum 2-adic exponent scanned in [`run_mod_char_census`].
pub const MAX_CHAR_DYADIC_EXP: u32 = 20;

/// Typed refusal returned whenever an integer operation overflows, a conversion
/// leaves its target width, a bounded model exceeds its declared cap, a model
/// violates structural invariants, or a non-exact cochain refuses potential
/// integration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
    NonExactCochain {
        chord_index: usize,
        chord_link: usize,
        cycle_tally: i128,
    },
    RankMismatch {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
}

impl From<cohomology_stage5::Refused> for Refused {
    fn from(err: cohomology_stage5::Refused) -> Self {
        match err {
            cohomology_stage5::Refused::Overflow { op } => Refused::Overflow { op },
            cohomology_stage5::Refused::DomainBound { param, given, max } => {
                Refused::DomainBound { param, given, max }
            }
            cohomology_stage5::Refused::InvalidModel { reason } => Refused::InvalidModel { reason },
            cohomology_stage5::Refused::NonExactCochain {
                chord_index,
                chord_link,
                cycle_tally,
            } => Refused::NonExactCochain {
                chord_index,
                chord_link,
                cycle_tally,
            },
            cohomology_stage5::Refused::RankMismatch {
                what,
                expected,
                actual,
            } => Refused::RankMismatch {
                what,
                expected,
                actual,
            },
        }
    }
}

impl From<quantum_stage6::Refused> for Refused {
    fn from(err: quantum_stage6::Refused) -> Self {
        match err {
            quantum_stage6::Refused::Overflow { op } => Refused::Overflow { op },
            quantum_stage6::Refused::DomainBound { param, given, max } => {
                Refused::DomainBound { param, given, max }
            }
            quantum_stage6::Refused::InvalidModel { reason } => Refused::InvalidModel { reason },
            quantum_stage6::Refused::NonExactCochain {
                chord_index,
                chord_link,
                cycle_tally,
            } => Refused::NonExactCochain {
                chord_index,
                chord_link,
                cycle_tally,
            },
            quantum_stage6::Refused::RankMismatch {
                what,
                expected,
                actual,
            } => Refused::RankMismatch {
                what,
                expected,
                actual,
            },
        }
    }
}

/// Checked `usize` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` left shift with explicit refusal tag, refusing both shift-width
/// overflow and nonzero high-bit truncation.
#[inline(always)]
pub fn ck_shl_usize(val: usize, shift: u32, op: &'static str) -> Result<usize, Refused> {
    let out = val.checked_shl(shift).ok_or(Refused::Overflow { op })?;
    if out.checked_shr(shift) != Some(val) {
        return Err(Refused::Overflow { op });
    }
    Ok(out)
}

/// Checked `usize` right shift with explicit refusal tag.
#[inline(always)]
pub fn ck_shr_usize(val: usize, shift: u32, op: &'static str) -> Result<usize, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> u8` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u8_from_usize(val: usize, op: &'static str) -> Result<u8, Refused> {
    u8::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u8 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_u8(val: u8, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> i64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i64_from_usize(val: usize, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_i64(val: i64, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> u64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u64_from_usize(val: usize, op: &'static str) -> Result<u64, Refused> {
    u64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u64 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_u64(val: u64, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64 -> u64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u64_from_i64(val: i64, op: &'static str) -> Result<u64, Refused> {
    u64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u64 -> i64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i64_from_u64(val: u64, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> i128` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i128_from_usize(val: usize, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64 -> i128` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i128_from_i64(val: i64, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u64 -> i128` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i128_from_u64(val: u64, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i128 -> i64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i64_from_i128(val: i128, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i128 -> u64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u64_from_i128(val: i128, op: &'static str) -> Result<u64, Refused> {
    u64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i128 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_i128(val: i128, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` Euclidean remainder in `0..modulus` for `modulus > 0`.
#[inline(always)]
pub fn ck_rem_euclid_i64(a: i64, modulus: i64, op: &'static str) -> Result<i64, Refused> {
    if modulus <= 0 {
        return Err(Refused::Overflow { op });
    }
    a.checked_rem_euclid(modulus).ok_or(Refused::Overflow { op })
}

/// Checked `i64` negation with explicit refusal tag.
#[inline(always)]
pub fn ck_neg_i64(a: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `i64` absolute value with explicit refusal tag.
#[inline(always)]
pub fn ck_abs_i64(a: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_abs().ok_or(Refused::Overflow { op })
}

/// Checked Euclidean greatest common divisor on `i64` (`>= 0`).
pub fn ck_gcd_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    let mut x = ck_abs_i64(a, op)?;
    let mut y = ck_abs_i64(b, op)?;
    while y != 0 {
        let r = ck_rem_i64(x, y, op)?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// Checked `u64` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_u64(a: u64, b: u64, op: &'static str) -> Result<u64, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `u64` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_u64(a: u64, b: u64, op: &'static str) -> Result<u64, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `u64` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul_u64(a: u64, b: u64, op: &'static str) -> Result<u64, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `u64` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem_u64(a: u64, b: u64, op: &'static str) -> Result<u64, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `2^exp` on `u64` via `checked_shl`.
#[inline(always)]
pub fn ck_pow2_u64(exp: u32, op: &'static str) -> Result<u64, Refused> {
    1u64.checked_shl(exp).ok_or(Refused::Overflow { op })
}

/// Checked `i128` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` Euclidean remainder in `0..modulus` for `modulus > 0`.
#[inline(always)]
pub fn ck_rem_euclid_i128(a: i128, modulus: i128, op: &'static str) -> Result<i128, Refused> {
    if modulus <= 0 {
        return Err(Refused::Overflow { op });
    }
    a.checked_rem_euclid(modulus).ok_or(Refused::Overflow { op })
}

/// Checked `i128` negation with explicit refusal tag.
#[inline(always)]
pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `i128` absolute value with explicit refusal tag.
#[inline(always)]
pub fn ck_abs_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_abs().ok_or(Refused::Overflow { op })
}

/// Checked Euclidean greatest common divisor on `i128` (`>= 0`).
pub fn ck_gcd_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    let mut x = ck_abs_i128(a, op)?;
    let mut y = ck_abs_i128(b, op)?;
    while y != 0 {
        let r = ck_rem_i128(x, y, op)?;
        x = y;
        y = r;
    }
    Ok(x)
}

/// Build the inclusive integer range `[-bound, bound]` using checked arithmetic.
pub fn checked_sym_range_i64(bound: i64, param: &'static str, max: i64) -> Result<Vec<i64>, Refused> {
    if bound < 0 {
        return Err(Refused::InvalidModel {
            reason: "symmetric grid bound must be nonnegative",
        });
    }
    let given_u = ck_usize_from_i64(bound, "sym_range bound")?;
    let max_u = ck_usize_from_i64(max, "sym_range max")?;
    if bound > max {
        return Err(Refused::DomainBound {
            param,
            given: given_u,
            max: max_u,
        });
    }
    let two_b = ck_mul_i64(2, bound, "sym_range 2*bound")?;
    let len_i64 = ck_add_i64(two_b, 1, "sym_range len")?;
    let len = ck_usize_from_i64(len_i64, "sym_range usize len")?;
    let mut cur = ck_neg_i64(bound, "sym_range neg bound")?;
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(cur);
        cur = ck_add_i64(cur, 1, "sym_range step")?;
    }
    Ok(out)
}

#[inline(always)]
fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn slice_copy<T: Copy>(xs: &[T], idx: usize, reason: &'static str) -> Result<T, Refused> {
    xs.get(idx).copied().ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn set_slot<T>(xs: &mut [T], idx: usize, val: T, reason: &'static str) -> Result<(), Refused> {
    let slot = xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })?;
    let _ = std::mem::replace(slot, val);
    Ok(())
}

// ============================================================================
// 1. DER-14700: 1+1 Rational Cone-Keeping Maps & Interval Calibration Census
// ============================================================================

/// Reduced exact rational `num / den` with `den > 0` and `gcd(|num|, den) == 1`.
/// Does not derive lexicographic `Ord`; order comparisons go through [`Self::cmp_checked`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CheckedRat {
    num: i128,
    den: i128,
}

impl CheckedRat {
    /// Construct a reduced rational `num / den`, refusing `den == 0` or overflow.
    pub fn new(num: i128, den: i128) -> Result<Self, Refused> {
        if den == 0 {
            return Err(Refused::InvalidModel {
                reason: "rational denominator must be nonzero",
            });
        }
        let (norm_num, norm_den) = if den < 0 {
            (
                ck_neg_i128(num, "CheckedRat::new neg num")?,
                ck_neg_i128(den, "CheckedRat::new neg den")?,
            )
        } else {
            (num, den)
        };
        if norm_num == 0 {
            return Ok(Self { num: 0, den: 1 });
        }
        let g = ck_gcd_i128(norm_num, norm_den, "CheckedRat::new gcd")?;
        Ok(Self {
            num: ck_div_i128(norm_num, g, "CheckedRat::new red num")?,
            den: ck_div_i128(norm_den, g, "CheckedRat::new red den")?,
        })
    }

    /// Embed an `i64` integer as `n / 1`.
    pub fn from_i64(n: i64) -> Result<Self, Refused> {
        Ok(Self {
            num: ck_i128_from_i64(n, "CheckedRat::from_i64")?,
            den: 1,
        })
    }

    /// Exact zero `0 / 1`.
    #[inline(always)]
    pub const fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    /// Exact unit `1 / 1`.
    #[inline(always)]
    pub const fn one() -> Self {
        Self { num: 1, den: 1 }
    }

    /// Numerator in lowest terms.
    #[inline(always)]
    pub const fn num(self) -> i128 {
        self.num
    }

    /// Positive denominator in lowest terms.
    #[inline(always)]
    pub const fn den(self) -> i128 {
        self.den
    }

    /// Checked rational addition.
    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        let lhs_scaled = ck_mul_i128(self.num, rhs.den, "CheckedRat::add lhs")?;
        let rhs_scaled = ck_mul_i128(rhs.num, self.den, "CheckedRat::add rhs")?;
        let num = ck_add_i128(lhs_scaled, rhs_scaled, "CheckedRat::add sum")?;
        let den = ck_mul_i128(self.den, rhs.den, "CheckedRat::add den")?;
        Self::new(num, den)
    }

    /// Checked rational subtraction.
    pub fn sub(self, rhs: Self) -> Result<Self, Refused> {
        let lhs_scaled = ck_mul_i128(self.num, rhs.den, "CheckedRat::sub lhs")?;
        let rhs_scaled = ck_mul_i128(rhs.num, self.den, "CheckedRat::sub rhs")?;
        let num = ck_sub_i128(lhs_scaled, rhs_scaled, "CheckedRat::sub diff")?;
        let den = ck_mul_i128(self.den, rhs.den, "CheckedRat::sub den")?;
        Self::new(num, den)
    }

    /// Checked rational multiplication.
    pub fn mul(self, rhs: Self) -> Result<Self, Refused> {
        let num = ck_mul_i128(self.num, rhs.num, "CheckedRat::mul num")?;
        let den = ck_mul_i128(self.den, rhs.den, "CheckedRat::mul den")?;
        Self::new(num, den)
    }

    /// Checked rational division, refusing division by zero.
    pub fn div(self, rhs: Self) -> Result<Self, Refused> {
        if rhs.num == 0 {
            return Err(Refused::InvalidModel {
                reason: "division by zero rational",
            });
        }
        let num = ck_mul_i128(self.num, rhs.den, "CheckedRat::div num")?;
        let den = ck_mul_i128(self.den, rhs.num, "CheckedRat::div den")?;
        Self::new(num, den)
    }

    /// Checked rational negation.
    pub fn neg(self) -> Result<Self, Refused> {
        Ok(Self {
            num: ck_neg_i128(self.num, "CheckedRat::neg")?,
            den: self.den,
        })
    }

    /// Checked nonnegative integer power `self^exp`.
    pub fn pow_u32(self, exp: u32) -> Result<Self, Refused> {
        let mut acc = Self::one();
        let mut rem = exp;
        while rem > 0 {
            acc = acc.mul(self)?;
            rem = rem.checked_sub(1).ok_or(Refused::Overflow {
                op: "CheckedRat::pow_u32 rem",
            })?;
        }
        Ok(acc)
    }

    /// Checked order comparison `self ? rhs`.
    pub fn cmp_checked(self, rhs: Self) -> Result<Ordering, Refused> {
        let lhs_cross = ck_mul_i128(self.num, rhs.den, "CheckedRat::cmp lhs")?;
        let rhs_cross = ck_mul_i128(rhs.num, self.den, "CheckedRat::cmp rhs")?;
        Ok(lhs_cross.cmp(&rhs_cross))
    }

    /// Checked `self <= rhs`.
    pub fn le_checked(self, rhs: Self) -> Result<bool, Refused> {
        Ok(self.cmp_checked(rhs)? != Ordering::Greater)
    }

    /// Checked `self < rhs`.
    pub fn lt_checked(self, rhs: Self) -> Result<bool, Refused> {
        Ok(self.cmp_checked(rhs)? == Ordering::Less)
    }

    /// True iff `self == 0`.
    #[inline(always)]
    pub const fn is_zero(self) -> bool {
        self.num == 0
    }

    /// True iff `self >= 0`.
    #[inline(always)]
    pub const fn is_nonneg(self) -> bool {
        self.num >= 0
    }

    /// True iff `self > 0`.
    #[inline(always)]
    pub const fn is_pos(self) -> bool {
        self.num > 0
    }
}

/// Evaluate `squaredInterval(t, x) = t^2 - x^2` over [`CheckedRat`].
pub fn squared_interval_rat(t: CheckedRat, x: CheckedRat) -> Result<CheckedRat, Refused> {
    let t2 = t.mul(t)?;
    let x2 = x.mul(x)?;
    t2.sub(x2)
}

/// True iff `squaredInterval(t, x) == 0` (`x^2 == t^2`).
pub fn is_null_cone_rat(t: CheckedRat, x: CheckedRat) -> Result<bool, Refused> {
    Ok(squared_interval_rat(t, x)?.is_zero())
}

/// True iff `(t, x)` lies in `FutureCausal` (`0 <= t` and `x^2 <= t^2`).
pub fn is_future_causal_rat(t: CheckedRat, x: CheckedRat) -> Result<bool, Refused> {
    if !t.is_nonneg() {
        return Ok(false);
    }
    let t2 = t.mul(t)?;
    let x2 = x.mul(x)?;
    x2.le_checked(t2)
}

/// Evaluate `quarticConeReadout(t, x) = t^4 - x^4` over [`CheckedRat`].
pub fn quartic_cone_readout_rat(t: CheckedRat, x: CheckedRat) -> Result<CheckedRat, Refused> {
    let t4 = t.pow_u32(4)?;
    let x4 = x.pow_u32(4)?;
    t4.sub(x4)
}

/// Apply positive/arbitrary dilation `dilate(scale, t, x) = (scale * t, scale * x)`.
pub fn dilate_rat(
    scale: CheckedRat,
    t: CheckedRat,
    x: CheckedRat,
) -> Result<(CheckedRat, CheckedRat), Refused> {
    Ok((scale.mul(t)?, scale.mul(x)?))
}

/// Apply 1+1 linear boost `boost(a, b, t, x) = (a*t + b*x, b*t + a*x)`.
pub fn boost_rat(
    a: CheckedRat,
    b: CheckedRat,
    t: CheckedRat,
    x: CheckedRat,
) -> Result<(CheckedRat, CheckedRat), Refused> {
    let nt = a.mul(t)?.add(b.mul(x)?)?;
    let nx = b.mul(t)?.add(a.mul(x)?)?;
    Ok((nt, nx))
}

/// True iff `a^2 - b^2 == 1` (`Normalized a b`).
pub fn is_normalized_boost_rat(a: CheckedRat, b: CheckedRat) -> Result<bool, Refused> {
    Ok(squared_interval_rat(a, b)? == CheckedRat::one())
}

/// Integer `2 x 2` linear map `[[a, b], [c, d]]` acting on `(t, x)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntMat2 {
    pub a: i64,
    pub b: i64,
    pub c: i64,
    pub d: i64,
}

impl IntMat2 {
    /// Apply `[[a, b], [c, d]]` to rational displacement `(t, x)`.
    pub fn apply_rat(
        self,
        t: CheckedRat,
        x: CheckedRat,
    ) -> Result<(CheckedRat, CheckedRat), Refused> {
        let ra = CheckedRat::from_i64(self.a)?;
        let rb = CheckedRat::from_i64(self.b)?;
        let rc = CheckedRat::from_i64(self.c)?;
        let rd = CheckedRat::from_i64(self.d)?;
        let nt = ra.mul(t)?.add(rb.mul(x)?)?;
        let nx = rc.mul(t)?.add(rd.mul(x)?)?;
        Ok((nt, nx))
    }

    /// Checked determinant `a * d - b * c`.
    pub fn det(self) -> Result<i128, Refused> {
        let ad = ck_mul_i128(
            ck_i128_from_i64(self.a, "IntMat2::det a")?,
            ck_i128_from_i64(self.d, "IntMat2::det d")?,
            "IntMat2::det a*d",
        )?;
        let bc = ck_mul_i128(
            ck_i128_from_i64(self.b, "IntMat2::det b")?,
            ck_i128_from_i64(self.c, "IntMat2::det c")?,
            "IntMat2::det b*c",
        )?;
        ck_sub_i128(ad, bc, "IntMat2::det diff")
    }

    /// Checked `(a^2 - b^2)` conformal interval scale factor on two-branch matrices.
    pub fn interval_scale(self) -> Result<i128, Refused> {
        let a128 = ck_i128_from_i64(self.a, "IntMat2::scale a")?;
        let b128 = ck_i128_from_i64(self.b, "IntMat2::scale b")?;
        let a2 = ck_mul_i128(a128, a128, "IntMat2::scale a^2")?;
        let b2 = ck_mul_i128(b128, b128, "IntMat2::scale b^2")?;
        ck_sub_i128(a2, b2, "IntMat2::scale a^2-b^2")
    }

    /// True iff `(d == a && c == b) || (d == -a && c == -b)`.
    pub fn is_two_branch_form(self) -> Result<bool, Refused> {
        let neg_a = ck_neg_i64(self.a, "IntMat2::two_branch neg a")?;
        let neg_b = ck_neg_i64(self.b, "IntMat2::two_branch neg b")?;
        Ok((self.d == self.a && self.c == self.b) || (self.d == neg_a && self.c == neg_b))
    }

    /// True iff `M` maps `(1, 1)` and `(1, -1)` into `NullCone` (four-branch linear condition,
    /// including singular rank-1 null-ray collapses `c == +-a && d == +-b`).
    pub fn is_four_branch_forward_null(self) -> Result<bool, Refused> {
        if self.is_two_branch_form()? {
            return Ok(true);
        }
        let neg_a = ck_neg_i64(self.a, "IntMat2::four_branch neg a")?;
        let neg_b = ck_neg_i64(self.b, "IntMat2::four_branch neg b")?;
        Ok((self.c == self.a && self.d == self.b) || (self.c == neg_a && self.d == neg_b))
    }

    /// True iff `M` satisfies the algebraic `NullCone(M v) <=> NullCone(v)` criterion:
    /// two-branch form with `a^2 != b^2`.
    pub fn is_algebraic_null_iff(self) -> Result<bool, Refused> {
        Ok(self.is_two_branch_form()? && self.interval_scale()? != 0)
    }

    /// True iff `M` lies in the orthochronous conformal Lorentz group `CO+(1, 1)`:
    /// `a > 0 && |b| < a && ((d == a && c == b) || (d == -a && c == -b))`.
    pub fn is_algebraic_co_plus_11(self) -> Result<bool, Refused> {
        let abs_b = ck_abs_i64(self.b, "IntMat2::co_plus abs b")?;
        Ok(self.a > 0 && abs_b < self.a && self.is_two_branch_form()?)
    }

    /// True iff `M` lies in proper co-oriented `SO+(1, 1) * R+` (`d == a && c == b && a > |b|`).
    pub fn is_algebraic_proper_conformal(self) -> Result<bool, Refused> {
        let abs_b = ck_abs_i64(self.b, "IntMat2::proper abs b")?;
        Ok(self.a > 0 && abs_b < self.a && self.d == self.a && self.c == self.b)
    }

    /// True iff `M` lies in orthochronous interval-preserving `O+(1, 1)` (`CO+(1, 1)` and `a^2 - b^2 == 1`).
    pub fn is_algebraic_o_plus_11(self) -> Result<bool, Refused> {
        Ok(self.is_algebraic_co_plus_11()? && self.interval_scale()? == 1)
    }

    /// True iff `M` lies in full interval-preserving `O(1, 1)` (`two_branch_form` and `a^2 - b^2 == 1`).
    pub fn is_algebraic_o_11(self) -> Result<bool, Refused> {
        Ok(self.is_two_branch_form()? && self.interval_scale()? == 1)
    }
}

/// Build deduplicated reduced rational grid values `p / q` with `|p| <= num_bound` and `1 <= q <= max_den`.
pub fn build_bounded_rational_axis(num_bound: i64, max_den: i64) -> Result<Vec<CheckedRat>, Refused> {
    let nums = checked_sym_range_i64(num_bound, "num_bound", MAX_RAT_NUM_BOUND)?;
    if max_den <= 0 {
        return Err(Refused::InvalidModel {
            reason: "max_den must be positive",
        });
    }
    let max_den_u = ck_usize_from_i64(max_den, "rat_axis max_den")?;
    let cap_u = ck_usize_from_i64(MAX_RAT_DEN_BOUND, "rat_axis cap")?;
    if max_den_u > cap_u {
        return Err(Refused::DomainBound {
            param: "max_den",
            given: max_den_u,
            max: cap_u,
        });
    }
    let mut seen_pairs = BTreeSet::new();
    let mut axis = Vec::new();
    let mut den: i64 = 1;
    for _ in 0..max_den_u {
        let den128 = ck_i128_from_i64(den, "rat_axis den128")?;
        for &p in &nums {
            let p128 = ck_i128_from_i64(p, "rat_axis p128")?;
            let r = CheckedRat::new(p128, den128)?;
            if seen_pairs.insert((r.num(), r.den())) {
                axis.push(r);
            }
        }
        den = ck_add_i64(den, 1, "rat_axis next den")?;
    }
    // Checked insertion sort by true numerical order (`cmp_checked`).
    let mut i: usize = 1;
    while i < axis.len() {
        let key = slice_copy(&axis, i, "rat_axis sort key")?;
        let mut j = i;
        while j > 0 {
            let prev = slice_copy(&axis, ck_sub(j, 1, "rat_axis j-1")?, "rat_axis prev")?;
            if prev.cmp_checked(key)? == Ordering::Greater {
                set_slot(&mut axis, j, prev, "rat_axis shift")?;
                j = ck_sub(j, 1, "rat_axis dec j")?;
            } else {
                break;
            }
        }
        set_slot(&mut axis, j, key, "rat_axis insert")?;
        i = ck_add(i, 1, "rat_axis inc i")?;
    }
    Ok(axis)
}

/// Summary of the exhaustive `2 x 2` integer matrix census (`DER-14700`, `OWE-10600`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConeMatrixCensusSummary {
    pub total_matrices: usize,
    pub test_displacement_count: usize,
    pub forward_null_ray_count: usize,
    pub forward_null_algebraic_matches: usize,
    pub two_branch_form_count: usize,
    pub null_cone_iff_count: usize,
    pub null_cone_iff_algebraic_matches: usize,
    pub co_plus_11_count: usize,
    pub proper_conformal_count: usize,
    pub flipped_conformal_count: usize,
    pub future_causal_iff_only_count: usize,
    pub null_and_future_iff_algebraic_matches: usize,
    pub future_only_iff_algebraic_matches: usize,
    pub o_plus_11_interval_count: usize,
    pub o_11_interval_count: usize,
    pub interval_iff_algebraic_matches: usize,
    pub co_plus_11_survivors: Vec<(i64, i64, i64, i64)>,
    pub o_plus_11_survivors: Vec<(i64, i64, i64, i64)>,
    pub o_11_survivors: Vec<(i64, i64, i64, i64)>,
}

/// Run the exhaustive `[-entry_bound, entry_bound]^4` (`6,561` for `entry_bound = 4`) `2 x 2`
/// integer matrix census against rational test displacements `p / q` (`|p| <= num_bound`,
/// `1 <= q <= max_den`).
pub fn run_cone_matrix_6561_census(
    entry_bound: i64,
    num_bound: i64,
    max_den: i64,
) -> Result<ConeMatrixCensusSummary, Refused> {
    let entries = checked_sym_range_i64(entry_bound, "entry_bound", MAX_CONE_MATRIX_BOUND)?;
    let axis = build_bounded_rational_axis(num_bound, max_den)?;
    let pair_cap = ck_mul(axis.len(), axis.len(), "cone_census pair_cap")?;
    let mut test_pts = Vec::with_capacity(pair_cap);
    for &t in &axis {
        for &x in &axis {
            let null_flag = is_null_cone_rat(t, x)?;
            let fut_flag = is_future_causal_rat(t, x)?;
            let sq = squared_interval_rat(t, x)?;
            test_pts.push((t, x, null_flag, fut_flag, sq));
        }
    }

    let pos_one = CheckedRat::one();
    let neg_one = CheckedRat::one().neg()?;

    let mut total_matrices: usize = 0;
    let mut forward_null_ray_count: usize = 0;
    let mut forward_null_algebraic_matches: usize = 0;
    let mut two_branch_form_count: usize = 0;
    let mut null_cone_iff_count: usize = 0;
    let mut null_cone_iff_algebraic_matches: usize = 0;
    let mut co_plus_11_count: usize = 0;
    let mut proper_conformal_count: usize = 0;
    let mut flipped_conformal_count: usize = 0;
    let mut future_causal_iff_only_count: usize = 0;
    let mut null_and_future_iff_algebraic_matches: usize = 0;
    let mut future_only_iff_algebraic_matches: usize = 0;
    let mut o_plus_11_interval_count: usize = 0;
    let mut o_11_interval_count: usize = 0;
    let mut interval_iff_algebraic_matches: usize = 0;
    let mut co_plus_11_survivors = Vec::new();
    let mut o_plus_11_survivors = Vec::new();
    let mut o_11_survivors = Vec::new();

    for &a in &entries {
        for &b in &entries {
            for &c in &entries {
                for &d in &entries {
                    total_matrices = ck_add(total_matrices, 1, "cone_census total")?;
                    let mat = IntMat2 { a, b, c, d };

                    let (r1_t, r1_x) = mat.apply_rat(pos_one, pos_one)?;
                    let (r2_t, r2_x) = mat.apply_rat(pos_one, neg_one)?;
                    let fwd_null_grid =
                        is_null_cone_rat(r1_t, r1_x)? && is_null_cone_rat(r2_t, r2_x)?;
                    let fwd_null_alg = mat.is_four_branch_forward_null()?;
                    if fwd_null_grid {
                        forward_null_ray_count =
                            ck_add(forward_null_ray_count, 1, "cone_census fwd_null")?;
                    }
                    if fwd_null_grid == fwd_null_alg {
                        forward_null_algebraic_matches = ck_add(
                            forward_null_algebraic_matches,
                            1,
                            "cone_census fwd_null match",
                        )?;
                    }
                    if mat.is_two_branch_form()? {
                        two_branch_form_count =
                            ck_add(two_branch_form_count, 1, "cone_census two_branch")?;
                    }

                    let mut null_iff_grid = true;
                    let mut fut_iff_grid = true;
                    let mut int_eq_grid = true;
                    for &(t, x, null_in, fut_in, sq_in) in &test_pts {
                        if !null_iff_grid && !fut_iff_grid && !int_eq_grid {
                            break;
                        }
                        let (nt, nx) = mat.apply_rat(t, x)?;
                        if null_iff_grid && is_null_cone_rat(nt, nx)? != null_in {
                            null_iff_grid = false;
                        }
                        if fut_iff_grid && is_future_causal_rat(nt, nx)? != fut_in {
                            fut_iff_grid = false;
                        }
                        if int_eq_grid && squared_interval_rat(nt, nx)? != sq_in {
                            int_eq_grid = false;
                        }
                    }

                    let alg_null_iff = mat.is_algebraic_null_iff()?;
                    let alg_co_plus = mat.is_algebraic_co_plus_11()?;
                    let alg_proper = mat.is_algebraic_proper_conformal()?;
                    let alg_o_plus = mat.is_algebraic_o_plus_11()?;
                    let alg_o_11 = mat.is_algebraic_o_11()?;

                    if null_iff_grid {
                        null_cone_iff_count =
                            ck_add(null_cone_iff_count, 1, "cone_census null_iff")?;
                    }
                    if null_iff_grid == alg_null_iff {
                        null_cone_iff_algebraic_matches = ck_add(
                            null_cone_iff_algebraic_matches,
                            1,
                            "cone_census null_iff match",
                        )?;
                    }
                    if fut_iff_grid {
                        future_causal_iff_only_count = ck_add(
                            future_causal_iff_only_count,
                            1,
                            "cone_census fut_only",
                        )?;
                    }
                    if (null_iff_grid && fut_iff_grid) == alg_co_plus {
                        null_and_future_iff_algebraic_matches = ck_add(
                            null_and_future_iff_algebraic_matches,
                            1,
                            "cone_census co_plus match",
                        )?;
                    }
                    if fut_iff_grid == alg_co_plus {
                        future_only_iff_algebraic_matches = ck_add(
                            future_only_iff_algebraic_matches,
                            1,
                            "cone_census fut_only match",
                        )?;
                    }
                    if null_iff_grid && fut_iff_grid {
                        co_plus_11_count = ck_add(co_plus_11_count, 1, "cone_census co_plus")?;
                        co_plus_11_survivors.push((a, b, c, d));
                        if alg_proper {
                            proper_conformal_count =
                                ck_add(proper_conformal_count, 1, "cone_census proper")?;
                        } else {
                            flipped_conformal_count =
                                ck_add(flipped_conformal_count, 1, "cone_census flipped")?;
                        }
                    }
                    if int_eq_grid == alg_o_11 {
                        interval_iff_algebraic_matches = ck_add(
                            interval_iff_algebraic_matches,
                            1,
                            "cone_census int match",
                        )?;
                    }
                    if int_eq_grid {
                        o_11_interval_count =
                            ck_add(o_11_interval_count, 1, "cone_census o_11")?;
                        o_11_survivors.push((a, b, c, d));
                    }
                    if int_eq_grid && fut_iff_grid && alg_o_plus {
                        o_plus_11_interval_count =
                            ck_add(o_plus_11_interval_count, 1, "cone_census o_plus_11")?;
                        o_plus_11_survivors.push((a, b, c, d));
                    }
                }
            }
        }
    }

    Ok(ConeMatrixCensusSummary {
        total_matrices,
        test_displacement_count: test_pts.len(),
        forward_null_ray_count,
        forward_null_algebraic_matches,
        two_branch_form_count,
        null_cone_iff_count,
        null_cone_iff_algebraic_matches,
        co_plus_11_count,
        proper_conformal_count,
        flipped_conformal_count,
        future_causal_iff_only_count,
        null_and_future_iff_algebraic_matches,
        future_only_iff_algebraic_matches,
        o_plus_11_interval_count,
        o_11_interval_count,
        interval_iff_algebraic_matches,
        co_plus_11_survivors,
        o_plus_11_survivors,
        o_11_survivors,
    })
}

/// Summary of the `quad11(A, B, C)(t, x) = A t^2 + 2 B t x + C x^2` calibration census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Quad11CalibrationSummary {
    pub total_forms: usize,
    pub null_vanishing_count: usize,
    pub null_algebraic_matches: usize,
    pub calibrated_survivors: Vec<(i64, i64, i64)>,
}

/// Scan `quad11(A, B, C)(t, x) = A t^2 + 2 B t x + C x^2` over `[-coeff_bound, coeff_bound]^3`
/// (`729` forms at `coeff_bound = 4`), verifying `quad11(1, 1) == 0 && quad11(1, -1) == 0 <=> B == 0 && C == -A`
/// and unique unit-clock calibration `quad11(1, 0) == 1 -> (1, 0, -1)`.
pub fn run_quad11_calibration_census(coeff_bound: i64) -> Result<Quad11CalibrationSummary, Refused> {
    let coeffs = checked_sym_range_i64(coeff_bound, "coeff_bound", MAX_QUAD11_COEFF_BOUND)?;
    let mut total_forms: usize = 0;
    let mut null_vanishing_count: usize = 0;
    let mut null_algebraic_matches: usize = 0;
    let mut calibrated_survivors = Vec::new();

    for &ca in &coeffs {
        for &cb in &coeffs {
            for &cc in &coeffs {
                total_forms = ck_add(total_forms, 1, "quad11 total")?;
                let two_b = ck_mul_i64(2, cb, "quad11 2*B")?;
                let ac = ck_add_i64(ca, cc, "quad11 A+C")?;
                let q_pos = ck_add_i64(ac, two_b, "quad11 (1,1)")?;
                let q_neg = ck_sub_i64(ac, two_b, "quad11 (1,-1)")?;
                let vanishes_on_null = q_pos == 0 && q_neg == 0;
                let neg_a = ck_neg_i64(ca, "quad11 -A")?;
                let alg_match = cb == 0 && cc == neg_a;
                if vanishes_on_null {
                    null_vanishing_count = ck_add(null_vanishing_count, 1, "quad11 null count")?;
                }
                if vanishes_on_null == alg_match {
                    null_algebraic_matches =
                        ck_add(null_algebraic_matches, 1, "quad11 null match")?;
                }
                if vanishes_on_null && ca == 1 {
                    calibrated_survivors.push((ca, cb, cc));
                }
            }
        }
    }

    Ok(Quad11CalibrationSummary {
        total_forms,
        null_vanishing_count,
        null_algebraic_matches,
        calibrated_survivors,
    })
}

/// Audit record for the `dilate(2)` and `quarticConeReadout` countermodels (`OWE-10600`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConeCountermodelAudit {
    pub grid_points_checked: usize,
    pub dilate2_cone_matches: usize,
    pub dilate2_null_matches: usize,
    pub dilate2_interval_at_1_0: CheckedRat,
    pub dilate2_interval_at_1_2: CheckedRat,
    pub quartic_cone_matches: usize,
    pub quartic_null_matches: usize,
    pub boost_5_3_4_3_normalized: bool,
    pub boost_5_3_4_3_interval_at_1_0: CheckedRat,
    pub boost_5_3_4_3_quartic_at_1_0: CheckedRat,
    pub boost_5_4_3_4_normalized: bool,
    pub boost_5_4_3_4_interval_at_1_0: CheckedRat,
    pub boost_5_4_3_4_quartic_at_1_0: CheckedRat,
}

/// Replay both `dilate(2)` and `quarticConeReadout(t, x) = t^4 - x^4` on the bounded rational
/// grid `|p| <= num_bound, 1 <= q <= max_den` and against normalized boosts `(5/3, 4/3)` and `(5/4, 3/4)`.
pub fn audit_cone_interval_countermodels(
    num_bound: i64,
    max_den: i64,
) -> Result<ConeCountermodelAudit, Refused> {
    let axis = build_bounded_rational_axis(num_bound, max_den)?;
    let two = CheckedRat::from_i64(2)?;
    let mut grid_points_checked: usize = 0;
    let mut dilate2_cone_matches: usize = 0;
    let mut dilate2_null_matches: usize = 0;
    let mut quartic_cone_matches: usize = 0;
    let mut quartic_null_matches: usize = 0;

    for &t in &axis {
        for &x in &axis {
            grid_points_checked = ck_add(grid_points_checked, 1, "countermodel pts")?;
            let fut = is_future_causal_rat(t, x)?;
            let null = is_null_cone_rat(t, x)?;
            let (dt, dx) = dilate_rat(two, t, x)?;
            if is_future_causal_rat(dt, dx)? == fut {
                dilate2_cone_matches = ck_add(dilate2_cone_matches, 1, "countermodel dilate fut")?;
            }
            if is_null_cone_rat(dt, dx)? == null {
                dilate2_null_matches = ck_add(dilate2_null_matches, 1, "countermodel dilate null")?;
            }
            let q4 = quartic_cone_readout_rat(t, x)?;
            let q4_fut = t.is_nonneg() && q4.is_nonneg();
            if q4_fut == fut {
                quartic_cone_matches = ck_add(quartic_cone_matches, 1, "countermodel q4 fut")?;
            }
            if q4.is_zero() == null {
                quartic_null_matches = ck_add(quartic_null_matches, 1, "countermodel q4 null")?;
            }
        }
    }

    let one = CheckedRat::one();
    let zero = CheckedRat::zero();
    let (d10_t, d10_x) = dilate_rat(two, one, zero)?;
    let (d12_t, d12_x) = dilate_rat(two, one, two)?;
    let dilate2_interval_at_1_0 = squared_interval_rat(d10_t, d10_x)?;
    let dilate2_interval_at_1_2 = squared_interval_rat(d12_t, d12_x)?;

    let a1 = CheckedRat::new(5, 3)?;
    let b1 = CheckedRat::new(4, 3)?;
    let boost_5_3_4_3_normalized = is_normalized_boost_rat(a1, b1)?;
    let (b1_t, b1_x) = boost_rat(a1, b1, one, zero)?;
    let boost_5_3_4_3_interval_at_1_0 = squared_interval_rat(b1_t, b1_x)?;
    let boost_5_3_4_3_quartic_at_1_0 = quartic_cone_readout_rat(b1_t, b1_x)?;

    let a2 = CheckedRat::new(5, 4)?;
    let b2 = CheckedRat::new(3, 4)?;
    let boost_5_4_3_4_normalized = is_normalized_boost_rat(a2, b2)?;
    let (b2_t, b2_x) = boost_rat(a2, b2, one, zero)?;
    let boost_5_4_3_4_interval_at_1_0 = squared_interval_rat(b2_t, b2_x)?;
    let boost_5_4_3_4_quartic_at_1_0 = quartic_cone_readout_rat(b2_t, b2_x)?;

    Ok(ConeCountermodelAudit {
        grid_points_checked,
        dilate2_cone_matches,
        dilate2_null_matches,
        dilate2_interval_at_1_0,
        dilate2_interval_at_1_2,
        quartic_cone_matches,
        quartic_null_matches,
        boost_5_3_4_3_normalized,
        boost_5_3_4_3_interval_at_1_0,
        boost_5_3_4_3_quartic_at_1_0,
        boost_5_4_3_4_normalized,
        boost_5_4_3_4_interval_at_1_0,
        boost_5_4_3_4_quartic_at_1_0,
    })
}

// ============================================================================
// 2. DER-14701: Nonabelian Frame-Graph Curvature vs Abelian Shadows Census
// ============================================================================

/// Validated finite permutation on `0..degree` (`degree <= MAX_PERM_DEGREE`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FinitePerm {
    images: Vec<usize>,
}

impl FinitePerm {
    /// Identity bijection on `0..degree`.
    pub fn identity(degree: usize) -> Result<Self, Refused> {
        if degree == 0 {
            return Err(Refused::InvalidModel {
                reason: "permutation degree must be positive",
            });
        }
        if degree > MAX_PERM_DEGREE {
            return Err(Refused::DomainBound {
                param: "perm_degree",
                given: degree,
                max: MAX_PERM_DEGREE,
            });
        }
        let mut images = Vec::with_capacity(degree);
        let mut idx: usize = 0;
        for _ in 0..degree {
            images.push(idx);
            idx = ck_add(idx, 1, "FinitePerm::identity idx")?;
        }
        Ok(Self { images })
    }

    /// Validate and wrap an image table `images` on `0..images.len()`.
    pub fn from_images(images: Vec<usize>) -> Result<Self, Refused> {
        let n = images.len();
        if n == 0 {
            return Err(Refused::InvalidModel {
                reason: "permutation degree must be positive",
            });
        }
        if n > MAX_PERM_DEGREE {
            return Err(Refused::DomainBound {
                param: "perm_degree",
                given: n,
                max: MAX_PERM_DEGREE,
            });
        }
        let mut seen = vec![false; n];
        for &img in &images {
            if img >= n {
                return Err(Refused::InvalidModel {
                    reason: "permutation image out of bounds",
                });
            }
            if slice_copy(&seen, img, "FinitePerm::from_images seen")? {
                return Err(Refused::InvalidModel {
                    reason: "permutation image table has duplicate entry",
                });
            }
            set_slot(&mut seen, img, true, "FinitePerm::from_images mark")?;
        }
        Ok(Self { images })
    }

    /// Carrier degree `n`.
    #[inline(always)]
    pub fn degree(&self) -> usize {
        self.images.len()
    }

    /// Borrow raw image table.
    #[inline(always)]
    pub fn images(&self) -> &[usize] {
        &self.images
    }

    /// Evaluate `self(x)`.
    pub fn apply(&self, x: usize) -> Result<usize, Refused> {
        slice_copy(&self.images, x, "FinitePerm::apply out of bounds")
    }

    /// True iff `self` is the identity permutation on `0..degree`.
    pub fn is_identity(&self) -> Result<bool, Refused> {
        let mut idx: usize = 0;
        for &img in &self.images {
            if img != idx {
                return Ok(false);
            }
            idx = ck_add(idx, 1, "FinitePerm::is_identity idx")?;
        }
        Ok(true)
    }

    /// Compose `self` followed by `next` (`(self.trans(next))(x) = next(self(x))`),
    /// matching Lean `Bij.trans`.
    pub fn trans(&self, next: &Self) -> Result<Self, Refused> {
        if self.degree() != next.degree() {
            return Err(Refused::InvalidModel {
                reason: "permutation degrees do not match in trans",
            });
        }
        let mut out = Vec::with_capacity(self.degree());
        for &mid in &self.images {
            out.push(next.apply(mid)?);
        }
        Self::from_images(out)
    }

    /// Two-sided inverse permutation (`Bij.symm`).
    pub fn symm(&self) -> Result<Self, Refused> {
        let n = self.degree();
        let mut out = vec![0usize; n];
        let mut x: usize = 0;
        for &y in &self.images {
            set_slot(&mut out, y, x, "FinitePerm::symm slot")?;
            x = ck_add(x, 1, "FinitePerm::symm x")?;
        }
        Self::from_images(out)
    }

    /// Group commutator `self * other * self^{-1} * other^{-1}` under `Bij.trans`.
    pub fn commutator(&self, other: &Self) -> Result<Self, Refused> {
        let inv_self = self.symm()?;
        let inv_other = other.symm()?;
        self.trans(other)?.trans(&inv_self)?.trans(&inv_other)
    }

    /// Inversion count `|{(i, j) : 0 <= i < j < n, self(i) > self(j)}|`.
    pub fn inversion_count(&self) -> Result<usize, Refused> {
        let n = self.degree();
        let mut invs: usize = 0;
        let mut i: usize = 0;
        while i < n {
            let yi = self.apply(i)?;
            let mut j = ck_add(i, 1, "FinitePerm::inv j init")?;
            while j < n {
                let yj = self.apply(j)?;
                if yi > yj {
                    invs = ck_add(invs, 1, "FinitePerm::inv count")?;
                }
                j = ck_add(j, 1, "FinitePerm::inv j next")?;
            }
            i = ck_add(i, 1, "FinitePerm::inv i next")?;
        }
        Ok(invs)
    }

    /// Mod-2 sign parity `0` (even, in `A_n`) or `1` (odd).
    pub fn sign_parity_bit(&self) -> Result<u8, Refused> {
        let invs = self.inversion_count()?;
        let rem = ck_rem(invs, 2, "FinitePerm::sign_parity rem")?;
        ck_u8_from_usize(rem, "FinitePerm::sign_parity u8")
    }

    /// Count fixed points `|{x : self(x) == x}|`.
    pub fn fixed_point_count(&self) -> Result<usize, Refused> {
        let mut count: usize = 0;
        let mut x: usize = 0;
        for &y in &self.images {
            if y == x {
                count = ck_add(count, 1, "FinitePerm::fixed count")?;
            }
            x = ck_add(x, 1, "FinitePerm::fixed x")?;
        }
        Ok(count)
    }
}

/// Enumerate all `n!` permutations of `0..n` in lexicographic order using checked Heap/next-perm steps.
pub fn enumerate_symmetric_group(degree: usize) -> Result<Vec<FinitePerm>, Refused> {
    let first = FinitePerm::identity(degree)?;
    let mut cur = first.images().to_vec();
    let mut out = vec![first];
    if degree <= 1 {
        return Ok(out);
    }

    loop {
        let last_pivot_cand = ck_sub(degree, 2, "sym_group pivot init")?;
        let mut i_opt: Option<usize> = None;
        let mut probe = last_pivot_cand;
        loop {
            let next_probe = ck_add(probe, 1, "sym_group probe+1")?;
            let lhs = slice_copy(&cur, probe, "sym_group lhs")?;
            let rhs = slice_copy(&cur, next_probe, "sym_group rhs")?;
            if lhs < rhs {
                i_opt = Some(probe);
                break;
            }
            if probe == 0 {
                break;
            }
            probe = ck_sub(probe, 1, "sym_group probe-1")?;
        }
        let Some(pivot) = i_opt else {
            break;
        };
        let pivot_val = slice_copy(&cur, pivot, "sym_group pivot_val")?;

        let mut swap_idx = ck_sub(degree, 1, "sym_group swap init")?;
        loop {
            let cand_val = slice_copy(&cur, swap_idx, "sym_group cand_val")?;
            if cand_val > pivot_val {
                break;
            }
            swap_idx = ck_sub(swap_idx, 1, "sym_group swap-1")?;
        }
        let swap_val = slice_copy(&cur, swap_idx, "sym_group swap_val")?;
        set_slot(&mut cur, pivot, swap_val, "sym_group set pivot")?;
        set_slot(&mut cur, swap_idx, pivot_val, "sym_group set swap")?;

        let mut lo = ck_add(pivot, 1, "sym_group rev lo")?;
        let mut hi = ck_sub(degree, 1, "sym_group rev hi")?;
        while lo < hi {
            let vlo = slice_copy(&cur, lo, "sym_group vlo")?;
            let vhi = slice_copy(&cur, hi, "sym_group vhi")?;
            set_slot(&mut cur, lo, vhi, "sym_group set lo")?;
            set_slot(&mut cur, hi, vlo, "sym_group set hi")?;
            lo = ck_add(lo, 1, "sym_group lo+1")?;
            hi = ck_sub(hi, 1, "sym_group hi-1")?;
        }
        out.push(FinitePerm::from_images(cur.clone())?);
    }
    Ok(out)
}

/// Nonabelian frame connection over a [`DirectedGraph`] with fiber carrier `0..fiber_degree`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameGraph {
    graph: DirectedGraph,
    fiber_degree: usize,
    step_perms: Vec<FinitePerm>,
}

impl FrameGraph {
    /// Construct a validated `FrameGraph`.
    pub fn new(
        graph: DirectedGraph,
        fiber_degree: usize,
        step_perms: Vec<FinitePerm>,
    ) -> Result<Self, Refused> {
        let candidate = Self {
            graph,
            fiber_degree,
            step_perms,
        };
        candidate.validate_checked()?;
        Ok(candidate)
    }

    /// Underlying validated [`DirectedGraph`].
    pub const fn graph(&self) -> &DirectedGraph {
        &self.graph
    }

    /// Fiber permutation degree (`1 <= fiber_degree <= MAX_PERM_DEGREE`).
    pub const fn fiber_degree(&self) -> usize {
        self.fiber_degree
    }

    /// Validated per-link fiber permutations.
    pub fn step_perms(&self) -> &[FinitePerm] {
        &self.step_perms
    }

    /// Validate underlying graph bounds, fiber degree, and per-link permutation degrees.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        self.graph.validate()?;
        let _ = FinitePerm::identity(self.fiber_degree)?;
        if self.step_perms.len() != self.graph.links.len() {
            return Err(Refused::InvalidModel {
                reason: "step_perms length must match graph links length",
            });
        }
        for perm in &self.step_perms {
            if perm.degree() != self.fiber_degree {
                return Err(Refused::InvalidModel {
                    reason: "step permutation degree mismatch",
                });
            }
        }
        Ok(())
    }

    /// Evaluate walk transport along a validated walk from `start` to `end`.
    pub fn walk_holonomy(
        &self,
        start: usize,
        end: usize,
        walk: &[WalkStep],
    ) -> Result<FinitePerm, Refused> {
        self.validate_checked()?;
        if start >= self.graph.num_places || end >= self.graph.num_places {
            return Err(Refused::InvalidModel {
                reason: "walk endpoint out of bounds",
            });
        }
        let mut cur_place = start;
        let mut acc = FinitePerm::identity(self.fiber_degree)?;
        for step in walk {
            if step.forward {
                let link = slice_ref(&self.graph.links, step.link_idx, "FrameGraph fwd link")?;
                if link.src != cur_place {
                    return Err(Refused::InvalidModel {
                        reason: "forward walk link source mismatch",
                    });
                }
                let perm = slice_ref(&self.step_perms, step.link_idx, "FrameGraph fwd perm")?;
                acc = acc.trans(perm)?;
                cur_place = link.tgt;
            } else {
                let link = slice_ref(&self.graph.links, step.link_idx, "FrameGraph bwd link")?;
                if link.tgt != cur_place {
                    return Err(Refused::InvalidModel {
                        reason: "backward walk link target mismatch",
                    });
                }
                let perm = slice_ref(&self.step_perms, step.link_idx, "FrameGraph bwd perm")?;
                let inv_perm = perm.symm()?;
                acc = acc.trans(&inv_perm)?;
                cur_place = link.src;
            }
        }
        if cur_place != end {
            return Err(Refused::InvalidModel {
                reason: "walk final place does not match declared end",
            });
        }
        Ok(acc)
    }

    /// Apply local vertex gauge `gauge[v]` (`e -> gauge[src]^{-1} * step_perm[e] * gauge[tgt]`).
    pub fn gauge_transform(&self, gauge: &[FinitePerm]) -> Result<Self, Refused> {
        self.validate_checked()?;
        if gauge.len() != self.graph.num_places {
            return Err(Refused::InvalidModel {
                reason: "gauge length must match graph num_places",
            });
        }
        for g in gauge {
            if g.degree() != self.fiber_degree {
                return Err(Refused::InvalidModel {
                    reason: "gauge permutation degree mismatch",
                });
            }
        }
        let mut transformed = Vec::with_capacity(self.step_perms.len());
        let mut e: usize = 0;
        while e < self.graph.links.len() {
            let link = slice_ref(&self.graph.links, e, "gauge link")?;
            let step = slice_ref(&self.step_perms, e, "gauge perm")?;
            let g_src_inv = slice_ref(gauge, link.src, "gauge src")?.symm()?;
            let g_tgt = slice_ref(gauge, link.tgt, "gauge tgt")?;
            transformed.push(g_src_inv.trans(step)?.trans(g_tgt)?);
            e = ck_add(e, 1, "gauge next e")?;
        }
        Self::new(self.graph.clone(), self.fiber_degree, transformed)
    }
}

/// Build the 4-place, 4-link square plaquette graph (`0 -> 1 -> 2` and `0 -> 3 -> 2`) carrying
/// parallel link transports `(u_x, u_y)` on `(0->1, 1->2)` and `(u_y, u_x)` on `(0->3, 3->2)` so
/// the closed loop `0 -> 1 -> 2 <- 3 <- 0` traverses `u_x * u_y * u_x^{-1} * u_y^{-1}`, with
/// abelian integer weights `(w_x, w_y, w_y, w_x)`.
pub fn build_square_plaquette_frame_graph(
    u_x: &FinitePerm,
    u_y: &FinitePerm,
    w_x: i64,
    w_y: i64,
) -> Result<(FrameGraph, [WalkStep; 4]), Refused> {
    if u_x.degree() != u_y.degree() {
        return Err(Refused::InvalidModel {
            reason: "plaquette generator degrees must match",
        });
    }
    let links = vec![
        GraphLink {
            src: 0,
            tgt: 1,
            tally: w_x,
        },
        GraphLink {
            src: 1,
            tgt: 2,
            tally: w_y,
        },
        GraphLink {
            src: 0,
            tgt: 3,
            tally: w_y,
        },
        GraphLink {
            src: 3,
            tgt: 2,
            tally: w_x,
        },
    ];
    let graph = DirectedGraph::new_checked(4, links)?;
    let fg = FrameGraph::new(
        graph,
        u_x.degree(),
        vec![u_x.clone(), u_y.clone(), u_y.clone(), u_x.clone()],
    )?;
    let loop_walk = [
        WalkStep {
            link_idx: 0,
            forward: true,
        },
        WalkStep {
            link_idx: 1,
            forward: true,
        },
        WalkStep {
            link_idx: 3,
            forward: false,
        },
        WalkStep {
            link_idx: 2,
            forward: false,
        },
    ];
    Ok((fg, loop_walk))
}

/// Enumerate the affine group `Aff(p) = {x -> (a*x + b) mod p : 1 <= a < p, 0 <= b < p}` on prime `p`.
pub fn enumerate_affine_perms_mod_prime(p: usize) -> Result<Vec<FinitePerm>, Refused> {
    if p < 2 {
        return Err(Refused::InvalidModel {
            reason: "affine modulus p must be at least 2",
        });
    }
    let _ = FinitePerm::identity(p)?;
    let mut d: usize = 2;
    while d < p {
        if ck_rem(p, d, "aff prime check")? == 0 {
            return Err(Refused::InvalidModel {
                reason: "affine modulus p must be prime",
            });
        }
        d = ck_add(d, 1, "aff next divisor")?;
    }
    let cap = ck_mul(ck_sub(p, 1, "aff p-1")?, p, "aff cap")?;
    let mut out = Vec::with_capacity(cap);
    let mut a: usize = 1;
    while a < p {
        let mut b: usize = 0;
        while b < p {
            let mut imgs = Vec::with_capacity(p);
            let mut x: usize = 0;
            while x < p {
                let ax = ck_mul(a, x, "aff a*x")?;
                let axb = ck_add(ax, b, "aff a*x+b")?;
                imgs.push(ck_rem(axb, p, "aff mod p")?);
                x = ck_add(x, 1, "aff next x")?;
            }
            out.push(FinitePerm::from_images(imgs)?);
            b = ck_add(b, 1, "aff next b")?;
        }
        a = ck_add(a, 1, "aff next a")?;
    }
    Ok(out)
}

/// Summary of the `14,400`-pair `S_5` commutator plaquette & `OWE-10707` relabelling census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct S5PlaquetteCensusSummary {
    pub group_order: usize,
    pub total_pairs: usize,
    pub flat_commuting_pairs: usize,
    pub curved_noncommuting_pairs: usize,
    pub even_commutator_count: usize,
    pub zero_int_shadow_count: usize,
    pub distinct_commutator_count: usize,
    pub alternating_group_order: usize,
    pub swap01_is_affine: bool,
    pub z5witness_is_affine: bool,
    pub swap01_z5witness_commutator: Vec<usize>,
    pub aff_shift1_is_affine: bool,
    pub aff_shift1_z5witness_commutator: Vec<usize>,
    pub aff_flip01_is_affine: bool,
    pub aff_flip01_z5witness_commutator: Vec<usize>,
    pub gauge_conjugacy_verified_pairs: usize,
    pub affine_subgroup_order: usize,
    pub matched_relabel_double_coset_count: usize,
    pub matched_relabel_class_sizes: Vec<usize>,
    pub shared_sigma_plaq_trivial_survivors: usize,
    pub independent_relabel_class_count: usize,
}

/// Run the exhaustive `120 * 120 = 14,400`-pair `S_5` square-plaquette census, `[(0 1), z5Witness]`,
/// affine-vs-`z5Witness` commutators, vertex-gauge basepoint conjugacy checks, and `OWE-10707`
/// shared vs independent relabelling audit.
pub fn run_s5_plaquette_14400_census() -> Result<S5PlaquetteCensusSummary, Refused> {
    let s5 = enumerate_symmetric_group(5)?;
    let group_order = s5.len();
    let mut alternating_group_order: usize = 0;
    for perm in &s5 {
        if perm.sign_parity_bit()? == 0 {
            alternating_group_order = ck_add(alternating_group_order, 1, "s5 alt count")?;
        }
    }

    let id5 = FinitePerm::identity(5)?;
    let (sample_fg, loop_walk) = build_square_plaquette_frame_graph(&id5, &id5, 0, 0)?;
    let coh = analyze_graph_cohomology(sample_fg.graph())?;

    let mut total_pairs: usize = 0;
    let mut flat_commuting_pairs: usize = 0;
    let mut curved_noncommuting_pairs: usize = 0;
    let mut even_commutator_count: usize = 0;
    let mut zero_int_shadow_count: usize = 0;
    let mut reachable_commutators = BTreeSet::new();

    for ux in &s5 {
        let wx = i128::from(ux.sign_parity_bit()?);
        for uy in &s5 {
            total_pairs = ck_add(total_pairs, 1, "s5 total_pairs")?;
            let comm = ux.commutator(uy)?;
            if comm.is_identity()? {
                flat_commuting_pairs = ck_add(flat_commuting_pairs, 1, "s5 flat")?;
            } else {
                curved_noncommuting_pairs = ck_add(curved_noncommuting_pairs, 1, "s5 curved")?;
            }
            if comm.sign_parity_bit()? == 0 {
                even_commutator_count = ck_add(even_commutator_count, 1, "s5 even comm")?;
            }
            let wy = i128::from(uy.sign_parity_bit()?);
            let pair_cochain = [wx, wy, wy, wx];
            let chord_class = eval_h1_chord_class(sample_fg.graph(), &coh, &pair_cochain)?;
            let loop_int_tally =
                eval_walk_tally(sample_fg.graph(), &pair_cochain, &loop_walk, 0, 0)?;
            if chord_class == vec![0] && loop_int_tally == 0 {
                zero_int_shadow_count = ck_add(zero_int_shadow_count, 1, "s5 zero int shadow")?;
            }
            reachable_commutators.insert(comm);
        }
    }

    let aff5 = enumerate_affine_perms_mod_prime(5)?;
    let swap01 = FinitePerm::from_images(vec![1, 0, 2, 3, 4])?;
    let z5_witness = FinitePerm::from_images(vec![0, 2, 1, 3, 4])?;
    let aff_shift1 = FinitePerm::from_images(vec![1, 2, 3, 4, 0])?;
    let aff_flip01 = FinitePerm::from_images(vec![1, 0, 4, 3, 2])?;
    let swap01_is_affine = aff5.iter().any(|p| p == &swap01);
    let z5witness_is_affine = aff5.iter().any(|p| p == &z5_witness);
    let aff_shift1_is_affine = aff5.iter().any(|p| p == &aff_shift1);
    let aff_flip01_is_affine = aff5.iter().any(|p| p == &aff_flip01);

    let (wit_fg, wit_loop) = build_square_plaquette_frame_graph(&swap01, &z5_witness, 3, 5)?;
    let wit_holonomy = wit_fg.walk_holonomy(0, 0, &wit_loop)?;
    let swap01_z5witness_commutator = wit_holonomy.images().to_vec();
    let aff_shift1_z5witness_commutator =
        aff_shift1.commutator(&z5_witness)?.images().to_vec();
    let aff_flip01_z5witness_commutator =
        aff_flip01.commutator(&z5_witness)?.images().to_vec();

    // Verify basepoint gauge conjugacy across 24 representative gauges on the witness plaquette.
    let g1 = FinitePerm::from_images(vec![2, 0, 1, 4, 3])?;
    let g2 = FinitePerm::from_images(vec![1, 2, 3, 4, 0])?;
    let g3 = FinitePerm::from_images(vec![4, 3, 2, 1, 0])?;
    let mut gauge_conjugacy_verified_pairs: usize = 0;
    let mut idx: usize = 0;
    while idx < 24 && idx < s5.len() {
        let g0 = slice_ref(&s5, idx, "s5 gauge g0")?;
        let gauged = wit_fg.gauge_transform(&[g0.clone(), g1.clone(), g2.clone(), g3.clone()])?;
        let gauged_hol = gauged.walk_holonomy(0, 0, &wit_loop)?;
        let expected_hol = g0.symm()?.trans(&wit_holonomy)?.trans(g0)?;
        if gauged_hol == expected_hol {
            gauge_conjugacy_verified_pairs =
                ck_add(gauge_conjugacy_verified_pairs, 1, "s5 gauge ok")?;
        }
        idx = ck_add(idx, 1, "s5 gauge idx")?;
    }

    // Shared-end obstruction: check whether ANY shared sigma in S_5 matches anchored plaq mod 5
    // of k * sigma(x) * z5Witness(sigma(u)) against q * x * u mod 5 for nonzero k, q in 1..5.
    let mut shared_sigma_plaq_trivial_survivors: usize = 0;
    for sigma in &s5 {
        let sig0 = ck_i64_from_usize(sigma.apply(0)?, "plaq sig0")?;
        let w_sig0 = ck_i64_from_usize(z5_witness.apply(sigma.apply(0)?)?, "plaq w_sig0")?;
        let mut any_kq_match = false;
        let mut k: i64 = 1;
        while k < 5 {
            let mut q: i64 = 1;
            while q < 5 {
                let mut all_xu = true;
                let mut x: usize = 0;
                while x < 5 && all_xu {
                    let sx = ck_i64_from_usize(sigma.apply(x)?, "plaq sx")?;
                    let dx = ck_sub_i64(sx, sig0, "plaq dx")?;
                    let xi = ck_i64_from_usize(x, "plaq xi")?;
                    let mut u: usize = 0;
                    while u < 5 {
                        let su = sigma.apply(u)?;
                        let wsu = ck_i64_from_usize(z5_witness.apply(su)?, "plaq wsu")?;
                        let du = ck_sub_i64(wsu, w_sig0, "plaq du")?;
                        let ui = ck_i64_from_usize(u, "plaq ui")?;
                        let lhs = ck_rem_euclid_i64(
                            ck_mul_i64(k, ck_mul_i64(dx, du, "plaq dx*du")?, "plaq k*dx*du")?,
                            5,
                            "plaq lhs mod 5",
                        )?;
                        let rhs = ck_rem_euclid_i64(
                            ck_mul_i64(q, ck_mul_i64(xi, ui, "plaq x*u")?, "plaq q*x*u")?,
                            5,
                            "plaq rhs mod 5",
                        )?;
                        if lhs != rhs {
                            all_xu = false;
                            break;
                        }
                        u = ck_add(u, 1, "plaq next u")?;
                    }
                    x = ck_add(x, 1, "plaq next x")?;
                }
                if all_xu {
                    any_kq_match = true;
                }
                q = ck_add_i64(q, 1, "plaq next q")?;
            }
            k = ck_add_i64(k, 1, "plaq next k")?;
        }
        if any_kq_match {
            shared_sigma_plaq_trivial_survivors =
                ck_add(shared_sigma_plaq_trivial_survivors, 1, "plaq surv")?;
        }
    }

    // Double-coset count under matched OWE-10707 relabelling Aff(5) \ S_5 / Aff(5)
    // vs independent source/target relabelling S_5 \ S_5 / S_5.
    let mut double_coset_reps: Vec<(FinitePerm, usize)> = Vec::new();
    let mut indep_reps = BTreeSet::new();
    for t in &s5 {
        let mut best_aff: Option<FinitePerm> = None;
        for a in &aff5 {
            for b in &aff5 {
                let cand = a.trans(t)?.trans(b)?;
                let take = match &best_aff {
                    None => true,
                    Some(cur) => cand < *cur,
                };
                if take {
                    best_aff = Some(cand);
                }
            }
        }
        let rep = best_aff.ok_or(Refused::InvalidModel {
            reason: "empty affine group on p=5",
        })?;
        let mut found = false;
        for entry in &mut double_coset_reps {
            if entry.0 == rep {
                entry.1 = ck_add(entry.1, 1, "s5 double coset size")?;
                found = true;
                break;
            }
        }
        if !found {
            double_coset_reps.push((rep, 1));
        }

        // Under independent (sigma_src = id, sigma_tgt = t^{-1}), t maps to t * t^{-1} = id5.
        let trivialized = id5.trans(t)?.trans(&t.symm()?)?;
        indep_reps.insert(trivialized);
    }
    double_coset_reps.sort_by(|lhs, rhs| lhs.1.cmp(&rhs.1));
    let matched_relabel_class_sizes: Vec<usize> =
        double_coset_reps.iter().map(|pair| pair.1).collect();

    Ok(S5PlaquetteCensusSummary {
        group_order,
        total_pairs,
        flat_commuting_pairs,
        curved_noncommuting_pairs,
        even_commutator_count,
        zero_int_shadow_count,
        distinct_commutator_count: reachable_commutators.len(),
        alternating_group_order,
        swap01_is_affine,
        z5witness_is_affine,
        swap01_z5witness_commutator,
        aff_shift1_is_affine,
        aff_shift1_z5witness_commutator,
        aff_flip01_is_affine,
        aff_flip01_z5witness_commutator,
        gauge_conjugacy_verified_pairs,
        affine_subgroup_order: aff5.len(),
        matched_relabel_double_coset_count: double_coset_reps.len(),
        matched_relabel_class_sizes,
        shared_sigma_plaq_trivial_survivors,
        independent_relabel_class_count: indep_reps.len(),
    })
}

/// 4D integer vector `(w, x, y, z)` mirroring `FiniteGravityObstructions.V4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct V4Vec {
    pub w: i64,
    pub x: i64,
    pub y: i64,
    pub z: i64,
}

impl V4Vec {
    /// Checked addition in `Z^4`.
    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_add_i64(self.w, rhs.w, "V4Vec::add w")?,
            x: ck_add_i64(self.x, rhs.x, "V4Vec::add x")?,
            y: ck_add_i64(self.y, rhs.y, "V4Vec::add y")?,
            z: ck_add_i64(self.z, rhs.z, "V4Vec::add z")?,
        })
    }

    /// Checked subtraction in `Z^4`.
    pub fn sub(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_sub_i64(self.w, rhs.w, "V4Vec::sub w")?,
            x: ck_sub_i64(self.x, rhs.x, "V4Vec::sub x")?,
            y: ck_sub_i64(self.y, rhs.y, "V4Vec::sub y")?,
            z: ck_sub_i64(self.z, rhs.z, "V4Vec::sub z")?,
        })
    }

    /// Checked negation in `Z^4`.
    pub fn neg(self) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_neg_i64(self.w, "V4Vec::neg w")?,
            x: ck_neg_i64(self.x, "V4Vec::neg x")?,
            y: ck_neg_i64(self.y, "V4Vec::neg y")?,
            z: ck_neg_i64(self.z, "V4Vec::neg z")?,
        })
    }

    /// Checked scalar multiplication `c * self`.
    pub fn scale(self, c: i64) -> Result<Self, Refused> {
        Ok(Self {
            w: ck_mul_i64(c, self.w, "V4Vec::scale w")?,
            x: ck_mul_i64(c, self.x, "V4Vec::scale x")?,
            y: ck_mul_i64(c, self.y, "V4Vec::scale y")?,
            z: ck_mul_i64(c, self.z, "V4Vec::scale z")?,
        })
    }

    /// Checked Euclidean dot product in `Z^4`.
    pub fn dot(self, rhs: Self) -> Result<i64, Refused> {
        let pw = ck_mul_i64(self.w, rhs.w, "V4Vec::dot w")?;
        let px = ck_mul_i64(self.x, rhs.x, "V4Vec::dot x")?;
        let py = ck_mul_i64(self.y, rhs.y, "V4Vec::dot y")?;
        let pz = ck_mul_i64(self.z, rhs.z, "V4Vec::dot z")?;
        let s1 = ck_add_i64(pw, px, "V4Vec::dot w+x")?;
        let s2 = ck_add_i64(py, pz, "V4Vec::dot y+z")?;
        ck_add_i64(s1, s2, "V4Vec::dot total")
    }
}

/// Return the four standard basis vectors `(e4_0, e4_1, e4_2, e4_3)` of `Z^4`.
pub const fn standard_basis_v4() -> [V4Vec; 4] {
    [
        V4Vec {
            w: 1,
            x: 0,
            y: 0,
            z: 0,
        },
        V4Vec {
            w: 0,
            x: 1,
            y: 0,
            z: 0,
        },
        V4Vec {
            w: 0,
            x: 0,
            y: 1,
            z: 0,
        },
        V4Vec {
            w: 0,
            x: 0,
            y: 0,
            z: 1,
        },
    ]
}

/// Return the 8 signed unit coordinate axes `unitAxes4` of `Z^4`.
pub fn unit_axes_v4() -> Result<[V4Vec; 8], Refused> {
    let [e0, e1, e2, e3] = standard_basis_v4();
    Ok([e0, e1, e2, e3, e0.neg()?, e1.neg()?, e2.neg()?, e3.neg()?])
}

/// Evaluate `foldTurn4(n, m, v) = v + (n . v)(m - n) - (m . v)(n + m)` using checked arithmetic.
pub fn fold_turn4(n: V4Vec, m: V4Vec, v: V4Vec) -> Result<V4Vec, Refused> {
    let nv = n.dot(v)?;
    let mv = m.dot(v)?;
    let m_sub_n = m.sub(n)?;
    let n_add_m = n.add(m)?;
    let term1 = v.add(m_sub_n.scale(nv)?)?;
    term1.sub(n_add_m.scale(mv)?)
}

/// Exact `4 x 4` integer operator represented by its action on the standard basis `(e0, e1, e2, e3)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct IntOp4 {
    /// Images `[T(e0), T(e1), T(e2), T(e3)]` (columns of the matrix).
    pub cols: [V4Vec; 4],
}

impl IntOp4 {
    /// Identity operator `I_4`.
    pub const fn identity() -> Self {
        Self {
            cols: standard_basis_v4(),
        }
    }

    /// Construct the linear operator `v -> foldTurn4(n, m, v)`.
    pub fn from_fold_turn4(n: V4Vec, m: V4Vec) -> Result<Self, Refused> {
        let [e0, e1, e2, e3] = standard_basis_v4();
        Ok(Self {
            cols: [
                fold_turn4(n, m, e0)?,
                fold_turn4(n, m, e1)?,
                fold_turn4(n, m, e2)?,
                fold_turn4(n, m, e3)?,
            ],
        })
    }

    /// Apply `self` to `v : V4Vec`.
    pub fn apply(self, v: V4Vec) -> Result<V4Vec, Refused> {
        let c0 = slice_copy(&self.cols, 0, "IntOp4 col 0")?.scale(v.w)?;
        let c1 = slice_copy(&self.cols, 1, "IntOp4 col 1")?.scale(v.x)?;
        let c2 = slice_copy(&self.cols, 2, "IntOp4 col 2")?.scale(v.y)?;
        let c3 = slice_copy(&self.cols, 3, "IntOp4 col 3")?.scale(v.z)?;
        c0.add(c1)?.add(c2)?.add(c3)
    }

    /// Diagrammatic composition `self` followed by `next` (`(self.trans(next))(v) = next(self(v))`),
    /// matching Lean `Bij.trans`.
    pub fn trans(self, next: Self) -> Result<Self, Refused> {
        let c0 = next.apply(slice_copy(&self.cols, 0, "IntOp4::trans 0")?)?;
        let c1 = next.apply(slice_copy(&self.cols, 1, "IntOp4::trans 1")?)?;
        let c2 = next.apply(slice_copy(&self.cols, 2, "IntOp4::trans 2")?)?;
        let c3 = next.apply(slice_copy(&self.cols, 3, "IntOp4::trans 3")?)?;
        Ok(Self {
            cols: [c0, c1, c2, c3],
        })
    }

    /// Transpose operator (two-sided inverse for every orthogonal `O(4, Z)` operator).
    pub fn transpose(self) -> Result<Self, Refused> {
        let c0 = slice_copy(&self.cols, 0, "IntOp4::transpose 0")?;
        let c1 = slice_copy(&self.cols, 1, "IntOp4::transpose 1")?;
        let c2 = slice_copy(&self.cols, 2, "IntOp4::transpose 2")?;
        let c3 = slice_copy(&self.cols, 3, "IntOp4::transpose 3")?;
        Ok(Self {
            cols: [
                V4Vec {
                    w: c0.w,
                    x: c1.w,
                    y: c2.w,
                    z: c3.w,
                },
                V4Vec {
                    w: c0.x,
                    x: c1.x,
                    y: c2.x,
                    z: c3.x,
                },
                V4Vec {
                    w: c0.y,
                    x: c1.y,
                    y: c2.y,
                    z: c3.y,
                },
                V4Vec {
                    w: c0.z,
                    x: c1.z,
                    y: c2.z,
                    z: c3.z,
                },
            ],
        })
    }

    /// True iff `self^T * self == I_4` and `self * self^T == I_4`.
    pub fn is_orthogonal_z4(self) -> Result<bool, Refused> {
        let tr = self.transpose()?;
        let id = Self::identity();
        Ok(self.trans(tr)? == id && tr.trans(self)? == id)
    }

    /// Exact `4 x 4` determinant via Laplace expansion along column rows in `i128`.
    pub fn det(self) -> Result<i128, Refused> {
        let mut m = [[0i128; 4]; 4];
        let mut col_idx: usize = 0;
        while col_idx < 4 {
            let c = slice_copy(&self.cols, col_idx, "IntOp4::det col")?;
            let row0 = slice_ref(&m, 0, "IntOp4::det r0")?;
            let _ = row0;
            set_slot(
                m.get_mut(0)
                    .ok_or(Refused::InvalidModel { reason: "det r0" })?,
                col_idx,
                ck_i128_from_i64(c.w, "det w")?,
                "det set w",
            )?;
            set_slot(
                m.get_mut(1)
                    .ok_or(Refused::InvalidModel { reason: "det r1" })?,
                col_idx,
                ck_i128_from_i64(c.x, "det x")?,
                "det set x",
            )?;
            set_slot(
                m.get_mut(2)
                    .ok_or(Refused::InvalidModel { reason: "det r2" })?,
                col_idx,
                ck_i128_from_i64(c.y, "det y")?,
                "det set y",
            )?;
            set_slot(
                m.get_mut(3)
                    .ok_or(Refused::InvalidModel { reason: "det r3" })?,
                col_idx,
                ck_i128_from_i64(c.z, "det z")?,
                "det set z",
            )?;
            col_idx = ck_add(col_idx, 1, "det next col")?;
        }
        det4_checked(&m)
    }

    /// Orthogonal group commutator `self * other * self^{-1} * other^{-1}` under `trans`.
    pub fn commutator_orthogonal(self, other: Self) -> Result<Self, Refused> {
        if !self.is_orthogonal_z4()? || !other.is_orthogonal_z4()? {
            return Err(Refused::InvalidModel {
                reason: "commutator_orthogonal requires O(4, Z) operators",
            });
        }
        let inv_self = self.transpose()?;
        let inv_other = other.transpose()?;
        self.trans(other)?.trans(inv_self)?.trans(inv_other)
    }
}

fn det3_checked(m: &[[i128; 3]; 3]) -> Result<i128, Refused> {
    let r0 = slice_ref(m, 0, "det3 r0")?;
    let r1 = slice_ref(m, 1, "det3 r1")?;
    let r2 = slice_ref(m, 2, "det3 r2")?;
    let a00 = slice_copy(r0, 0, "det3 00")?;
    let a01 = slice_copy(r0, 1, "det3 01")?;
    let a02 = slice_copy(r0, 2, "det3 02")?;
    let a10 = slice_copy(r1, 0, "det3 10")?;
    let a11 = slice_copy(r1, 1, "det3 11")?;
    let a12 = slice_copy(r1, 2, "det3 12")?;
    let a20 = slice_copy(r2, 0, "det3 20")?;
    let a21 = slice_copy(r2, 1, "det3 21")?;
    let a22 = slice_copy(r2, 2, "det3 22")?;

    let m0 = ck_sub_i128(
        ck_mul_i128(a11, a22, "det3 m0a")?,
        ck_mul_i128(a12, a21, "det3 m0b")?,
        "det3 m0",
    )?;
    let m1 = ck_sub_i128(
        ck_mul_i128(a10, a22, "det3 m1a")?,
        ck_mul_i128(a12, a20, "det3 m1b")?,
        "det3 m1",
    )?;
    let m2 = ck_sub_i128(
        ck_mul_i128(a10, a21, "det3 m2a")?,
        ck_mul_i128(a11, a20, "det3 m2b")?,
        "det3 m2",
    )?;
    let t0 = ck_mul_i128(a00, m0, "det3 t0")?;
    let t1 = ck_mul_i128(a01, m1, "det3 t1")?;
    let t2 = ck_mul_i128(a02, m2, "det3 t2")?;
    ck_add_i128(ck_sub_i128(t0, t1, "det3 t0-t1")?, t2, "det3 sum")
}

fn det4_checked(m: &[[i128; 4]; 4]) -> Result<i128, Refused> {
    let r0 = slice_ref(m, 0, "det4 r0")?;
    let mut acc: i128 = 0;
    let mut skip_col: usize = 0;
    while skip_col < 4 {
        let top = slice_copy(r0, skip_col, "det4 top")?;
        let mut sub = [[0i128; 3]; 3];
        let mut r: usize = 1;
        while r < 4 {
            let src_row = slice_ref(m, r, "det4 src_row")?;
            let dst_r = ck_sub(r, 1, "det4 dst_r")?;
            let dst_row = sub
                .get_mut(dst_r)
                .ok_or(Refused::InvalidModel { reason: "det4 dst" })?;
            let mut c: usize = 0;
            let mut dst_c: usize = 0;
            while c < 4 {
                if c != skip_col {
                    let val = slice_copy(src_row, c, "det4 val")?;
                    set_slot(dst_row, dst_c, val, "det4 set sub")?;
                    dst_c = ck_add(dst_c, 1, "det4 dst_c")?;
                }
                c = ck_add(c, 1, "det4 next c")?;
            }
            r = ck_add(r, 1, "det4 next r")?;
        }
        let minor = det3_checked(&sub)?;
        let term = ck_mul_i128(top, minor, "det4 term")?;
        if ck_rem(skip_col, 2, "det4 parity")? == 0 {
            acc = ck_add_i128(acc, term, "det4 +term")?;
        } else {
            acc = ck_sub_i128(acc, term, "det4 -term")?;
        }
        skip_col = ck_add(skip_col, 1, "det4 next col")?;
    }
    Ok(acc)
}

/// Summary of the 4D `foldTurn4` box-frame commutator plaquette census in `SO(4, Z)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldTurn4CensusSummary {
    pub orthogonal_axis_pairs: usize,
    pub positive_first_axis_pairs: usize,
    pub distinct_quarter_turn_ops: usize,
    pub all_ops_so4_verified: bool,
    pub axis_pair_plaquettes: usize,
    pub axis_pair_flat: usize,
    pub axis_pair_curved: usize,
    pub positive_first_plaquettes: usize,
    pub positive_first_flat: usize,
    pub positive_first_curved: usize,
    pub operator_pair_plaquettes: usize,
    pub operator_pair_flat: usize,
    pub operator_pair_curved: usize,
    pub all_curved_commutators_order3_so4: bool,
    pub fold01_fold02_commutator_cols: [V4Vec; 4],
}

/// Run the exact 4D `foldTurn4` intersecting-hinge commutator census in `GL(4, Z)`.
pub fn run_fold_turn4_plaquette_census() -> Result<FoldTurn4CensusSummary, Refused> {
    let axes = unit_axes_v4()?;
    let pos_axes = standard_basis_v4();
    let mut axis_ops = Vec::new();
    let mut pos_first_ops = Vec::new();
    let mut distinct_set = BTreeSet::new();
    let mut all_ops_so4_verified = true;

    for &n in &axes {
        let n_is_pos = pos_axes.iter().any(|p| *p == n);
        for &m in &axes {
            if n.dot(m)? == 0 {
                let op = IntOp4::from_fold_turn4(n, m)?;
                if !op.is_orthogonal_z4()? || op.det()? != 1 {
                    all_ops_so4_verified = false;
                }
                axis_ops.push(op);
                if n_is_pos {
                    pos_first_ops.push(op);
                }
                distinct_set.insert(op);
            }
        }
    }

    let id4 = IntOp4::identity();
    let mut axis_pair_plaquettes: usize = 0;
    let mut axis_pair_flat: usize = 0;
    let mut axis_pair_curved: usize = 0;
    for &op_x in &axis_ops {
        for &op_y in &axis_ops {
            axis_pair_plaquettes = ck_add(axis_pair_plaquettes, 1, "fold4 axis pair")?;
            let comm = op_x.commutator_orthogonal(op_y)?;
            if comm == id4 {
                axis_pair_flat = ck_add(axis_pair_flat, 1, "fold4 axis flat")?;
            } else {
                axis_pair_curved = ck_add(axis_pair_curved, 1, "fold4 axis curved")?;
            }
        }
    }

    let mut positive_first_plaquettes: usize = 0;
    let mut positive_first_flat: usize = 0;
    let mut positive_first_curved: usize = 0;
    for &op_x in &pos_first_ops {
        for &op_y in &pos_first_ops {
            positive_first_plaquettes = ck_add(positive_first_plaquettes, 1, "fold4 pos pair")?;
            let comm = op_x.commutator_orthogonal(op_y)?;
            if comm == id4 {
                positive_first_flat = ck_add(positive_first_flat, 1, "fold4 pos flat")?;
            } else {
                positive_first_curved = ck_add(positive_first_curved, 1, "fold4 pos curved")?;
            }
        }
    }

    let distinct_ops: Vec<IntOp4> = distinct_set.into_iter().collect();
    let mut operator_pair_plaquettes: usize = 0;
    let mut operator_pair_flat: usize = 0;
    let mut operator_pair_curved: usize = 0;
    let mut all_curved_commutators_order3_so4 = true;
    for &op_x in &distinct_ops {
        for &op_y in &distinct_ops {
            operator_pair_plaquettes = ck_add(operator_pair_plaquettes, 1, "fold4 op pair")?;
            let comm = op_x.commutator_orthogonal(op_y)?;
            if comm == id4 {
                operator_pair_flat = ck_add(operator_pair_flat, 1, "fold4 op flat")?;
            } else {
                operator_pair_curved = ck_add(operator_pair_curved, 1, "fold4 op curved")?;
                let comm2 = comm.trans(comm)?;
                let comm3 = comm2.trans(comm)?;
                if comm3 != id4 || !comm.is_orthogonal_z4()? || comm.det()? != 1 {
                    all_curved_commutators_order3_so4 = false;
                }
            }
        }
    }

    let [e0, e1, e2, _] = standard_basis_v4();
    let fold01 = IntOp4::from_fold_turn4(e0, e1)?;
    let fold02 = IntOp4::from_fold_turn4(e0, e2)?;
    let comm_01_02 = fold01.commutator_orthogonal(fold02)?;

    Ok(FoldTurn4CensusSummary {
        orthogonal_axis_pairs: axis_ops.len(),
        positive_first_axis_pairs: pos_first_ops.len(),
        distinct_quarter_turn_ops: distinct_ops.len(),
        all_ops_so4_verified,
        axis_pair_plaquettes,
        axis_pair_flat,
        axis_pair_curved,
        positive_first_plaquettes,
        positive_first_flat,
        positive_first_curved,
        operator_pair_plaquettes,
        operator_pair_flat,
        operator_pair_curved,
        all_curved_commutators_order3_so4,
        fold01_fold02_commutator_cols: comm_01_02.cols,
    })
}

// ============================================================================
// 3. DER-14702: Scalar vs Two-Component Spinor Walk Step-Graph Cohomology
// ============================================================================

fn validate_walk_grid_params(p: usize, steps: usize) -> Result<(), Refused> {
    if p == 0 {
        return Err(Refused::InvalidModel {
            reason: "spatial modulus p must be positive",
        });
    }
    if p > MAX_WALK_MODULUS {
        return Err(Refused::DomainBound {
            param: "walk_modulus_p",
            given: p,
            max: MAX_WALK_MODULUS,
        });
    }
    if steps == 0 {
        return Err(Refused::InvalidModel {
            reason: "walk horizon steps must be positive",
        });
    }
    if steps > MAX_WALK_STEPS {
        return Err(Refused::DomainBound {
            param: "walk_steps",
            given: steps,
            max: MAX_WALK_STEPS,
        });
    }
    Ok(())
}

fn shift_mod_p(x: usize, delta: i64, p: usize) -> Result<usize, Refused> {
    let x_i64 = ck_i64_from_usize(x, "shift_mod_p x")?;
    let p_i64 = ck_i64_from_usize(p, "shift_mod_p p")?;
    let sum = ck_add_i64(x_i64, delta, "shift_mod_p x+delta")?;
    let rem = ck_rem_euclid_i64(sum, p_i64, "shift_mod_p rem")?;
    ck_usize_from_i64(rem, "shift_mod_p usize")
}

/// Build the deterministic 1-branch `steps`-horizon step graph on `Z/p` (`(steps + 1) * p` places,
/// `steps * p` links), representing any norm-preserving 1-component scalar walk (`DER-12602`).
pub fn build_det_shift_step_graph(
    p: usize,
    steps: usize,
    shift: i64,
    step_weight: i64,
) -> Result<DirectedGraph, Refused> {
    validate_walk_grid_params(p, steps)?;
    let slices = ck_add(steps, 1, "det_shift slices")?;
    let num_places = ck_mul(slices, p, "det_shift places")?;
    let num_links = ck_mul(steps, p, "det_shift links")?;
    let mut links = Vec::with_capacity(num_links);
    let mut t: usize = 0;
    while t < steps {
        let next_t = ck_add(t, 1, "det_shift next_t")?;
        let src_base = ck_mul(t, p, "det_shift src_base")?;
        let tgt_base = ck_mul(next_t, p, "det_shift tgt_base")?;
        let mut x: usize = 0;
        while x < p {
            let nx = shift_mod_p(x, shift, p)?;
            let src = ck_add(src_base, x, "det_shift src")?;
            let tgt = ck_add(tgt_base, nx, "det_shift tgt")?;
            links.push(GraphLink {
                src,
                tgt,
                tally: step_weight,
            });
            x = ck_add(x, 1, "det_shift next_x")?;
        }
        t = next_t;
    }
    Ok(DirectedGraph::new_checked(num_places, links)?)
}

/// Build the full translation-invariant 2-branch `(x - 1, x + 1)` step graph on `Z/p`
/// (`(steps + 1) * p` places, `2 * steps * p` links).
pub fn build_spinor_full_step_graph(
    p: usize,
    steps: usize,
    left_weight: i64,
    right_weight: i64,
) -> Result<DirectedGraph, Refused> {
    validate_walk_grid_params(p, steps)?;
    let slices = ck_add(steps, 1, "spinor_full slices")?;
    let num_places = ck_mul(slices, p, "spinor_full places")?;
    let two_steps = ck_mul(2, steps, "spinor_full 2*steps")?;
    let num_links = ck_mul(two_steps, p, "spinor_full links")?;
    let neg_one = ck_neg_i64(1, "spinor_full -1")?;
    let mut links = Vec::with_capacity(num_links);
    let mut t: usize = 0;
    while t < steps {
        let next_t = ck_add(t, 1, "spinor_full next_t")?;
        let src_base = ck_mul(t, p, "spinor_full src_base")?;
        let tgt_base = ck_mul(next_t, p, "spinor_full tgt_base")?;
        let mut x: usize = 0;
        while x < p {
            let left_x = shift_mod_p(x, neg_one, p)?;
            let right_x = shift_mod_p(x, 1, p)?;
            let src = ck_add(src_base, x, "spinor_full src")?;
            let tgt_l = ck_add(tgt_base, left_x, "spinor_full tgt_l")?;
            let tgt_r = ck_add(tgt_base, right_x, "spinor_full tgt_r")?;
            links.push(GraphLink {
                src,
                tgt: tgt_l,
                tally: left_weight,
            });
            links.push(GraphLink {
                src,
                tgt: tgt_r,
                tally: right_weight,
            });
            x = ck_add(x, 1, "spinor_full next_x")?;
        }
        t = next_t;
    }
    Ok(DirectedGraph::new_checked(num_places, links)?)
}

/// Build the active forward-cone transition graph from `(t = 0, x = 0)` on `Z/p` across `steps`
/// steps under `(x - 1, x + 1)` branching.
pub fn build_spinor_forward_cone_graph(
    p: usize,
    steps: usize,
    left_weight: i64,
    right_weight: i64,
) -> Result<DirectedGraph, Refused> {
    validate_walk_grid_params(p, steps)?;
    let slices = ck_add(steps, 1, "spinor_cone slices")?;
    let neg_one = ck_neg_i64(1, "spinor_cone -1")?;

    let mut active_by_slice: Vec<Vec<usize>> = Vec::with_capacity(slices);
    active_by_slice.push(vec![0usize]);
    let mut t: usize = 0;
    while t < steps {
        let cur_sites = slice_ref(&active_by_slice, t, "spinor_cone cur_sites")?;
        let mut next_set = BTreeSet::new();
        for &x in cur_sites {
            next_set.insert(shift_mod_p(x, neg_one, p)?);
            next_set.insert(shift_mod_p(x, 1, p)?);
        }
        active_by_slice.push(next_set.into_iter().collect());
        t = ck_add(t, 1, "spinor_cone next_t")?;
    }

    let mut slice_offsets = Vec::with_capacity(slices);
    let mut total_places: usize = 0;
    for sites in &active_by_slice {
        slice_offsets.push(total_places);
        total_places = ck_add(total_places, sites.len(), "spinor_cone total_places")?;
    }

    let mut links = Vec::new();
    let mut step_idx: usize = 0;
    while step_idx < steps {
        let next_idx = ck_add(step_idx, 1, "spinor_cone next_idx")?;
        let cur_sites = slice_ref(&active_by_slice, step_idx, "spinor_cone cur")?;
        let next_sites = slice_ref(&active_by_slice, next_idx, "spinor_cone next")?;
        let cur_off = slice_copy(&slice_offsets, step_idx, "spinor_cone cur_off")?;
        let next_off = slice_copy(&slice_offsets, next_idx, "spinor_cone next_off")?;

        let mut local_i: usize = 0;
        for &x in cur_sites {
            let src = ck_add(cur_off, local_i, "spinor_cone src")?;
            let lx = shift_mod_p(x, neg_one, p)?;
            let rx = shift_mod_p(x, 1, p)?;
            let l_pos = find_sorted_index(next_sites, lx)?;
            let r_pos = find_sorted_index(next_sites, rx)?;
            links.push(GraphLink {
                src,
                tgt: ck_add(next_off, l_pos, "spinor_cone tgt_l")?,
                tally: left_weight,
            });
            links.push(GraphLink {
                src,
                tgt: ck_add(next_off, r_pos, "spinor_cone tgt_r")?,
                tally: right_weight,
            });
            local_i = ck_add(local_i, 1, "spinor_cone local_i")?;
        }
        step_idx = next_idx;
    }

    Ok(DirectedGraph::new_checked(total_places, links)?)
}

fn find_sorted_index(xs: &[usize], target: usize) -> Result<usize, Refused> {
    let mut idx: usize = 0;
    for &val in xs {
        if val == target {
            return Ok(idx);
        }
        idx = ck_add(idx, 1, "find_sorted_index idx")?;
    }
    Err(Refused::InvalidModel {
        reason: "target residue missing from active slice",
    })
}

/// Build the 2-step 4-place, 4-link spinor reunion diamond `(0,0) -> (1,-1), (1,+1) -> (2,0)`.
pub fn build_spinor_diamond_graph(
    left_weight: i64,
    right_weight: i64,
) -> Result<DirectedGraph, Refused> {
    let links = vec![
        GraphLink {
            src: 0,
            tgt: 1,
            tally: left_weight,
        },
        GraphLink {
            src: 0,
            tgt: 2,
            tally: right_weight,
        },
        GraphLink {
            src: 1,
            tgt: 3,
            tally: right_weight,
        },
        GraphLink {
            src: 2,
            tgt: 3,
            tally: left_weight,
        },
    ];
    Ok(DirectedGraph::new_checked(4, links)?)
}

/// Two-component Gaussian-integer spinor state on `Z/p` (`(u[x], d[x])` for `x in 0..p`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwoCompSpinorState {
    modulus: usize,
    up: Vec<CheckedGaussInt>,
    down: Vec<CheckedGaussInt>,
}

impl TwoCompSpinorState {
    /// Construct a validated two-component spinor state on `Z/modulus`.
    pub fn new_checked(
        modulus: usize,
        up: Vec<CheckedGaussInt>,
        down: Vec<CheckedGaussInt>,
    ) -> Result<Self, Refused> {
        let candidate = Self { modulus, up, down };
        candidate.validate_checked()?;
        Ok(candidate)
    }

    /// Ring modulus `p` (`1 <= p <= MAX_WALK_MODULUS`).
    pub const fn modulus(&self) -> usize {
        self.modulus
    }

    /// Upper spinor amplitudes `u[0..p]`.
    pub fn up(&self) -> &[CheckedGaussInt] {
        &self.up
    }

    /// Lower spinor amplitudes `d[0..p]`.
    pub fn down(&self) -> &[CheckedGaussInt] {
        &self.down
    }

    /// Validate `1 <= modulus <= MAX_WALK_MODULUS` and `up.len() == down.len() == modulus`.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        if self.modulus == 0 {
            return Err(Refused::InvalidModel {
                reason: "spinor modulus p must be positive",
            });
        }
        if self.modulus > MAX_WALK_MODULUS {
            return Err(Refused::DomainBound {
                param: "walk_modulus_p",
                given: self.modulus,
                max: MAX_WALK_MODULUS,
            });
        }
        if self.up.len() != self.modulus || self.down.len() != self.modulus {
            return Err(Refused::InvalidModel {
                reason: "spinor component vector length must match modulus",
            });
        }
        Ok(())
    }

    /// Localized point mass `(1, 0)` in the upper component at `site`.
    pub fn delta_up(p: usize, site: usize) -> Result<Self, Refused> {
        if p == 0 {
            return Err(Refused::InvalidModel {
                reason: "spinor modulus p must be positive",
            });
        }
        if p > MAX_WALK_MODULUS {
            return Err(Refused::DomainBound {
                param: "walk_modulus_p",
                given: p,
                max: MAX_WALK_MODULUS,
            });
        }
        if site >= p {
            return Err(Refused::InvalidModel {
                reason: "spinor initial site out of bounds",
            });
        }
        let mut up = vec![CheckedGaussInt::ZERO; p];
        let down = vec![CheckedGaussInt::ZERO; p];
        set_slot(&mut up, site, CheckedGaussInt::ONE, "delta_up site")?;
        Self::new_checked(p, up, down)
    }

    /// Apply one cleared-denominator Hadamard-Dirac step (`u' = u + d` shifts `-1`, `d' = u - d`
    /// shifts `+1`), multiplying total quadratic weight by `2`.
    pub fn hadamard_step(&self) -> Result<Self, Refused> {
        self.validate_checked()?;
        let p = self.modulus;
        let neg_one = ck_neg_i64(1, "hadamard_step -1")?;
        let mut next_up = vec![CheckedGaussInt::ZERO; p];
        let mut next_down = vec![CheckedGaussInt::ZERO; p];
        let mut y: usize = 0;
        while y < p {
            let uy = slice_copy(&self.up, y, "hadamard_step uy")?;
            let dy = slice_copy(&self.down, y, "hadamard_step dy")?;
            let coin_u = uy.add(dy)?;
            let coin_d = uy.sub(dy)?;
            let left_x = shift_mod_p(y, neg_one, p)?;
            let right_x = shift_mod_p(y, 1, p)?;
            let cur_lu = slice_copy(&next_up, left_x, "hadamard_step cur_lu")?;
            let cur_rd = slice_copy(&next_down, right_x, "hadamard_step cur_rd")?;
            set_slot(&mut next_up, left_x, cur_lu.add(coin_u)?, "hadamard_step set_u")?;
            set_slot(
                &mut next_down,
                right_x,
                cur_rd.add(coin_d)?,
                "hadamard_step set_d",
            )?;
            y = ck_add(y, 1, "hadamard_step next_y")?;
        }
        Self::new_checked(p, next_up, next_down)
    }

    /// Apply one cleared-denominator Pythagorean `(3, 4)` coin step (`u' = 3 u + 4 d` shifts `-1`,
    /// `d' = 4 u - 3 d` shifts `+1`), multiplying total quadratic weight by `25` (`5^2`).
    pub fn pythagorean_345_step(&self) -> Result<Self, Refused> {
        self.validate_checked()?;
        let p = self.modulus;
        let neg_one = ck_neg_i64(1, "pyth_step -1")?;
        let c3 = CheckedGaussInt::new(3, 0);
        let c4 = CheckedGaussInt::new(4, 0);
        let mut next_up = vec![CheckedGaussInt::ZERO; p];
        let mut next_down = vec![CheckedGaussInt::ZERO; p];
        let mut y: usize = 0;
        while y < p {
            let uy = slice_copy(&self.up, y, "pyth_step uy")?;
            let dy = slice_copy(&self.down, y, "pyth_step dy")?;
            let coin_u = c3.mul(uy)?.add(c4.mul(dy)?)?;
            let coin_d = c4.mul(uy)?.sub(c3.mul(dy)?)?;
            let left_x = shift_mod_p(y, neg_one, p)?;
            let right_x = shift_mod_p(y, 1, p)?;
            let cur_lu = slice_copy(&next_up, left_x, "pyth_step cur_lu")?;
            let cur_rd = slice_copy(&next_down, right_x, "pyth_step cur_rd")?;
            set_slot(&mut next_up, left_x, cur_lu.add(coin_u)?, "pyth_step set_u")?;
            set_slot(&mut next_down, right_x, cur_rd.add(coin_d)?, "pyth_step set_d")?;
            y = ck_add(y, 1, "pyth_step next_y")?;
        }
        Self::new_checked(p, next_up, next_down)
    }

    /// Quadratic weight `|u[site]|^2 + |d[site]|^2` at `site`.
    pub fn site_quad_weight(&self, site: usize) -> Result<i128, Refused> {
        self.validate_checked()?;
        let u = slice_copy(&self.up, site, "site_quad_weight u")?;
        let d = slice_copy(&self.down, site, "site_quad_weight d")?;
        ck_add_i128(u.norm_sq()?, d.norm_sq()?, "site_quad_weight sum")
    }

    /// Total quadratic weight `sum_x (|u[x]|^2 + |d[x]|^2)` across `0..modulus`.
    pub fn total_quad_weight(&self) -> Result<i128, Refused> {
        self.validate_checked()?;
        let mut total: i128 = 0;
        let mut x: usize = 0;
        while x < self.modulus {
            total = ck_add_i128(total, self.site_quad_weight(x)?, "total_quad_weight")?;
            x = ck_add(x, 1, "total_quad_weight next_x")?;
        }
        Ok(total)
    }

    /// Count sites `x` with nonzero spinor weight `|u[x]|^2 + |d[x]|^2 > 0`.
    pub fn occupied_site_count(&self) -> Result<usize, Refused> {
        self.validate_checked()?;
        let mut count: usize = 0;
        let mut x: usize = 0;
        while x < self.modulus {
            if self.site_quad_weight(x)? > 0 {
                count = ck_add(count, 1, "occupied_site_count")?;
            }
            x = ck_add(x, 1, "occupied_site_count next_x")?;
        }
        Ok(count)
    }
}

/// Per-`(p, T)` comparison row between deterministic 1-branch scalar step graphs and 2-component
/// spinor step graphs (`DER-14702`, `OWE-10601`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalkCohomologyRow {
    pub modulus: usize,
    pub steps: usize,
    pub scalar_places: usize,
    pub scalar_links: usize,
    pub scalar_b0: usize,
    pub scalar_b1: usize,
    pub scalar_exact: bool,
    pub spinor_full_places: usize,
    pub spinor_full_links: usize,
    pub spinor_full_b0: usize,
    pub spinor_full_b1: usize,
    pub spinor_cone_places: usize,
    pub spinor_cone_links: usize,
    pub spinor_cone_b0: usize,
    pub spinor_cone_b1: usize,
    pub hadamard_quad_weight: i128,
    pub hadamard_occupied_sites: usize,
    pub pythagorean_quad_weight: i128,
}

/// Audit `detShiftGraph`, `spinorFullStepGraph`, `spinorForwardConeGraph`, and Hadamard plus
/// Pythagorean `(3, 4, 5)` spinor norm scaling across `p in {5, 7, 11}` and `steps in 1..=4`.
pub fn audit_scalar_vs_spinor_walks() -> Result<Vec<WalkCohomologyRow>, Refused> {
    let moduli = [5usize, 7usize, 11usize];
    let mut rows = Vec::with_capacity(12);

    for &p in &moduli {
        let mut state = TwoCompSpinorState::delta_up(p, 0)?;
        let mut pyth_state = TwoCompSpinorState::delta_up(p, 0)?;
        let mut steps: usize = 1;
        while steps <= 4 {
            state = state.hadamard_step()?;
            pyth_state = pyth_state.pythagorean_345_step()?;

            let scalar_g = build_det_shift_step_graph(p, steps, 1, 3)?;
            let scalar_coh: GraphCohomologyAnalysis = analyze_graph_cohomology(&scalar_g)?;
            let scalar_w = scalar_g.default_cochain1()?;
            let scalar_exact = solve_exact_potential(&scalar_g, &scalar_coh, &scalar_w).is_ok();

            let full_g = build_spinor_full_step_graph(p, steps, 1, 2)?;
            let full_coh = analyze_graph_cohomology(&full_g)?;

            let cone_g = build_spinor_forward_cone_graph(p, steps, 1, 2)?;
            let cone_coh = analyze_graph_cohomology(&cone_g)?;

            rows.push(WalkCohomologyRow {
                modulus: p,
                steps,
                scalar_places: scalar_g.num_places,
                scalar_links: scalar_g.links.len(),
                scalar_b0: scalar_coh.b0,
                scalar_b1: scalar_coh.b1,
                scalar_exact,
                spinor_full_places: full_g.num_places,
                spinor_full_links: full_g.links.len(),
                spinor_full_b0: full_coh.b0,
                spinor_full_b1: full_coh.b1,
                spinor_cone_places: cone_g.num_places,
                spinor_cone_links: cone_g.links.len(),
                spinor_cone_b0: cone_coh.b0,
                spinor_cone_b1: cone_coh.b1,
                hadamard_quad_weight: state.total_quad_weight()?,
                hadamard_occupied_sites: state.occupied_site_count()?,
                pythagorean_quad_weight: pyth_state.total_quad_weight()?,
            });

            steps = ck_add(steps, 1, "audit_walks next step")?;
        }
    }
    Ok(rows)
}

// ============================================================================
// 4. DER-14703: Dyadic Dual Thread Group & 2-Adic vs Discrete Character Census
// ============================================================================

/// Compatible prefix `(t_0, t_1, ..., t_{max_n})` of a dyadic dual `Thread` (`t_n < 2^n` and
/// `t_{n+1} % 2^n == t_n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DyadicThreadPrefix {
    max_n: usize,
    levels: Vec<u64>,
}

impl DyadicThreadPrefix {
    /// Validate bounds and tower compatibility on `levels` (`len == max_n + 1`).
    pub fn from_levels(levels: Vec<u64>) -> Result<Self, Refused> {
        if levels.is_empty() {
            return Err(Refused::InvalidModel {
                reason: "DyadicThreadPrefix levels must be non-empty",
            });
        }
        let max_n = ck_sub(levels.len(), 1, "DyadicThreadPrefix max_n")?;
        if max_n > MAX_DYADIC_LEVEL {
            return Err(Refused::DomainBound {
                param: "max_dyadic_level",
                given: max_n,
                max: MAX_DYADIC_LEVEL,
            });
        }
        let mut n: usize = 0;
        while n <= max_n {
            let exp = ck_u32(n, "DyadicThreadPrefix exp")?;
            let modulus = ck_pow2_u64(exp, "DyadicThreadPrefix 2^n")?;
            let tn = slice_copy(&levels, n, "DyadicThreadPrefix tn")?;
            if tn >= modulus {
                return Err(Refused::InvalidModel {
                    reason: "thread level exceeds 2^n",
                });
            }
            if n < max_n {
                let next_n = ck_add(n, 1, "DyadicThreadPrefix n+1")?;
                let t_next = slice_copy(&levels, next_n, "DyadicThreadPrefix t_next")?;
                if ck_rem_u64(t_next, modulus, "DyadicThreadPrefix compat")? != tn {
                    return Err(Refused::InvalidModel {
                        reason: "thread level fails tower compatibility mod 2^n",
                    });
                }
            }
            n = ck_add(n, 1, "DyadicThreadPrefix loop n")?;
        }
        Ok(Self { max_n, levels })
    }

    /// Maximum tower level `max_n`.
    #[inline(always)]
    pub const fn max_n(&self) -> usize {
        self.max_n
    }

    /// Borrow all levels `0..=max_n`.
    #[inline(always)]
    pub fn levels(&self) -> &[u64] {
        &self.levels
    }

    /// Read `t_n` at `n <= max_n`.
    pub fn level(&self, n: usize) -> Result<u64, Refused> {
        slice_copy(&self.levels, n, "DyadicThreadPrefix::level out of bounds")
    }

    /// Zero thread `(0, 0, ..., 0)` up to `max_n`.
    pub fn zero(max_n: usize) -> Result<Self, Refused> {
        if max_n > MAX_DYADIC_LEVEL {
            return Err(Refused::DomainBound {
                param: "max_dyadic_level",
                given: max_n,
                max: MAX_DYADIC_LEVEL,
            });
        }
        let len = ck_add(max_n, 1, "DyadicThreadPrefix::zero len")?;
        Self::from_levels(vec![0u64; len])
    }

    /// Integer thread `intThread(m)` (`m mod 2^n` at each level `0..=max_n`).
    pub fn from_int(m: i64, max_n: usize) -> Result<Self, Refused> {
        if max_n > MAX_DYADIC_LEVEL {
            return Err(Refused::DomainBound {
                param: "max_dyadic_level",
                given: max_n,
                max: MAX_DYADIC_LEVEL,
            });
        }
        let len = ck_add(max_n, 1, "DyadicThreadPrefix::from_int len")?;
        let m128 = ck_i128_from_i64(m, "DyadicThreadPrefix::from_int m")?;
        let mut levels = Vec::with_capacity(len);
        let mut n: usize = 0;
        while n <= max_n {
            let exp = ck_u32(n, "from_int exp")?;
            let mod_u64 = ck_pow2_u64(exp, "from_int 2^n")?;
            let mod_128 = ck_i128_from_u64(mod_u64, "from_int mod128")?;
            let rem = ck_rem_euclid_i128(m128, mod_128, "from_int rem")?;
            levels.push(ck_u64_from_i128(rem, "from_int u64")?);
            n = ck_add(n, 1, "from_int next_n")?;
        }
        Self::from_levels(levels)
    }

    /// Recursive inverse-of-three thread `thirdThread` (`3 * t_n == 1 (mod 2^n)`) up to `max_n`.
    pub fn third(max_n: usize) -> Result<Self, Refused> {
        if max_n > MAX_DYADIC_LEVEL {
            return Err(Refused::DomainBound {
                param: "max_dyadic_level",
                given: max_n,
                max: MAX_DYADIC_LEVEL,
            });
        }
        let len = ck_add(max_n, 1, "third len")?;
        let mut levels = Vec::with_capacity(len);
        levels.push(0u64);
        let mut n: usize = 0;
        while n < max_n {
            let tn = slice_copy(&levels, n, "third tn")?;
            let next_n = ck_add(n, 1, "third n+1")?;
            let exp_n = ck_u32(n, "third exp_n")?;
            let exp_next = ck_u32(next_n, "third exp_next")?;
            let pow_n = ck_pow2_u64(exp_n, "third 2^n")?;
            let pow_next = ck_pow2_u64(exp_next, "third 2^(n+1)")?;
            let three_tn = ck_mul_u64(3, tn, "third 3*tn")?;
            let lhs = ck_rem_u64(three_tn, pow_next, "third lhs")?;
            let rhs = ck_rem_u64(1, pow_next, "third rhs")?;
            let next_val = if lhs == rhs {
                tn
            } else {
                ck_add_u64(tn, pow_n, "third tn+2^n")?
            };
            levels.push(next_val);
            n = next_n;
        }
        Self::from_levels(levels)
    }

    /// Group addition `addThread(self, other)` (`(t_n + s_n) % 2^n`).
    pub fn add(&self, other: &Self) -> Result<Self, Refused> {
        if self.max_n != other.max_n {
            return Err(Refused::InvalidModel {
                reason: "thread addition requires matching max_n",
            });
        }
        let mut out = Vec::with_capacity(self.levels.len());
        let mut n: usize = 0;
        while n <= self.max_n {
            let exp = ck_u32(n, "addThread exp")?;
            let modulus = ck_pow2_u64(exp, "addThread 2^n")?;
            let sum = ck_add_u64(self.level(n)?, other.level(n)?, "addThread sum")?;
            out.push(ck_rem_u64(sum, modulus, "addThread rem")?);
            n = ck_add(n, 1, "addThread next_n")?;
        }
        Self::from_levels(out)
    }

    /// Group negation `negThread(self)` (`(2^n - t_n) % 2^n`).
    pub fn neg(&self) -> Result<Self, Refused> {
        let mut out = Vec::with_capacity(self.levels.len());
        let mut n: usize = 0;
        while n <= self.max_n {
            let exp = ck_u32(n, "negThread exp")?;
            let modulus = ck_pow2_u64(exp, "negThread 2^n")?;
            let diff = ck_sub_u64(modulus, self.level(n)?, "negThread diff")?;
            out.push(ck_rem_u64(diff, modulus, "negThread rem")?);
            n = ck_add(n, 1, "negThread next_n")?;
        }
        Self::from_levels(out)
    }
}

/// Summary of `DyadicThreadPrefix` group-law and `thirdThread` checks up to `max_n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DyadicThreadAudit {
    pub max_n: usize,
    pub third_at_max_n: u64,
    pub third_spec_levels_verified: usize,
    pub three_times_third_equals_one_thread: bool,
    pub prefix_natural_matches: usize,
    pub int_hom_pairs_verified: usize,
    pub int_injective_pairs_verified: usize,
}

/// Verify `Thread` group laws, `intThread` homomorphism & injectivity on `[-int_bound, int_bound]`,
/// `3 * third(n) == 1 (mod 2^n)` for `0 <= n <= max_n`, `third + third + third == intThread(1)`,
/// and prefix agreement with `intThread(third(N))` across all `0 <= N <= max_n`.
pub fn verify_dyadic_thread_group_and_third(
    max_n: usize,
    int_bound: i64,
) -> Result<DyadicThreadAudit, Refused> {
    let zero = DyadicThreadPrefix::zero(max_n)?;
    let one_t = DyadicThreadPrefix::from_int(1, max_n)?;
    let third = DyadicThreadPrefix::third(max_n)?;

    let mut third_spec_levels_verified: usize = 0;
    let mut prefix_natural_matches: usize = 0;
    let mut n: usize = 0;
    while n <= max_n {
        let exp = ck_u32(n, "audit_third exp")?;
        let modulus = ck_pow2_u64(exp, "audit_third 2^n")?;
        let tn = third.level(n)?;
        let lhs = ck_rem_u64(ck_mul_u64(3, tn, "audit_third 3*tn")?, modulus, "audit_third lhs")?;
        let rhs = ck_rem_u64(1, modulus, "audit_third rhs")?;
        if lhs == rhs {
            third_spec_levels_verified = ck_add(third_spec_levels_verified, 1, "audit_third ok")?;
        }

        let tn_i64 = ck_i64_from_u64(tn, "audit_third tn_i64")?;
        let approx = DyadicThreadPrefix::from_int(tn_i64, max_n)?;
        let mut all_j_match = true;
        let mut j: usize = 0;
        while j <= n {
            if approx.level(j)? != third.level(j)? {
                all_j_match = false;
                break;
            }
            j = ck_add(j, 1, "audit_third j")?;
        }
        if all_j_match {
            prefix_natural_matches = ck_add(prefix_natural_matches, 1, "audit_third prefix")?;
        }
        n = ck_add(n, 1, "audit_third next_n")?;
    }

    let two_third = third.add(&third)?;
    let three_third = two_third.add(&third)?;
    let three_times_third_equals_one_thread =
        three_third == one_t && third.add(&third.neg()?)? == zero && zero.add(&third)? == third;

    let ints = checked_sym_range_i64(int_bound, "int_bound", 32)?;
    let mut int_hom_pairs_verified: usize = 0;
    let mut int_injective_pairs_verified: usize = 0;
    for &a in &ints {
        let ta = DyadicThreadPrefix::from_int(a, max_n)?;
        let neg_a = ck_neg_i64(a, "audit_third -a")?;
        let t_neg_a = DyadicThreadPrefix::from_int(neg_a, max_n)?;
        if ta.neg()? != t_neg_a || ta.add(&t_neg_a)? != zero {
            return Err(Refused::InvalidModel {
                reason: "intThread negation law failed",
            });
        }
        for &b in &ints {
            let tb = DyadicThreadPrefix::from_int(b, max_n)?;
            let sum_ab = ck_add_i64(a, b, "audit_third a+b")?;
            let t_ab = DyadicThreadPrefix::from_int(sum_ab, max_n)?;
            if ta.add(&tb)? == t_ab && ta.add(&tb)? == tb.add(&ta)? {
                int_hom_pairs_verified = ck_add(int_hom_pairs_verified, 1, "audit_third hom")?;
            }
            if (ta == tb) == (a == b) {
                int_injective_pairs_verified =
                    ck_add(int_injective_pairs_verified, 1, "audit_third inj")?;
            }
        }
    }

    let assoc_lhs = third.add(&one_t)?.add(&two_third)?;
    let assoc_rhs = third.add(&one_t.add(&two_third)?)?;
    if assoc_lhs != assoc_rhs {
        return Err(Refused::InvalidModel {
            reason: "Thread associativity check failed",
        });
    }

    Ok(DyadicThreadAudit {
        max_n,
        third_at_max_n: third.level(max_n)?,
        third_spec_levels_verified,
        three_times_third_equals_one_thread,
        prefix_natural_matches,
        int_hom_pairs_verified,
        int_injective_pairs_verified,
    })
}

/// Per-modulus row comparing discrete vs 2-adic-continuous characters `Hom(Z, Z/M)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModCharRow {
    pub modulus: usize,
    pub discrete_count: usize,
    pub two_adic_count: usize,
    pub expected_two_part: usize,
    pub discrete_only_count: usize,
}

/// Summary of the `M = 1..=max_modulus` 2-adic vs discrete character census (`DER-14703`, `OWE-47`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModCharCensusSummary {
    pub rows: Vec<ModCharRow>,
    pub total_discrete_chars: usize,
    pub total_two_adic_chars: usize,
    pub total_discrete_only_chars: usize,
    pub two_part_formula_matches: usize,
    pub odd_moduli_all_trivial: bool,
    pub mod3_generator_discrete_valid: bool,
    pub mod3_generator_two_adic: bool,
}

/// Compute `2^{v_2(m)}` (the largest power of `2` dividing `m > 0`) using checked arithmetic.
pub fn two_part_of_positive(m: usize) -> Result<usize, Refused> {
    if m == 0 {
        return Err(Refused::InvalidModel {
            reason: "two_part requires positive modulus",
        });
    }
    let mut rem = m;
    let mut two_part: usize = 1;
    while ck_rem(rem, 2, "two_part rem 2")? == 0 {
        rem = ck_div(rem, 2, "two_part div 2")?;
        two_part = ck_mul(two_part, 2, "two_part mul 2")?;
    }
    Ok(two_part)
}

/// Evaluate modular character `chi_{r, M}(x) = (r * x) mod M` on `x : i64`.
pub fn eval_mod_char(modulus: usize, generator_r: usize, x: i64) -> Result<usize, Refused> {
    if modulus == 0 || generator_r >= modulus {
        return Err(Refused::InvalidModel {
            reason: "invalid modular character parameters",
        });
    }
    let m128 = ck_i128_from_usize(modulus, "eval_mod_char m")?;
    let r128 = ck_i128_from_usize(generator_r, "eval_mod_char r")?;
    let x128 = ck_i128_from_i64(x, "eval_mod_char x")?;
    let prod = ck_mul_i128(r128, x128, "eval_mod_char r*x")?;
    let rem = ck_rem_euclid_i128(prod, m128, "eval_mod_char rem")?;
    ck_usize_from_i128(rem, "eval_mod_char usize")
}

/// True iff `chi_{r, M}` vanishes on `2^n Z` for some `0 <= n <= max_dyadic_exp`, refusing when
/// `modulus > MAX_CHAR_MODULUS` or `2^{max_dyadic_exp} < two_part_of_positive(modulus)` cannot
/// certify 2-adic continuity on `Z / modulus`.
pub fn is_two_adic_continuous_mod_char(
    modulus: usize,
    generator_r: usize,
    max_dyadic_exp: u32,
) -> Result<bool, Refused> {
    if modulus == 0 || generator_r >= modulus {
        return Err(Refused::InvalidModel {
            reason: "invalid modular character parameters",
        });
    }
    if modulus > MAX_CHAR_MODULUS {
        return Err(Refused::DomainBound {
            param: "char_modulus",
            given: modulus,
            max: MAX_CHAR_MODULUS,
        });
    }
    if max_dyadic_exp > MAX_CHAR_DYADIC_EXP {
        return Err(Refused::DomainBound {
            param: "max_dyadic_exp",
            given: ck_usize_from_u64(u64::from(max_dyadic_exp), "max_dyadic_exp")?,
            max: ck_usize_from_u64(u64::from(MAX_CHAR_DYADIC_EXP), "MAX_CHAR_DYADIC_EXP")?,
        });
    }
    let two_part = ck_u64_from_usize(two_part_of_positive(modulus)?, "two_adic two_part")?;
    let search_cap = ck_pow2_u64(max_dyadic_exp, "two_adic search_cap")?;
    if search_cap < two_part {
        return Err(Refused::InvalidModel {
            reason: "max_dyadic_exp too small to certify 2-adic continuity for modulus",
        });
    }
    let mut n: u32 = 0;
    loop {
        let pow2_u64 = ck_pow2_u64(n, "two_adic pow2")?;
        let pow2_i64 = ck_i64_from_u64(pow2_u64, "two_adic pow2 i64")?;
        let mut all_vanish = true;
        let mut m_step: usize = 0;
        while m_step < modulus {
            let m_i64 = ck_i64_from_usize(m_step, "two_adic m_i64")?;
            let arg = ck_mul_i64(pow2_i64, m_i64, "two_adic 2^n*m")?;
            if eval_mod_char(modulus, generator_r, arg)? != 0 {
                all_vanish = false;
                break;
            }
            m_step = ck_add(m_step, 1, "two_adic next m")?;
        }
        if all_vanish {
            return Ok(true);
        }
        if n == max_dyadic_exp {
            break;
        }
        n = n.checked_add(1).ok_or(Refused::Overflow {
            op: "two_adic next n",
        })?;
    }
    Ok(false)
}

/// Run the exact `M = 1..=max_modulus` (`1..=16`) census comparing `Hom_2adic(Z, Z/M)` against
/// `Hom_discrete(Z, Z/M)`.
pub fn run_mod_char_census(
    max_modulus: usize,
    max_dyadic_exp: u32,
) -> Result<ModCharCensusSummary, Refused> {
    if max_modulus == 0 {
        return Err(Refused::InvalidModel {
            reason: "max_modulus must be positive",
        });
    }
    if max_modulus > MAX_CHAR_MODULUS {
        return Err(Refused::DomainBound {
            param: "max_modulus",
            given: max_modulus,
            max: MAX_CHAR_MODULUS,
        });
    }
    if max_dyadic_exp > MAX_CHAR_DYADIC_EXP {
        return Err(Refused::DomainBound {
            param: "max_dyadic_exp",
            given: ck_usize_from_u64(u64::from(max_dyadic_exp), "census max_dyadic_exp")?,
            max: ck_usize_from_u64(u64::from(MAX_CHAR_DYADIC_EXP), "census MAX_CHAR_DYADIC_EXP")?,
        });
    }

    let sample_args = checked_sym_range_i64(4, "char_hom_bound", 8)?;
    let mut rows = Vec::with_capacity(max_modulus);
    let mut total_discrete_chars: usize = 0;
    let mut total_two_adic_chars: usize = 0;
    let mut total_discrete_only_chars: usize = 0;
    let mut two_part_formula_matches: usize = 0;
    let mut odd_moduli_all_trivial = true;

    let mut modulus: usize = 1;
    while modulus <= max_modulus {
        let mut discrete_count: usize = 0;
        let mut two_adic_count: usize = 0;
        let mut r: usize = 0;
        while r < modulus {
            // Verify additive homomorphism law on [-4, 4]^2 and vanishing at {0} (discrete continuity).
            if eval_mod_char(modulus, r, 0)? != 0 {
                return Err(Refused::InvalidModel {
                    reason: "character failed to vanish at 0",
                });
            }
            for &a in &sample_args {
                for &b in &sample_args {
                    let ab = ck_add_i64(a, b, "char hom a+b")?;
                    let lhs = eval_mod_char(modulus, r, ab)?;
                    let sum = ck_add(
                        eval_mod_char(modulus, r, a)?,
                        eval_mod_char(modulus, r, b)?,
                        "char hom rhs sum",
                    )?;
                    let rhs = ck_rem(sum, modulus, "char hom rhs mod")?;
                    if lhs != rhs {
                        return Err(Refused::InvalidModel {
                            reason: "character failed additive homomorphism check",
                        });
                    }
                }
            }
            discrete_count = ck_add(discrete_count, 1, "char discrete_count")?;
            if is_two_adic_continuous_mod_char(modulus, r, max_dyadic_exp)? {
                two_adic_count = ck_add(two_adic_count, 1, "char two_adic_count")?;
            }
            r = ck_add(r, 1, "char next_r")?;
        }

        let expected_two_part = two_part_of_positive(modulus)?;
        let discrete_only_count = ck_sub(discrete_count, two_adic_count, "char discrete_only")?;
        if two_adic_count == expected_two_part {
            two_part_formula_matches = ck_add(two_part_formula_matches, 1, "char formula match")?;
        }
        if ck_rem(modulus, 2, "char odd check")? == 1 && two_adic_count != 1 {
            odd_moduli_all_trivial = false;
        }
        total_discrete_chars = ck_add(total_discrete_chars, discrete_count, "char total disc")?;
        total_two_adic_chars = ck_add(total_two_adic_chars, two_adic_count, "char total 2adic")?;
        total_discrete_only_chars = ck_add(
            total_discrete_only_chars,
            discrete_only_count,
            "char total disc_only",
        )?;

        rows.push(ModCharRow {
            modulus,
            discrete_count,
            two_adic_count,
            expected_two_part,
            discrete_only_count,
        });
        modulus = ck_add(modulus, 1, "char next_modulus")?;
    }

    let mod3_generator_discrete_valid = if max_modulus >= 3 {
        eval_mod_char(3, 1, 1)? == 1 && eval_mod_char(3, 1, 0)? == 0
    } else {
        false
    };
    let mod3_generator_two_adic = if max_modulus >= 3 {
        is_two_adic_continuous_mod_char(3, 1, max_dyadic_exp)?
    } else {
        false
    };

    Ok(ModCharCensusSummary {
        rows,
        total_discrete_chars,
        total_two_adic_chars,
        total_discrete_only_chars,
        two_part_formula_matches,
        odd_moduli_all_trivial,
        mod3_generator_discrete_valid,
        mod3_generator_two_adic,
    })
}
