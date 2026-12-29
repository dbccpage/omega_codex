//! DER-14600, DER-14601, DER-14602, and DER-14603. Stage 6 finite checks for
//! inner-separability and `TwoMoves` countermodels (`DER-14600`, retiring
//! `OWE-10304`, `OWE-15`, and `OWE-14` via `NEEDED`), the dephasing-descended
//! Born readout characterization (`DER-14601`, retiring `OWE-10306` via `NEEDED`),
//! quadratic path-sum walk holonomy in Stage 5 `H^1(G; Z)` (`DER-14602`,
//! `DER-347`, `DER-14500`), and the idempotent `Z/2`-linear classical zero-class
//! retraction on contextuality covers (`DER-14603`, `DER-116`, `DER-14501`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.InnerSeparabilityCountermodel`
//!   (`fm/lean/Math/WitnessedDifference/InnerSeparabilityCountermodel.lean`)
//! - `WitnessedDifference.BornReadoutCharacterization`
//!   (`fm/lean/Math/WitnessedDifference/BornReadoutCharacterization.lean`)
//! - `WitnessedDifference.QuadraticPathHolonomy`
//!   (`fm/lean/Math/WitnessedDifference/QuadraticPathHolonomy.lean`)
//! - `WitnessedDifference.ClassicalZeroClassRetract`
//!   (`fm/lean/Math/WitnessedDifference/ClassicalZeroClassRetract.lean`)
//!
//! Legacy source: none. Integers only; zero floats; 100% checked arithmetic,
//! bounds-checked slice indexing, and `try_from` conversions returning [`Refused`].

use crate::spine::information::cohomology_stage5::{
    self, analyze_graph_cohomology, analyze_z2_cech, eval_h1_chord_class, eval_walk_tally,
    solve_exact_potential, solve_z2_target, verify_chord_basis_decomposition, z2_dot,
    DirectedGraph, GraphCohomologyAnalysis, GraphLink, WalkStep, Z2CechSystem, Z2RankAnalysis,
    Z2TargetDecision,
};
use crate::spine::information::observation_identity::{bound_count, witness_count, Report};

/// Maximum absolute coefficient bound accepted by [`run_quad_form_729_census`].
pub const MAX_QUAD_COEFF_BOUND: i64 = 12;
/// Maximum absolute grid evaluation bound accepted by quadratic-form and `TwoMoves` checks.
pub const MAX_GRID_EVAL_BOUND: i64 = 16;
/// Maximum `GaussInt` square matrix dimension accepted by [`GaussMat`].
pub const MAX_GAUSS_MAT_DIM: usize = 6;
/// Maximum state count per slice accepted by [`build_time_sliced_lattice_graph`].
pub const MAX_SLICE_STATES: usize = 7;
/// Maximum step count accepted by [`build_time_sliced_lattice_graph`].
pub const MAX_SLICE_STEPS: usize = 4;
/// Maximum context count accepted by exhaustive [`exhaust_classical_retraction_census`]
/// (`2^7 = 128` targets, `128^2 = 16,384` pairs for exact `F_2`-linearity verification).
pub const MAX_EXHAUSTIVE_RETRACT_CTXS: usize = 7;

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

/// Checked `i128 -> i64` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i64_from_i128(val: i128, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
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

#[inline(always)]
fn mat_get<T: Copy>(
    mat: &[Vec<T>],
    row: usize,
    col: usize,
    reason: &'static str,
) -> Result<T, Refused> {
    let r = mat.get(row).ok_or(Refused::InvalidModel { reason })?;
    r.get(col).copied().ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn mat_set<T>(
    mat: &mut [Vec<T>],
    row: usize,
    col: usize,
    val: T,
    reason: &'static str,
) -> Result<(), Refused> {
    let r = mat.get_mut(row).ok_or(Refused::InvalidModel { reason })?;
    let slot = r.get_mut(col).ok_or(Refused::InvalidModel { reason })?;
    let _ = std::mem::replace(slot, val);
    Ok(())
}

// ============================================================================
// 1. Quadratic Form & TwoMoves Countermodel Census (`DER-14600`)
// ============================================================================

/// Binary integer quadratic form `qf(a, d, c)(m, n) = a m^2 + d m n + c n^2`
/// (`DER-12301`, `DER-12304`, `DER-14600`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntQuadForm {
    pub a: i64,
    pub d: i64,
    pub c: i64,
}

impl IntQuadForm {
    /// Evaluate `a m^2 + d m n + c n^2` with checked `i64` arithmetic.
    pub fn eval(&self, m: i64, n: i64) -> Result<i64, Refused> {
        let m2 = ck_mul_i64(m, m, "qf m^2")?;
        let mn = ck_mul_i64(m, n, "qf m*n")?;
        let n2 = ck_mul_i64(n, n, "qf n^2")?;
        let t1 = ck_mul_i64(self.a, m2, "qf a*m^2")?;
        let t2 = ck_mul_i64(self.d, mn, "qf d*m*n")?;
        let t3 = ck_mul_i64(self.c, n2, "qf c*n^2")?;
        let s12 = ck_add_i64(t1, t2, "qf t1+t2")?;
        ck_add_i64(s12, t3, "qf sum")
    }

    /// Two-sector separable readout `R(s1, s2) = qf(s1) + qf(s2)`.
    pub fn outer_eval(&self, s1: (i64, i64), s2: (i64, i64)) -> Result<i64, Refused> {
        let v1 = self.eval(s1.0, s1.1)?;
        let v2 = self.eval(s2.0, s2.1)?;
        ck_add_i64(v1, v2, "qf outer_eval")
    }

    /// Evaluate `4 a c - d^2`.
    pub fn four_ac_minus_d_sq(&self) -> Result<i64, Refused> {
        let four_a = ck_mul_i64(4, self.a, "qf 4*a")?;
        let four_ac = ck_mul_i64(four_a, self.c, "qf 4*a*c")?;
        let d2 = ck_mul_i64(self.d, self.d, "qf d^2")?;
        ck_sub_i64(four_ac, d2, "qf 4ac - d^2")
    }

    /// Exact positive semidefiniteness `a >= 0 && c >= 0 && 4 a c - d^2 >= 0` (`DER-12301`).
    pub fn is_psd(&self) -> Result<bool, Refused> {
        if self.a < 0 || self.c < 0 {
            return Ok(false);
        }
        Ok(self.four_ac_minus_d_sq()? >= 0)
    }

    /// Strict positive definiteness `a > 0 && c > 0 && 4 a c - d^2 > 0`.
    pub fn is_strictly_pd(&self) -> Result<bool, Refused> {
        if self.a <= 0 || self.c <= 0 {
            return Ok(false);
        }
        Ok(self.four_ac_minus_d_sq()? > 0)
    }

    /// Algebraic inner `MLaw`: `qf(m + n, m - n) == 2 qf(m, n)` iff `c == a - d` (`DER-12304`).
    pub fn has_mlaw(&self) -> Result<bool, Refused> {
        Ok(self.c == ck_sub_i64(self.a, self.d, "qf a - d")?)
    }

    /// Unit-atom calibration `qf(1, 0) == 1` (`a == 1`).
    pub fn has_unit_atom(&self) -> bool {
        self.a == 1
    }

    /// Exact `CoprimeCount` (`UnitCalibration.CoprimeCount`): nonnegative on all of `Z^2`
    /// (`is_psd`) and `gcd(|a|, |d|, |c|) == 1`.
    pub fn has_coprime_count(&self) -> Result<bool, Refused> {
        if !self.is_psd()? {
            return Ok(false);
        }
        let gad = ck_gcd_i64(self.a, self.d, "qf gcd(a,d)")?;
        let gadc = ck_gcd_i64(gad, self.c, "qf gcd(a,d,c)")?;
        Ok(gadc == 1)
    }

    /// Inner `Split` (`qf(m, n) == qf(m, 0) + qf(0, n)` for all `m, n`): `d == 0`.
    pub fn is_split_diagonal(&self) -> bool {
        self.d == 0
    }

    /// Isotropic split square (`d == 0 && a == c`, i.e. `a (m^2 + n^2)`).
    pub fn is_isotropic_split(&self) -> bool {
        self.d == 0 && self.a == self.c
    }
}

/// Coupled countermodel `q_coupled(m, n) = m^2 - m n + 2 n^2` (`(A, D, C) = (1, -1, 2)`),
/// retiring `OWE-10304` (`inner_separability_terms`) via `NEEDED DER-14600`.
pub fn q_coupled_form() -> Result<IntQuadForm, Refused> {
    let neg_one = ck_sub_i64(0, 1, "q_coupled d")?;
    Ok(IntQuadForm {
        a: 1,
        d: neg_one,
        c: 2,
    })
}

/// Verify the completion-of-square identity `4 * q_coupled(m, n) == (2 m - n)^2 + 7 n^2`
/// and strict positivity off `(0, 0)` across `[-bound, bound]^2`.
pub fn verify_q_coupled_sq_completion(bound: i64) -> Result<usize, Refused> {
    let q = q_coupled_form()?;
    let grid = checked_sym_range_i64(bound, "bound", MAX_GRID_EVAL_BOUND)?;
    let mut checked_points: usize = 0;
    for m in grid.iter().copied() {
        for n in grid.iter().copied() {
            let val = q.eval(m, n)?;
            let lhs = ck_mul_i64(4, val, "4 * q_coupled")?;
            let two_m = ck_mul_i64(2, m, "2 * m")?;
            let diff = ck_sub_i64(two_m, n, "2*m - n")?;
            let sq1 = ck_mul_i64(diff, diff, "(2*m - n)^2")?;
            let n2 = ck_mul_i64(n, n, "n^2")?;
            let seven_n2 = ck_mul_i64(7, n2, "7 * n^2")?;
            let rhs = ck_add_i64(sq1, seven_n2, "sq1 + 7*n^2")?;
            if lhs != rhs {
                return Err(Refused::InvalidModel {
                    reason: "4 * q_coupled completion-of-square mismatch",
                });
            }
            if m == 0 && n == 0 {
                if val != 0 {
                    return Err(Refused::InvalidModel {
                        reason: "q_coupled(0, 0) must vanish",
                    });
                }
            } else if val <= 0 {
                return Err(Refused::InvalidModel {
                    reason: "q_coupled failed strict positivity off (0, 0)",
                });
            }
            checked_points = ck_add(checked_points, 1, "q_coupled point count")?;
        }
    }
    Ok(checked_points)
}

/// Summary of the exhaustive `729`-form quadratic census on `[-coeff_bound, coeff_bound]^3`
/// (`DER-14600`, `DER-14601`, `OWE-10304`, `OWE-10306`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadFormCensusSummary {
    pub coeff_bound: i64,
    pub eval_bound: i64,
    pub total_forms: usize,
    pub psd_count: usize,
    pub grid_nonneg_count: usize,
    pub grid_nonneg_non_psd_forms: Vec<(i64, i64, i64)>,
    pub strictly_pd_count: usize,
    pub mlaw_count: usize,
    pub raw_gcd_one_count: usize,
    pub psd_and_coprime_count: usize,
    pub pd_and_coprime_count: usize,
    pub mlaw_and_unit_atom_count: usize,
    pub psd_and_mlaw_count: usize,
    pub pd_and_mlaw_count: usize,
    pub psd_mlaw_and_coprime_count: usize,
    pub pd_mlaw_and_coprime_count: usize,
    pub psd_mlaw_and_unit_atom_count: usize,
    pub split_diagonal_count: usize,
    pub isotropic_split_count: usize,
    pub psd_split_and_mlaw_count: usize,
    pub psd_split_mlaw_and_coprime_survivors: Vec<(i64, i64, i64)>,
    pub psd_mlaw_unit_non_split_survivors: Vec<(i64, i64, i64)>,
    pub psd_mlaw_coprime_non_split_survivors: Vec<(i64, i64, i64)>,
    pub slot_disjoint_iff_split_matches: usize,
    pub outer_keeps_matches: usize,
}

/// Exhaustively scan all `(2 * coeff_bound + 1)^3` integer binary quadratic forms
/// (`729` forms for `coeff_bound = 4`) over grid `[-eval_bound, eval_bound]^2`
/// (`81` points for `eval_bound = 4`), cross-checking algebraic laws against grid behavior.
pub fn run_quad_form_729_census(
    coeff_bound: i64,
    eval_bound: i64,
) -> Result<QuadFormCensusSummary, Refused> {
    let coeffs = checked_sym_range_i64(coeff_bound, "coeff_bound", MAX_QUAD_COEFF_BOUND)?;
    let grid = checked_sym_range_i64(eval_bound, "eval_bound", MAX_GRID_EVAL_BOUND)?;
    let small_grid = checked_sym_range_i64(2, "small_grid", MAX_GRID_EVAL_BOUND)?;

    let mut total_forms: usize = 0;
    let mut psd_count: usize = 0;
    let mut grid_nonneg_count: usize = 0;
    let mut grid_nonneg_non_psd_forms = Vec::new();
    let mut strictly_pd_count: usize = 0;
    let mut mlaw_count: usize = 0;
    let mut raw_gcd_one_count: usize = 0;
    let mut psd_and_coprime_count: usize = 0;
    let mut pd_and_coprime_count: usize = 0;
    let mut mlaw_and_unit_atom_count: usize = 0;
    let mut psd_and_mlaw_count: usize = 0;
    let mut pd_and_mlaw_count: usize = 0;
    let mut psd_mlaw_and_coprime_count: usize = 0;
    let mut pd_mlaw_and_coprime_count: usize = 0;
    let mut psd_mlaw_and_unit_atom_count: usize = 0;
    let mut split_diagonal_count: usize = 0;
    let mut isotropic_split_count: usize = 0;
    let mut psd_split_and_mlaw_count: usize = 0;
    let mut psd_split_mlaw_and_coprime_survivors = Vec::new();
    let mut psd_mlaw_unit_non_split_survivors = Vec::new();
    let mut psd_mlaw_coprime_non_split_survivors = Vec::new();
    let mut slot_disjoint_iff_split_matches: usize = 0;
    let mut outer_keeps_matches: usize = 0;

    for a in coeffs.iter().copied() {
        for d in coeffs.iter().copied() {
            for c in coeffs.iter().copied() {
                total_forms = ck_add(total_forms, 1, "census total_forms")?;
                let qf = IntQuadForm { a, d, c };

                let psd = qf.is_psd()?;
                let pd = qf.is_strictly_pd()?;
                let mlaw = qf.has_mlaw()?;
                let unit_atom = qf.has_unit_atom();
                let coprime = qf.has_coprime_count()?;
                let raw_gcd = ck_gcd_i64(ck_gcd_i64(a, d, "raw gcd ad")?, c, "raw gcd adc")?;
                let split_diag = qf.is_split_diagonal();
                let iso_split = qf.is_isotropic_split();

                let mut grid_nonneg = true;
                let mut grid_mlaw = true;
                let mut grid_split = true;
                let mut grid_gcd: i64 = 0;
                for m in grid.iter().copied() {
                    for n in grid.iter().copied() {
                        let v = qf.eval(m, n)?;
                        if v < 0 {
                            grid_nonneg = false;
                        }
                        grid_gcd = ck_gcd_i64(grid_gcd, v, "census grid_gcd")?;
                        let mp = ck_add_i64(m, n, "census m+n")?;
                        let mm = ck_sub_i64(m, n, "census m-n")?;
                        let lhs = qf.eval(mp, mm)?;
                        let rhs = ck_mul_i64(2, v, "census 2*qf")?;
                        if lhs != rhs {
                            grid_mlaw = false;
                        }
                        let sm = qf.eval(m, 0)?;
                        let sn = qf.eval(0, n)?;
                        if v != ck_add_i64(sm, sn, "census split sum")? {
                            grid_split = false;
                        }
                    }
                }

                // Cross-check grid MLaw, Split, and gcd against exact algebraic characterizations.
                if eval_bound >= 1 && (grid_mlaw != mlaw || grid_split != split_diag) {
                    return Err(Refused::InvalidModel {
                        reason: "grid MLaw or Split disagreed with algebraic condition",
                    });
                }
                if eval_bound >= 1 && psd && ((grid_gcd == 1) != coprime) {
                    return Err(Refused::InvalidModel {
                        reason: "grid gcd == 1 disagreed with CoprimeCount on PSD form",
                    });
                }
                if psd && !grid_nonneg {
                    return Err(Refused::InvalidModel {
                        reason: "algebraic PSD form took a negative value on grid",
                    });
                }

                // Check `SlotDisjointAdd` and outer `Keeps` on `[-2, 2]^2 x [-2, 2]^2`.
                let mut slot_disjoint_ok = true;
                let mut outer_keeps_ok = true;
                for x0 in small_grid.iter().copied() {
                    for x1 in small_grid.iter().copied() {
                        for y0 in small_grid.iter().copied() {
                            for y1 in small_grid.iter().copied() {
                                let disj = (x0 == 0 || y0 == 0) && (x1 == 0 || y1 == 0);
                                let sx = ck_add_i64(x0, y0, "disj x0+y0")?;
                                let sy = ck_add_i64(x1, y1, "disj x1+y1")?;
                                if disj {
                                    let qsum = qf.eval(sx, sy)?;
                                    let qparts =
                                        ck_add_i64(qf.eval(x0, x1)?, qf.eval(y0, y1)?, "disj q+q")?;
                                    if qsum != qparts {
                                        slot_disjoint_ok = false;
                                    }
                                }
                                let dx = ck_sub_i64(x0, y0, "outer x0-y0")?;
                                let dy = ck_sub_i64(x1, y1, "outer x1-y1")?;
                                let mixed_outer = qf.outer_eval((sx, sy), (dx, dy))?;
                                let two_outer =
                                    ck_mul_i64(2, qf.outer_eval((x0, x1), (y0, y1))?, "2*outer")?;
                                if mixed_outer != two_outer {
                                    outer_keeps_ok = false;
                                }
                            }
                        }
                    }
                }
                if slot_disjoint_ok == split_diag {
                    slot_disjoint_iff_split_matches = ck_add(
                        slot_disjoint_iff_split_matches,
                        1,
                        "slot_disjoint_iff_split_matches",
                    )?;
                }
                if outer_keeps_ok {
                    outer_keeps_matches =
                        ck_add(outer_keeps_matches, 1, "outer_keeps_matches")?;
                }

                if raw_gcd == 1 {
                    raw_gcd_one_count = ck_add(raw_gcd_one_count, 1, "raw_gcd_one_count")?;
                }
                if psd {
                    psd_count = ck_add(psd_count, 1, "psd_count")?;
                    if coprime {
                        psd_and_coprime_count =
                            ck_add(psd_and_coprime_count, 1, "psd_and_coprime_count")?;
                    }
                }
                if grid_nonneg {
                    grid_nonneg_count = ck_add(grid_nonneg_count, 1, "grid_nonneg_count")?;
                    if !psd {
                        grid_nonneg_non_psd_forms.push((a, d, c));
                    }
                }
                if pd {
                    strictly_pd_count = ck_add(strictly_pd_count, 1, "strictly_pd_count")?;
                    if coprime {
                        pd_and_coprime_count =
                            ck_add(pd_and_coprime_count, 1, "pd_and_coprime_count")?;
                    }
                    if mlaw {
                        pd_and_mlaw_count = ck_add(pd_and_mlaw_count, 1, "pd_and_mlaw_count")?;
                        if coprime {
                            pd_mlaw_and_coprime_count =
                                ck_add(pd_mlaw_and_coprime_count, 1, "pd_mlaw_and_coprime_count")?;
                        }
                    }
                }
                if mlaw {
                    mlaw_count = ck_add(mlaw_count, 1, "mlaw_count")?;
                    if unit_atom {
                        mlaw_and_unit_atom_count =
                            ck_add(mlaw_and_unit_atom_count, 1, "mlaw_and_unit_atom_count")?;
                    }
                }
                if psd && mlaw {
                    psd_and_mlaw_count = ck_add(psd_and_mlaw_count, 1, "psd_and_mlaw_count")?;
                    if coprime {
                        psd_mlaw_and_coprime_count =
                            ck_add(psd_mlaw_and_coprime_count, 1, "psd_mlaw_and_coprime_count")?;
                        if !split_diag {
                            psd_mlaw_coprime_non_split_survivors.push((a, d, c));
                        }
                    }
                    if unit_atom {
                        psd_mlaw_and_unit_atom_count = ck_add(
                            psd_mlaw_and_unit_atom_count,
                            1,
                            "psd_mlaw_and_unit_atom_count",
                        )?;
                        if !split_diag {
                            psd_mlaw_unit_non_split_survivors.push((a, d, c));
                        }
                    }
                }
                if split_diag {
                    split_diagonal_count =
                        ck_add(split_diagonal_count, 1, "split_diagonal_count")?;
                }
                if iso_split {
                    isotropic_split_count =
                        ck_add(isotropic_split_count, 1, "isotropic_split_count")?;
                }
                if psd && split_diag && mlaw {
                    psd_split_and_mlaw_count =
                        ck_add(psd_split_and_mlaw_count, 1, "psd_split_and_mlaw_count")?;
                    if coprime {
                        psd_split_mlaw_and_coprime_survivors.push((a, d, c));
                    }
                }
            }
        }
    }

    Ok(QuadFormCensusSummary {
        coeff_bound,
        eval_bound,
        total_forms,
        psd_count,
        grid_nonneg_count,
        grid_nonneg_non_psd_forms,
        strictly_pd_count,
        mlaw_count,
        raw_gcd_one_count,
        psd_and_coprime_count,
        pd_and_coprime_count,
        mlaw_and_unit_atom_count,
        psd_and_mlaw_count,
        pd_and_mlaw_count,
        psd_mlaw_and_coprime_count,
        pd_mlaw_and_coprime_count,
        psd_mlaw_and_unit_atom_count,
        split_diagonal_count,
        isotropic_split_count,
        psd_split_and_mlaw_count,
        psd_split_mlaw_and_coprime_survivors,
        psd_mlaw_unit_non_split_survivors,
        psd_mlaw_coprime_non_split_survivors,
        slot_disjoint_iff_split_matches,
        outer_keeps_matches,
    })
}

/// Bridge report comparing `DER-13001` count-once duplicate idempotence (`witness_count`)
/// against `MixLaw(2, 1)` under both Guard A (unconstrained distinct-origin encoding) and
/// Guard B (carrier-doubling invariance `f(2 z) = f(z)`, where `M(M z) = 2 z` blocks two-step
/// `MixLaw(2, 1)` on every nonzero state while permitting one-step coincidence; `DER-14600`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ObservationMixingBridgeReport {
    pub single_origin_witness_count: usize,
    pub duplicated_witness_count: usize,
    pub duplicated_bound_count: usize,
    pub duplicate_idempotent: bool,
    pub guard_a_distinct_origin_encoding_keeps_mlaw: bool,
    pub guard_b_one_step_nonzero_slots_holds_at_unit: bool,
    pub guard_b_two_step_doubling_obstructs_nonzero: bool,
}

/// Verify on `DER-13001` bound reports:
/// 1. List-level duplicate-idempotence: `witness_count([r, r_relayed]) == witness_count([r]) == 1`
///    while `bound_count == 2`.
/// 2. Guard A (`#125`): without a carrier-doubling term `f(2 z) = f(z)`, an unconstrained
///    encoding issuing `q_coupled(z)` distinct origins satisfies `witness_count == q_coupled(z)`
///    and hence keeps `MixLaw(2, 1)`.
/// 3. Guard B (`#125`): under carrier-doubling invariance `f(2 z) = f(z)` (e.g. counting
///    occupied nonzero coordinates `(m != 0) + (n != 0)`), one mixing step `f(M(1,0)) = f(1,1) = 2 = 2 f(1,0)`
///    can hold at `(1, 0)`, whereas two steps `M(M z) = 2 z` force `f(2 z) = f(z)` vs `4 f(z)`,
///    refuting global `MixLaw(2, 1)` on every nonzero state (`1 != 4` at `M(1, 1) = (2, 0)`).
pub fn verify_observation_identity_vs_mixing() -> Result<ObservationMixingBridgeReport, Refused> {
    let r0 = Report {
        tag: "t0".to_string(),
        subject: "slot".to_string(),
        predicate: "active".to_string(),
        span: Some((0, 4)),
        lineage: vec!["orig_7".to_string()],
    };
    let r0_dup = Report {
        tag: "t1".to_string(),
        subject: "slot".to_string(),
        predicate: "active".to_string(),
        span: Some((0, 4)),
        lineage: vec!["relay_1".to_string(), "orig_7".to_string()],
    };
    let single = [r0.clone()];
    let doubled = [r0, r0_dup];
    let c1 = witness_count("slot", "active", &single);
    let c2 = witness_count("slot", "active", &doubled);
    let b2 = bound_count("slot", "active", &doubled);

    // Guard A: distinct-origin encoding of size `q_coupled(z)` across `z in [-2, 2]^2`
    // vs `M(z) = (m + n, m - n)` (25 grid points, including `(1, 0) -> (1, 1)`).
    let qc = q_coupled_form()?;
    let grid2 = checked_sym_range_i64(2, "guard_a_grid", MAX_GRID_EVAL_BOUND)?;
    let distinct_origin_reports = |tag_prefix: &str, count: usize| -> Vec<Report> {
        let mut reps = Vec::with_capacity(count);
        for idx in 0..count {
            reps.push(Report {
                tag: format!("{tag_prefix}_{idx}"),
                subject: "slot".to_string(),
                predicate: "active".to_string(),
                span: Some((0, 4)),
                lineage: vec![format!("orig_{idx}")],
            });
        }
        reps
    };
    let mut guard_a_ok = true;
    for m in grid2.iter().copied() {
        for n in grid2.iter().copied() {
            let n_z = ck_usize_from_i64(qc.eval(m, n)?, "guard_a n_z")?;
            let mp = ck_add_i64(m, n, "guard_a m+n")?;
            let mn = ck_sub_i64(m, n, "guard_a m-n")?;
            let n_mz = ck_usize_from_i64(qc.eval(mp, mn)?, "guard_a n_mz")?;
            let wc_z = witness_count("slot", "active", &distinct_origin_reports("a", n_z));
            let wc_mz = witness_count("slot", "active", &distinct_origin_reports("b", n_mz));
            if wc_mz != ck_mul(2, wc_z, "guard_a 2*wc_z")? {
                guard_a_ok = false;
            }
        }
    }

    // Guard B: occupied-coordinate origin encoding (`orig_re` if `m != 0`, `orig_im` if `n != 0`),
    // which satisfies `f(2 z) = f(z)` for every `z`:
    let occ_count = |m: i64, n: i64| -> usize {
        let mut reps = Vec::new();
        if m != 0 {
            reps.push(Report {
                tag: "re".to_string(),
                subject: "slot".to_string(),
                predicate: "active".to_string(),
                span: Some((0, 4)),
                lineage: vec!["orig_re".to_string()],
            });
        }
        if n != 0 {
            reps.push(Report {
                tag: "im".to_string(),
                subject: "slot".to_string(),
                predicate: "active".to_string(),
                span: Some((0, 4)),
                lineage: vec!["orig_im".to_string()],
            });
        }
        witness_count("slot", "active", &reps)
    };
    let f_10 = occ_count(1, 0);
    let f_11 = occ_count(1, 1);
    let f_20 = occ_count(2, 0);
    let step1_holds = f_11 == ck_mul(2, f_10, "guard_b 2*f_10")?;
    let step2_obstructs = f_20 == f_10 && f_10 > 0 && f_20 != ck_mul(4, f_10, "guard_b 4*f_10")?;

    Ok(ObservationMixingBridgeReport {
        single_origin_witness_count: c1,
        duplicated_witness_count: c2,
        duplicated_bound_count: b2,
        duplicate_idempotent: c1 == c2 && b2 == 2,
        guard_a_distinct_origin_encoding_keeps_mlaw: guard_a_ok,
        guard_b_one_step_nonzero_slots_holds_at_unit: step1_holds,
        guard_b_two_step_doubling_obstructs_nonzero: step2_obstructs,
    })
}

/// Checked `L1` cost `|a| + |b|` on `Int x Int` (`DER-14600` `l1PairComparison`).
pub fn l1_pair_cost(u: (i64, i64)) -> Result<i64, Refused> {
    let a = ck_abs_i64(u.0, "l1_pair_cost |a|")?;
    let b = ck_abs_i64(u.1, "l1_pair_cost |b|")?;
    ck_add_i64(a, b, "l1_pair_cost sum")
}

/// Checked squared `L1` cost `N(u) = (|u.0| + |u.1|)^2` (`TwoMoves.Comparison.N`).
pub fn l1_pair_sq_cost(u: (i64, i64)) -> Result<i64, Refused> {
    let c = l1_pair_cost(u)?;
    ck_mul_i64(c, c, "l1_pair_sq_cost c^2")
}

#[inline(always)]
fn pair_add(u: (i64, i64), v: (i64, i64)) -> Result<(i64, i64), Refused> {
    Ok((
        ck_add_i64(u.0, v.0, "pair_add .0")?,
        ck_add_i64(u.1, v.1, "pair_add .1")?,
    ))
}

#[inline(always)]
fn pair_neg(u: (i64, i64)) -> Result<(i64, i64), Refused> {
    Ok((
        ck_neg_i64(u.0, "pair_neg .0")?,
        ck_neg_i64(u.1, "pair_neg .1")?,
    ))
}

#[inline(always)]
fn pair_sub(u: (i64, i64), v: (i64, i64)) -> Result<(i64, i64), Refused> {
    pair_add(u, pair_neg(v)?)
}

#[inline(always)]
fn pair_smul(s: i64, u: (i64, i64)) -> Result<(i64, i64), Refused> {
    Ok((
        ck_mul_i64(s, u.0, "pair_smul .0")?,
        ck_mul_i64(s, u.1, "pair_smul .1")?,
    ))
}

/// Check `TwoMoves` probe independence `q^2 * N(u) <= N(q u + p v)` across
/// `p in [-scalar_bound, scalar_bound]` and `q in 1..=scalar_bound`, returning
/// `(holds_on_all, pairs_checked, failure_count)`.
pub fn check_l1_probe_indep_grid(
    u: (i64, i64),
    v: (i64, i64),
    scalar_bound: i64,
) -> Result<(bool, usize, usize), Refused> {
    if scalar_bound < 1 {
        return Err(Refused::InvalidModel {
            reason: "scalar_bound must be at least 1",
        });
    }
    let p_grid = checked_sym_range_i64(scalar_bound, "scalar_bound", MAX_GRID_EVAL_BOUND)?;
    let q_max = ck_usize_from_i64(scalar_bound, "probe_indep q_max")?;
    let nu = l1_pair_sq_cost(u)?;
    let mut pairs_checked: usize = 0;
    let mut failures: usize = 0;
    for q_idx in 1..=q_max {
        let q = ck_i64_from_usize(q_idx, "probe_indep q")?;
        let q2 = ck_mul_i64(q, q, "probe_indep q^2")?;
        let lhs = ck_mul_i64(q2, nu, "probe_indep q^2*N(u)")?;
        let qu = pair_smul(q, u)?;
        for p in p_grid.iter().copied() {
            let pv = pair_smul(p, v)?;
            let comb = pair_add(qu, pv)?;
            let rhs = l1_pair_sq_cost(comb)?;
            pairs_checked = ck_add(pairs_checked, 1, "probe_indep count")?;
            if lhs > rhs {
                failures = ck_add(failures, 1, "probe_indep fail")?;
            }
        }
    }
    Ok((failures == 0, pairs_checked, failures))
}

/// Finite replay summary for `l1PairComparison` (`DER-14600`, retiring `OWE-15` and `OWE-14`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct L1PairTwoMovesReport {
    pub comparison_laws_verified: bool,
    pub unit_capacity_lhs: i64,
    pub unit_capacity_rhs: i64,
    pub unit_capacity_defect: i64,
    pub grid_capacity_failures: usize,
    pub grid_pair_total: usize,
    pub forward_probe_indep_u_v: bool,
    pub forward_probe_pairs_checked: usize,
    pub forward_probe_failures: usize,
    pub reverse_probe_indep_v_u: bool,
    pub reverse_probe_failures: usize,
    pub reverse_witness_lhs: i64,
    pub reverse_witness_rhs: i64,
    pub grid_reciprocity_failures: usize,
}

/// Replay `l1PairComparison` on `Int x Int`, verifying all `TwoMoves.Comparison` laws,
/// the `+4` `CapacityConservation` defect at `u = (1, 0), v = (0, 1)` (`OWE-15`), and
/// the asymmetric `Reciprocity` failure at `u = (1, 0), v = (1, -1)` over
/// `-scalar_bound <= p <= scalar_bound, 1 <= q <= scalar_bound` (`OWE-14`).
pub fn replay_l1_pair_two_moves(
    vec_bound: i64,
    scalar_bound: i64,
) -> Result<L1PairTwoMovesReport, Refused> {
    if scalar_bound < 1 {
        return Err(Refused::InvalidModel {
            reason: "scalar_bound must be at least 1",
        });
    }
    let coords = checked_sym_range_i64(vec_bound, "vec_bound", 4)?;
    let scalars = checked_sym_range_i64(scalar_bound, "scalar_bound", MAX_GRID_EVAL_BOUND)?;
    let mut vecs = Vec::with_capacity(ck_mul(coords.len(), coords.len(), "vecs cap")?);
    for a in coords.iter().copied() {
        for b in coords.iter().copied() {
            vecs.push((a, b));
        }
    }

    let zero = (0_i64, 0_i64);
    let neg_one = ck_sub_i64(0, 1, "two_moves -1")?;
    let mut laws_ok = l1_pair_cost(zero)? == 0;

    for u in vecs.iter().copied() {
        let cu = l1_pair_cost(u)?;
        let nu = pair_neg(u)?;
        let du = pair_add(u, u)?;
        if cu < 0
            || pair_add(zero, u)? != u
            || pair_add(u, zero)? != u
            || pair_add(u, nu)? != zero
            || pair_add(nu, u)? != zero
            || pair_neg(nu)? != u
            || pair_smul(0, u)? != zero
            || pair_smul(1, u)? != u
            || pair_smul(neg_one, u)? != nu
            || l1_pair_cost(nu)? != cu
            || l1_pair_cost(du)? != ck_mul_i64(2, cu, "2*cost(u)")?
        {
            laws_ok = false;
        }
        for a in scalars.iter().copied() {
            for b in scalars.iter().copied() {
                let ab = ck_add_i64(a, b, "smul a+b")?;
                if pair_smul(ab, u)? != pair_add(pair_smul(a, u)?, pair_smul(b, u)?)? {
                    laws_ok = false;
                }
            }
        }
        for v in vecs.iter().copied() {
            if pair_add(u, v)? != pair_add(v, u)?
                || pair_neg(pair_add(u, v)?)? != pair_add(nu, pair_neg(v)?)?
            {
                laws_ok = false;
            }
            for w in vecs.iter().copied() {
                if pair_add(pair_add(u, v)?, w)? != pair_add(u, pair_add(v, w)?)? {
                    laws_ok = false;
                }
            }
        }
    }

    let u_cap = (1_i64, 0_i64);
    let v_cap = (0_i64, 1_i64);
    let unit_capacity_lhs = ck_add_i64(
        l1_pair_sq_cost(pair_add(u_cap, v_cap)?)?,
        l1_pair_sq_cost(pair_sub(u_cap, v_cap)?)?,
        "cap lhs",
    )?;
    let unit_capacity_rhs = ck_mul_i64(
        2,
        ck_add_i64(l1_pair_sq_cost(u_cap)?, l1_pair_sq_cost(v_cap)?, "N(u)+N(v)")?,
        "cap rhs",
    )?;
    let unit_capacity_defect = ck_sub_i64(unit_capacity_lhs, unit_capacity_rhs, "cap defect")?;

    let mut grid_capacity_failures: usize = 0;
    let mut grid_reciprocity_failures: usize = 0;
    let mut grid_pair_total: usize = 0;
    for u in vecs.iter().copied() {
        for v in vecs.iter().copied() {
            grid_pair_total = ck_add(grid_pair_total, 1, "grid_pair_total")?;
            let lhs = ck_add_i64(
                l1_pair_sq_cost(pair_add(u, v)?)?,
                l1_pair_sq_cost(pair_sub(u, v)?)?,
                "grid cap lhs",
            )?;
            let rhs = ck_mul_i64(
                2,
                ck_add_i64(l1_pair_sq_cost(u)?, l1_pair_sq_cost(v)?, "grid Nu+Nv")?,
                "grid cap rhs",
            )?;
            if lhs != rhs {
                grid_capacity_failures = ck_add(grid_capacity_failures, 1, "grid cap fail")?;
            }
            let (fwd, _, _) = check_l1_probe_indep_grid(u, v, scalar_bound)?;
            if fwd {
                let (rev, _, _) = check_l1_probe_indep_grid(v, u, scalar_bound)?;
                if !rev {
                    grid_reciprocity_failures =
                        ck_add(grid_reciprocity_failures, 1, "grid recip fail")?;
                }
            }
        }
    }

    let u_rec = (1_i64, 0_i64);
    let v_rec = (1_i64, neg_one);
    let (forward_probe_indep_u_v, forward_probe_pairs_checked, forward_probe_failures) =
        check_l1_probe_indep_grid(u_rec, v_rec, scalar_bound)?;
    let (reverse_probe_indep_v_u, _, reverse_probe_failures) =
        check_l1_probe_indep_grid(v_rec, u_rec, scalar_bound)?;
    let reverse_witness_lhs = l1_pair_sq_cost(v_rec)?;
    let reverse_witness_rhs =
        l1_pair_sq_cost(pair_add(pair_smul(1, v_rec)?, pair_smul(neg_one, u_rec)?)?)?;

    Ok(L1PairTwoMovesReport {
        comparison_laws_verified: laws_ok,
        unit_capacity_lhs,
        unit_capacity_rhs,
        unit_capacity_defect,
        grid_capacity_failures,
        grid_pair_total,
        forward_probe_indep_u_v,
        forward_probe_pairs_checked,
        forward_probe_failures,
        reverse_probe_indep_v_u,
        reverse_probe_failures,
        reverse_witness_lhs,
        reverse_witness_rhs,
        grid_reciprocity_failures,
    })
}

// ============================================================================
// 2. Born Readout Dephasing & Calibration Census (`DER-14601`, `OWE-10306`)
// ============================================================================

/// Checked Gaussian integer `re + i im` over `i128` (`DER-12400`, `DER-14601`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedGaussInt {
    pub re: i128,
    pub im: i128,
}

impl CheckedGaussInt {
    pub const ZERO: Self = Self { re: 0, im: 0 };
    pub const ONE: Self = Self { re: 1, im: 0 };
    pub const I_UNIT: Self = Self { re: 0, im: 1 };

    pub const fn new(re: i128, im: i128) -> Self {
        Self { re, im }
    }

    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            re: ck_add_i128(self.re, rhs.re, "gauss add re")?,
            im: ck_add_i128(self.im, rhs.im, "gauss add im")?,
        })
    }

    pub fn sub(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            re: ck_sub_i128(self.re, rhs.re, "gauss sub re")?,
            im: ck_sub_i128(self.im, rhs.im, "gauss sub im")?,
        })
    }

    pub fn mul(self, rhs: Self) -> Result<Self, Refused> {
        let ac = ck_mul_i128(self.re, rhs.re, "gauss mul ac")?;
        let bd = ck_mul_i128(self.im, rhs.im, "gauss mul bd")?;
        let ad = ck_mul_i128(self.re, rhs.im, "gauss mul ad")?;
        let bc = ck_mul_i128(self.im, rhs.re, "gauss mul bc")?;
        Ok(Self {
            re: ck_sub_i128(ac, bd, "gauss mul re")?,
            im: ck_add_i128(ad, bc, "gauss mul im")?,
        })
    }

    pub fn conj(self) -> Result<Self, Refused> {
        Ok(Self {
            re: self.re,
            im: ck_neg_i128(self.im, "gauss conj im")?,
        })
    }

    pub fn norm_sq(self) -> Result<i128, Refused> {
        let r2 = ck_mul_i128(self.re, self.re, "gauss norm re^2")?;
        let i2 = ck_mul_i128(self.im, self.im, "gauss norm im^2")?;
        ck_add_i128(r2, i2, "gauss norm sum")
    }

    pub fn scale(self, factor: i128) -> Result<Self, Refused> {
        Ok(Self {
            re: ck_mul_i128(factor, self.re, "gauss scale re")?,
            im: ck_mul_i128(factor, self.im, "gauss scale im")?,
        })
    }

    pub fn pow_nat(self, exp: usize) -> Result<Self, Refused> {
        let mut acc = Self::ONE;
        for _ in 0..exp {
            acc = acc.mul(self)?;
        }
        Ok(acc)
    }
}

/// Bounds-checked `dim x dim` matrix over [`CheckedGaussInt`] (`Mat n` in `DER-12400`, `DER-14601`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GaussMat {
    dim: usize,
    entries: Vec<Vec<CheckedGaussInt>>,
}

impl GaussMat {
    /// Construct a validated `dim x dim` Gaussian-integer matrix.
    pub fn new_checked(dim: usize, entries: Vec<Vec<CheckedGaussInt>>) -> Result<Self, Refused> {
        let candidate = Self { dim, entries };
        candidate.validate_checked()?;
        Ok(candidate)
    }

    /// Matrix dimension `dim` (`1 <= dim <= MAX_GAUSS_MAT_DIM`).
    pub const fn dim(&self) -> usize {
        self.dim
    }

    /// Read-only view of the validated `dim x dim` rows.
    pub fn entries(&self) -> &[Vec<CheckedGaussInt>] {
        &self.entries
    }

    /// Validate `1 <= dim <= MAX_GAUSS_MAT_DIM` and rectangular `dim x dim` row lengths.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        if self.dim == 0 || self.dim > MAX_GAUSS_MAT_DIM {
            return Err(Refused::DomainBound {
                param: "gauss_mat_dim",
                given: self.dim,
                max: MAX_GAUSS_MAT_DIM,
            });
        }
        if self.entries.len() != self.dim {
            return Err(Refused::InvalidModel {
                reason: "GaussMat row count mismatch",
            });
        }
        for row in &self.entries {
            if row.len() != self.dim {
                return Err(Refused::InvalidModel {
                    reason: "GaussMat col count mismatch",
                });
            }
        }
        Ok(())
    }

    /// Rank-1 pure-state outer density `pureDensity(psi)[j][k] = psi[j] * conj(psi[k])`.
    pub fn pure_density(psi: &[CheckedGaussInt]) -> Result<Self, Refused> {
        let n = psi.len();
        if n == 0 || n > MAX_GAUSS_MAT_DIM {
            return Err(Refused::DomainBound {
                param: "pure_density_dim",
                given: n,
                max: MAX_GAUSS_MAT_DIM,
            });
        }
        let mut rows = Vec::with_capacity(n);
        for j in 0..n {
            let pj = slice_copy(psi, j, "pure_density pj")?;
            let mut row = Vec::with_capacity(n);
            for k in 0..n {
                let pk = slice_copy(psi, k, "pure_density pk")?;
                row.push(pj.mul(pk.conj()?)?);
            }
            rows.push(row);
        }
        Self::new_checked(n, rows)
    }

    /// Diagonal population vector `dephase(rho)[j] = rho[j][j]`.
    pub fn dephase(&self) -> Result<Vec<CheckedGaussInt>, Refused> {
        self.validate_checked()?;
        let mut out = Vec::with_capacity(self.dim);
        for j in 0..self.dim {
            out.push(mat_get(&self.entries, j, j, "dephase diag")?);
        }
        Ok(out)
    }

    /// Embed a diagonal population vector `incl(diag)`.
    pub fn incl(diag: &[CheckedGaussInt]) -> Result<Self, Refused> {
        let n = diag.len();
        if n == 0 || n > MAX_GAUSS_MAT_DIM {
            return Err(Refused::DomainBound {
                param: "incl_dim",
                given: n,
                max: MAX_GAUSS_MAT_DIM,
            });
        }
        let mut rows = Vec::with_capacity(n);
        for j in 0..n {
            let mut row = Vec::with_capacity(n);
            for k in 0..n {
                if j == k {
                    row.push(slice_copy(diag, j, "incl diag")?);
                } else {
                    row.push(CheckedGaussInt::ZERO);
                }
            }
            rows.push(row);
        }
        Self::new_checked(n, rows)
    }

    /// Diagonal conditional expectation `cexp(rho) = incl(dephase(rho))`.
    pub fn cexp(&self) -> Result<Self, Refused> {
        self.validate_checked()?;
        Self::incl(&self.dephase()?)
    }

    /// Check Hermiticity `rho[k][j] == conj(rho[j][k])`.
    pub fn is_hermitian(&self) -> Result<bool, Refused> {
        self.validate_checked()?;
        for j in 0..self.dim {
            for k in 0..self.dim {
                let rkj = mat_get(&self.entries, k, j, "hermitian rkj")?;
                let rjk = mat_get(&self.entries, j, k, "hermitian rjk")?;
                if rkj != rjk.conj()? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Evaluate `quadRe(rho, v) = Re sum_{j, k} conj(v[j]) * rho[j][k] * v[k]`.
    pub fn quad_re(&self, v: &[CheckedGaussInt]) -> Result<i128, Refused> {
        self.validate_checked()?;
        if v.len() != self.dim {
            return Err(Refused::InvalidModel {
                reason: "GaussMat::quad_re vector length mismatch",
            });
        }
        let mut acc: i128 = 0;
        for j in 0..self.dim {
            let vj_c = slice_copy(v, j, "quad_re vj")?.conj()?;
            for k in 0..self.dim {
                let rjk = mat_get(&self.entries, j, k, "quad_re rjk")?;
                let vk = slice_copy(v, k, "quad_re vk")?;
                let term = vj_c.mul(rjk)?.mul(vk)?;
                acc = ck_add_i128(acc, term.re, "quad_re acc")?;
            }
        }
        Ok(acc)
    }

    /// Conjugate `rho` by diagonal phase matrix `diag(g)`: `(D rho D*)[j][k] = g[j] rho[j][k] conj(g[k])`.
    pub fn dconj(&self, g: &[CheckedGaussInt]) -> Result<Self, Refused> {
        self.validate_checked()?;
        if g.len() != self.dim {
            return Err(Refused::InvalidModel {
                reason: "GaussMat::dconj phase vector length mismatch",
            });
        }
        let mut rows = Vec::with_capacity(self.dim);
        for j in 0..self.dim {
            let gj = slice_copy(g, j, "dconj gj")?;
            let mut row = Vec::with_capacity(self.dim);
            for k in 0..self.dim {
                let rjk = mat_get(&self.entries, j, k, "dconj rjk")?;
                let gk_c = slice_copy(g, k, "dconj gk")?.conj()?;
                row.push(gj.mul(rjk)?.mul(gk_c)?);
            }
            rows.push(row);
        }
        Self::new_checked(self.dim, rows)
    }

    /// Entrywise scalar multiple `factor * rho`.
    pub fn scale(&self, factor: i128) -> Result<Self, Refused> {
        self.validate_checked()?;
        let mut rows = Vec::with_capacity(self.dim);
        for j in 0..self.dim {
            let mut row = Vec::with_capacity(self.dim);
            for k in 0..self.dim {
                let rjk = mat_get(&self.entries, j, k, "scale rjk")?;
                row.push(rjk.scale(factor)?);
            }
            rows.push(row);
        }
        Self::new_checked(self.dim, rows)
    }

    /// Sum `dconj(g, rho)` over all `4^dim` phase vectors `g in {1, i, -1, -i}^dim`,
    /// returning `(sum_mat, term_count)` (`DER-12400` `phase_sum_eq_scaled_cexp`).
    pub fn mu4_phase_conjugation_sum(&self) -> Result<(Self, i128), Refused> {
        self.validate_checked()?;
        let units = mu4_units()?;
        let mut vecs: Vec<Vec<CheckedGaussInt>> = vec![Vec::new()];
        for _ in 0..self.dim {
            let next_cap = ck_mul(vecs.len(), units.len(), "mu4 vecs cap")?;
            let mut next = Vec::with_capacity(next_cap);
            for prefix in &vecs {
                for u in units.iter().copied() {
                    let mut w = prefix.clone();
                    w.push(u);
                    next.push(w);
                }
            }
            vecs = next;
        }

        let mut acc = vec![vec![CheckedGaussInt::ZERO; self.dim]; self.dim];
        let mut count: i128 = 0;
        for g in &vecs {
            let term = self.dconj(g)?;
            for j in 0..self.dim {
                for k in 0..self.dim {
                    let cur = mat_get(&acc, j, k, "mu4 acc read")?;
                    let tjk = mat_get(&term.entries, j, k, "mu4 term read")?;
                    mat_set(&mut acc, j, k, cur.add(tjk)?, "mu4 acc write")?;
                }
            }
            count = ck_add_i128(count, 1, "mu4 count inc")?;
        }
        Ok((Self::new_checked(self.dim, acc)?, count))
    }

    /// Born diagonal real trace `sum_j Re(dephase(rho)[j])` (`DER-14601`).
    pub fn born_trace(&self) -> Result<i128, Refused> {
        self.validate_checked()?;
        let diag = self.dephase()?;
        let mut acc: i128 = 0;
        for d in diag.iter().copied() {
            acc = ck_add_i128(acc, d.re, "born_trace acc")?;
        }
        Ok(acc)
    }
}

/// The four Gaussian units `{1, -1, i, -i}` (`|z|^2 == 1`).
pub fn mu4_units() -> Result<[CheckedGaussInt; 4], Refused> {
    let neg_one = ck_sub_i128(0, 1, "mu4 -1")?;
    Ok([
        CheckedGaussInt::new(1, 0),
        CheckedGaussInt::new(neg_one, 0),
        CheckedGaussInt::new(0, 1),
        CheckedGaussInt::new(0, neg_one),
    ])
}

/// Summary of `Mat 2` and `Mat 3` dephasing, `cexp` idempotence, and `4^n * cexp` phase sums.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DephaseMatrixAuditReport {
    pub n2_phase_sum_terms: i128,
    pub n3_phase_sum_terms: i128,
    pub n2_pure_states_checked: usize,
    pub n3_pure_states_checked: usize,
    pub all_dephase_identities_hold: bool,
    pub n2_all_ones_cexp_breaks_quad_re: bool,
}

/// Audit `pure_density`, `dephase`, `cexp`, Hermiticity, `PosRe`, and `4^n * cexp(rho)`
/// phase sums on `Mat 2` (`16` phase vectors) and `Mat 3` (`64` phase vectors).
pub fn verify_dephase_and_phase_sum_n2_n3() -> Result<DephaseMatrixAuditReport, Refused> {
    let neg_one = ck_sub_i128(0, 1, "dephase -1")?;
    let neg_two = ck_sub_i128(0, 2, "dephase -2")?;
    let test_scalars = [
        CheckedGaussInt::new(0, 0),
        CheckedGaussInt::new(1, 0),
        CheckedGaussInt::new(neg_one, 0),
        CheckedGaussInt::new(0, 1),
        CheckedGaussInt::new(2, neg_one),
    ];

    let mut all_ok = true;
    let mut n2_pure_states_checked: usize = 0;
    let mut n2_phase_sum_terms: i128 = 0;
    for a in test_scalars.iter().copied() {
        for b in test_scalars.iter().copied() {
            let psi = [a, b];
            let rho = GaussMat::pure_density(&psi)?;
            let c_rho = rho.cexp()?;
            let diag = rho.dephase()?;
            if GaussMat::incl(&diag)?.dephase()? != diag
                || c_rho.cexp()? != c_rho
                || !rho.is_hermitian()?
                || !c_rho.is_hermitian()?
            {
                all_ok = false;
            }
            for j in 0..2_usize {
                let pj = slice_copy(&psi, j, "n2 pj")?;
                let dj = slice_copy(&diag, j, "n2 dj")?;
                if dj != CheckedGaussInt::new(pj.norm_sq()?, 0) {
                    all_ok = false;
                }
            }
            for v0 in test_scalars.iter().copied() {
                for v1 in test_scalars.iter().copied() {
                    let v = [v0, v1];
                    if rho.quad_re(&v)? < 0 || c_rho.quad_re(&v)? < 0 {
                        all_ok = false;
                    }
                }
            }
            let (psum, terms) = rho.mu4_phase_conjugation_sum()?;
            n2_phase_sum_terms = terms;
            if terms != 16 || psum != c_rho.scale(16)? {
                all_ok = false;
            }
            n2_pure_states_checked = ck_add(n2_pure_states_checked, 1, "n2 pure count")?;
        }
    }

    let n3_samples: [[CheckedGaussInt; 3]; 4] = [
        [
            CheckedGaussInt::new(1, 0),
            CheckedGaussInt::new(1, 1),
            CheckedGaussInt::new(neg_two, 1),
        ],
        [
            CheckedGaussInt::new(2, 1),
            CheckedGaussInt::new(0, neg_one),
            CheckedGaussInt::new(1, 2),
        ],
        [
            CheckedGaussInt::new(3, 4),
            CheckedGaussInt::new(0, 0),
            CheckedGaussInt::new(neg_one, neg_one),
        ],
        [
            CheckedGaussInt::new(5, 0),
            CheckedGaussInt::new(0, 0),
            CheckedGaussInt::new(1, neg_one),
        ],
    ];
    let mut n3_pure_states_checked: usize = 0;
    let mut n3_phase_sum_terms: i128 = 0;
    for psi in n3_samples {
        let rho = GaussMat::pure_density(&psi)?;
        let c_rho = rho.cexp()?;
        let diag = rho.dephase()?;
        if GaussMat::incl(&diag)?.dephase()? != diag
            || c_rho.cexp()? != c_rho
            || !rho.is_hermitian()?
            || !c_rho.is_hermitian()?
        {
            all_ok = false;
        }
        for j in 0..3_usize {
            let pj = slice_copy(&psi, j, "n3 pj")?;
            let dj = slice_copy(&diag, j, "n3 dj")?;
            if dj != CheckedGaussInt::new(pj.norm_sq()?, 0) {
                all_ok = false;
            }
        }
        let (psum, terms) = rho.mu4_phase_conjugation_sum()?;
        n3_phase_sum_terms = terms;
        if terms != 64 || psum != c_rho.scale(64)? {
            all_ok = false;
        }
        n3_pure_states_checked = ck_add(n3_pure_states_checked, 1, "n3 pure count")?;
    }

    let psi_plus = [CheckedGaussInt::ONE, CheckedGaussInt::ONE];
    let ones_rho = GaussMat::pure_density(&psi_plus)?;
    let all_ones_2 = [CheckedGaussInt::ONE, CheckedGaussInt::ONE];
    let q_ones = ones_rho.quad_re(&all_ones_2)?;
    let q_cexp_ones = ones_rho.cexp()?.quad_re(&all_ones_2)?;
    let n2_all_ones_cexp_breaks_quad_re = q_ones == 4 && q_cexp_ones == 2;

    Ok(DephaseMatrixAuditReport {
        n2_phase_sum_terms,
        n3_phase_sum_terms,
        n2_pure_states_checked,
        n3_pure_states_checked,
        all_dephase_identities_hold: all_ok,
        n2_all_ones_cexp_breaks_quad_re,
    })
}

/// Five candidate pure-state / matrix readouts compared in `DER-14601`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateReadoutKind {
    Born,
    QuadReAllOnes,
    QCoupled,
    TwoBorn,
    L1Tally,
}

/// Pillar-by-pillar audit row for one [`CandidateReadoutKind`] (`DER-14601`, `OWE-10306`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandidateReadoutAudit {
    pub kind: CandidateReadoutKind,
    pub descends_dephase: bool,
    pub zero_and_nonneg: bool,
    pub split: bool,
    pub mix_law_2_1: bool,
    pub coprime_count: bool,
    pub passes_all_four: bool,
}

fn eval_candidate_on_pure_state(
    kind: CandidateReadoutKind,
    psi: &[CheckedGaussInt],
    use_cexp_matrix: bool,
) -> Result<i128, Refused> {
    let rho_raw = GaussMat::pure_density(psi)?;
    let rho = if use_cexp_matrix {
        rho_raw.cexp()?
    } else {
        rho_raw
    };
    match kind {
        CandidateReadoutKind::Born => rho.born_trace(),
        CandidateReadoutKind::QuadReAllOnes => {
            let ones = vec![CheckedGaussInt::ONE; psi.len()];
            rho.quad_re(&ones)
        }
        CandidateReadoutKind::QCoupled => {
            let q = q_coupled_form()?;
            let mut acc: i128 = 0;
            for z in psi.iter().copied() {
                let m = ck_i64_from_i128(z.re, "q_coupled re")?;
                let n = ck_i64_from_i128(z.im, "q_coupled im")?;
                let v = ck_i128_from_i64(q.eval(m, n)?, "q_coupled val")?;
                acc = ck_add_i128(acc, v, "q_coupled sum")?;
            }
            Ok(acc)
        }
        CandidateReadoutKind::TwoBorn => ck_mul_i128(2, rho.born_trace()?, "2 * born"),
        CandidateReadoutKind::L1Tally => {
            let mut acc: i128 = 0;
            for z in psi.iter().copied() {
                let m = ck_i64_from_i128(z.re, "l1 re")?;
                let n = ck_i64_from_i128(z.im, "l1 im")?;
                let v = ck_i128_from_i64(l1_pair_cost((m, n))?, "l1 val")?;
                acc = ck_add_i128(acc, v, "l1 sum")?;
            }
            Ok(acc)
        }
    }
}

/// Audit all five candidate readouts (`Born`, `QuadReAllOnes`, `QCoupled`, `TwoBorn`, `L1Tally`)
/// across `Mat 2`, `Mat 3`, and single-slot grid `[-4, 4]^2`, confirming `Born` is the unique
/// survivor passing `descends_dephase + Split + MixLaw(2, 1) + CoprimeCount`.
pub fn audit_candidate_readouts() -> Result<Vec<CandidateReadoutAudit>, Refused> {
    let neg_one = ck_sub_i128(0, 1, "cand -1")?;
    let candidates = [
        CandidateReadoutKind::Born,
        CandidateReadoutKind::QuadReAllOnes,
        CandidateReadoutKind::QCoupled,
        CandidateReadoutKind::TwoBorn,
        CandidateReadoutKind::L1Tally,
    ];

    // Pairs `(psi_a, psi_b)` sharing identical `dephase(pure_density(.))` on `Mat 2` and `Mat 3`,
    // plus `cexp` comparison on superpositions.
    let dephase_fibre_pairs_2: [([CheckedGaussInt; 2], [CheckedGaussInt; 2]); 3] = [
        (
            [CheckedGaussInt::ONE, CheckedGaussInt::ONE],
            [CheckedGaussInt::ONE, CheckedGaussInt::new(neg_one, 0)],
        ),
        (
            [CheckedGaussInt::ONE, CheckedGaussInt::ZERO],
            [CheckedGaussInt::I_UNIT, CheckedGaussInt::ZERO],
        ),
        (
            [CheckedGaussInt::new(3, 4), CheckedGaussInt::ONE],
            [CheckedGaussInt::new(5, 0), CheckedGaussInt::ONE],
        ),
    ];
    let dephase_fibre_pairs_3: [([CheckedGaussInt; 3], [CheckedGaussInt; 3]); 2] = [
        (
            [
                CheckedGaussInt::ONE,
                CheckedGaussInt::ONE,
                CheckedGaussInt::I_UNIT,
            ],
            [
                CheckedGaussInt::ONE,
                CheckedGaussInt::new(neg_one, 0),
                CheckedGaussInt::ONE,
            ],
        ),
        (
            [
                CheckedGaussInt::new(3, 4),
                CheckedGaussInt::ZERO,
                CheckedGaussInt::ONE,
            ],
            [
                CheckedGaussInt::new(5, 0),
                CheckedGaussInt::ZERO,
                CheckedGaussInt::I_UNIT,
            ],
        ),
    ];

    let grid = checked_sym_range_i64(4, "cand_grid", MAX_GRID_EVAL_BOUND)?;
    let mut out = Vec::with_capacity(candidates.len());

    for kind in candidates {
        let mut descends = true;
        for (pa, pb) in dephase_fibre_pairs_2 {
            let ra = GaussMat::pure_density(&pa)?;
            let rb = GaussMat::pure_density(&pb)?;
            if ra.dephase()? != rb.dephase()? {
                return Err(Refused::InvalidModel {
                    reason: "Mat 2 fibre pair does not share dephase diagonal",
                });
            }
            let va = eval_candidate_on_pure_state(kind, &pa, false)?;
            let vb = eval_candidate_on_pure_state(kind, &pb, false)?;
            let vc = eval_candidate_on_pure_state(kind, &pa, true)?;
            if va != vb || va != vc {
                descends = false;
            }
        }
        for (pa, pb) in dephase_fibre_pairs_3 {
            let ra = GaussMat::pure_density(&pa)?;
            let rb = GaussMat::pure_density(&pb)?;
            if ra.dephase()? != rb.dephase()? {
                return Err(Refused::InvalidModel {
                    reason: "Mat 3 fibre pair does not share dephase diagonal",
                });
            }
            let va = eval_candidate_on_pure_state(kind, &pa, false)?;
            let vb = eval_candidate_on_pure_state(kind, &pb, false)?;
            let vc = eval_candidate_on_pure_state(kind, &pa, true)?;
            if va != vb || va != vc {
                descends = false;
            }
        }

        // Evaluate induced single-slot function `q(m, n)` via `psi = [(m, n), (0, 0)]`.
        let zero_val = eval_candidate_on_pure_state(
            kind,
            &[CheckedGaussInt::ZERO, CheckedGaussInt::ZERO],
            false,
        )?;
        let mut nonneg = zero_val == 0;
        let mut split = true;
        let mut mix_law = true;
        let mut val_gcd: i64 = 0;

        for m in grid.iter().copied() {
            for n in grid.iter().copied() {
                let z = CheckedGaussInt::new(
                    ck_i128_from_i64(m, "cand m")?,
                    ck_i128_from_i64(n, "cand n")?,
                );
                let zm = CheckedGaussInt::new(ck_i128_from_i64(m, "cand zm")?, 0);
                let zn = CheckedGaussInt::new(0, ck_i128_from_i64(n, "cand zn")?);
                let mp = ck_add_i64(m, n, "cand m+n")?;
                let mm = ck_sub_i64(m, n, "cand m-n")?;
                let z_mix = CheckedGaussInt::new(
                    ck_i128_from_i64(mp, "cand mp")?,
                    ck_i128_from_i64(mm, "cand mm")?,
                );

                let q_mn =
                    eval_candidate_on_pure_state(kind, &[z, CheckedGaussInt::ZERO], false)?;
                let q_m0 =
                    eval_candidate_on_pure_state(kind, &[zm, CheckedGaussInt::ZERO], false)?;
                let q_0n =
                    eval_candidate_on_pure_state(kind, &[zn, CheckedGaussInt::ZERO], false)?;
                let q_mix =
                    eval_candidate_on_pure_state(kind, &[z_mix, CheckedGaussInt::ZERO], false)?;

                if q_mn < 0 {
                    nonneg = false;
                }
                if q_mn != ck_add_i128(q_m0, q_0n, "cand split")? {
                    split = false;
                }
                if q_mix != ck_mul_i128(2, q_mn, "cand mix")? {
                    mix_law = false;
                }
                let q_i64 = ck_i64_from_i128(q_mn, "cand gcd i64")?;
                val_gcd = ck_gcd_i64(val_gcd, q_i64, "cand gcd")?;
            }
        }
        let coprime = nonneg && val_gcd == 1;
        let passes_all_four = descends && nonneg && split && mix_law && coprime;
        out.push(CandidateReadoutAudit {
            kind,
            descends_dephase: descends,
            zero_and_nonneg: nonneg,
            split,
            mix_law_2_1: mix_law,
            coprime_count: coprime,
            passes_all_four,
        });
    }
    Ok(out)
}

// ============================================================================
// 3. Quadratic Path-Sum Step-Graph Cohomology (`DER-14602`)
// ============================================================================

/// Build the 4-place, 4-link quadratic diamond step graph `quadDiamondGraph(a)` (`DER-14602`):
/// `0 -> 1` (`0`), `1 -> 3` (`0`), `0 -> 2` (`a`), `2 -> 3` (`a`).
pub fn build_quad_diamond_graph(a: i64) -> Result<DirectedGraph, Refused> {
    Ok(DirectedGraph::new_checked(
        4,
        vec![
            GraphLink {
                src: 0,
                tgt: 1,
                tally: 0,
            },
            GraphLink {
                src: 1,
                tgt: 3,
                tally: 0,
            },
            GraphLink {
                src: 0,
                tgt: 2,
                tally: a,
            },
            GraphLink {
                src: 2,
                tgt: 3,
                tally: a,
            },
        ],
    )?)
}

/// Build the 2-step `m_states`-branch quadratic middle-slice graph `quadMiddleGraph(m, a, x0, x2)`
/// (`m_states + 2` places, `2 * m_states` links; `DER-14602`, `DER-347`).
pub fn build_quad_middle_graph(
    m_states: usize,
    a: i64,
    x0: i64,
    x2: i64,
) -> Result<DirectedGraph, Refused> {
    if m_states == 0 || m_states > MAX_SLICE_STATES {
        return Err(Refused::DomainBound {
            param: "m_states",
            given: m_states,
            max: MAX_SLICE_STATES,
        });
    }
    let num_places = ck_add(m_states, 2, "quad_middle places")?;
    let end_place = ck_add(m_states, 1, "quad_middle end")?;
    let mut links = Vec::with_capacity(ck_mul(2, m_states, "quad_middle links")?);
    for x_idx in 0..m_states {
        let mid_place = ck_add(x_idx, 1, "quad_middle mid")?;
        let x = ck_i64_from_usize(x_idx, "quad_middle x")?;
        let d1 = ck_sub_i64(x, x0, "quad_middle x - x0")?;
        let d2 = ck_sub_i64(x2, x, "quad_middle x2 - x")?;
        let w1 = ck_mul_i64(a, ck_mul_i64(d1, d1, "d1^2")?, "a*d1^2")?;
        let w2 = ck_mul_i64(a, ck_mul_i64(d2, d2, "d2^2")?, "a*d2^2")?;
        links.push(GraphLink {
            src: 0,
            tgt: mid_place,
            tally: w1,
        });
        links.push(GraphLink {
            src: mid_place,
            tgt: end_place,
            tally: w2,
        });
    }
    Ok(DirectedGraph::new_checked(num_places, links)?)
}

/// Build the full `(steps_t + 1)`-layer time-sliced lattice graph over `0..n_states`
/// (`v = (steps_t + 1) * n_states` places, `m = steps_t * n_states^2` links) with
/// quadratic step tally `a * (x_{t+1} - x_t)^2` (`DER-14602`).
pub fn build_time_sliced_lattice_graph(
    n_states: usize,
    steps_t: usize,
    a: i64,
) -> Result<DirectedGraph, Refused> {
    if n_states < 2 || n_states > MAX_SLICE_STATES {
        return Err(Refused::DomainBound {
            param: "n_states",
            given: n_states,
            max: MAX_SLICE_STATES,
        });
    }
    if steps_t == 0 || steps_t > MAX_SLICE_STEPS {
        return Err(Refused::DomainBound {
            param: "steps_t",
            given: steps_t,
            max: MAX_SLICE_STEPS,
        });
    }
    let layers = ck_add(steps_t, 1, "lattice layers")?;
    let num_places = ck_mul(layers, n_states, "lattice num_places")?;
    let n2 = ck_mul(n_states, n_states, "lattice n^2")?;
    let num_links = ck_mul(steps_t, n2, "lattice num_links")?;
    let mut links = Vec::with_capacity(num_links);

    for t in 0..steps_t {
        let next_t = ck_add(t, 1, "lattice t+1")?;
        let src_base = ck_mul(t, n_states, "lattice src_base")?;
        let tgt_base = ck_mul(next_t, n_states, "lattice tgt_base")?;
        for x_src in 0..n_states {
            let src = ck_add(src_base, x_src, "lattice src")?;
            let xs_i64 = ck_i64_from_usize(x_src, "lattice xs")?;
            for x_tgt in 0..n_states {
                let tgt = ck_add(tgt_base, x_tgt, "lattice tgt")?;
                let xt_i64 = ck_i64_from_usize(x_tgt, "lattice xt")?;
                let diff = ck_sub_i64(xt_i64, xs_i64, "lattice xt - xs")?;
                let sq = ck_mul_i64(diff, diff, "lattice diff^2")?;
                let tally = ck_mul_i64(a, sq, "lattice a*diff^2")?;
                links.push(GraphLink { src, tgt, tally });
            }
        }
    }
    Ok(DirectedGraph::new_checked(num_places, links)?)
}

/// Cohomology summary for one time-sliced lattice graph `(n_states, steps_t, a)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LatticeSliceCohomologyRow {
    pub n_states: usize,
    pub steps_t: usize,
    pub a: i64,
    pub num_places: usize,
    pub num_links: usize,
    pub comp_count: usize,
    pub rank_d0: usize,
    pub b1: usize,
    pub nonzero_chord_count: usize,
    pub is_exact: bool,
}

/// Analyze a time-sliced lattice graph with Stage 5 `cohomology_stage5`, checking
/// `b0 = 1`, `rank_d0 = v - 1`, `b1 = m - v + 1`, chord-basis roundtrip, and exactness iff `a == 0`.
pub fn analyze_time_sliced_lattice_cohomology(
    n_states: usize,
    steps_t: usize,
    a: i64,
) -> Result<(DirectedGraph, GraphCohomologyAnalysis, LatticeSliceCohomologyRow), Refused> {
    let g = build_time_sliced_lattice_graph(n_states, steps_t, a)?;
    let an = analyze_graph_cohomology(&g)?;
    let w = g.default_cochain1()?;
    let (_, cls) = verify_chord_basis_decomposition(&g, &an, &w)?;
    let mut nonzero_chord_count: usize = 0;
    for c_val in cls.iter().copied() {
        if c_val != 0 {
            nonzero_chord_count = ck_add(nonzero_chord_count, 1, "lattice nonzero chord")?;
        }
    }
    let is_exact = nonzero_chord_count == 0;
    if is_exact {
        let _phi = solve_exact_potential(&g, &an, &w)?;
    } else if solve_exact_potential(&g, &an, &w).is_ok() {
        return Err(Refused::InvalidModel {
            reason: "non-exact lattice cochain unexpectedly integrated to a potential",
        });
    }
    let row = LatticeSliceCohomologyRow {
        n_states,
        steps_t,
        a,
        num_places: an.num_places,
        num_links: an.num_links,
        comp_count: an.comp_count,
        rank_d0: an.rank_d0,
        b1: an.b1,
        nonzero_chord_count,
        is_exact,
    };
    Ok((g, an, row))
}

/// Checked Eisenstein integer `p + q w` (`w^2 = -1 - w`, `w^3 = 1`) for turn-`3` path sums.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedEisensteinInt {
    pub p: i128,
    pub q: i128,
}

impl CheckedEisensteinInt {
    pub const ZERO: Self = Self { p: 0, q: 0 };
    pub const ONE: Self = Self { p: 1, q: 0 };
    pub const OMEGA: Self = Self { p: 0, q: 1 };

    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        Ok(Self {
            p: ck_add_i128(self.p, rhs.p, "eis add p")?,
            q: ck_add_i128(self.q, rhs.q, "eis add q")?,
        })
    }

    pub fn mul(self, rhs: Self) -> Result<Self, Refused> {
        let p1p2 = ck_mul_i128(self.p, rhs.p, "eis p1*p2")?;
        let q1q2 = ck_mul_i128(self.q, rhs.q, "eis q1*q2")?;
        let p1q2 = ck_mul_i128(self.p, rhs.q, "eis p1*q2")?;
        let q1p2 = ck_mul_i128(self.q, rhs.p, "eis q1*p2")?;
        let cross = ck_add_i128(p1q2, q1p2, "eis cross")?;
        Ok(Self {
            p: ck_sub_i128(p1p2, q1q2, "eis mul p")?,
            q: ck_sub_i128(cross, q1q2, "eis mul q")?,
        })
    }

    /// Eisenstein norm `p^2 - p q + q^2`.
    pub fn norm_sq(self) -> Result<i128, Refused> {
        let p2 = ck_mul_i128(self.p, self.p, "eis p^2")?;
        let pq = ck_mul_i128(self.p, self.q, "eis p*q")?;
        let q2 = ck_mul_i128(self.q, self.q, "eis q^2")?;
        ck_add_i128(ck_sub_i128(p2, pq, "eis p^2-pq")?, q2, "eis norm")
    }

    /// Turn-`3` phase `ew^(k mod 3)`.
    pub fn phase3(exponent: i128) -> Result<Self, Refused> {
        let r = ck_rem_euclid_i128(exponent, 3, "phase3 mod 3")?;
        let mut acc = Self::ONE;
        let steps = ck_usize_from_i128(r, "phase3 steps")?;
        for _ in 0..steps {
            acc = acc.mul(Self::OMEGA)?;
        }
        Ok(acc)
    }
}

/// Checked cyclotomic integer in `Z[zeta_5]` represented in basis `[1, zeta, zeta^2, zeta^3]`
/// modulo `1 + zeta + zeta^2 + zeta^3 + zeta^4 = 0` for turn-`5` path sums.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedZeta5Int {
    pub coeffs: [i128; 4],
}

impl CheckedZeta5Int {
    pub const ZERO: Self = Self { coeffs: [0; 4] };
    pub const ONE: Self = Self {
        coeffs: [1, 0, 0, 0],
    };

    /// Basis power `zeta_5^(k mod 5)`.
    pub fn phase5(exponent: i128) -> Result<Self, Refused> {
        let r = ck_rem_euclid_i128(exponent, 5, "phase5 mod 5")?;
        let neg_one = ck_sub_i128(0, 1, "phase5 -1")?;
        match r {
            0 => Ok(Self::ONE),
            1 => Ok(Self {
                coeffs: [0, 1, 0, 0],
            }),
            2 => Ok(Self {
                coeffs: [0, 0, 1, 0],
            }),
            3 => Ok(Self {
                coeffs: [0, 0, 0, 1],
            }),
            4 => Ok(Self {
                coeffs: [neg_one, neg_one, neg_one, neg_one],
            }),
            _ => Err(Refused::InvalidModel {
                reason: "phase5 remainder out of 0..5",
            }),
        }
    }

    pub fn add(self, rhs: Self) -> Result<Self, Refused> {
        let mut out = [0_i128; 4];
        for i in 0..4_usize {
            let a = slice_copy(&self.coeffs, i, "zeta5 add a")?;
            let b = slice_copy(&rhs.coeffs, i, "zeta5 add b")?;
            set_slot(&mut out, i, ck_add_i128(a, b, "zeta5 add")?, "zeta5 add set")?;
        }
        Ok(Self { coeffs: out })
    }

    pub fn mul(self, rhs: Self) -> Result<Self, Refused> {
        let mut acc = Self::ZERO;
        for i in 0..4_usize {
            let ai = slice_copy(&self.coeffs, i, "zeta5 mul ai")?;
            for j in 0..4_usize {
                let bj = slice_copy(&rhs.coeffs, j, "zeta5 mul bj")?;
                let prod = ck_mul_i128(ai, bj, "zeta5 mul ai*bj")?;
                let exp = ck_i128_from_usize(ck_add(i, j, "zeta5 i+j")?, "zeta5 exp")?;
                let basis = Self::phase5(exp)?;
                let mut scaled = [0_i128; 4];
                for k in 0..4_usize {
                    let bk = slice_copy(&basis.coeffs, k, "zeta5 bk")?;
                    set_slot(
                        &mut scaled,
                        k,
                        ck_mul_i128(prod, bk, "zeta5 prod*bk")?,
                        "zeta5 scaled",
                    )?;
                }
                acc = acc.add(Self { coeffs: scaled })?;
            }
        }
        Ok(acc)
    }

    /// Complex conjugation `zeta_5^k -> zeta_5^(5 - k)`.
    pub fn conj(self) -> Result<Self, Refused> {
        let mut acc = Self::ZERO;
        for i in 0..4_usize {
            let ai = slice_copy(&self.coeffs, i, "zeta5 conj ai")?;
            let neg_exp = ck_neg_i128(ck_i128_from_usize(i, "zeta5 conj i")?, "zeta5 -i")?;
            let basis = Self::phase5(neg_exp)?;
            let mut scaled = [0_i128; 4];
            for k in 0..4_usize {
                let bk = slice_copy(&basis.coeffs, k, "zeta5 conj bk")?;
                set_slot(
                    &mut scaled,
                    k,
                    ck_mul_i128(ai, bk, "zeta5 conj scale")?,
                    "zeta5 conj set",
                )?;
            }
            acc = acc.add(Self { coeffs: scaled })?;
        }
        Ok(acc)
    }
}

/// Turn-`4` Gaussian phase `i^(k mod 4)`.
pub fn gauss_phase4(exponent: i128) -> Result<CheckedGaussInt, Refused> {
    let r = ck_rem_euclid_i128(exponent, 4, "gauss_phase4 mod 4")?;
    let step = ck_usize_from_i128(r, "gauss_phase4 steps")?;
    CheckedGaussInt::I_UNIT.pow_nat(step)
}

/// Comprehensive audit report for `DER-14602` quadratic path-sum holonomy and middle sums.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuadraticPathHolonomyReport {
    pub diamond_classes_abs: Vec<(i64, i128)>,
    pub diamond_walk_phase_loop_ratio_verified: bool,
    pub middle_graph_betti_b1: Vec<(usize, usize)>,
    pub lattice_rows: Vec<LatticeSliceCohomologyRow>,
    pub n2_all_factorized: bool,
    pub n3_all_factorized_norm3: bool,
    pub n4_a1_even_zero_count: usize,
    pub n4_a1_odd_four_i_count: usize,
    pub n4_a2_all_factorized_norm16: bool,
    pub n4_a0_all_exact_four: bool,
    pub n5_all_factorized_norm5: bool,
}

/// Execute the full Stage 6 `DER-14602` step-graph cohomology and cyclotomic middle-sum census.
pub fn audit_quadratic_path_holonomy() -> Result<QuadraticPathHolonomyReport, Refused> {
    let neg_two = ck_sub_i64(0, 2, "qpath -2")?;
    let neg_one = ck_sub_i64(0, 1, "qpath -1")?;
    let diamond_as = [neg_two, neg_one, 0, 1, 2, 3];
    let mut diamond_classes_abs = Vec::with_capacity(diamond_as.len());
    let mut loop_ratio_ok = true;

    for a in diamond_as {
        let dg = build_quad_diamond_graph(a)?;
        let dan = analyze_graph_cohomology(&dg)?;
        if dan.num_places != 4 || dan.num_links != 4 || dan.b0 != 1 || dan.b1 != 1 {
            return Err(Refused::InvalidModel {
                reason: "quadDiamondGraph unexpected Betti ranks",
            });
        }
        let w = dg.default_cochain1()?;
        let cls = eval_h1_chord_class(&dg, &dan, &w)?;
        let c0 = ck_abs_i128(slice_copy(&cls, 0, "diamond cls[0]")?, "diamond |cls|")?;
        let exp_abs = ck_mul_i128(
            2,
            ck_abs_i128(ck_i128_from_i64(a, "diamond a")?, "diamond |a|")?,
            "2*|a|",
        )?;
        if c0 != exp_abs {
            return Err(Refused::InvalidModel {
                reason: "quadDiamondGraph H^1 coordinate magnitude != 2|a|",
            });
        }
        if (a == 0) != solve_exact_potential(&dg, &dan, &w).is_ok() {
            return Err(Refused::InvalidModel {
                reason: "quadDiamondGraph exactness iff a == 0 violated",
            });
        }
        diamond_classes_abs.push((a, c0));

        // Verify `walkPhase` concatenation and loop-holonomy ratio on upper vs lower branch (`0 -> 3`).
        let gamma_low = [
            WalkStep {
                link_idx: 0,
                forward: true,
            },
            WalkStep {
                link_idx: 1,
                forward: true,
            },
        ];
        let gamma_high = [
            WalkStep {
                link_idx: 2,
                forward: true,
            },
            WalkStep {
                link_idx: 3,
                forward: true,
            },
        ];
        let loop_walk = [
            WalkStep {
                link_idx: 2,
                forward: true,
            },
            WalkStep {
                link_idx: 3,
                forward: true,
            },
            WalkStep {
                link_idx: 1,
                forward: false,
            },
            WalkStep {
                link_idx: 0,
                forward: false,
            },
        ];
        let t_low = eval_walk_tally(&dg, &w, &gamma_low, 0, 3)?;
        let t_high = eval_walk_tally(&dg, &w, &gamma_high, 0, 3)?;
        let t_loop = eval_walk_tally(&dg, &w, &loop_walk, 0, 0)?;
        let ph_low = gauss_phase4(t_low)?;
        let ph_high = gauss_phase4(t_high)?;
        let ph_loop = gauss_phase4(t_loop)?;
        if ph_low.mul(ph_loop)? != ph_high {
            loop_ratio_ok = false;
        }
    }

    let mut middle_graph_betti_b1 = Vec::new();
    for m_states in [2_usize, 3, 4, 5] {
        // At `(x0, x2) = (0, 0)`, branch `x` has total action `2 a x^2`, so chord `x >= 1`
        // has nonzero cycle tally `2 a x^2` whenever `a != 0`.
        let mg_nz = build_quad_middle_graph(m_states, 1, 0, 0)?;
        let man = analyze_graph_cohomology(&mg_nz)?;
        let expected_b1 = ck_sub(m_states, 1, "middle expected b1")?;
        if man.b0 != 1 || man.b1 != expected_b1 {
            return Err(Refused::InvalidModel {
                reason: "quadMiddleGraph unexpected Betti rank",
            });
        }
        let w_nz = mg_nz.default_cochain1()?;
        if solve_exact_potential(&mg_nz, &man, &w_nz).is_ok() {
            return Err(Refused::InvalidModel {
                reason: "quadMiddleGraph(a=1, x0=0, x2=0) unexpectedly exact",
            });
        }
        let mg_z = build_quad_middle_graph(m_states, 0, 0, 0)?;
        let man_z = analyze_graph_cohomology(&mg_z)?;
        let w_z = mg_z.default_cochain1()?;
        let _ = solve_exact_potential(&mg_z, &man_z, &w_z)?;
        middle_graph_betti_b1.push((m_states, man.b1));
    }
    // Symmetric midpoint cancellation on `m = 2, x0 = 0, x2 = 1`: both branches have action `1`,
    // so `2 a (1 - x0 - x2) = 0` and the 2-branch cochain is exact!
    let mg_sym = build_quad_middle_graph(2, 1, 0, 1)?;
    let man_sym = analyze_graph_cohomology(&mg_sym)?;
    let w_sym = mg_sym.default_cochain1()?;
    let _ = solve_exact_potential(&mg_sym, &man_sym, &w_sym)?;

    let mut lattice_rows = Vec::new();
    for n_states in [3_usize, 4, 5] {
        for steps_t in [2_usize, 3] {
            for a in [0_i64, 1] {
                let (_, _, row) = analyze_time_sliced_lattice_cohomology(n_states, steps_t, a)?;
                if (a == 0) != row.is_exact {
                    return Err(Refused::InvalidModel {
                        reason: "time-sliced lattice exactness iff a == 0 violated",
                    });
                }
                lattice_rows.push(row);
            }
        }
    }

    // Turn 2 (`n = 2`, sign carrier `Z`, `z = -1`, `a = 1`).
    let mut n2_all_factorized = true;
    for x0 in 0..2_usize {
        for x2 in 0..2_usize {
            let x0_i = ck_i64_from_usize(x0, "n2 x0")?;
            let x2_i = ck_i64_from_usize(x2, "n2 x2")?;
            let mg = build_quad_middle_graph(2, 1, x0_i, x2_i)?;
            let w = mg.default_cochain1()?;
            let mut sum_sign: i128 = 0;
            for x in 0..2_usize {
                let l1 = ck_mul(2, x, "n2 l1")?;
                let l2 = ck_add(l1, 1, "n2 l2")?;
                let mid = ck_add(x, 1, "n2 mid")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg, &w, &branch, 0, 3)?;
                let rem = ck_rem_euclid_i128(action, 2, "n2 mod 2")?;
                let term = if rem == 0 {
                    1_i128
                } else {
                    ck_sub_i128(0, 1, "n2 -1")?
                };
                let _ = mid;
                sum_sign = ck_add_i128(sum_sign, term, "n2 sum")?;
            }
            let d = ck_i128_from_i64(ck_sub_i64(x2_i, x0_i, "n2 d")?, "n2 d128")?;
            let d2 = ck_mul_i128(d, d, "n2 d^2")?;
            let dir_rem = ck_rem_euclid_i128(d2, 2, "n2 dir mod 2")?;
            let expected = if dir_rem == 0 {
                2_i128
            } else {
                ck_sub_i128(0, 2, "n2 -2")?
            };
            if sum_sign != expected {
                n2_all_factorized = false;
            }
        }
    }

    // Turn 3 (`n = 3`, Eisenstein `Z[w]`, `a = 1`): factor `(-1, -2)` of norm `3`.
    let eis_factor = CheckedEisensteinInt {
        p: ck_sub_i128(0, 1, "eis -1")?,
        q: ck_sub_i128(0, 2, "eis -2")?,
    };
    let mut n3_all_factorized_norm3 = eis_factor.norm_sq()? == 3;
    for x0 in 0..3_usize {
        for x2 in 0..3_usize {
            let x0_i = ck_i64_from_usize(x0, "n3 x0")?;
            let x2_i = ck_i64_from_usize(x2, "n3 x2")?;
            let mg = build_quad_middle_graph(3, 1, x0_i, x2_i)?;
            let w = mg.default_cochain1()?;
            let mut acc = CheckedEisensteinInt::ZERO;
            for x in 0..3_usize {
                let l1 = ck_mul(2, x, "n3 l1")?;
                let l2 = ck_add(l1, 1, "n3 l2")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg, &w, &branch, 0, 4)?;
                acc = acc.add(CheckedEisensteinInt::phase3(action)?)?;
            }
            let d = ck_i128_from_i64(ck_sub_i64(x2_i, x0_i, "n3 d")?, "n3 d128")?;
            let front_exp = ck_mul_i128(2, ck_mul_i128(d, d, "n3 d^2")?, "n3 2*d^2")?;
            let rhs = CheckedEisensteinInt::phase3(front_exp)?.mul(eis_factor)?;
            if acc != rhs || acc.norm_sq()? != 3 {
                n3_all_factorized_norm3 = false;
            }
        }
    }

    // Turn 4 (`n = 4`, Gaussian `Z[i]`): `a = 1` endpoint-dependent magnitude failure vs `a = 2` vs `a = 0`.
    let mut n4_a1_even_zero_count: usize = 0;
    let mut n4_a1_odd_four_i_count: usize = 0;
    let mut n4_a2_all_factorized_norm16 = true;
    let mut n4_a0_all_exact_four = true;
    for x0 in 0..4_usize {
        for x2 in 0..4_usize {
            let x0_i = ck_i64_from_usize(x0, "n4 x0")?;
            let x2_i = ck_i64_from_usize(x2, "n4 x2")?;

            // `a = 1`
            let mg1 = build_quad_middle_graph(4, 1, x0_i, x2_i)?;
            let w1 = mg1.default_cochain1()?;
            let mut sum1 = CheckedGaussInt::ZERO;
            for x in 0..4_usize {
                let l1 = ck_mul(2, x, "n4 l1")?;
                let l2 = ck_add(l1, 1, "n4 l2")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg1, &w1, &branch, 0, 5)?;
                sum1 = sum1.add(gauss_phase4(action)?)?;
            }
            if sum1 == CheckedGaussInt::ZERO {
                n4_a1_even_zero_count = ck_add(n4_a1_even_zero_count, 1, "n4 even 0")?;
            } else if sum1 == CheckedGaussInt::new(0, 4) {
                n4_a1_odd_four_i_count = ck_add(n4_a1_odd_four_i_count, 1, "n4 odd 4i")?;
            }

            // `a = 2` (`v = 0, t = -1` solves `2 * 2 * (2v - 1) = 4t`)
            let mg2 = build_quad_middle_graph(4, 2, x0_i, x2_i)?;
            let w2 = mg2.default_cochain1()?;
            let mut sum2 = CheckedGaussInt::ZERO;
            for x in 0..4_usize {
                let l1 = ck_mul(2, x, "n4a2 l1")?;
                let l2 = ck_add(l1, 1, "n4a2 l2")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg2, &w2, &branch, 0, 5)?;
                sum2 = sum2.add(gauss_phase4(action)?)?;
            }
            let d = ck_i128_from_i64(ck_sub_i64(x2_i, x0_i, "n4 d")?, "n4 d128")?;
            let front2 = gauss_phase4(ck_mul_i128(2, ck_mul_i128(d, d, "n4 d^2")?, "2*d^2")?)?;
            if sum2 != front2.mul(CheckedGaussInt::new(4, 0))? || sum2.norm_sq()? != 16 {
                n4_a2_all_factorized_norm16 = false;
            }

            // `a = 0` (zero-class exactness)
            let mg0 = build_quad_middle_graph(4, 0, x0_i, x2_i)?;
            let w0 = mg0.default_cochain1()?;
            let mut sum0 = CheckedGaussInt::ZERO;
            for x in 0..4_usize {
                let l1 = ck_mul(2, x, "n4a0 l1")?;
                let l2 = ck_add(l1, 1, "n4a0 l2")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg0, &w0, &branch, 0, 5)?;
                sum0 = sum0.add(gauss_phase4(action)?)?;
            }
            if sum0 != CheckedGaussInt::new(4, 0) {
                n4_a0_all_exact_four = false;
            }
        }
    }

    // Turn 5 (`n = 5`, cyclotomic `Z[zeta_5]`, `a = 1`, `h = 2`, `h + 1 = 3`):
    // `G_5(2) = sum_{y=0..4} zeta_5^(2 y^2) = 1 + 2 zeta_5^2 + 2 zeta_5^3`, `G_5(2) * conj(G_5(2)) = 5`.
    let zeta5_gauss_factor = CheckedZeta5Int {
        coeffs: [1, 0, 2, 2],
    };
    let five_const = CheckedZeta5Int {
        coeffs: [5, 0, 0, 0],
    };
    let mut n5_all_factorized_norm5 =
        zeta5_gauss_factor.mul(zeta5_gauss_factor.conj()?)? == five_const;
    for x0 in 0..5_usize {
        for x2 in 0..5_usize {
            let x0_i = ck_i64_from_usize(x0, "n5 x0")?;
            let x2_i = ck_i64_from_usize(x2, "n5 x2")?;
            let mg = build_quad_middle_graph(5, 1, x0_i, x2_i)?;
            let w = mg.default_cochain1()?;
            let mut acc = CheckedZeta5Int::ZERO;
            for x in 0..5_usize {
                let l1 = ck_mul(2, x, "n5 l1")?;
                let l2 = ck_add(l1, 1, "n5 l2")?;
                let branch = [
                    WalkStep {
                        link_idx: l1,
                        forward: true,
                    },
                    WalkStep {
                        link_idx: l2,
                        forward: true,
                    },
                ];
                let action = eval_walk_tally(&mg, &w, &branch, 0, 6)?;
                acc = acc.add(CheckedZeta5Int::phase5(action)?)?;
            }
            let d = ck_i128_from_i64(ck_sub_i64(x2_i, x0_i, "n5 d")?, "n5 d128")?;
            let front_exp = ck_mul_i128(3, ck_mul_i128(d, d, "n5 d^2")?, "3*d^2")?;
            let rhs = CheckedZeta5Int::phase5(front_exp)?.mul(zeta5_gauss_factor)?;
            if acc != rhs || acc.mul(acc.conj()?)? != five_const {
                n5_all_factorized_norm5 = false;
            }
        }
    }

    Ok(QuadraticPathHolonomyReport {
        diamond_classes_abs,
        diamond_walk_phase_loop_ratio_verified: loop_ratio_ok,
        middle_graph_betti_b1,
        lattice_rows,
        n2_all_factorized,
        n3_all_factorized_norm3,
        n4_a1_even_zero_count,
        n4_a1_odd_four_i_count,
        n4_a2_all_factorized_norm16,
        n4_a0_all_exact_four,
        n5_all_factorized_norm5,
    })
}

// ============================================================================
// 4. Classical Zero-Class Retraction (`DER-14603`)
// ============================================================================

/// Constructive `F_2`-linear zero-class retraction on a [`Z2CechSystem`] built from
/// Stage 5 `F_2` RREF right-inverses (`DER-14603`, `DER-14501`, `DER-116`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalZ2Retraction {
    sys: Z2CechSystem,
    analysis: Z2RankAnalysis,
}

impl ClassicalZ2Retraction {
    /// Build a verified [`ClassicalZ2Retraction`] from `sys`, checking on every basis
    /// variable `e_v` (`v in 0..num_vars`) that `d0(section_of(d0(e_v))) == d0(e_v)`.
    pub fn from_system_checked(sys: &Z2CechSystem) -> Result<Self, Refused> {
        let analysis = analyze_z2_cech(sys)?;
        let ret = Self {
            sys: sys.clone(),
            analysis,
        };
        ret.validate_checked()?;
        Ok(ret)
    }

    /// Underlying validated [`Z2CechSystem`].
    pub const fn sys(&self) -> &Z2CechSystem {
        &self.sys
    }

    /// Canonical [`Z2RankAnalysis`] paired with [`Self::sys`].
    pub const fn analysis(&self) -> &Z2RankAnalysis {
        &self.analysis
    }

    /// Validate that `sys` and `analysis` satisfy Stage 5 RREF invariants and the
    /// coboundary fixed-point law `d0(section_of(d0(e_v))) == d0(e_v)` on every basis variable.
    pub fn validate_checked(&self) -> Result<(), Refused> {
        self.sys.validate()?;
        self.analysis.validate_for(&self.sys)?;
        for v in 0..self.sys.num_vars {
            let mut ev = vec![0_u8; self.sys.num_vars];
            set_slot(&mut ev, v, 1, "retract basis ev")?;
            let cob = self.sys.eval_d0(&ev)?;
            let r_cob = self.retract_target(&cob)?;
            if r_cob != cob {
                return Err(Refused::InvalidModel {
                    reason: "RREF section failed coboundary fixed-point law on basis vector",
                });
            }
        }
        Ok(())
    }

    #[inline]
    fn validate_dimensions(&self) -> Result<(), Refused> {
        if self.sys.num_ctxs != self.sys.contexts.len()
            || self.analysis.num_vars != self.sys.num_vars
            || self.analysis.num_ctxs != self.sys.num_ctxs
            || self.analysis.pivot_cols.len() != self.analysis.rank_d0
            || self.analysis.transform_ctxs.len() != self.sys.num_ctxs
        {
            return Err(Refused::InvalidModel {
                reason: "ClassicalZ2Retraction dimension invariant violated",
            });
        }
        Ok(())
    }

    /// Evaluate the `F_2`-linear right-inverse section `section_of(target) in F_2^{num_vars}`.
    pub fn section_of(&self, target: &[u8]) -> Result<Vec<u8>, Refused> {
        self.validate_dimensions()?;
        if target.len() != self.sys.num_ctxs {
            return Err(Refused::InvalidModel {
                reason: "ClassicalZ2Retraction::section_of target length mismatch",
            });
        }
        for b in target.iter().copied() {
            if b > 1 {
                return Err(Refused::InvalidModel {
                    reason: "ClassicalZ2Retraction::section_of non-bit entry",
                });
            }
        }
        let mut x = vec![0_u8; self.sys.num_vars];
        for (piv_row, piv_col) in self.analysis.pivot_cols.iter().copied().enumerate() {
            let t_row = slice_ref(
                &self.analysis.transform_ctxs,
                piv_row,
                "section_of transform row",
            )?;
            let bit = z2_dot(t_row, target)?;
            set_slot(&mut x, piv_col, bit, "section_of write pivot")?;
        }
        Ok(x)
    }

    /// Project any target 1-cochain `target in F_2^{num_ctxs}` onto the classical coboundary
    /// subspace `retract_target(target) = d0(section_of(target))`.
    pub fn retract_target(&self, target: &[u8]) -> Result<Vec<u8>, Refused> {
        let sec = self.section_of(target)?;
        Ok(self.sys.eval_d0(&sec)?)
    }

    /// Residual contextual defect 1-cochain `contextual_defect(target) = retract_target(target) ^ target`.
    pub fn contextual_defect(&self, target: &[u8]) -> Result<Vec<u8>, Refused> {
        let rt = self.retract_target(target)?;
        z2_xor_vec(&rt, target)
    }
}

/// Bitwise `XOR` of equal-length bit vectors in `F_2^k`.
pub fn z2_xor_vec(a: &[u8], b: &[u8]) -> Result<Vec<u8>, Refused> {
    if a.len() != b.len() {
        return Err(Refused::InvalidModel {
            reason: "z2_xor_vec length mismatch",
        });
    }
    let mut out = Vec::with_capacity(a.len());
    for (i, ai) in a.iter().copied().enumerate() {
        let bi = slice_copy(b, i, "z2_xor_vec b")?;
        if ai > 1 || bi > 1 {
            return Err(Refused::InvalidModel {
                reason: "z2_xor_vec non-bit entry",
            });
        }
        out.push(ai ^ bi);
    }
    Ok(out)
}

/// Checked Hamming weight of a bit vector in `F_2^k`.
pub fn hamming_weight_bits(bits: &[u8]) -> Result<usize, Refused> {
    let mut w: usize = 0;
    for b in bits.iter().copied() {
        if b > 1 {
            return Err(Refused::InvalidModel {
                reason: "hamming_weight_bits non-bit entry",
            });
        }
        if b == 1 {
            w = ck_add(w, 1, "hamming_weight inc")?;
        }
    }
    Ok(w)
}

/// Exhaustive `2^{num_ctxs}` census report for [`ClassicalZ2Retraction`] (`DER-14603`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassicalRetractionCensus {
    pub label: &'static str,
    pub num_vars: usize,
    pub num_ctxs: usize,
    pub rank_d0: usize,
    pub dim_h1: usize,
    pub total_targets: usize,
    pub classical_fixed_count: usize,
    pub contextual_count: usize,
    pub min_contextual_defect_weight: Option<usize>,
    pub max_contextual_defect_weight: usize,
    pub idempotent_on_all: bool,
    pub fixed_iff_class_zero_on_all: bool,
    pub defect_preserves_class_on_all: bool,
    pub xor_linear_on_all_pairs: bool,
    pub all_contextual_achieve_min_classical_distance: bool,
}

fn bit_vec_from_mask(mask: usize, len: usize) -> Result<Vec<u8>, Refused> {
    let mut out = Vec::with_capacity(len);
    for bit in 0..len {
        let sh = ck_shr_usize(mask, ck_u32(bit, "mask bit u32")?, "mask shr")?;
        out.push(ck_u8_from_usize(sh & 1, "mask bit u8")?);
    }
    Ok(out)
}

/// Exhaustively evaluate `retract_target` and `contextual_defect` across all `2^{num_ctxs}`
/// targets of `sys` (`64` for Mermin-Peres, `16` for GHZ, `8` for 3-window Specker),
/// checking `retract(retract(t)) == retract(t)`, `retract(t) == t <=> class(t) == 0`,
/// `class(defect(t)) == class(t)`, `F_2`-linearity, and minimum Hamming distance to `im(d0)`.
pub fn exhaust_classical_retraction_census(
    label: &'static str,
    sys: &Z2CechSystem,
) -> Result<ClassicalRetractionCensus, Refused> {
    if sys.num_ctxs > MAX_EXHAUSTIVE_RETRACT_CTXS {
        return Err(Refused::DomainBound {
            param: "retract_num_ctxs",
            given: sys.num_ctxs,
            max: MAX_EXHAUSTIVE_RETRACT_CTXS,
        });
    }
    let ret = ClassicalZ2Retraction::from_system_checked(sys)?;
    let total_targets = ck_shl_usize(
        1,
        ck_u32(sys.num_ctxs, "retract shift u32")?,
        "retract 2^ctxs",
    )?;

    let mut targets = Vec::with_capacity(total_targets);
    let mut retracts = Vec::with_capacity(total_targets);
    let mut classical_targets = Vec::new();
    for mask in 0..total_targets {
        let t = bit_vec_from_mask(mask, sys.num_ctxs)?;
        let rt = ret.retract_target(&t)?;
        if rt == t {
            classical_targets.push(t.clone());
        }
        targets.push(t);
        retracts.push(rt);
    }

    let mut classical_fixed_count: usize = 0;
    let mut contextual_count: usize = 0;
    let mut min_contextual_defect_weight: Option<usize> = None;
    let mut max_contextual_defect_weight: usize = 0;
    let mut idempotent_on_all = true;
    let mut fixed_iff_class_zero_on_all = true;
    let mut defect_preserves_class_on_all = true;
    let mut all_contextual_achieve_min_classical_distance = true;

    for idx in 0..total_targets {
        let t = slice_ref(&targets, idx, "census target")?;
        let rt = slice_ref(&retracts, idx, "census retract")?;
        let rrt = ret.retract_target(rt)?;
        if &rrt != rt {
            idempotent_on_all = false;
        }
        let dec_t = solve_z2_target(sys, &ret.analysis, t)?;
        let dec_rt = solve_z2_target(sys, &ret.analysis, rt)?;
        if !matches!(dec_rt, Z2TargetDecision::Exact { .. }) {
            idempotent_on_all = false;
        }
        let class_t = match &dec_t {
            Z2TargetDecision::Exact {
                cohomology_coords, ..
            } => (true, cohomology_coords.clone()),
            Z2TargetDecision::Obstructed {
                cohomology_coords, ..
            } => (false, cohomology_coords.clone()),
        };
        let is_fixed = rt == t;
        if is_fixed != class_t.0 {
            fixed_iff_class_zero_on_all = false;
        }

        let defect = z2_xor_vec(rt, t)?;
        let w_def = hamming_weight_bits(&defect)?;
        let dec_def = solve_z2_target(sys, &ret.analysis, &defect)?;
        let coords_def = match dec_def {
            Z2TargetDecision::Exact {
                cohomology_coords, ..
            } => cohomology_coords,
            Z2TargetDecision::Obstructed {
                cohomology_coords, ..
            } => cohomology_coords,
        };
        if coords_def != class_t.1 || (w_def == 0) != class_t.0 {
            defect_preserves_class_on_all = false;
        }

        if is_fixed {
            classical_fixed_count = ck_add(classical_fixed_count, 1, "classical_fixed_count")?;
        } else {
            contextual_count = ck_add(contextual_count, 1, "contextual_count")?;
            min_contextual_defect_weight = Some(match min_contextual_defect_weight {
                None => w_def,
                Some(cur) => cur.min(w_def),
            });
            if w_def > max_contextual_defect_weight {
                max_contextual_defect_weight = w_def;
            }
            let mut best_dist = usize::MAX;
            for c_vec in &classical_targets {
                let d_vec = z2_xor_vec(t, c_vec)?;
                let dist = hamming_weight_bits(&d_vec)?;
                if dist < best_dist {
                    best_dist = dist;
                }
            }
            if w_def != best_dist || w_def == 0 {
                all_contextual_achieve_min_classical_distance = false;
            }
        }
    }

    let mut xor_linear_on_all_pairs = true;
    for i in 0..total_targets {
        let ti = slice_ref(&targets, i, "lin ti")?;
        let rti = slice_ref(&retracts, i, "lin rti")?;
        for j in 0..total_targets {
            let tj = slice_ref(&targets, j, "lin tj")?;
            let rtj = slice_ref(&retracts, j, "lin rtj")?;
            let lhs = ret.retract_target(&z2_xor_vec(ti, tj)?)?;
            let rhs = z2_xor_vec(rti, rtj)?;
            if lhs != rhs {
                xor_linear_on_all_pairs = false;
            }
        }
    }

    Ok(ClassicalRetractionCensus {
        label,
        num_vars: sys.num_vars,
        num_ctxs: sys.num_ctxs,
        rank_d0: ret.analysis.rank_d0,
        dim_h1: ret.analysis.dim_h1,
        total_targets,
        classical_fixed_count,
        contextual_count,
        min_contextual_defect_weight,
        max_contextual_defect_weight,
        idempotent_on_all,
        fixed_iff_class_zero_on_all,
        defect_preserves_class_on_all,
        xor_linear_on_all_pairs,
        all_contextual_achieve_min_classical_distance,
    })
}
