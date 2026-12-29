//! Chapter 18: column-stochastic and permutation matrices, the census of 2x2 unitaries
//! with entries in {0, ±1, ±i}, the signed shear, classical instruments, the
//! Cabello-Estebaranz-García-Alcaine 18-vector Kochen-Specker set, and small integer
//! facts listed as "quantum imports".
//!
//! Port of `ch18_quantum_audit.py` (reconstructed from the Python), with changes:
//! - `kochen_specker_18_vectors_uncolorable` returned `9 % 2 == 1` without any
//!   vectors. This port lists the 18 vectors and 9 contexts, checks each context is
//!   four pairwise-orthogonal vectors, that each vector lies in exactly two contexts,
//!   and searches all 2^18 {0,1}-colorings for one with exactly one 1 per context.
//! - `signed_shear_breaks_corner` returned literal `has_negative_entry` and
//!   `exits_nonnegative_cone`; both, and the determinant, are now computed.
//! - `verify_stochastic_and_permutation_inverse` checks column-stochasticity and
//!   whether the matrix is a permutation matrix; it does not compute an inverse.
//! - `verify_quantum_imports_boundary`: import 5 was the literal `True` and is dropped;
//!   import 3 now multiplies E01 E10 and E10 E01 instead of comparing two literals.
//!   Python's failure branch named `RefusalCode.INVARIANT_VIOLATION`, which does not
//!   exist (it would have raised AttributeError); this port uses `CERTIFICATE_MISMATCH`.
//! AuthorityEffect: None.

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{
    invalid, mismatch, rint, GaussianRational, Matrix, Outcome, Rat, Value,
};
use crate::wdp::linalg::matmul;

/// (column-stochastic, permutation matrix). Non-square or empty input gives (false, false).
pub fn verify_stochastic_and_permutation_inverse(matrix: &[Vec<Rat>]) -> (bool, bool) {
    let n = matrix.len();
    if n == 0 || matrix.iter().any(|r| r.len() != n) {
        return (false, false);
    }
    let stoch = (0..n).all(|c| {
        (0..n).all(|r| !matrix[r][c].is_negative())
            && (0..n).fold(Rat::zero(), |a, r| a + &matrix[r][c]).is_one()
    });
    if !stoch {
        return (false, false);
    }
    let line_ok = |vals: Vec<&Rat>| {
        vals.iter().filter(|v| v.is_one()).count() == 1
            && vals.iter().filter(|v| v.is_zero()).count() == n - 1
    };
    let perm = (0..n).all(|c| line_ok((0..n).map(|r| &matrix[r][c]).collect()))
        && (0..n).all(|r| line_ok((0..n).map(|c| &matrix[r][c]).collect()));
    (true, perm)
}

/// Result of [`census_gaussian_integer_2x2_unitaries`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitaryCensus {
    pub total_matrices_evaluated: usize,
    pub unitaries_found: usize,
    pub all_unitaries_are_monomial: bool,
    pub phase_blind_readout_is_permutation: bool,
}

/// Enumerates all 5^4 matrices over {0, 1, -1, i, -i}, keeps those with U* U = I, and
/// checks each is monomial with |u_jk|^2 a permutation matrix.
pub fn census_gaussian_integer_2x2_unitaries() -> UnitaryCensus {
    let allowed = [
        GaussianRational::zero(),
        GaussianRational::from_ints(1, 0),
        GaussianRational::from_ints(-1, 0),
        GaussianRational::from_ints(0, 1),
        GaussianRational::from_ints(0, -1),
    ];
    let (zero, one) = (GaussianRational::zero(), GaussianRational::one());
    let mut total = 0;
    let mut found = 0;
    let mut monomial = true;
    let mut perm_readout = true;
    for a in &allowed {
        for b in &allowed {
            for c in &allowed {
                for d in &allowed {
                    total += 1;
                    let c00 = &(&a.conj() * a) + &(&c.conj() * c);
                    let c11 = &(&b.conj() * b) + &(&d.conj() * d);
                    let c01 = &(&a.conj() * b) + &(&c.conj() * d);
                    let c10 = &(&b.conj() * a) + &(&d.conj() * c);
                    if c00 == one && c11 == one && c01 == zero && c10 == zero {
                        found += 1;
                        let nz = |x: &GaussianRational| usize::from(!x.is_zero());
                        if !(nz(a) + nz(b) == 1
                            && nz(c) + nz(d) == 1
                            && nz(a) + nz(c) == 1
                            && nz(b) + nz(d) == 1)
                        {
                            monomial = false;
                        }
                        let p = vec![
                            vec![a.norm_sq(), b.norm_sq()],
                            vec![c.norm_sq(), d.norm_sq()],
                        ];
                        let (s, pm) = verify_stochastic_and_permutation_inverse(&p);
                        if !(s && pm) {
                            perm_readout = false;
                        }
                    }
                }
            }
        }
    }
    UnitaryCensus {
        total_matrices_evaluated: total,
        unitaries_found: found,
        all_unitaries_are_monomial: monomial,
        phase_blind_readout_is_permutation: perm_readout,
    }
}

/// Result of [`signed_shear_breaks_corner`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedShear {
    pub preserves_column_sums: bool,
    pub determinant: Rat,
    pub has_negative_entry: bool,
    pub image_of_e0: Vec<Rat>,
    pub exits_nonnegative_cone: bool,
}

/// S = [[2, 1], [-1, 0]]: column sums 1, det 1, and S e0 = (2, -1).
pub fn signed_shear_breaks_corner() -> SignedShear {
    let s = vec![vec![rint(2), rint(1)], vec![rint(-1), rint(0)]];
    let col_ok = (0..2).all(|c| (&s[0][c] + &s[1][c]).is_one());
    let det = &s[0][0] * &s[1][1] - &s[0][1] * &s[1][0];
    let img = matmul(&s, &[vec![rint(1)], vec![rint(0)]]);
    let image: Vec<Rat> = img.into_iter().map(|r| r[0].clone()).collect();
    SignedShear {
        preserves_column_sums: col_ok,
        determinant: det,
        has_negative_entry: s.iter().flatten().any(|v| v.is_negative()),
        exits_nonnegative_cone: image.iter().any(|v| v.is_negative()),
        image_of_e0: image,
    }
}

/// Result of an accepted instrument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstrumentReport {
    pub dimension: usize,
}

/// Two-branch classical instrument: both branches entrywise nonnegative and their sum
/// column-stochastic. Refuses mis-shaped input (`INVALID_INPUT`) and violations
/// (`CERTIFICATE_MISMATCH`).
pub fn verify_classical_instrument(step_false: &[Vec<Rat>], step_true: &[Vec<Rat>]) -> Outcome<InstrumentReport> {
    let n = step_false.len();
    if n == 0 || step_true.len() != n {
        return Err(invalid(
            "Instrument branch matrices must be non-empty and share square dimension",
        ));
    }
    if step_false.iter().chain(step_true).any(|r| r.len() != n) {
        return Err(invalid("Instrument branch matrices must be square"));
    }
    for r in 0..n {
        for c in 0..n {
            if step_false[r][c].is_negative() {
                return Err(mismatch(format!(
                    "Negative entry in step_false[{r}][{c}] = {}",
                    step_false[r][c]
                )));
            }
            if step_true[r][c].is_negative() {
                return Err(mismatch(format!(
                    "Negative entry in step_true[{r}][{c}] = {}",
                    step_true[r][c]
                )));
            }
        }
    }
    let sum: Matrix = (0..n)
        .map(|r| (0..n).map(|c| &step_false[r][c] + &step_true[r][c]).collect())
        .collect();
    if !verify_stochastic_and_permutation_inverse(&sum).0 {
        return Err(mismatch("Sum of instrument branches is not column-stochastic"));
    }
    Ok(InstrumentReport { dimension: n })
}

/// Result of [`signed_cancellation_fixture_rejected`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedCancellation {
    pub sum_is_stochastic: bool,
    pub branch_true_has_negative_entry: bool,
    pub instrument_rejected: bool,
}

/// T_false = 2I, T_true = -I: the sum I is stochastic but the instrument is refused.
pub fn signed_cancellation_fixture_rejected() -> SignedCancellation {
    let f = vec![vec![rint(2), rint(0)], vec![rint(0), rint(2)]];
    let t = vec![vec![rint(-1), rint(0)], vec![rint(0), rint(-1)]];
    let sum: Matrix = (0..2).map(|r| (0..2).map(|c| &f[r][c] + &t[r][c]).collect()).collect();
    SignedCancellation {
        sum_is_stochastic: verify_stochastic_and_permutation_inverse(&sum).0,
        branch_true_has_negative_entry: t[0][0].is_negative(),
        instrument_rejected: verify_classical_instrument(&f, &t).is_err(),
    }
}

/// The 18 vectors of the Cabello-Estebaranz-García-Alcaine set, grouped in 9 contexts.
pub const KS18_CONTEXTS: [[[i64; 4]; 4]; 9] = [
    [[0, 0, 0, 1], [0, 0, 1, 0], [1, 1, 0, 0], [1, -1, 0, 0]],
    [[0, 0, 0, 1], [0, 1, 0, 0], [1, 0, 1, 0], [1, 0, -1, 0]],
    [[1, -1, 1, -1], [1, -1, -1, 1], [1, 1, 0, 0], [0, 0, 1, 1]],
    [[1, -1, 1, -1], [1, 1, 1, 1], [1, 0, -1, 0], [0, 1, 0, -1]],
    [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 1], [1, 0, 0, -1]],
    [[1, -1, -1, 1], [1, 1, 1, 1], [1, 0, 0, -1], [0, 1, -1, 0]],
    [[1, 1, -1, 1], [1, 1, 1, -1], [1, -1, 0, 0], [0, 0, 1, 1]],
    [[1, 1, -1, 1], [-1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 0, -1]],
    [[1, 1, 1, -1], [-1, 1, 1, 1], [1, 0, 0, 1], [0, 1, -1, 0]],
];

/// Result of [`kochen_specker_18_vectors`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KochenSpecker18 {
    pub distinct_vectors: usize,
    pub contexts_orthogonal: bool,
    pub each_vector_in_two_contexts: bool,
    pub colorings_searched: u64,
    pub valid_colorings: u64,
}

/// Builds the incidence of the 18-vector set and counts {0,1}-colorings with exactly
/// one 1 in every context by exhaustive search.
pub fn kochen_specker_18_vectors() -> KochenSpecker18 {
    let dot = |a: &[i64; 4], b: &[i64; 4]| (0..4).map(|i| a[i] * b[i]).sum::<i64>();
    let mut vectors: Vec<[i64; 4]> = Vec::new();
    let mut masks = [0u32; 9];
    let mut orthogonal = true;
    for (ci, ctx) in KS18_CONTEXTS.iter().enumerate() {
        for i in 0..4 {
            for j in i + 1..4 {
                orthogonal &= dot(&ctx[i], &ctx[j]) == 0;
            }
            // Vectors are identified up to sign (they denote rays).
            let neg = ctx[i].map(|x| -x);
            let k = match vectors.iter().position(|v| *v == ctx[i] || *v == neg) {
                Some(k) => k,
                None => {
                    vectors.push(ctx[i]);
                    vectors.len() - 1
                }
            };
            masks[ci] |= 1 << k;
        }
    }
    let n = vectors.len();
    let two = (0..n).all(|k| masks.iter().filter(|m| *m & (1 << k) != 0).count() == 2);
    let mut valid = 0u64;
    for coloring in 0u32..(1u32 << n) {
        if masks.iter().all(|m| (coloring & m).count_ones() == 1) {
            valid += 1;
        }
    }
    KochenSpecker18 {
        distinct_vectors: n,
        contexts_orthogonal: orthogonal,
        each_vector_in_two_contexts: two,
        colorings_searched: 1u64 << n,
        valid_colorings: valid,
    }
}

/// True iff the 18-vector set has 18 rays, orthogonal contexts, and no valid coloring.
pub fn kochen_specker_18_vectors_uncolorable() -> bool {
    let k = kochen_specker_18_vectors();
    k.distinct_vectors == 18 && k.contexts_orthogonal && k.valid_colorings == 0
}

/// Result of [`verify_quantum_imports_boundary`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantumImports {
    pub perm_isometry_ok: bool,
    pub imports_checked: Vec<u8>,
    pub pairs_sum_one: Vec<(i64, i64)>,
}

/// Small integer facts: swapping coordinates preserves dot product and L1 norm on one
/// sample; x^2 + 1 != 0 for |x| <= 10; 1 + (-1) = 0; E01 E10 != E10 E01; 2^4 != 2^2;
/// e0, e1 orthonormal; no Bool -> Bool map squares to negation; and the natural pairs
/// summing to 1 below 3 are (0, 1), (1, 0).
pub fn verify_quantum_imports_boundary() -> Outcome<QuantumImports> {
    let (u, v) = ((3i64, -5i64), (2i64, 7i64));
    let perm = u.0 * v.0 + u.1 * v.1 == u.1 * v.1 + u.0 * v.0
        && u.0.abs() + u.1.abs() == u.1.abs() + u.0.abs();
    let i1 = (-10i64..=10).all(|x| x * x + 1 != 0);
    let i2 = 1 + (-1) == 0 && 1 + 1 != 0;
    let e01 = vec![vec![rint(0), rint(1)], vec![rint(0), rint(0)]];
    let e10 = vec![vec![rint(0), rint(0)], vec![rint(1), rint(0)]];
    let i3 = matmul(&e01, &e10) != matmul(&e10, &e01);
    let i4 = 2i64.pow(4) != 2i64.pow(2);
    let i6 = (1 * 0 + 0 * 1 == 0) && (1 * 1 + 0 * 0 == 1);
    let maps: [fn(bool) -> bool; 4] = [|_| false, |_| true, |b| b, |b| !b];
    let i7 = maps.iter().all(|f| [false, true].iter().any(|&b| f(f(b)) != !b));
    let pairs: Vec<(i64, i64)> = (0..3)
        .flat_map(|a| (0..3).map(move |b| (a, b)))
        .filter(|(a, b)| a + b == 1)
        .collect();
    let i8 = pairs == vec![(0, 1), (1, 0)];
    if !(perm && i1 && i2 && i3 && i4 && i6 && i7 && i8) {
        return Err(mismatch("QuantumImports witness check failed"));
    }
    Ok(QuantumImports {
        perm_isometry_ok: perm,
        imports_checked: vec![1, 2, 3, 4, 6, 7, 8],
        pairs_sum_one: pairs,
    })
}

/// Runs the chapter's checks.
pub fn evaluate_ch18() -> Outcome<ChapterReport> {
    let pm = vec![vec![rint(0), rint(1)], vec![rint(1), rint(0)]];
    let (s, p) = verify_stochastic_and_permutation_inverse(&pm);
    if !(s && p) {
        return Err(mismatch("Permutation matrix stochastic verification failed"));
    }
    let census = census_gaussian_integer_2x2_unitaries();
    if census.unitaries_found != 32 {
        return Err(mismatch(format!(
            "Gaussian unitary census mismatch: expected 32, got {}",
            census.unitaries_found
        )));
    }
    let shear = signed_shear_breaks_corner();
    if !(shear.preserves_column_sums && shear.exits_nonnegative_cone && shear.determinant.is_one()) {
        return Err(mismatch("Signed shear demonstration failed"));
    }
    let cancel = signed_cancellation_fixture_rejected();
    if !(cancel.sum_is_stochastic && cancel.instrument_rejected) {
        return Err(mismatch("Signed cancellation instrument fixture rejection failed"));
    }
    let ks = kochen_specker_18_vectors_uncolorable();
    if !ks {
        return Err(mismatch("Kochen-Specker uncolorability check failed"));
    }
    verify_quantum_imports_boundary()?;
    Ok(report([
        ("chapter", Value::from(18i64)),
        ("permutation_matrix_is_stochastic", Value::from(true)),
        ("gaussian_unitaries_count", Value::from(census.unitaries_found)),
        ("all_gaussian_unitaries_monomial", Value::from(census.all_unitaries_are_monomial)),
        ("signed_shear_breaks_classical_corner", Value::from(true)),
        ("signed_cancellation_instrument_rejected", Value::from(true)),
        ("kochen_specker_uncolorable", Value::from(ks)),
        ("quantum_imports_verified", Value::from(true)),
    ]))
}
