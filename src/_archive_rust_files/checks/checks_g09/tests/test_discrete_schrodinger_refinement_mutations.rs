//! Statement mutations for `fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean`
//! (`DER-15000`, `DER-15001`, `DER-15002`) that must fail to compile.
//!
//! Each mutation drops a required hypothesis or alters a theorem conclusion so that the
//! mutated statement becomes mathematically false across the comparison class:
//! - `M01`: drops the factor `2` in `der15000_restriction_norm_bound` (falsified by even-supported data).
//! - `M02`: tightens `256` to `512` in `der15000_time_doubling_bound` (falsified at `M = 1`, small `T > 0`).
//! - `M03`: flips the minus sign in `der15000_spatial_stencil_identity` (falsified on `delta_0`).
//! - `M04`: claims `denseK4` fixes the odd mode `chi_1` in `der15001_n4_modes` (falsified since `K chi_1 = 0`).
//! - `M05`: replaces `cofQ p (natToQ p)` with `cone p` in `der15001_gauss_sum_norm` (unnormalized Gauss sum).
//! - `M06`: reverses the Fourier eigenvalue sign in `der15001_dense_V_eigenvalue` (`z^{+...}` instead of `z^{-...}`).
//! - `M07`: replaces the lower bound `(9 : F) / 640000 <= P(U^{p^2} psi)` with `(0 : F) = P(U^{p^2} psi)` in `der15001_smooth_fixed_time_negative`.
//! - `M08`: drops the positive-gap hypothesis `(hgPos : 0 < g)` in `der15002_explicit_gap_cancellation`.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.
//! The unmutated source and all eight mutants compile sequentially under
//! `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const REFINEMENT_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean",
    "DiscreteSchrodingerRefinementMutant.lean",
);

const REFINEMENT_MUTATIONS: &[Mutation] = &[
    (
        "M01_der15000_restriction_drops_factor_two",
        "theorem der15000_restriction_norm_bound {N : Nat} (hN : 0 < N) (f : VecN (2 * N)) :\n    meanNormSq (restrictEven f) ≤ 2 * meanNormSq f := by",
        "theorem der15000_restriction_norm_bound {N : Nat} (hN : 0 < N) (f : VecN (2 * N)) :\n    meanNormSq (restrictEven f) ≤ meanNormSq f := by",
    ),
    (
        "M02_der15000_time_doubling_tightens_256_to_512",
        "    meanNormSq (vsubG\n      (cayleyIter (by omega : 0 < N) L (T / natToQ M) M psi)\n      (cayleyIter (by omega : 0 < N) L (T / natToQ (2 * M)) (2 * M) psi)) ≤\n      powQ T 6 * B3 / (256 * powQ (natToQ M) 4) := by",
        "    meanNormSq (vsubG\n      (cayleyIter (by omega : 0 < N) L (T / natToQ M) M psi)\n      (cayleyIter (by omega : 0 < N) L (T / natToQ (2 * M)) (2 * M) psi)) ≤\n      powQ T 6 * B3 / (512 * powQ (natToQ M) 4) := by",
    ),
    (
        "M03_der15000_spatial_stencil_flips_sign",
        "    vsubG (lapOp hN L (restrictEven f)) (restrictEven (lapOp (by omega : 0 < 2 * N) L f)) =\n      vscaleQ (-((L / natToQ N) * (L / natToQ N) / 8))\n        (restrictEven (lapPow (by omega : 0 < 2 * N) L 2 f)) := by",
        "    vsubG (lapOp hN L (restrictEven f)) (restrictEven (lapOp (by omega : 0 < 2 * N) L f)) =\n      vscaleQ ((L / natToQ N) * (L / natToQ N) / 8)\n        (restrictEven (lapPow (by omega : 0 < 2 * N) L 2 f)) := by",
    ),
    (
        "M04_der15001_n4_claims_odd_mode_preserved",
        "theorem der15001_n4_modes :\n    denseK4 (chi4 ⟨1, by decide⟩) = vzeroG (N := 4) ∧\n    denseK4 (chi4 ⟨3, by decide⟩) = vzeroG (N := 4) ∧",
        "theorem der15001_n4_modes :\n    denseK4 (chi4 ⟨1, by decide⟩) = chi4 ⟨1, by decide⟩ ∧\n    denseK4 (chi4 ⟨3, by decide⟩) = vzeroG (N := 4) ∧",
    ),
    (
        "M05_der15001_gauss_sum_unnormalized_one",
        "theorem der15001_gauss_sum_norm {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :\n    cmul (gaussSumC p a) (cconj hp.ge1 hp.odd (gaussSumC p a)) = cofQ p (natToQ p) := by",
        "theorem der15001_gauss_sum_norm {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) :\n    cmul (gaussSumC p a) (cconj hp.ge1 hp.odd (gaussSumC p a)) = cone p := by",
    ),
    (
        "M06_der15001_dense_V_reverses_fourier_sign",
        "theorem der15001_dense_V_eigenvalue {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) (k : Fin p) :\n    denseVC hp.ge1 hp.odd a (chiC p k) =\n      vscaleC (cpow (cconj hp.ge1 hp.odd (cZ p)) (modInv p (4 * a) * k.val * k.val))\n              (chiC p k) := by",
        "theorem der15001_dense_V_eigenvalue {p a : Nat} (hp : IsOddPrime p) (ha : a % p ≠ 0) (k : Fin p) :\n    denseVC hp.ge1 hp.odd a (chiC p k) =\n      vscaleC (cpow (cZ p) (modInv p (4 * a) * k.val * k.val))\n              (chiC p k) := by",
    ),
    (
        "M07_der15001_smooth_fixed_time_claims_zero",
        "theorem der15001_smooth_fixed_time_negative {p : Nat} (hp : 5 ≤ p) (E : SmallAngleEmbedding p F) :\n    readoutProbF (smoothReadoutWF E) (twoModeStateF E coneF) = 0 ∧\n    (9 : F) / 640000 ≤\n      readoutProbF (smoothReadoutWF E)\n        (twoModeStateF E (cpowF (cayley1F (smoothTau F p * embLambda E)) (p * p))) := by",
        "theorem der15001_smooth_fixed_time_negative {p : Nat} (hp : 5 ≤ p) (E : SmallAngleEmbedding p F) :\n    readoutProbF (smoothReadoutWF E) (twoModeStateF E coneF) = 0 ∧\n    (0 : F) =\n      readoutProbF (smoothReadoutWF E)\n        (twoModeStateF E (cpowF (cayley1F (smoothTau F p * embLambda E)) (p * p))) := by",
    ),
    (
        "M08_der15002_cancellation_drops_gap_pos",
        "theorem der15002_explicit_gap_cancellation {z : ComplexOf F} (hz : cnormF z = 1)\n    (s0 d K : Nat) (hK : 0 < K) {g : F} (hgPos : 0 < g)\n    (hgLe : g ≤ cnormF (csubF (cpowF z d) coneF)) :",
        "theorem der15002_explicit_gap_cancellation {z : ComplexOf F} (hz : cnormF z = 1)\n    (s0 d K : Nat) (hK : 0 < K) {g : F}\n    (hgLe : g ≤ cnormF (csubF (cpowF z d) coneF)) :",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    REFINEMENT_HARNESS.assert_table_well_formed(REFINEMENT_MUTATIONS);
}

#[test]
fn original_compiles_and_mutations_fail_to_compile() {
    if !gate_on("original_compiles_and_mutations_fail_to_compile") {
        return;
    }
    let original = REFINEMENT_HARNESS.original();
    let control = REFINEMENT_HARNESS.compile(&original);
    assert!(
        control.ok(),
        "{} does not compile (code {:?})\n{}",
        REFINEMENT_HARNESS.source,
        control.code,
        control.out
    );
    let mut faults = Vec::new();
    for (label, old, new) in REFINEMENT_MUTATIONS {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!(
                "{label}: anchor occurs {count} times in {}",
                REFINEMENT_HARNESS.source
            ));
            continue;
        }
        if REFINEMENT_HARNESS.compile(&original.replacen(old, new, 1)).ok() {
            faults.push(format!(
                "{label} still compiles in {}",
                REFINEMENT_HARNESS.source
            ));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
