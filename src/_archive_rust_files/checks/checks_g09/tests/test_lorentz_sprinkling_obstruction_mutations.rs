//! Statement mutations on `fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`
//! (`DER-15030`, `DER-15031`, `DER-15032`, `DER-15033`) that must fail to compile.
//!
//! Each mutation drops a required hypothesis or replaces a verified constant with a
//! falsified alternative (e.g., `k = 1` closure, contracting-ray forward escape,
//! `4^m` denominator bug, identical-site tie `7/8`, dropped overlap covariance `5/64`,
//! invalid `1/(4N)` variance bound, biased random-2D mean, dropped random-2D overlap).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.
//! `original_compiles_and_mutations_fail_to_compile` runs under `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const LORENTZ_SPRINKLING_HARNESS: Harness = Harness::new(
    "fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean",
    "LorentzSprinklingObstructionMutant.lean",
);

const LORENTZ_SPRINKLING_MUTATIONS: &[Mutation] = &[
    (
        "M01_der15030_drops_k_ne_one_hyp",
        "theorem finite_boost_closed_subset_origin {a b : Q} (hnorm : Normalized a b)\n    (hk0 : 0 < doppler a b) (hk1 : doppler a b ≠ 1)\n    (S : List Event) (hclosed : ∀ e ∈ S, boostEvent a b e ∈ S) :",
        "theorem finite_boost_closed_subset_origin {a b : Q} (hnorm : Normalized a b)\n    (hk0 : 0 < doppler a b)\n    (S : List Event) (hclosed : ∀ e ∈ S, boostEvent a b e ∈ S) :",
    ),
    (
        "M02_der15031_contracting_ray_claims_forward_escape",
        "    (∀ m : Nat, l1NormEvent (iterBoost (5 / 4) (3 / 4) (1, 1) m) ≤ 2) ∧",
        "    (∀ m : Nat, 2 < l1NormEvent (iterBoost (5 / 4) (3 / 4) (1, 1) m)) ∧",
    ),
    (
        "M03_der15031_lattice_den_claims_4_pow_m",
        "    (∀ (n : Int) (d : Nat), 0 < d →\n      (iterBoost (5 / 4) (3 / 4) (1, 0) m).1 = (n : Q) / natToQ d → 2 ^ (m + 1) ∣ d) ∧",
        "    (∀ (n : Int) (d : Nat), 0 < d →\n      (iterBoost (5 / 4) (3 / 4) (1, 0) m).1 = (n : Q) / natToQ d → 4 ^ m ∣ d) ∧",
    ),
    (
        "M04_der15032_pGrid_22_claims_7_8_identical_tie",
        "    pGrid 2 2 = 5 / 8 ∧",
        "    pGrid 2 2 = 7 / 8 ∧",
    ),
    (
        "M05_der15032_varGrid_223_drops_overlap_cov",
        "    varGrid 2 2 3 = 17 / 192 ∧",
        "    varGrid 2 2 3 = 5 / 64 ∧",
    ),
    (
        "M06_der15032_varGrid_claims_strict_quarter_bound",
        "    (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) ≤ 1 / (2 * natToQ N) := by",
        "    (2 * natToQ N + 5) / (18 * natToQ N * natToQ (N - 1)) ≤ 1 / (4 * natToQ N) := by",
    ),
    (
        "M07_der15033_expected_mean_claims_biased",
        "    meanPermOrderingFrac N = 1 / 2 := by",
        "    meanPermOrderingFrac N = 5 / 8 := by",
    ),
    (
        "M08_der15033_variance_drops_overlap_term",
        "    varPermRelCount N = natToQ N * natToQ (N - 1) * (2 * natToQ N + 5) / 72 ∧",
        "    varPermRelCount N = natToQ N * natToQ (N - 1) / 8 ∧",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    LORENTZ_SPRINKLING_HARNESS.assert_table_well_formed(LORENTZ_SPRINKLING_MUTATIONS);
}

#[test]
fn original_compiles_and_mutations_fail_to_compile() {
    if !gate_on("original_compiles_and_mutations_fail_to_compile") {
        return;
    }
    let original = LORENTZ_SPRINKLING_HARNESS.original();
    let control = LORENTZ_SPRINKLING_HARNESS.compile(&original);
    assert!(
        control.ok(),
        "{} does not compile (code {:?})\n{}",
        LORENTZ_SPRINKLING_HARNESS.source,
        control.code,
        control.out
    );

    let mut faults = Vec::new();
    for (label, old, new) in LORENTZ_SPRINKLING_MUTATIONS {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!(
                "{label}: anchor occurs {count} times in {}",
                LORENTZ_SPRINKLING_HARNESS.source
            ));
            continue;
        }
        if LORENTZ_SPRINKLING_HARNESS
            .compile(&original.replacen(old, new, 1))
            .ok()
        {
            faults.push(format!(
                "{label} still compiles in {}",
                LORENTZ_SPRINKLING_HARNESS.source
            ));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
