//! Statement mutations for `fm/lean/WitnessedDifference/ResidueRefinement.lean`
//! (`DER-15020`, `DER-15021`, `DER-15022`, Test 1c) that must fail to compile.
//!
//! Every mutation alters a theorem into a genuinely false mathematical statement:
//! - `M01`: ordered vs unordered factor-of-2 residue drop (`+ 3` instead of `+ 2`, false on `n = 2`)
//! - `M02`: premature stopping prefix treated as zero-residue (`t < n - 1`, false at `n = 2, t = 0`)
//! - `M03`: naive value-count split claiming pair-halving on `(4,4,4,4,1,1,1,1)` (`408 <= 332` false)
//! - `M04`: dropping fibre count `c` in all-fibre coverage bound (false at `c = 2, N = 1`: `1 <= 2/3`)
//! - `M05`: dropping `delta != 0` in quadratic drift family (false at `delta = 0, N = 2`: `0 = 2`)
//! - `M06`: claiming 3-state continuation witness descends through transmitted report (false on `0` vs `1`)
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean toolchain and always runs.

use checks_g09::lean_mutation::{gate_on, Harness, Mutation};

const RESIDUE_HARNESS: Harness = Harness::new(
    "fm/lean/WitnessedDifference/ResidueRefinement.lean",
    "ResidueRefinementMutant.lean",
);

const RESIDUE_MUTATIONS: &[Mutation] = &[
    (
        "M01_rr_separatingStep_factor_of_two_flipped",
        "theorem separatingStep_progress {f n r : Nat} (F : Fam f n r) (a : Fin n → Int)\n    (q : Fin n → Fin r) (hsep : SeparatingStep F a q) :\n    residueCount (appendReport F q) a + 2 ≤ residueCount F a ∧",
        "theorem separatingStep_progress {f n r : Nat} (F : Fam f n r) (a : Fin n → Int)\n    (q : Fin n → Fin r) (hsep : SeparatingStep F a q) :\n    residueCount (appendReport F q) a + 3 ≤ residueCount F a ∧",
    ),
    (
        "M02_rr_sharpness_premature_stop_claims_zero",
        "theorem singletonPrefix_sharp_n_sub_one (n : Nat) (hn : 2 ≤ n) :\n    (∀ t : Nat, t < n - 1 → 0 < residueCount (singletonPrefix n t) (idReadout n) ∧",
        "theorem singletonPrefix_sharp_n_sub_one (n : Nat) (hn : 2 ≤ n) :\n    (∀ t : Nat, t < n - 1 → residueCount (singletonPrefix n t) (idReadout n) = 0 ∧",
    ),
    (
        "M03_rr_mult20_naive_split_claims_halving",
        "    2 * residueCount (appendReport (initEmptyFam 20) naiveHeavyLightBit) mult20Readout >\n      residueCount (initEmptyFam 20) mult20Readout ∧",
        "    2 * residueCount (appendReport (initEmptyFam 20) naiveHeavyLightBit) mult20Readout ≤\n      residueCount (initEmptyFam 20) mult20Readout ∧",
    ),
    (
        "M04_rr_all_fibre_bound_drops_fibre_count_c",
        "theorem all_fibre_union_miss_bound (ps : List Q) (p_min : Q)\n    (hmin_pos : 0 < p_min) (hmin1 : p_min ≤ 1)\n    (hmem : ∀ p ∈ ps, p_min ≤ p ∧ p ≤ 1) (N : Nat) :\n    minQ 1 (sumQ (ps.map fun p => qPow (1 - p) N)) ≤\n      minQ 1 (natToQ ps.length / (1 + natToQ N * p_min)) := by",
        "theorem all_fibre_union_miss_bound (ps : List Q) (p_min : Q)\n    (hmin_pos : 0 < p_min) (hmin1 : p_min ≤ 1)\n    (hmem : ∀ p ∈ ps, p_min ≤ p ∧ p ≤ 1) (N : Nat) :\n    minQ 1 (sumQ (ps.map fun p => qPow (1 - p) N)) ≤\n      minQ 1 (1 / (1 + natToQ N * p_min)) := by",
    ),
    (
        "M05_rr_drift_quadratic_drops_delta_nonzero",
        "theorem drift_return_family_quadratic_residue (f N : Nat) (a0 delta : Int) (hd : delta ≠ 0) :\n    residueCount (zeroConstFam f N) (driftReadout a0 delta N) = N * (N - 1) := by",
        "theorem drift_return_family_quadratic_residue (f N : Nat) (a0 delta : Int) :\n    residueCount (zeroConstFam f N) (driftReadout a0 delta N) = N * (N - 1) := by",
    ),
    (
        "M06_rr_continuation_3state_claims_descends",
        "theorem threeState_continuation_recovery_exact_min :\n    ¬ ContinuationDescends cont3Transmitted cont3Allowed ∧",
        "theorem threeState_continuation_recovery_exact_min :\n    ContinuationDescends cont3Transmitted cont3Allowed ∧",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    RESIDUE_HARNESS.assert_table_well_formed(RESIDUE_MUTATIONS);
}

#[test]
fn original_compiles_and_mutations_fail_to_compile() {
    if !gate_on("original_compiles_and_mutations_fail_to_compile") {
        return;
    }
    let original = RESIDUE_HARNESS.original();
    let control = RESIDUE_HARNESS.compile(&original);
    assert!(
        control.ok(),
        "{} does not compile (code {:?})\n{}",
        RESIDUE_HARNESS.source,
        control.code,
        control.out
    );

    let mut faults = Vec::new();
    for (label, old, new) in RESIDUE_MUTATIONS {
        let count = original.matches(old).count();
        if count != 1 {
            faults.push(format!(
                "{label}: anchor occurs {count} times in {}",
                RESIDUE_HARNESS.source
            ));
            continue;
        }
        if RESIDUE_HARNESS.compile(&original.replacen(old, new, 1)).ok() {
            faults.push(format!("{label} still compiles in {}", RESIDUE_HARNESS.source));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
