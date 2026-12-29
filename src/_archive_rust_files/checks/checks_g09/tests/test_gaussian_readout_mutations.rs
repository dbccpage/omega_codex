//! Statement mutations of `WitnessedDifference.GaussianReadout` (`DER-12306`)
//! that must fail to compile.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_image_m_drops_mod2_parity",
        "theorem image_m (s : L) :\n    (∃ t : L, m t = s) ↔ eqMod2 s.1 s.2 := by",
        "theorem image_m (s : L) :\n    (∃ t : L, m t = s) ↔ True := by",
    ),
    (
        "M02_depth_sum_claims_double_k",
        "theorem depth_sum (s : L) (p : Root) (n k j : Nat)\n    (h : iterM n p.val = s) (hk : vTwoIs s k) (hj : vTwoIs (m s) j) :\n    n = k + j := by",
        "theorem depth_sum (s : L) (p : Root) (n k j : Nat)\n    (h : iterM n p.val = s) (hk : vTwoIs s k) (hj : vTwoIs (m s) j) :\n    n = k + k := by",
    ),
    (
        "M03_off_axis_root_class_size_four",
        "    ((p.val.1 ≠ zg ∧ p.val.2 ≠ zg) → classSize p.val 8) := by",
        "    ((p.val.1 ≠ zg ∧ p.val.2 ≠ zg) → classSize p.val 4) := by",
    ),
    (
        "M04_mix_swap_par_drops_par",
        "theorem mix_swap_par (R : Readout) (c : Scale) (hc : posScale c) :\n    (OK R ∧ Mix R c ∧ Swap R ∧ Par R) ↔ listed R c := by",
        "theorem mix_swap_par (R : Readout) (c : Scale) (hc : posScale c) :\n    (OK R ∧ Mix R c ∧ Swap R) ↔ listed R c := by",
    ),
    (
        "M05_add_iff_separable_drops_origin_zero",
        "theorem add_iff_separable (R : Readout) (h0 : R zl = 0) :\n    AddAxes R ↔ Sep R := by",
        "theorem add_iff_separable (R : Readout) (_h0 : True) :\n    AddAxes R ↔ Sep R := by",
    ),
    (
        "M06_bounded_search_horizon_off_by_one",
        "theorem testComponent_depth_le_l1Bound {n : Nat} {p : L}\n    (hp : signedPerm testPair p) : n ≤ l1Bound (iterM n p) := by",
        "theorem testComponent_depth_le_l1Bound {n : Nat} {p : L}\n    (hp : signedPerm testPair p) : n + 1 ≤ l1Bound (iterM n p) := by",
    ),
    (
        "M07_ex_re_im_claimed_axis_additive",
        "    exReIm testPair = 0 ∧ exReIm (realG 1, zg) + exReIm (zg, imagG 1) = 2 ∧\n    ¬ AddAxes exReIm ∧ ¬ Sep exReIm := by",
        "    exReIm testPair = 0 ∧ exReIm (realG 1, zg) + exReIm (zg, imagG 1) = 2 ∧\n    AddAxes exReIm ∧ ¬ Sep exReIm := by",
    ),
    (
        "M08_ex_real_wrong_axis_sum",
        "    exReal testPair = 0 ∧ exReal (realG 1, zg) + exReal (zg, imagG 1) = 1 ∧",
        "    exReal testPair = 0 ∧ exReal (realG 1, zg) + exReal (zg, imagG 1) = 2 ∧",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/WitnessedDifference/GaussianReadout.lean",
            "GaussianReadoutMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
