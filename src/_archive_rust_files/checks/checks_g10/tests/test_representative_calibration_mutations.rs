//! Statement mutations of RepresentativeCalibration that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports nothing beyond Lean core, so the mutants compile with plain
//! `lean` and no library build is needed first.
//!
//! Ported from `tests/test_representative_calibration_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/RepresentativeCalibration.lean"],
    mutant_file: "RepresentativeCalibrationMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_complete_drops_detector_constancy",
            source: 0,
            old: "theorem calibration_complete (classes : List (List Nat)) (R : List Nat)\n    (spec det : Nat → Bool) (hs : ClassConst classes spec) (hd : ClassConst classes det)\n",
            new: "theorem calibration_complete (classes : List (List Nat)) (R : List Nat)\n    (spec det : Nat → Bool) (hs : ClassConst classes spec)\n",
        },
        Mutation {
            label: "M2_sharpness_drops_apartness",
            source: 0,
            old: "(miss : List Nat) (w : Nat) (hs : ClassConst classes spec)\n    (hap : ∀ c, c ∈ classes → c ≠ miss → Apart c miss)\n    (hmiss : miss ∈ classes) (hw : w ∈ miss) (hmissed",
            new: "(miss : List Nat) (w : Nat) (hs : ClassConst classes spec)\n    (hmiss : miss ∈ classes) (hw : w ∈ miss) (hmissed",
        },
        Mutation {
            label: "M3_flip_is_identity",
            source: 0,
            old: "  if x ∈ miss then !spec x else spec x",
            new: "  if x ∈ miss then spec x else spec x",
        },
        Mutation {
            label: "M4_disj_is_legacy_notion",
            source: 0,
            old: "abbrev Disj (classes : List (List Nat)) : Prop := classes.Pairwise Apart",
            new: "abbrev Disj (classes : List (List Nat)) : Prop :=\n  ∀ c, c ∈ classes → ∀ d, d ∈ classes → c ≠ d → Apart c d",
        },
        Mutation {
            label: "M5_lower_bound_off_by_one",
            source: 0,
            old: "    Meets classes R → classes.length ≤ R.length\n  | [], R, _, _",
            new: "    Meets classes R → classes.length + 1 ≤ R.length\n  | [], R, _, _",
        },
        Mutation {
            label: "M6_meets_flipped_to_exists_class_one_probe",
            source: 0,
            old: "  ∀ c, c ∈ classes → ∃ r, r ∈ R ∧ r ∈ c\n\n/-- `f` and `g` agree",
            new: "  ∃ c, c ∈ classes ∧ ∃ r, r ∈ R ∧ r ∈ c\n\n/-- `f` and `g` agree",
        },
        Mutation {
            label: "M7_overlap_fixture_made_disjoint",
            source: 0,
            old: "¬ ClassConst [[1, 2], [2, 3]] (flipOn [1, 2] (fun _ => false)) := by",
            new: "¬ ClassConst [[1, 2], [3, 4]] (flipOn [1, 2] (fun _ => false)) := by",
        },
        Mutation {
            label: "M8_repeated_class_claims_disjoint",
            source: 0,
            old: "theorem repeated_not_disjoint : ¬ Disj [[1], [1]] := by decide",
            new: "theorem repeated_not_disjoint : Disj [[1], [1]] := by decide",
        },
        Mutation {
            label: "M9_nonconstant_det_fixture_agrees_on_class",
            source: 0,
            old: "      ¬ AgreeOn [0, 1] (fun _ => false) (fun x => x == 1) := by",
            new: "      AgreeOn [0, 1] (fun _ => false) (fun x => x == 1) := by",
        },
        Mutation {
            label: "M10_fixture_detector_equals_spec_on_seven",
            source: 0,
            old: "def fxDet (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 7",
            new: "def fxDet (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 4",
        },
        Mutation {
            label: "M11_fixture_probe_list_misses_class",
            source: 0,
            old: "      Meets fxClasses [0, 1, 3] ∧ AgreeOn [0, 1, 3] fxSpec fxDet := by",
            new: "      Meets fxClasses [0, 1] ∧ AgreeOn [0, 1, 3] fxSpec fxDet := by",
        },
        Mutation {
            label: "M12_heads_length_wrong",
            source: 0,
            old: "theorem heads_length : ∀ classes : List (List Nat), (heads classes).length = classes.length\n",
            new: "theorem heads_length : ∀ classes : List (List Nat), (heads classes).length = classes.length + 1\n",
        },
        Mutation {
            label: "M13_converse_drops_probe_hypothesis",
            source: 0,
            old: "    (hR : ∀ r, r ∈ R → ∃ c, c ∈ classes ∧ r ∈ c)\n    (h : ∀ c, c ∈ classes → AgreeOn c spec det) : AgreeOn R spec det := by",
            new: "    (h : ∀ c, c ∈ classes → AgreeOn c spec det) : AgreeOn R spec det := by",
        },
        Mutation {
            label: "M14_valid_iff_meets_drops_apartness",
            source: 0,
            old: "theorem valid_iff_meets (classes : List (List Nat)) (R : List Nat) (hd : DistinctApart classes)\n",
            new: "theorem valid_iff_meets (classes : List (List Nat)) (R : List Nat)\n",
        },
        Mutation {
            label: "M15_overlap_valid_fixture_made_apart",
            source: 0,
            old: "theorem overlap_valid_not_meets : Valid [[1, 2], [2]] [1] ∧ ¬ Meets [[1, 2], [2]] [1] := by",
            new: "theorem overlap_valid_not_meets : Valid [[1, 2], [3]] [1] ∧ ¬ Meets [[1, 2], [3]] [1] := by",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
