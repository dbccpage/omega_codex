//! Statement mutations of AccountabilityInstances (DER-349) that must fail to compile.
//!
//! The 24 mutations below each make a definition or a theorem statement false: label, text
//! to replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it. They cover the four parts of the node: the kinds of local green
//! and global red (M01 to M06), the justified no-change, where both the silent answer and
//! the reflexive request must stay refuted (M07 to M17), context change (M18, M19), and
//! obligations, where closing must not count as establishing (M20 to M24).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness {
    timeout: true,
    ..Harness::new("fm/lean/WitnessedDifference/AccountabilityInstances.lean", "AccountabilityInstancesMutant.lean")
};

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_same_report_with_one_side_green",
        "(hp : AllGreen E p) (hq : AllGreen E q) : report E p = report E q :=",
        "(hp : AllGreen E p) : report E p = report E q :=",
    ),
    (
        "M02_no_decoder_from_two_red_presentations",
        "(ok : Eg q = true) : ¬ FactorsOnImage (report E) Eg := by",
        "(ok : Eg q = false) : ¬ FactorsOnImage (report E) Eg := by",
    ),
    (
        "M03_constant_verdict_turns_all_green_green",
        "(green : AllGreen E q) : Eg q = false := by",
        "(green : AllGreen E q) : Eg q = true := by",
    ),
    (
        "M04_witness_has_zero_defect",
        "(E true w.p) (E false w.p) (Eg w.p) = -1 := by",
        "(E true w.p) (E false w.p) (Eg w.p) = 0 := by",
    ),
    (
        "M05_wrong_rule_fixture_loses_information",
        "Nonempty (LGGRWitness unitE notBoth) ∧ FiberConstant (report unitE) notBoth := by",
        "Nonempty (LGGRWitness unitE notBoth) ∧ ¬ FiberConstant (report unitE) notBoth := by",
    ),
    (
        "M06_global_verdict_reads_only_what_locals_read",
        "def allThree (p : Bool × Bool × Bool) : Bool := p.1 && p.2.1 && p.2.2",
        "def allThree (p : Bool × Bool × Bool) : Bool := p.1 && p.2.1",
    ),
    (
        "M07_pointwise_answer_gives_constancy",
        "(∀ p0, ∃ a, ∀ p, Q p = Q p0 → a = f p) ↔ FiberConstant Q f := by",
        "(∀ p0, ∃ a, a = f p0) ↔ FiberConstant Q f := by",
    ),
    (
        "M08_request_forced_without_a_differing_need",
        "(p q : P) (same : Q q = Q p) (differ : f q ≠ f p) : rho (Q p) = Resp.ask := by",
        "(p q : P) (same : Q q = Q p) : rho (Q p) = Resp.ask := by",
    ),
    (
        "M09_request_forced_by_another_report_class",
        "(p q : P) (same : Q q = Q p) (differ : f q ≠ f p) : rho (Q p) = Resp.ask := by",
        "(p q : P) (differ : f q ≠ f p) : rho (Q p) = Resp.ask := by",
    ),
    (
        "M10_answer_forced_without_constancy",
        "(p : P) (constant : ∀ q, Q q = Q p → f q = f p) : rho (Q p) = Resp.act (f p) := by",
        "(p : P) : rho (Q p) = Resp.act (f p) := by",
    ),
    (
        "M11_correct_allows_requesting_anywhere",
        "       (rho (Q p) = Resp.ask → ∃ q, Q q = Q p ∧ f q ≠ f p)",
        "       True",
    ),
    (
        "M12_correct_allows_any_answer",
        "  ∀ p, (∀ a, rho (Q p) = Resp.act a → a = f p) ∧",
        "  ∀ p, True ∧",
    ),
    (
        "M13_silent_answer_refuted_without_a_need_for_another_action",
        "    (needs : f q ≠ quiet) : ¬ Correct Q f rho := by",
        "    : ¬ Correct Q f rho := by",
    ),
    (
        "M14_request_refuted_on_a_mixed_class",
        "    (p : P) (constant : ∀ q, Q q = Q p → f q = f p) (asked : rho (Q p) = Resp.ask) :",
        "    (p : P) (asked : rho (Q p) = Resp.ask) :",
    ),
    (
        "M15_fixture_must_request_with_the_lamp_off",
        "(hc : Correct lamp needed rho) : rho true = Resp.ask :=",
        "(hc : Correct lamp needed rho) : rho false = Resp.ask :=",
    ),
    (
        "M16_fixture_responder_never_requests",
        "Correct lamp needed (fun d => if d then Resp.ask else Resp.act Move.change) := by",
        "Correct lamp needed (fun _ => Resp.act Move.change) := by",
    ),
    (
        "M17_fixture_hidden_coordinate_never_matters",
        "def needed (p : Bool × Bool) : Move :=\n  if p.1 then (if p.2 then Move.keep else Move.change) else Move.change",
        "def needed (p : Bool × Bool) : Move :=\n  Move.change",
    ),
    (
        "M18_constancy_survives_more_presentations",
        "    ¬ FiberConstant (fun _ : Bool => ()) (fun b : Bool => b) := by",
        "    FiberConstant (fun _ : Bool => ()) (fun b : Bool => b) := by",
    ),
    (
        "M19_constancy_passes_to_an_unrelated_report",
        "(c : D' → D) (hc : ∀ p, c (Q' p) = Q p)",
        "(c : D' → D)",
    ),
    (
        "M20_a_waiver_establishes",
        "  | Resolution.discharged => true\n  | _ => false",
        "  | Resolution.discharged => true\n  | Resolution.waived => true\n  | _ => false",
    ),
    (
        "M21_refusal_left_out_of_closed_without_establishing",
        "(r = Resolution.waived ∨ r = Resolution.superseded ∨ r = Resolution.refused) := by",
        "(r = Resolution.waived ∨ r = Resolution.superseded) := by",
    ),
    (
        "M22_certification_needs_only_closing",
        "  own_discharged : ∀ n, cert n → establishes (own n) = true",
        "  own_discharged : ∀ n, cert n → closed (own n) = true",
    ),
    (
        "M23_no_promotion_against_the_dependency_direction",
        "(R : CertRule dep own cert) (n m : N) (path : Reaches dep n m)\n    (owed : establishes (own m) = false) : ¬ cert n := by",
        "(R : CertRule dep own cert) (n m : N) (path : Reaches dep m n)\n    (owed : establishes (own m) = false) : ¬ cert n := by",
    ),
    (
        "M24_no_decoder_from_ledgers_with_different_summaries",
        "(L L' : N → Resolution) (same : summary L = summary L') (n : N)",
        "(L L' : N → Resolution) (n : N)",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 24);
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail_parallel(MUTATIONS);
}
