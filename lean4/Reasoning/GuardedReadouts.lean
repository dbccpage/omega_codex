import ConfluenceFlip
import Derivation.Initiality
import Derivation.IsoCanon
import FidelityAdequacy
import NormalFormsCore
import WitnessedDifference.LggrIGlobalFailure

namespace Reasoning.GuardedReadouts

-- OWE-3266. The guard supplies a locally red, globally red sample.
-- Its other fields are unnecessary for the strict inequality.
open WitnessedDifference.LggrIMetricDefinitions.Source
open WitnessedDifference.LggrIGlobalFailure.Source

theorem count_positive_of_witness (p : EvalTriple → Bool) (xs : List EvalTriple)
    (w : ∃ t ∈ xs, p t = true) : 0 < classCount p xs := by
  induction xs with
  | nil => simp at w
  | cons x xs ih =>
    obtain ⟨t, ht, hp⟩ := w
    rcases List.mem_cons.mp ht with h | h
    · subst t
      simp only [classCount, hp, if_true]
      omega
    · have hpos := ih ⟨t, h, hp⟩
      simp only [classCount]
      omega

theorem guarded_ngd_lt_failures (xs : List EvalTriple)
    (lrgrWitness : ∃ t ∈ xs, isLRGRTriple t = true) :
    classCount isNGDTriple xs < globalFailureCount xs := by
  rw [global_failure_count_eq_ngd_add_lrgr]
  exact Nat.lt_add_of_pos_right (count_positive_of_witness isLRGRTriple xs lrgrWitness)

-- OWE-3324

theorem dedup_load_bearing : type_of% @Initiality.dedup_load_bearing :=
  @Initiality.dedup_load_bearing

theorem require_guard_load_bearing : type_of% @Initiality.require_guard_load_bearing :=
  @Initiality.require_guard_load_bearing

theorem accept_guard_load_bearing : type_of% @Initiality.accept_guard_load_bearing :=
  @Initiality.accept_guard_load_bearing

theorem budget_gate_load_bearing : type_of% @Initiality.budget_gate_load_bearing :=
  @Initiality.budget_gate_load_bearing

theorem license_gate_load_bearing : type_of% @Initiality.license_gate_load_bearing :=
  @Initiality.license_gate_load_bearing

theorem refusal_certificate_load_bearing : type_of% @Initiality.refusal_certificate_load_bearing :=
  @Initiality.refusal_certificate_load_bearing

-- OWE-3325

open Derivation in
theorem iso_of_relabel_eq {r s : Regime}
    (πr : DRen r.data) (φr : DRen r.forms.length)
    (πs : DRen s.data) (φs : DRen s.forms.length)
    (hr : ∀ q ∈ r.reqs, q.1 ≤ q.2) (hs : ∀ q ∈ s.reqs, q.1 ≤ q.2)
    (heq : relabel r πr φr = relabel s πs φs) : Nonempty (Iso r s) :=
  ⟨Derivation.iso_of_relabel_eq πr φr πs φs hr hs heq⟩

-- OWE-3331

theorem step_r_orig_branch1 : type_of% @SymbolGame.ConfluenceFlip.step_r_orig_branch1 :=
  @SymbolGame.ConfluenceFlip.step_r_orig_branch1

theorem step_r_orig_branch2 : type_of% @SymbolGame.ConfluenceFlip.step_r_orig_branch2 :=
  @SymbolGame.ConfluenceFlip.step_r_orig_branch2

theorem cc_is_nf_orig : type_of% @SymbolGame.ConfluenceFlip.cc_is_nf_orig :=
  @SymbolGame.ConfluenceFlip.cc_is_nf_orig

theorem aa_is_nf_orig : type_of% @SymbolGame.ConfluenceFlip.aa_is_nf_orig :=
  @SymbolGame.ConfluenceFlip.aa_is_nf_orig

theorem r_orig_not_joinable : type_of% @SymbolGame.ConfluenceFlip.r_orig_not_joinable :=
  @SymbolGame.ConfluenceFlip.r_orig_not_joinable

-- OWE-3332

theorem detector_adequacy_rejects_constant_detectors : type_of% @PaperER007.detector_adequacy_rejects_constant_detectors :=
  @PaperER007.detector_adequacy_rejects_constant_detectors

-- OWE-3333

theorem constant_pass_detector_is_total : type_of% @PaperER007.constant_pass_detector_is_total :=
  @PaperER007.constant_pass_detector_is_total

theorem constant_pass_detector_not_adequate : type_of% @PaperER007.constant_pass_detector_not_adequate :=
  @PaperER007.constant_pass_detector_not_adequate

theorem eight_clause_fidelity_does_not_certify_constant_detector : type_of% @PaperER007.eight_clause_fidelity_does_not_certify_constant_detector :=
  @PaperER007.eight_clause_fidelity_does_not_certify_constant_detector

theorem finite_bool_fidelity_adequacy_separation : type_of% @PaperER007.finite_bool_fidelity_adequacy_separation :=
  @PaperER007.finite_bool_fidelity_adequacy_separation

-- OWE-3334

theorem scalar_max_fails_quotient_descent : type_of% @NormalForms.scalar_max_fails_quotient_descent :=
  @NormalForms.scalar_max_fails_quotient_descent

-- OWE-3335

theorem observer_relative_monotonicity : type_of% @NormalForms.observer_relative_monotonicity :=
  @NormalForms.observer_relative_monotonicity

theorem observer_relativity_asymmetry : type_of% @NormalForms.observer_relativity_asymmetry :=
  @NormalForms.observer_relativity_asymmetry

end Reasoning.GuardedReadouts
