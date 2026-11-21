import Derivation.Breaking
import Derivation.Completion
import Derivation.ControllerCategory
import Derivation.Ext
import Derivation.FidelityClosure
import Derivation.GraphGenesis
import Derivation.PresentationDescent
import Derivation.PresentationRelativity
import Derivation.PrimitiveCats
import Derivation.Represented
import Derivation.ResidualClosure
import Derivation.Rounds
import Derivation.RuleBridge
import Derivation.StableContent
import Derivation.TransitionAlphabet
import Derivation.TransitionTransport

namespace Reasoning.PresentationObligations

-- OWE-3323
theorem validResponse_ext : type_of% @Derivation.validResponse_ext :=
  @Derivation.validResponse_ext

-- OWE-3326
theorem common_refinement_closes_current_obstruction : type_of% @ResidualClosure.common_refinement_closes_current_obstruction :=
  @ResidualClosure.common_refinement_closes_current_obstruction

-- OWE-3327
theorem common_refinement_strictly_splits_left_face : type_of% @ResidualClosure.common_refinement_strictly_splits_left_face :=
  @ResidualClosure.common_refinement_strictly_splits_left_face

-- OWE-3328
theorem validResponse_dropRules : type_of% @Derivation.validResponse_dropRules :=
  @Derivation.validResponse_dropRules

-- OWE-3329, OWE-3580
theorem rule_item_never_minimal : type_of% @Derivation.rule_item_never_minimal :=
  @Derivation.rule_item_never_minimal

-- OWE-3330
theorem validResponse_rename : type_of% @Derivation.validResponse_rename :=
  @Derivation.validResponse_rename

-- OWE-3566
theorem selector_iff_common_fixed_point : type_of% @Breaking.selector_iff_common_fixed_point :=
  @Breaking.selector_iff_common_fixed_point

theorem no_orbit_constant_equivariant_endomap : type_of% @Breaking.no_orbit_constant_equivariant_endomap :=
  @Breaking.no_orbit_constant_equivariant_endomap

theorem no_fixed_point_free_involution_on_Tri : type_of% @Breaking.no_fixed_point_free_involution_on_Tri :=
  @Breaking.no_fixed_point_free_involution_on_Tri

-- OWE-3567
theorem rule1_repair_or_extension : type_of% @Completion.rule1_repair_or_extension :=
  @Completion.rule1_repair_or_extension

theorem witness_not_separation : type_of% @Completion.witness_not_separation :=
  @Completion.witness_not_separation

theorem separation_not_witness : type_of% @Completion.separation_not_witness :=
  @Completion.separation_not_witness

theorem ofWorld_obstruction : type_of% @Completion.ofWorld_obstruction :=
  @Completion.ofWorld_obstruction

-- OWE-3570
theorem no_initial_ctrl : type_of% @ControllerCategory.no_initial_ctrl :=
  @ControllerCategory.no_initial_ctrl

theorem allKinds_length : type_of% @ControllerCategory.allKinds_length :=
  @ControllerCategory.allKinds_length

theorem live_census : type_of% @ControllerCategory.live_census :=
  @ControllerCategory.live_census

theorem sims_never_unique : type_of% @ControllerCategory.sims_never_unique :=
  @ControllerCategory.sims_never_unique

theorem strict_not_unique : type_of% @ControllerCategory.strict_not_unique :=
  @ControllerCategory.strict_not_unique

-- OWE-3571
theorem holonomy_residual_refuses_faithful_network_descent : type_of% @FidelityClosure.holonomy_residual_refuses_faithful_network_descent :=
  @FidelityClosure.holonomy_residual_refuses_faithful_network_descent

theorem class_eq_iff_coherent_path : type_of% @FidelityClosure.class_eq_iff_coherent_path :=
  @FidelityClosure.class_eq_iff_coherent_path

theorem label_descends_iff_fidelity_invariant : type_of% @FidelityClosure.label_descends_iff_fidelity_invariant :=
  @FidelityClosure.label_descends_iff_fidelity_invariant

-- OWE-3572
theorem family_never_grows_carrier : type_of% @GraphGenesis.family_never_grows_carrier :=
  @GraphGenesis.family_never_grows_carrier

theorem internal_family_cannot_grow_carrier : type_of% @GraphGenesis.internal_family_cannot_grow_carrier :=
  @GraphGenesis.internal_family_cannot_grow_carrier

theorem graph_growth_is_supplied : type_of% @GraphGenesis.graph_growth_is_supplied :=
  @GraphGenesis.graph_growth_is_supplied

-- OWE-3575
theorem faithful_descent_iff_round_trip_coherent : type_of% @PresentationDescent.faithful_descent_iff_round_trip_coherent :=
  @PresentationDescent.faithful_descent_iff_round_trip_coherent

theorem translation_gap_refuses_totalization : type_of% @PresentationDescent.translation_gap_refuses_totalization :=
  @PresentationDescent.translation_gap_refuses_totalization

-- OWE-3576
theorem forced_split_of_factorization_failure : type_of% @PresentationRelativity.forced_split_of_factorization_failure :=
  @PresentationRelativity.forced_split_of_factorization_failure

theorem presentationIdentity_iff_fiberIdentity : type_of% @PresentationRelativity.presentationIdentity_iff_fiberIdentity :=
  @PresentationRelativity.presentationIdentity_iff_fiberIdentity

theorem presentationIdentity_iff_residualEmpty : type_of% @PresentationRelativity.presentationIdentity_iff_residualEmpty :=
  @PresentationRelativity.presentationIdentity_iff_residualEmpty

-- OWE-3577
theorem no_terminal_pres2 : type_of% @PrimitiveCats.no_terminal_pres2 :=
  @PrimitiveCats.no_terminal_pres2

theorem no_terminal_pres : type_of% @PrimitiveCats.no_terminal_pres :=
  @PrimitiveCats.no_terminal_pres

-- OWE-3578
theorem represented_progress : type_of% @Represented.represented_progress :=
  @Represented.represented_progress

theorem progress_needs_budget : type_of% @Represented.progress_needs_budget :=
  @Represented.progress_needs_budget

theorem progress_needs_license : type_of% @Represented.progress_needs_license :=
  @Represented.progress_needs_license

theorem quiescent_stable : type_of% @Represented.quiescent_stable :=
  @Represented.quiescent_stable

-- OWE-3579
theorem closedRun_round_bound : type_of% @Derivation.closedRun_round_bound :=
  @Derivation.closedRun_round_bound

theorem closedRun_reqs_nodup : type_of% @Derivation.closedRun_reqs_nodup :=
  @Derivation.closedRun_reqs_nodup

theorem closedRun_reqs_wf : type_of% @Derivation.closedRun_reqs_wf :=
  @Derivation.closedRun_reqs_wf

theorem closedRun_reqs_length : type_of% @Derivation.closedRun_reqs_length :=
  @Derivation.closedRun_reqs_length

-- OWE-3581
theorem protSep_trace_stable : type_of% @StableContent.protSep_trace_stable :=
  @StableContent.protSep_trace_stable

theorem halted_stable_not_protected : type_of% @StableContent.halted_stable_not_protected :=
  @StableContent.halted_stable_not_protected

theorem unfunded_restricted_stable_not_protected : type_of% @StableContent.unfunded_restricted_stable_not_protected :=
  @StableContent.unfunded_restricted_stable_not_protected

theorem quiescent_iff_protected_separated : type_of% @StableContent.quiescent_iff_protected_separated :=
  @StableContent.quiescent_iff_protected_separated

-- OWE-3583
theorem exists_unique_class : type_of% @TransitionAlphabet.exists_unique_class :=
  @TransitionAlphabet.exists_unique_class

theorem accepted_eq_guardHolds : type_of% @TransitionAlphabet.accepted_eq_guardHolds :=
  @TransitionAlphabet.accepted_eq_guardHolds

theorem classSig_inj : type_of% @TransitionAlphabet.classSig_inj :=
  @TransitionAlphabet.classSig_inj

theorem declared_codebook_size : type_of% @TransitionAlphabet.declared_codebook_size :=
  @TransitionAlphabet.declared_codebook_size

theorem guard_erased_codebook_size : type_of% @TransitionAlphabet.guard_erased_codebook_size :=
  @TransitionAlphabet.guard_erased_codebook_size

/-- An orbit with a fixed point matters for the unrestricted reading of OWE-3566. -/
theorem identity_action_unit :
    ∃ s : Unit → Unit, (∀ w, s (id w) = s w) ∧ (∀ w, s (id w) = id (s w)) :=
  ⟨id, fun _ => rfl, fun _ => rfl⟩

/-- The progress premises hold on this concrete recorded pair. -/
theorem schedWorld2_live :
    Represented.WF Represented.schedWorld2 ∧
    Represented.violB Represented.schedWorld2 (0, 1) = true := by
  constructor
  · intro r hr
    simp [Represented.schedWorld2] at hr
    subst r
    decide
  · decide

/-- Read only requirements which are both retained and protected. -/
def repairWorld (s : Completion.CommonState) : Represented.World where
  data := s.carrier
  views := s.views
  reqs := s.retained.filter (fun r => decide (r ∈ s.protectedReqs))
  refusals := s.refusals
  budget := s.budget
  augLicensed := s.licensed
  notes := []

theorem common_state_rule_one (s : Completion.CommonState) (i j : Nat)
    (wf : Represented.WF (repairWorld s)) (blocked : Completion.obstC s i j = true) :
    (∃ m, m ∈ Represented.repairFamily (repairWorld s) (i, j)) ∨
      (Represented.obstructedB (repairWorld s) (i, j) = true ∧
       [i] ∈ Completion.augFamily (repairWorld s) (i, j) ∧
       [j] ∈ Completion.augFamily (repairWorld s) (i, j)) := by
  apply Completion.rule1_repair_or_extension wf
  simpa [Completion.obstC, Completion.zeroC, Completion.sepC, Represented.violB,
    Represented.satB, repairWorld, List.mem_filter, Bool.and_eq_true, and_assoc] using blocked

open PrimitivePassage StableContent in
/-- Funding and protecting another pair breaks separation on the live fixture. -/
theorem funded_trace_breaks_unprotected : ¬ TraceStableSep sUnfunded 0 1 := by
  intro stable
  obtain ⟨cols, hcols, hsep⟩ := stable
    [.admitOcc 2, .assertWit 1 2, .admitWit 1 2, .protect 1 2,
     .setBudget 1, .refineCol [0] 1]
  change some [[1, 0]] = some cols at hcols
  cases hcols
  exact (by decide : ¬ sepP [[1, 0]] 0 1 = true) hsep

theorem closedRun_data_eq : type_of% @Derivation.closedRun_data_eq :=
  @Derivation.closedRun_data_eq

end Reasoning.PresentationObligations
