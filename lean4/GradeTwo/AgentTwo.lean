import PrimitiveSpineSummary
import Imported.LegacyTopLevel.FiniteConsequences
import GradeTwo.NativeModelBridge

namespace GradeTwo.AgentTwo

abbrev EpkLiftCandidate :=
  ObstructionCore.PrimitiveLiftCandidate.LiftCandidate

def IsLicensedEpkLiftCandidate (L : EpkLiftCandidate) : Prop :=
  ObstructionCore.PrimitiveLiftCandidate.IsLicensedLiftCandidate L

def fullEpkLiftCandidate : EpkLiftCandidate :=
  { hasSourceObstruction := true,
    hasNewCarrier := true,
    hasReplay := true,
    reducesPhi := true,
    preservesClosure := true }

def carrierOnlyEpkLiftCandidate : EpkLiftCandidate :=
  { hasSourceObstruction := true,
    hasNewCarrier := true,
    hasReplay := false,
    reducesPhi := false,
    preservesClosure := false }

theorem licensed_epk_lift_requires_all_lift_fields
    (L : EpkLiftCandidate) :
    IsLicensedEpkLiftCandidate L ↔
      L.hasSourceObstruction = true ∧
      L.hasNewCarrier = true ∧
      L.hasReplay = true ∧
      L.reducesPhi = true ∧
      L.preservesClosure = true :=
  ObstructionCore.PrimitiveLiftCandidate.licensed_lift_iff_all_fields_true L

theorem licensed_epk_lift_requires_source_obstruction
    (L : EpkLiftCandidate) :
    IsLicensedEpkLiftCandidate L →
      L.hasSourceObstruction = true :=
  ObstructionCore.PrimitiveLiftCandidate.licensed_lift_requires_source_obstruction L

theorem licensed_epk_lift_requires_new_carrier
    (L : EpkLiftCandidate) :
    IsLicensedEpkLiftCandidate L →
      L.hasNewCarrier = true :=
  ObstructionCore.PrimitiveLiftCandidate.licensed_lift_requires_new_carrier L

theorem licensed_epk_lift_requires_replay_reduction_closure
    (L : EpkLiftCandidate) :
    IsLicensedEpkLiftCandidate L →
      L.hasReplay = true ∧
        L.reducesPhi = true ∧
        L.preservesClosure = true := by
  intro hLicensed
  exact
    ⟨ObstructionCore.PrimitiveLiftCandidate.licensed_lift_requires_replay
        L hLicensed,
      ObstructionCore.PrimitiveLiftCandidate.licensed_lift_requires_residual_reduction
        L hLicensed,
      ObstructionCore.PrimitiveLiftCandidate.licensed_lift_requires_closure_preservation
        L hLicensed⟩

theorem missing_source_obstruction_refuses_epk_lift
    (L : EpkLiftCandidate)
    (hSource : L.hasSourceObstruction = false) :
    ¬ IsLicensedEpkLiftCandidate L :=
  ObstructionCore.PrimitiveLiftCandidate.missing_source_obstruction_blocks_lift
    L hSource

theorem missing_new_carrier_refuses_epk_lift
    (L : EpkLiftCandidate)
    (hCarrier : L.hasNewCarrier = false) :
    ¬ IsLicensedEpkLiftCandidate L :=
  ObstructionCore.PrimitiveLiftCandidate.missing_new_carrier_blocks_lift
    L hCarrier

theorem missing_replay_refuses_epk_lift
    (L : EpkLiftCandidate)
    (hReplay : L.hasReplay = false) :
    ¬ IsLicensedEpkLiftCandidate L :=
  ObstructionCore.PrimitiveLiftCandidate.missing_replay_blocks_lift L hReplay

theorem carrier_change_alone_does_not_license_epk_lift :
    ¬ IsLicensedEpkLiftCandidate carrierOnlyEpkLiftCandidate :=
  missing_replay_refuses_epk_lift carrierOnlyEpkLiftCandidate rfl

theorem full_epk_lift_candidate_is_licensed :
    IsLicensedEpkLiftCandidate fullEpkLiftCandidate := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem licensed_epk_lift_compatible_with_lggr :
    ∃ (L : EpkLiftCandidate) (e1 e2 eg : Bool),
      IsLicensedEpkLiftCandidate L ∧
        PaperAE004.localProduct e1 e2 = 1 ∧
        PaperAE004.b2i eg = 0 ∧
        PaperAE004.deltaEval e1 e2 eg = -1 := by
  exact
    ⟨fullEpkLiftCandidate, true, true, false,
      full_epk_lift_candidate_is_licensed,
      rfl,
      rfl,
      PaperAE004.local_green_global_red_counterexample⟩

theorem licensed_countermodel : ∃ L : EpkLiftCandidate, IsLicensedEpkLiftCandidate L ∧ ¬ (∀ a b g, PaperAE004.localProduct a b = 1 → PaperAE004.b2i g = 1) := by
  refine ⟨fullEpkLiftCandidate, full_epk_lift_candidate_is_licensed, ?_⟩
  intro h
  have := h true true false rfl
  contradiction

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

abbrev EpkPrimitiveSpineSummary
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P) :=
  ObstructionCore.PrimitiveSpineSummary.SpineSummary P C S q

abbrev EpkPrimitiveSpineSummaryWithCertificate
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P) :=
  ObstructionCore.PrimitiveSpineSummary.SpineSummaryWithCertificate P C S q

def EpkPrimitiveSpineReady
    {P : ObstructionCore.PointedPrimitiveDifference α β}
    {C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P)}
    {S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P)}
    {q : ObstructionCore.PointedResidualQuotient P}
    (summary : EpkPrimitiveSpineSummary P C S q) : Prop :=
  ObstructionCore.PrimitiveTerminalPacket.PacketReady summary.terminal_packet ∧
    ObstructionCore.PrimitiveLiftCandidate.IsLicensedLiftCandidate
      summary.lift_candidate

theorem epk_spine_raw_phi_noncongruent_blocks_classifier
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (phiRaw : α → Nat)
    (hnot :
      ¬ ObstructionCore.PrimitiveDifference.InvariantCongruent
        P.toPrimitiveDifference phiRaw) :
    ¬ (∃ C : ObstructionCore.ObstructionClassifier
          (ObstructionCore.PointedResidualQuotient P),
        ∀ x : α,
          C.Phi (ObstructionCore.PrimitiveDifference.classOf
            P.toPrimitiveDifference x) = phiRaw x) :=
  ObstructionCore.PrimitiveSpineSummary.spine_raw_phi_noncongruent_blocks_classifier
    P phiRaw hnot

theorem epk_spine_repair_boundary_repaired_iff
    (input : ObstructionCore.PrimitiveRepairBoundary.RepairBoundaryInput) :
    ObstructionCore.PrimitiveRepairBoundary.repairBoundaryDecision input =
        ObstructionCore.PrimitiveRepairBoundary.RepairBoundaryStatus.repaired ↔
      input.policyAllowed = true ∧
      input.hasRule = true ∧
      input.withinBudget = true ∧
      input.hasAdmissibleWitness = true :=
  ObstructionCore.PrimitiveSpineSummary.spine_repair_boundary_repaired_iff input

theorem epk_spine_summary_terminal_status_matches_classifier
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummary P C S q) :
    summary.terminal_packet.status = C.terminalize q :=
  ObstructionCore.PrimitiveSpineSummary.summary_terminal_status_matches
    P C S q summary

theorem epk_spine_certificate_implies_exact
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummaryWithCertificate P C S q) :
    C.IsExactRepair q :=
  ObstructionCore.PrimitiveSpineSummary.summaryWithCertificate_implies_exact
    P C S q summary

theorem epk_spine_certificate_implies_admissible_witnessed_exact
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummaryWithCertificate P C S q) :
    ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleWitnessedExactRepair
      C S P.zeroClass q :=
  ObstructionCore.PrimitiveSpineSummary.summaryWithCertificate_implies_admissible_witnessed_exact
    P C S q summary

theorem epk_spine_not_ready_iff_repaired_without_certificate
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummary P C S q) :
    ¬ ObstructionCore.PrimitiveTerminalPacket.PacketReady
        summary.terminal_packet ↔
      summary.terminal_packet.boundary =
          ObstructionCore.PrimitiveRepairBoundary.RepairBoundaryStatus.repaired ∧
        summary.terminal_packet.hasCertificate = false :=
  ObstructionCore.PrimitiveSpineSummary.spine_packet_not_ready_iff_repaired_without_certificate
    P C q summary.terminal_packet

theorem epk_spine_ready_decomposes
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummary P C S q) :
    EpkPrimitiveSpineReady summary →
      (ObstructionCore.PrimitiveTerminalPacket.PacketBlocked
          summary.terminal_packet ∨
        ObstructionCore.PrimitiveTerminalPacket.PacketRepaired
          summary.terminal_packet) ∧
      summary.lift_candidate.hasReplay = true ∧
      summary.lift_candidate.reducesPhi = true ∧
      summary.lift_candidate.preservesClosure = true := by
  intro hReady
  exact
    ⟨(ObstructionCore.PrimitiveTerminalPacket.packet_ready_iff_blocked_or_repaired
        C q summary.terminal_packet).mp hReady.left,
      ObstructionCore.PrimitiveSpineSummary.spine_lift_requires_replay_reduction_closure
        summary.lift_candidate hReady.right⟩

theorem missing_source_obstruction_blocks_epk_spine_ready
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummary P C S q)
    (hSource :
      summary.lift_candidate.hasSourceObstruction = false) :
    ¬ EpkPrimitiveSpineReady summary := by
  intro hReady
  exact
    ObstructionCore.PrimitiveSpineSummary.spine_lift_missing_source_blocks
      summary.lift_candidate hSource hReady.right

theorem missing_new_carrier_blocks_epk_spine_ready
    (P : ObstructionCore.PointedPrimitiveDifference α β)
    (C : ObstructionCore.ObstructionClassifier
      (ObstructionCore.PointedResidualQuotient P))
    (S : ObstructionCore.PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (ObstructionCore.PointedResidualQuotient P))
    (q : ObstructionCore.PointedResidualQuotient P)
    (summary : EpkPrimitiveSpineSummary P C S q)
    (hCarrier :
      summary.lift_candidate.hasNewCarrier = false) :
    ¬ EpkPrimitiveSpineReady summary := by
  intro hReady
  exact
    ObstructionCore.PrimitiveSpineSummary.spine_lift_missing_new_carrier_blocks
      summary.lift_candidate hCarrier hReady.right


open ObstructionCore.PrimitiveTerminalPacket in
theorem terminal_packet_controls {Q : Type} (C : ObstructionCore.ObstructionClassifier Q) (q : Q) :
    PacketReady (packetFor C q .repaired true) ∧
    PacketReady (packetFor C q .noRule false) ∧
    ¬ PacketReady (packetFor C q .repaired false) := by
  exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr (by decide), by
    intro h
    rcases h with h | h
    · cases h.2
    · exact h rfl⟩

private abbrev StatementOf {statement : Prop} (_ : statement) : Prop := statement

theorem missing_reduction : StatementOf (@ObstructionCore.PrimitiveLiftCandidate.missing_reduction_blocks_lift) := @ObstructionCore.PrimitiveLiftCandidate.missing_reduction_blocks_lift

theorem missing_closure : StatementOf (@ObstructionCore.PrimitiveLiftCandidate.missing_closure_preservation_blocks_lift) := @ObstructionCore.PrimitiveLiftCandidate.missing_closure_preservation_blocks_lift

theorem packetization_contract_no_authority : StatementOf (@SnPacketGame.packetization_contract_no_authority) := @SnPacketGame.packetization_contract_no_authority

theorem operation_tree_output_not_authority : StatementOf (@SnPacketGame.operation_tree_output_not_authority) := @SnPacketGame.operation_tree_output_not_authority

theorem local_sheaf_consistency_does_not_prove_epk_equivalence : StatementOf (@SnPacketGame.local_sheaf_consistency_does_not_prove_epk_equivalence) := @SnPacketGame.local_sheaf_consistency_does_not_prove_epk_equivalence

theorem identity_decodes : StatementOf (@Woland.NativeModelBridge.Controls.identity_decodes) := @Woland.NativeModelBridge.Controls.identity_decodes

theorem empty_fuel_refuses : StatementOf (@Woland.NativeModelBridge.Controls.empty_fuel_refuses) := @Woland.NativeModelBridge.Controls.empty_fuel_refuses

theorem unknown_profile_refuses : StatementOf (@Woland.NativeModelBridge.Controls.unknown_profile_refuses) := @Woland.NativeModelBridge.Controls.unknown_profile_refuses

theorem stale_boundary_refuses : StatementOf (@Woland.NativeModelBridge.Controls.stale_boundary_refuses) := @Woland.NativeModelBridge.Controls.stale_boundary_refuses

theorem extra_port_field_refuses : StatementOf (@Woland.NativeModelBridge.Controls.extra_port_field_refuses) := @Woland.NativeModelBridge.Controls.extra_port_field_refuses

theorem repeated_decodes : StatementOf (@Woland.NativeModelBridge.Controls.repeated_decodes) := @Woland.NativeModelBridge.Controls.repeated_decodes

theorem ill_typed_child_refuses : StatementOf (@Woland.NativeModelBridge.Controls.ill_typed_child_refuses) := @Woland.NativeModelBridge.Controls.ill_typed_child_refuses

theorem nullary_decodes : StatementOf (@Woland.NativeModelBridge.Controls.nullary_decodes) := @Woland.NativeModelBridge.Controls.nullary_decodes

theorem repeated_colour_swap_decodes : StatementOf (@Woland.NativeModelBridge.Controls.repeated_colour_swap_decodes) := @Woland.NativeModelBridge.Controls.repeated_colour_swap_decodes

theorem duplicate_permutation_refuses : StatementOf (@Woland.NativeModelBridge.Controls.duplicate_permutation_refuses) := @Woland.NativeModelBridge.Controls.duplicate_permutation_refuses

theorem out_of_range_permutation_refuses : StatementOf (@Woland.NativeModelBridge.Controls.out_of_range_permutation_refuses) := @Woland.NativeModelBridge.Controls.out_of_range_permutation_refuses

theorem boolean_permutation_refuses : StatementOf (@Woland.NativeModelBridge.Controls.boolean_permutation_refuses) := @Woland.NativeModelBridge.Controls.boolean_permutation_refuses

theorem byte_mismatch_refuses : StatementOf (@Woland.NativeModelBridge.Gate14.byte_mismatch_refuses) := @Woland.NativeModelBridge.Gate14.byte_mismatch_refuses

theorem dropped_coordinate_refuses : StatementOf (@Woland.NativeModelBridge.Gate14.dropped_coordinate_refuses) := @Woland.NativeModelBridge.Gate14.dropped_coordinate_refuses

theorem coordinate_mismatch_refuses : StatementOf (@Woland.NativeModelBridge.Gate14.coordinate_mismatch_refuses) := @Woland.NativeModelBridge.Gate14.coordinate_mismatch_refuses

theorem byte_mismatch_projects_to_bottom : StatementOf (@Woland.NativeModelBridge.Gate14.byte_mismatch_projects_to_bottom) := @Woland.NativeModelBridge.Gate14.byte_mismatch_projects_to_bottom

theorem checkedPermutation_roundtrip : StatementOf (@Woland.NativeModelBridge.checkedPermutation_roundtrip) := @Woland.NativeModelBridge.checkedPermutation_roundtrip

theorem checkedPermutation_vector : StatementOf (@Woland.NativeModelBridge.checkedPermutation_vector) := @Woland.NativeModelBridge.checkedPermutation_vector

theorem decoded_external_boundary : StatementOf (@Woland.NativeModelBridge.decoded_external_boundary) := @Woland.NativeModelBridge.decoded_external_boundary

theorem decoded_postorder_ordinals : StatementOf (@Woland.NativeModelBridge.decoded_postorder_ordinals) := @Woland.NativeModelBridge.decoded_postorder_ordinals

end GradeTwo.AgentTwo
