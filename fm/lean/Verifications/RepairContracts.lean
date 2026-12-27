import Aleph.«0.8.2.1.4.ReportedSpines»
import Lean

/-!
# Comparing the migrated classifier declarations

The examples instantiate the thirteen superseded declarations on their original
domains. The command at the end emits elaborated types, including constructor,
recursor and instance types. Pipe its output through
`lake env lean verification/RepairContracts.lean | python3 ../code/check_repair_contracts.py` from the Lean package root.
-/

namespace ObstructionCore
universe u v w
variable {Q : Type u} {α : Type u} {β : Type v} {γ : Type w}

-- Former PrimitiveRepairBoundary.no_certificate_under_empty_system
example
    (C : ObstructionClassifier Q) (zeroClass : Q) (q : Q) :
    ¬ PrimitiveRepairCertificate.HasRepairCertificate
      C (PrimitiveRepairCertificate.certificateEmptyRepairSystem Q) zeroClass q :=
  PrimitiveRepairCertificate.no_certificate_under_certificate_empty_system C zeroClass q

-- Former PrimitiveSpineSummary.spine_delta_descends_iff_congruent
example
    (P : PrimitiveDifference α β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y)
      ↔ P.DeltaCongruent :=
  PrimitiveDifference.deltaFactor_exists_iff_deltaCongruent P

-- Former PrimitiveSpineSummary.spine_delta_no_factor_of_not_congruent
example
    (P : PrimitiveDifference α β)
    (hδ : ¬ P.DeltaCongruent) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :=
  PrimitiveDifference.deltaFactor_no_factor_of_not_deltaCongruent P hδ

-- Former PrimitiveSpineSummary.spine_delta_no_factor_of_zeroRel_ne
example
    (P : PrimitiveDifference α β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : P.δ x y ≠ P.δ x' y') :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :=
  PrimitiveDifference.deltaFactor_no_factor_of_zeroRel_ne P hxx hyy hne

-- Former PrimitiveSpineSummary.spine_invariant_descends_iff_congruent
example
    (P : PrimitiveDifference α β) (phi : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = phi x)
      ↔ P.InvariantCongruent phi :=
  PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent P phi

-- Former PrimitiveSpineSummary.spine_admissible_repair_certificate_implies_exact
example
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (S : PrimitiveAdmissibleRepair.AdmissibleRepairSystem
      (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (cert : PrimitiveRepairCertificate.RepairCertificate C S P.zeroClass q) :
    C.IsExactRepair q :=
  PrimitiveRepairCertificate.certificate_implies_exact
    C S P.zeroClass q cert

-- Former PrimitiveSpineSummary.spine_repair_boundary_repaired_iff
example
    (input : PrimitiveRepairBoundary.RepairBoundaryInput) :
    PrimitiveRepairBoundary.reportedDecision input =
        PrimitiveRepairBoundary.RepairBoundaryStatus.repaired ↔
      input.policyAllowed = true ∧
      input.hasRule = true ∧
      input.withinBudget = true ∧
      input.hasAdmissibleWitness = true :=
  PrimitiveRepairBoundary.repairBoundary_repaired_iff input

-- Former PrimitiveSpineSummary.spine_terminal_packet_exact_without_certificate_not_repaired
example
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (packet : PrimitiveTerminalPacket.TerminalPacket C q)
    (hExact : C.IsExactRepair q)
    (hCertificate : packet.hasCertificate = false) :
    ¬ PrimitiveTerminalPacket.ReportedRepaired packet :=
  PrimitiveTerminalPacket.packet_exact_without_certificate_not_repaired
    C q packet hExact hCertificate

-- Former PrimitiveSpineSummary.spine_packet_not_ready_iff_repaired_without_certificate
example
    (P : PointedPrimitiveDifference α β)
    (C : ObstructionClassifier (PointedResidualQuotient P))
    (q : PointedResidualQuotient P)
    (packet : PrimitiveTerminalPacket.TerminalPacket C q) :
    ¬ PrimitiveTerminalPacket.PacketReady packet ↔
      packet.boundary =
        PrimitiveRepairBoundary.RepairBoundaryStatus.repaired ∧
      packet.hasCertificate = false :=
  PrimitiveTerminalPacket.packet_not_ready_iff_repaired_boundary_without_certificate
    C q packet

-- Former PrimitiveSpineSummary.spine_lift_missing_source_blocks
example
    (L : PrimitiveLiftCandidate.LiftCandidate)
    (hSource : L.hasSourceObstruction = false) :
    ¬ PrimitiveLiftCandidate.IsLicensedLiftCandidate L :=
  PrimitiveLiftCandidate.missing_source_obstruction_blocks_lift L hSource

-- Former PrimitiveSpineSummary.spine_lift_missing_new_carrier_blocks
example
    (L : PrimitiveLiftCandidate.LiftCandidate)
    (hCarrier : L.hasNewCarrier = false) :
    ¬ PrimitiveLiftCandidate.IsLicensedLiftCandidate L :=
  PrimitiveLiftCandidate.missing_new_carrier_blocks_lift L hCarrier

-- Former PrimitiveSpineSummary.spine_lift_certificate_implies_licensed_candidate
example
    (cert : PrimitiveLiftCertificate.LiftCertificate) :
    PrimitiveLiftCandidate.IsLicensedLiftCandidate cert.toCandidate :=
  PrimitiveLiftCertificate.liftCertificate_toCandidate_is_licensed cert

-- Former PrimitiveRepairBoundary.emptyRepairSystem
example (Q : Type u) :
    PrimitiveRepairCertificate.certificateEmptyRepairSystem Q =
      ({ admissible := fun _ => False } : PrimitiveAdmissibleRepair.AdmissibleRepairSystem Q) := rfl

end ObstructionCore

namespace Aleph.RepairContractInspection

open Lean Meta Elab Command

set_option pp.fullNames true
set_option pp.universes true
set_option pp.notation false
set_option pp.explicit true

elab "#repairContractTypes" : command => do
  let rows ← liftTermElabM do
    let mut found : Array String := #[]
    for (name, constant) in (← getEnv).constants.toList do
      if (`ObstructionCore).isPrefixOf name then
        let rendered ← ppExpr constant.type
        let row := Json.mkObj [("name", toJson name.toString), ("type", toJson (toString rendered))]
        found := found.push row.compress
    return found
  for row in rows do
    liftIO <| IO.println row

#repairContractTypes

end Aleph.RepairContractInspection
