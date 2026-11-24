import Reasoning.FiniteReadoutLaws
import Reasoning.ThreeValuedSemantics
import Reasoning.PresentationObligations

/-! Exact intake statements for the four rows matched to earlier proof owners.
The numeric equalities also check the encodings of the specific witnesses. -/
namespace GradeOneAgent4

open OperatorProposal

theorem translation_readout :
    phiTri (1, 0, 0) = 1 ∧ phiTri (-1, 0, 0) = 1 ∧
    (phiTri (translate (1, 0, 0)) = 2 ∧ phiTri (translate (-1, 0, 0)) = 0) ∧
    ¬ ContEq phiTri transFam (1, 0, 0) (-1, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := Reasoning.FiniteReadoutLaws.same_phi_split_by_translation
  exact ⟨a, b, ⟨c, d⟩, Reasoning.FiniteReadoutLaws.translation_splits_kernel⟩

open PaperFOC006

theorem squared_readout :
    squaredAggregate (1,-1,0) = 2 ∧ squaredAggregate (1,1,0) = 2 ∧
    c3d1 (1,-1,0) = 0 ∧ c3d1 (1,1,0) = 2 ∧
    c3d1 (1,-1,0) ≠ c3d1 (1,1,0) :=
  ⟨by decide, by decide, by decide, by decide, Reasoning.FiniteReadoutLaws.squaredAggregate_sign_collision.2⟩

open Reasoning.ThreeValuedSemantics in
theorem middle_at_half :
    TruthVal.join .half (TruthVal.neg .half) = .half ∧
    TruthVal.join .half (TruthVal.neg .half) ≠ .one ∧
    ∃ a, TruthVal.join a (TruthVal.neg a) ≠ .one :=
  ⟨by decide, by decide, constructive_lem_fails⟩

open PrimitivePassage Attachment GraphGenesis

theorem internal_and_supplied_graph (s : PState) (wellFormed : WFStores s)
    (live : s.halted = false) (p : Nat) (present : p < s.occ.length) :
    (∀ h, (∀ e ∈ h, IsInternal e = true) → GraphStoresFixed s (replayP h s)) ∧
    ¬ FamilyGrowsCarrier s ∧
    (∀ b ∈ nextFamilyP s, GraphStoresFixed s (replayP b s)) ∧
    (replayP (upBlock s p) s).occ.length = s.occ.length + 1 ∧
    (replayP (upBlock s p) s).asserted.length = s.asserted.length + 1 ∧
    (replayP (upBlock s p) s).wit.length = s.wit.length + 1 ∧
    (replayP (upBlock s p) s).prot.length = s.prot.length + 1 :=
  ⟨fun h hi => Reasoning.PresentationObligations.internal_family_cannot_grow_carrier h s hi,
   Reasoning.PresentationObligations.family_never_grows_carrier s,
   Reasoning.PresentationObligations.graph_growth_is_supplied s wellFormed live p present⟩

#print axioms translation_readout
#print axioms squared_readout
#print axioms middle_at_half
#print axioms internal_and_supplied_graph

end GradeOneAgent4
