import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.MainTheorem
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Corollaries
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Main
import Gln.Motives.AbelianVarieties.Weights.Main

namespace ShtukaTheory.Abelian

theorem theoremB_of_occurs (H : NumberFieldAbelianVarietyTheorems) (ℓ : ℕ) [Fact ℓ.Prime] (h : ∀ V : WeightOne ℓ, V.Connected → V.Occurs) :
    TheoremB ℓ :=
  TateModuleRepresentations.theoremB (Weights.firstWeightTheoremNumberField_five ℓ) (Weights.secondWeightTheoremNumberField_five ℓ) H h

theorem theoremA_of_theoremB (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : RationalSystemQuaternionicRealization :=
  TateModuleRepresentations.theoremA (Weights.Purity.systemPurity (Weights.secondWeightTheoremNumberField_five 2)) H B

theorem newformOccurs_of_theoremB (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : NewformOccurs :=
  TateModuleRepresentations.newformOccurs Weights.cuspFormTheorem H B

theorem newformQuaternion_of_theoremB (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : NewformQuaternion :=
  TateModuleRepresentations.newformQuaternion Weights.cuspFormTheorem H B

end ShtukaTheory.Abelian
