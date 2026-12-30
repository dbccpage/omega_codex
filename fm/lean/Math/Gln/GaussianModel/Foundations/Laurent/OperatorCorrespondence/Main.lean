import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Cover
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.RationalFunctions
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.Foundations.Main

namespace GaussianFoundations.Laurent

theorem exists_field : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L), Products L := by
  obtain ⟨L, _, -, -, -, s⟩ := ChargedBitModelsWithSwapsExist.out ℚ
  obtain ⟨K, _, _, p, -⟩ := exists_products (L := L) <|
    .of_hasSwaps (fun ι _ _ => (World.exists_packing ι).imp fun _ h => ⟨h.1, trivial⟩) (s (⊤ : Galois.SubField L).toClass fun _ _ => trivial) le_rfl
  exact ⟨K, _, ‹_›, p⟩

theorem exists_opField : ∃ R, Nonempty (OpField R) := let ⟨L, _, _, _⟩ := exists_field; ⟨Op L, ⟨inferInstance⟩⟩

end GaussianFoundations.Laurent
