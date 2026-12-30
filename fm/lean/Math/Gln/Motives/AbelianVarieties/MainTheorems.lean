import Gln.Motives.AbelianVarieties.Main
import Gln.Motives.AbelianVarieties.Model.ModelExistence
import Gln.Motives.AbelianVarieties.BaseExistence.Main

namespace AbelianMotives
open ShtukaTheory

theorem modelExists : ModelExists := modelExists_of_comparison base_exists

theorem abelian_main_theorem_ell_two_of_classical : Abelian.AbelianVarietyHypotheses → Abelian.TheoremB 2 := theoremB_of_model modelExists

def AbelianVarieties : Prop :=
  Abelian.AbelianVarietyHypotheses → Abelian.TheoremB 2 ∧ Abelian.RationalSystemQuaternionicRealization ∧ Abelian.NewformOccurs ∧ Abelian.NewformQuaternion

theorem abelianVarieties : AbelianVarieties := fun K =>
  have E : ∃ W : HeightedPlaceSystem, W.HasScaling := modelExists.imp fun _ h => h.1
  have P : Abelian.Positivity := fun _ => (Positive.exists_positive modelExists).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩
  ⟨Abelian.theoremB E P K, Abelian.theoremA E P K, Abelian.newformOccurs E P K, Abelian.newformQuaternion E P K⟩

end AbelianMotives
