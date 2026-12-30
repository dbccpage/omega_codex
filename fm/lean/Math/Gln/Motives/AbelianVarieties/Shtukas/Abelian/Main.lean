import Gln.Motives.AbelianVarieties.Shtukas.Abelian.WeightOneOccurrence
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Main
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Main
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Main
import Gln.Motives.AbelianVarieties.Shtukas.Main

namespace ShtukaTheory.Abelian

def Positivity : Prop :=
  ∀ m : ℕ → Positive.Motive, ∃ W : HeightedPlaceSystem, W.HasScaling ∧ Theta.Theorem W ∧ ∀ n, (m n).IsPositive W

variable (E : ∃ W : HeightedPlaceSystem, W.HasScaling) (P : Positivity) (K : AbelianVarietyHypotheses)
include E P K

theorem occurs (V : WeightOne 2) (con : V.Connected) : V.Occurs := by
  obtain ⟨M, pairing, curves⟩ := K.moduli
  obtain ⟨N⟩ := K.hodge
  obtain ⟨W, _⟩ := E
  obtain ⟨D, le, -⟩ := Reference.dataExist W M con N.e fun h => if p : 0 < 8 * h then M.p₁ p else 0
  refine occurs_of_data D (by rwa [dif_pos D.dim_pos] at le) pairing curves N con fun m => ?_
  obtain ⟨W, _, t, pos⟩ := P m
  exact ⟨W, ⟨inferInstance, inferInstance, t, inferInstance, inferInstance, inferInstance⟩, pos⟩

theorem theoremB : TheoremB 2 := theoremB_of_occurs K.numberFieldTheorems 2 (occurs E P K)

theorem theoremA : RationalSystemQuaternionicRealization := theoremA_of_theoremB K.numberFieldTheorems (theoremB E P K)

theorem newformOccurs : NewformOccurs := newformOccurs_of_theoremB K.numberFieldTheorems (theoremB E P K)

theorem newformQuaternion : NewformQuaternion := newformQuaternion_of_theoremB K.numberFieldTheorems (theoremB E P K)

end ShtukaTheory.Abelian
