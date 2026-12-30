import Gln.Motives.AbelianVarieties.Shtukas.Main
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.BoundedSpan
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Main

def AbelianMotives.ModelExists : Prop :=
  ∃ W : ShtukaTheory.HeightedPlaceSystem, W.HasScaling ∧ ShtukaTheory.Theta.HasCounts W ∧ ∀ m, ShtukaTheory.Positive.Covered W m

namespace ShtukaTheory.Positive

theorem exists_positive (h : AbelianMotives.ModelExists) : ∃ W : HeightedPlaceSystem, W.HasScaling ∧ Theta.Theorem W ∧ ∀ m : Motive, m.IsPositive W := by
  obtain ⟨W, this, _, covered⟩ := h
  exact ⟨W, this, Theta.theorem_of_counts W, fun m => isPositive_of (periodsExist W Count.countTheorem) (covered m)⟩

end ShtukaTheory.Positive
