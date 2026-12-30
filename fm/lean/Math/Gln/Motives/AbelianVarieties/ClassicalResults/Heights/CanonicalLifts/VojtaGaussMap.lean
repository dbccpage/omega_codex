import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.GaloisOfVojtaInequality
import Gln.AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Statement

namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight

theorem gaussLog_of {G : ℕ → ℕ} (h : AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.GaussWith G) : GaussLog :=
  ⟨G, fun F _ _ n σ ν B _ _ _ _ _ _ β ρ h1 h2 x v k1 k2 k3 k4 => h n σ ν B β ρ h1 h2 F x v ⟨k1, k2, k3, k4⟩⟩

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
