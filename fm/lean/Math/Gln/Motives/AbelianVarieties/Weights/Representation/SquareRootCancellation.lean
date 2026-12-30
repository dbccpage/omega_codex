import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.Motives.AbelianVarieties.Weights.Defs.ClassFunction

namespace Weights.Rep
open Weights.Statement

theorem theoremB {ℓ : ℕ} [Fact ℓ.Prime] (H : ClassFunctionTheorem ℓ) : TheoremB ℓ := by
  intro V _ _ _ ρ a θ h sm
  obtain ⟨r, hr, hc⟩ := H V ρ (LinearMap.trace _ _) a θ _ h (isClassFun_character ρ) sm (coeff_character ρ _)
  obtain rfl : (multiplicityOf ρ (cycPow ℓ ⌊θ⌋₊) : ℚ) = r := mod_cast hr
  have e : χPow ℓ ⌊θ⌋₊ = fun g : AbsoluteGaloisGroupOfRationals => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (cycPow ℓ ⌊θ⌋₊ g) :=
    funext fun g => by rw [cycPow_apply, map_pow, χPow, zpow_natCast]
  rw [e, multiplicityOf_map _ (character_overClosure ρ)]
  simpa using hc

end Weights.Rep
