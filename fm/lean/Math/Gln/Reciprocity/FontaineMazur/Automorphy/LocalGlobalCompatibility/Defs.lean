import Gln.Reciprocity.FontaineMazur.Automorphy.Statement
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Statement

open Filter FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory

variable {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : ∀ p, PrimeAbove Ω p}

def Local.Parameters.Parameter.IsOf (P : Parameter 𝔔) (f : RamanujanSelberg.Form ℚ) : Prop :=
  ∀ᶠ p in cofinite, (∃ a, RamanujanSelberg.Sat (Rat.HeightOneSpectrum.primesEquiv.symm p) f.φ a) ∧
    ∀ a, RamanujanSelberg.Sat (Rat.HeightOneSpectrum.primesEquiv.symm p) f.φ a → ∀ j φ, HasDegree j φ → P.trace p j φ = (a.map (· ^ j)).sum

structure IsLocalLanglands (𝒮 : Set (Parameter 𝔔)) : Prop extends IsSystem 𝒮 where
  exists_isOf : ∀ f : RamanujanSelberg.Form ℚ, f.IsTemperedAtAlmostAllPlaces → ∃ P ∈ 𝒮, P.IsOf f

end FontaineMazurTheory
