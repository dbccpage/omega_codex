import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Defs

namespace ShtukaTheory
open Filter Shtuka

def LangTheoremOverIntegers [NoisesExist] (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (R O Q : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (V : I → GalRep R O) (tr) (g : I → O →ₗ[R] Q) (ω : I → W.Place),
    Shtuka.Small V tr → GoodPlace W V ω → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) →
    (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (W.frob (ω i))) z) → (W.fibre I ω 0).Closed (Z W V 1) g →
    (∀ T > 0, ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
      (W.fibre I ω 0).partMod (Z W V s) g n t = (W.fibre I ω 0).partMod (Z W V 1) g n t) →
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), ∀ T, (W.fibre I ω 0).Spans (Z W V 1) g x τ T

end ShtukaTheory
