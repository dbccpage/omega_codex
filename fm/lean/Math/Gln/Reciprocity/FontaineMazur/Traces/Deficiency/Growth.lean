import Gln.Reciprocity.FontaineMazur.Traces.Representation

open Real Filter NumberField Polynomial

namespace FontaineMazurTheory.Traces

def RootsLE {E : Type} [Field E] (P : (𝓞 E)[X]) (B : ℝ) : Prop :=
  ∀ (σ : E →+* ℂ) (α : ℂ), (P.map (σ.comp (algebraMap (𝓞 E) E))).IsRoot α → ‖α‖ ≤ B

structure Rep.Growth (R : Rep) (E : Type) [Field E] [NumberField E] where
  ι : 𝓞 E →+* ℤ_[R.ℓ]
  poly : ℕ → (𝓞 E)[X]
  map_poly : ∀ {p}, R.Good p → (poly p).map ι = (R.ρ (R.frob p)).charpoly
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  rootsLE : ∀ {p}, R.Good p → RootsLE (poly p) ((p : ℝ) ^ κ)
  nearly : 0 < κ → ∀ ϑ > (0 : ℝ), ∃ᶠ n : ℝ in atTop,
    ({p : ℕ | R.Good p ∧ p ≤ exp n ∧ RootsLE (poly p) ((p : ℝ) ^ (κ - ϑ))}.ncard : ℝ) ≤ exp (n / 4)

end FontaineMazurTheory.Traces
