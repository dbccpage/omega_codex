import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian
open AppellHumbert₂ (Period Theta Principal)
open CanonicalThetaHeight (CanonicalThetaHeightLE HasThetaValuesHeightLe Tors)

def LLevel : Prop := ∀ (g k : ℕ) (Ω : Period g) χ φ (b : ℝ), Principal Ω → 0 < k → Tors χ → φ ≠ 0 → Theta Ω ((k : ℂ) • 1) χ φ →
  HasThetaValuesHeightLe Ω k (fun _ : Unit => φ) b → CanonicalThetaHeightLE Ω (k * b + 2 * g * Real.log k)

def HFamily : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) (X : Family ℓ g), X.HasCurves → (∀ z, X.IsPointOfBase z → Principal (X.period z)) →
  ∃ C : ℝ, ∀ (x : Fin X.m → Qbar) (e : Qbar →+* ℂ), X.IsPointOfBase x → CanonicalThetaHeightLE (X.period (e ∘ x)) (C * height x)

end AbelianMotives.ClassicalResults₂.PeriodTheorem
