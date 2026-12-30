import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Complex
open AppellHumbert₂ (E Period Theta Principal)
open SiegelFamily (sym siegel IsClassicalThetaFunction)
open scoped Real

variable {g : ℕ}

def th (d : ℕ) (c : Fin g → ℤ) (τ : sym g) (z : Fin g → ℂ) : ℂ := ∑' ν : Fin g → ℤ,
  exp (π * I / d * ∑ i, ∑ j, ((d * ν i + c i : ℤ) : ℂ) * τ.1 i j * ((d * ν j + c j : ℤ) : ℂ) +
    2 * π * I * ∑ i, ((d * ν i + c i : ℤ) : ℂ) * z i)

def Spans {ι : Type} [Fintype ι] (Ω : Period g) (θ : ι → E g → ℂ) : Prop :=
  (∀ i, IsTheta Ω 1 1 (θ i)) ∧ ∀ φ, IsTheta Ω 1 1 φ → ∃ c : ι → ℂ, ∀ z, φ z = ∑ i, c i * θ i z

def CitedThetaStatements : Prop := SiegelFamily.AppellHumbertInputs ∧ AppellHumbert₂.StIsTheta ∧ SiegelFamily.StSeries ∧ SiegelFamily.StBasis ∧ SiegelFamily.StPeriod

def KProduct : Prop := ∀ (g e a b : ℕ) (α β : Fin g → ℤ) (τ : sym g) (x y : Fin g → ℂ), 0 < e → 0 < a → 0 < b → τ ∈ siegel g →
  th (e * a) α τ x * th (e * b) β τ y = ∑ μ : Fin g → Fin (a + b),
    th (e * (a + b)) (fun i => α i + β i + e * a * (μ i : ℕ)) τ (fun i => (a * x i + b * y i) / (a + b)) *
    th (e * a * b * (a + b)) (fun i => b * α i - a * β i + e * a * b * (μ i : ℕ)) τ fun i => (x i - y i) / (a + b)

def LevelThreeProductsGenerateLevelSix : Prop := ∀ (g : ℕ) (τ : sym g) (u u' w : Fin g → ℂ) f, τ ∈ siegel g → u + u' = 2 • w → IsClassicalThetaFunction 6 τ w f →
  f ∈ Submodule.span ℂ {h | ∃ f₁ f₂, IsClassicalThetaFunction 3 τ u f₁ ∧ IsClassicalThetaFunction 3 τ u' f₂ ∧ h = f₁ * f₂}

def TranslateProductsGenerateLevelSum : Prop := ∀ (g a b : ℕ) (τ : sym g) (w : Fin g → ℂ) f, 0 < a → 0 < b → τ ∈ siegel g → IsClassicalThetaFunction (a + b) τ w f →
  f ∈ Submodule.span ℂ {h | ∃ u u' f₁ f₂, a • u + b • u' = (a + b) • w ∧ IsClassicalThetaFunction a τ u f₁ ∧ IsClassicalThetaFunction b τ u' f₂ ∧ h = f₁ * f₂}

def CanonicalToClassicalTheta : Prop := ∀ (g : ℕ) (Ω : Period g), Principal Ω →
  ∃ (τ : sym g) (L : (Fin g → ℂ) ≃L[ℂ] E g) (q : (Fin g → ℂ) → ℂ), τ ∈ siegel g ∧ Differentiable ℂ q ∧ (∀ z, q (-z) = q z) ∧
    (∀ (k : ℕ) φ, IsTheta Ω 1 k φ ↔ IsClassicalThetaFunction (6 * k) τ 0 fun z => exp (6 * k * q z) * φ (L z)) ∧
    ∀ (d : ℕ) (χ : (HomologyBasisIndex g → ℤ) → ℂ), 0 < d → (∀ a, χ a ≠ 0) → ∃ (l : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ),
      ∀ θ, Theta Ω ((d : ℂ) • 1) χ θ → IsClassicalThetaFunction d τ u fun z => exp (d * q z + l z) * θ (L z)

def KSegre : Prop := ∀ (g m : ℕ) (Ω : Period g) (χ : (HomologyBasisIndex g → ℤ) → ℂ) (ϑ : Fin m → E g → ℂ), Principal Ω → m = 3 ^ g →
  (∀ a, χ a ≠ 0) → (∀ i, Theta Ω (((3 : ℕ) : ℂ) • 1) χ (ϑ i)) → LinearIndependent ℂ ϑ →
  Spans Ω fun (i : Fin m × Fin m) z => ϑ i.1 z * ϑ i.2 (-z)

def KNormal : Prop := ∀ (g : ℕ) (Ω : Period g) (ι : Type) [Fintype ι] (θ : ι → E g → ℂ), Principal Ω → Spans Ω θ →
  ∀ (k : ℕ) φ, 0 < k → IsTheta Ω 1 k φ → ∃ F : MvPolynomial ι ℂ, F.IsHomogeneous k ∧ ∀ z, φ z = MvPolynomial.eval (θ · z) F

def FrobeniusThetaDimensionFormula : Prop := ∀ (g k : ℕ) (Ω : Period g), Principal Ω → 0 < k → ∃ b : Fin ((6 * k) ^ g) → E g → ℂ,
  (∀ i, IsTheta Ω 1 k (b i)) ∧ LinearIndependent ℂ b ∧ ∀ φ, IsTheta Ω 1 k φ → φ ∈ Submodule.span ℂ (Set.range b)

def KImmersion : Prop := ∀ (g : ℕ) (Ω : Period g) (ι : Type) [Fintype ι] (θ : ι → E g → ℂ), Principal Ω → Spans Ω θ →
  (∃ i z, θ i z ≠ 0) → ∀ (z v : E g) (c : ℂ), (∀ i, fderiv ℂ (θ i) z v = c * θ i z) → v = 0

end AbelianMotives.ClassicalResults₂.Cv
