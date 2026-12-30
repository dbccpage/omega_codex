import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open ComplexMultiplication (Mx)
open SiegelFamily (sym siegel pos classicalThetaSeries IsClassicalThetaFunction Pt)
open scoped Real

variable {g : ℕ}

def toR (a : HomologyBasisIndex g → ℚ) (i : HomologyBasisIndex g) : ℝ := a i

def qd (τ : sym g) (a : HomologyBasisIndex g → ℚ) : ℂ := ∑ i, (a (.inl i) : ℂ) * pos τ (toR a) i

def prodTh {d : ℕ} (τ : sym g) (s : Fin d → HomologyBasisIndex g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∏ i, ex (qd τ (s i) / 2) * classicalThetaSeries 1 0 τ (z + pos τ (toR (s i)))

def LQuasi : Prop := ∀ (g : ℕ), ∀ τ ∈ siegel g, (∀ a, SiegelHeight τ a = ex (qd τ a / 2) * classicalThetaSeries 1 0 τ (pos τ (toR a))) ∧
  (∀ (b : HomologyBasisIndex g → ℚ) (n : HomologyBasisIndex g → ℤ), SiegelHeight τ (b + fun i => (n i : ℚ)) =
    ex ((∑ i, ((b (.inl i) : ℂ) * n (.inr i) - n (.inl i) * b (.inr i) - n (.inl i) * n (.inr i))) / 2) * SiegelHeight τ b) ∧
  ∀ (d : ℕ) (s : Fin d → HomologyBasisIndex g → ℚ), ∑ i, s i = 0 → IsClassicalThetaFunction d τ 0 (prodTh τ s) ∧
    ∀ a, ∏ i, SiegelHeight τ (a + s i) = ex (d * qd τ a / 2) * prodTh τ s (pos τ (toR a))

def ThetaTranslateProductsSpan : Prop := ∀ (g d : ℕ), ∀ τ ∈ siegel g, ∀ c : Fin g → Fin d, 0 < d →
  classicalThetaSeries d c τ ∈ Submodule.span ℂ {f | ∃ s : Fin d → HomologyBasisIndex g → ℚ, ∑ i, s i = 0 ∧ f = prodTh τ s}

def LCarry : Prop := ∀ (g n d : ℕ) (σ : ℂ ≃+* ℂ) (τ τ' : sym g) (u : ℕ → Mx g ℤ) (γ : Fin (n + 1) → (Fin g → Fin d) → ℂ), 2 ≤ d → n + 1 = d ^ g →
  ConjugatesThetaConstants σ τ τ' u → LinearIndependent ℂ γ → ∃ γ' : Fin (n + 1) → (Fin g → Fin d) → ℂ, LinearIndependent ℂ γ' ∧
    ∀ (N : ℕ) (y : HomologyBasisIndex g → ℤ), 0 < N → Same (σ ∘ Pt (τ, 0, γ) (toR (frac N y))) (Pt (τ', 0, γ') (toR (frac N (u N *ᵥ y))))

def ConjugationMatrixInvertibleMod : Prop := ∀ (g : ℕ) (σ : ℂ ≃+* ℂ) (τ τ' : sym g) (u : ℕ → Mx g ℤ) (N : ℕ) (y' : HomologyBasisIndex g → ℤ), ConjugatesThetaConstants σ τ τ' u → 0 < N →
  ∃ y w : HomologyBasisIndex g → ℤ, y' = u N *ᵥ y + N • w

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
