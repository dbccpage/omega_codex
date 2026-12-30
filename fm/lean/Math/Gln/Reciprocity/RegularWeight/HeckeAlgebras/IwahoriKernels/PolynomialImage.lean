import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements

open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.PartialProductPolynomials
open Classicality
variable {l : ℕ} [Fact l.Prime]
def thP (N i : ℕ) : MvPolynomial (Fin N ⊕ Fin N) (Ql l) := ∏ b : Fin N, if b.val < i then MvPolynomial.X (Sum.inl b) else 1
def hP (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) : MvPolynomial (Fin (N + 1)) (OE E) →+* MvPolynomial (Fin N ⊕ Fin N) (Ql l) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (OE E).subtype) fun k => MvPolynomial.C (ψ k.val)⁻¹ * thP N k.val
def CharPolyCoeffPolynomial : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) (lam c : Ql l) (k₀ : ℕ),
  (∀ j ≤ N, ψ j ≠ 0) → lam ≠ 0 → (∀ j ≤ N, lam * ψ j ∈ OE E) → c ∈ OE E →
  ∃ p p' : MvPolynomial (Fin (N + 1)) (OE E),
    hP E N ψ p * MvPolynomial.C c * MvPolynomial.map (algebraMap ℚ (Ql l)) (cfT N k₀) = hP E N ψ p' ∧
    ∀ u : ℕ → Ql l, (∀ j ≤ N, u j ≠ 0) → MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p ≠ 0 ∧
      MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p' = MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
        (c * (∏ i : Fin N, (Polynomial.X - Polynomial.C (ψ (i.val + 1) * u (i.val + 1) / (ψ i.val * u i.val)))).coeff k₀)
def RootDifferenceProductPolynomial : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) (lam c : Ql l) (q : ℚ) (e : ℕ),
  (∀ j ≤ N, ψ j ≠ 0) → lam ≠ 0 → (∀ j ≤ N, lam * ψ j ∈ OE E) → c ∈ OE E → (q : Ql l) ∈ OE E →
  ∃ p p' : MvPolynomial (Fin (N + 1)) (OE E),
    hP E N ψ p * MvPolynomial.C c * MvPolynomial.map (algebraMap ℚ (Ql l)) (offDiagonalThetaProduct N q ^ e) = hP E N ψ p' ∧
    ∀ u : ℕ → Ql l, (∀ j ≤ N, u j ≠ 0) → MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p ≠ 0 ∧
      MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p' = MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
        (c * (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag,
          (ψ (z.1.val + 1) * u (z.1.val + 1) / (ψ z.1.val * u z.1.val) - (q : Ql l) * (ψ (z.2.val + 1) * u (z.2.val + 1) / (ψ z.2.val * u z.2.val)))) ^ e)
def IntegralAfterPrimePower : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (s : Finset (Ql l)), (∀ x ∈ s, x ∈ E) →
  ∃ A : ℕ, ∀ x ∈ s, (l : Ql l) ^ A * x ∈ OE E
end PhiModuleTheory.PartialProductPolynomials
