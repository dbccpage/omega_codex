import Gln.GaussianModel.Foundations.Zeros.Margin.PositiveTrace

noncomputable section
namespace GaussianFoundations.Points
open Filter Zeros ComplexConjugate
open Complex (I)
open scoped InnerProductSpace

structure UnitaryFlowRepresentation (Z : Flow) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : Z → H ≃ₗᵢ[ℂ] H
  U_mul (z z' v) : U (z * z') v = U z' (U z v)
  continuous (v) : Continuous fun z => U z v

namespace UnitaryFlowRepresentation
variable {Z : Flow} {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryFlowRepresentation Z H) (S : Spectrum Z)

def op (ψ : Z → ℝ) (v : H) : H := ∫ z, (√(Z.exp z) * ψ z) • R.U z v

structure Hodge (cls : X → H) (Ω : X → X → X → X → ℂ) : Prop where
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (P : ι → X) (Q : κ → X) (B : ι → κ → ℂ) {ψ} : ψ ∈ flowTestFunctions Z → 0 ≤ ψ →
    0 ≤ traceSq S.τ ψ - 2 * (∑ j, ∑ l, B j l * ⟪R.op ψ (cls (P j)), cls (Q l)⟫_ℂ).re +
      (∑ j, ∑ l, ∑ k, ∑ m, B j l * conj (B k m) * (⟪cls (P j), cls (P k)⟫_ℂ * ⟪cls (Q m), cls (Q l)⟫_ℂ)).re +
      (∑ j, ∑ l, ∑ k, ∑ m, B j l * B k m * Ω (P j) (P k) (Q l) (Q m)).re
  swap (P P' Q Q') : Ω P P' Q' Q = -Ω P P' Q Q'
  symm (P P' Q Q') : Ω Q Q' P P' = conj (Ω P P' Q Q')
  translate (z P P' Q Q') : ∃ T T', cls T = √(Z.exp z) • R.U z (cls Q) ∧ cls T' = √(Z.exp z) • R.U z (cls Q') ∧
    Ω P P' T T' = Z.exp z * Ω P P' Q Q'
  mul (P₁ P₂ Q₁ Q₂ P₁' P₂' Q₁' Q₂') : Ω P₁ P₂ Q₁ Q₂ * Ω P₁' P₂' Q₁' Q₂' = Ω P₁ P₂ Q₁' Q₂' * Ω P₁' P₂' Q₁ Q₂

def Imitates (cls : X → H) : Prop := ∃ C : Set H, Dense (Submodule.span ℂ C : Set H) ∧
  ∀ (n : ℕ) (u : Fin n → H), (∀ j, u j ∈ C) → ∃ P : Fin n → X, ∀ z j l, ⟪R.U z (cls (P j)), cls (P l)⟫_ℂ = ⟪R.U z (u j), u l⟫_ℂ

def Bessel : Prop := ∀ ⦃ψ⦄, ψ ∈ flowTestFunctions Z → 0 ≤ ψ → ∀ ⦃ι : Type⦄ [Fintype ι] ⦃u : ι → H⦄, Orthonormal ℂ u →
  ∑ j, ‖R.op ψ (u j)‖ ^ 2 ≤ 2 * traceSq S.τ ψ

structure Discrete : Prop where
  recurrent (z : Z) {s : Set H} {ε : ℝ} : s.Finite → 0 < ε → ∃ᶠ n : ℕ in atTop, ∀ v ∈ s, ‖R.U (z ^ n) v - v‖ < ε
  separable : TopologicalSpace.SeparableSpace H
  surjective (f : H →ₗᵢ[ℂ] H) : (∀ z v, f (R.U z v) = R.U z (f v)) → Function.Surjective f
  dense {ι : Type} {u v : ι → H} : (∀ z j l, ⟪R.U z (v j), v l⟫_ℂ = ⟪R.U z (u j), u l⟫_ℂ) →
    Dense (Submodule.span ℂ (Set.range u) : Set H) → Dense (Submodule.span ℂ (Set.range v) : Set H)

def twist (σ : URep Z) (t : ℝ) (z : Z) : Matrix σ.ι σ.ι ℂ := Complex.exp (t * Z.pos z * I) • σ.hom z

open scoped Classical in
def Attains (σ : URep Z) (t : ℝ) : Prop := ∃ (e : Matrix σ.ι σ.ι ℂ) (n : ℕ) (v : Fin n → H),
  IsStarProjection e ∧ e ≠ 0 ∧ e ∈ Submodule.span ℝ (Set.range (twist σ t)) ∧
  (if star σ.char = σ.char ∧ t = 0 then 1 else 2) * S.m σ.char t * e.trace.re ≤ n ∧ LinearIndependent ℂ v ∧
  ∀ j, ∃ f : Matrix σ.ι σ.ι ℂ →ₗ[ℝ] ℂ, ∀ z, ⟪R.U z (v j), v j⟫_ℂ = f (e * twist σ t z * e)

end UnitaryFlowRepresentation
end GaussianFoundations.Points
