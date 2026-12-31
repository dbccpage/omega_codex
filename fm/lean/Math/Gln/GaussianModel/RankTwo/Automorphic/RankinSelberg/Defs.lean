import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs

noncomputable section
namespace Automorphic
open NumberField Filter Finset ComplexConjugate RankTwoForms.Statement
open Complex (I)
variable {F : Type} [Field F] [NumberField F]

def rankinFactor (f : Eigenform F) (v : Place F) (c s : ℂ) : ℂ :=
  eulerFactor 1 v (f.α v * conj (f.α v) * c) (f.β v * conj (f.α v) * c) s * eulerFactor 1 v (f.α v * conj (f.β v) * c) (f.β v * conj (f.β v) * c) s

structure Quartic (f : Eigenform F) (S : Finset (Place F)) where
  R : Hecke F → ℂ → ℂ
  entire (ψ) : Differentiable ℂ (R ψ)
  eq (ψ) {s : ℂ} : 3 < s.re →
    HasProd (fun v : {v // v ∉ S} => rankinFactor f v.1 (ψ.χ v.1.asIdeal) s) (R ψ s / ((s - drift ψ * I) * (s - drift ψ * I - 1)))
  quadratic (ψ) : R ψ (1 + drift ψ * I) ≠ 0 → ∀ 𝔫, ψ.χ 𝔫 ≠ 0 → ψ.χ 𝔫 ^ 2 = (𝔫.absNorm : ℂ) ^ (2 * drift ψ * I)
  growth : ∀ ε > (0 : ℝ), ∀ᶠ A : ℝ in atTop, ∃ C, ∀ ψ (s : ℂ), |s.re| ≤ A → ‖R ψ s‖ ≤ C * (ψ.𝔪.absNorm * archSize ψ s.im) ^ ((4 + ε) * A)
  divides : ∃ (n : ℕ) (l : Fin n → ℝ) (c : Fin n → ℂ), (∀ i, 0 < l i) ∧ ∀ ψ, Known.IsPrimitive ψ → ∃ (u : Fin n → Circle) (γ : ℂ → ℂ),
    DifferentiableOn ℂ γ {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → (∏ i, (1 - u i * c i * Complex.exp (-l i * s))) * conj (R ψ (1 - conj s)) = γ s * R ψ s

class HasQuartic : Prop where
  out {F : Type} [Field F] [NumberField F] (f : Eigenform F) {S} : (∀ v ∉ S, ¬v.asIdeal ∣ f.level) → Nonempty (Quartic f S)

end Automorphic
