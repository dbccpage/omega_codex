import Gln.GaussianModel.RankTwo.Automorphic.Defs

noncomputable section
namespace Automorphic.Family
open NumberField Filter ComplexConjugate
open scoped ContDiff
variable {F : Type} [Field F] [NumberField F] {𝔮 : Place F} {B : ℝ}

def emb : 𝓞 F →+* InfinitePlace F → ℂ := RingHom.pi fun w => w.embedding.comp (algebraMap _ F)

def mean (X : Family 𝔮 B) (𝔫 𝔪 : Ideal (𝓞 F)) : ℂ := ∑ i, X.w i * ((X.ψ i).χ 𝔫 * conj ((X.ψ i).χ 𝔪))

open Classical in
def HasKernel (X : Family 𝔮 B) (φ : (InfinitePlace F → ℂ) → ℂ) (δ : ℝ) : Prop := ∀ 𝔞 𝔫 𝔪, ∀ ν ∉ 𝔮.asIdeal, 𝔞 * 𝔫 = .span {ν} →
  ‖X.mean 𝔫 𝔪 - ∑' μ, if 𝔞 * 𝔪 = .span {μ} ∧ μ - ν ∈ 𝔮.asIdeal then φ (emb μ / emb ν) else 0‖ ≤ δ

structure IsKernel (φ : (InfinitePlace F → ℂ) → ℂ) : Prop where
  smooth {z} : (∀ w, z w ≠ 0) → ContDiffAt ℝ ∞ φ z
  one : φ 1 = 1
  support : ∃ C, ∀ z, φ z ≠ 0 → ∀ w ≠ Units.dirichletUnitTheorem.w₀, |Real.log ‖z w‖| ≤ C
  family {l : ℕ} (A : ℕ) : l ≠ 0 → ∀ᶠ B : ℝ in atTop, ∀ 𝔮, ∃ X : Family 𝔮 B, 𝔮 ∈ moduli F (B ^ l) → X.HasKernel φ (B ^ A)⁻¹

end Automorphic.Family
