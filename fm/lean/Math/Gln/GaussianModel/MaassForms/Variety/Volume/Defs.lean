import Gln.GaussianModel.MaassForms.Variety.Classes

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
variable (𝓕)

def volume (ξ : 𝓕.Cl) : ℝ := Classical.epsilon fun v => ∃ X, 𝓕.Rational X ∧ 𝓕.cls X = ξ ∧ 𝓕.HasVolume X v

structure BoundsDescents (l : List ι) (f : List ι → 𝓕.Cl → ℝ) : Prop where
  nil {ξ} : Nef ξ → 1 ≤ f [] ξ
  nonneg {t ξ} : t <:+ l → Nef ξ → 0 ≤ f t ξ
  step {i t ξ η} {δ : ℝ} {a : ι → ℝ} : i :: t <:+ l → Nef ξ → Nef η → 0 < δ → (∀ j, 0 ≤ a j) → (∀ j ∈ i :: t, a j = 0) →
    η + δ • 𝓕.ruling i ≤ ξ + ∑ j, a j • 𝓕.ruling j → f (i :: t) η + δ * f t η ≤ f (i :: t) ξ

end
end Maass.Varieties
