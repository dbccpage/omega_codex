import Gln.GaussianModel.MaassForms.Variety.StableHull.Defs
import Gln.GaussianModel.RankTwo.BaseChange.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.WeightedSize

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

def GenericSurface.HasProducts {Ω : Lin} [Tensor Ω] (S : GenericSurface Ω) : Prop := ∃ C : ℝ,
  ∀ (I : Type) (Ω' : I → Lin) [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] (𝓕 : Varieties Ω' (Fin 2)) (e : ∀ n, Change S.variety (𝓕.term n))
    (t : Finset (∀ n, Sys (Ω' n))), (∀ X ∈ t, 𝓕.Over X) → ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ (s : _) (κ : ℝ) (m : ℕ) (w μ : Fin m → ℝ),
      Member.weight s ≤ ε * 𝓕.unit n ∧ 1 ≤ ε * κ ∧ (∀ a, 0 ≤ w a ∧ 0 < μ a) ∧ ∑ a, w a = 1 ∧ ∑ a, w a * |Real.log (μ a)| ≤ C ∧
      ∀ X ∈ t, ∀ Λ ∈ Set.Icc 0 ε⁻¹, |((e n).sys (S.prod s) * X n).hull (𝓕.const n) (Λ * κ) / κ - ∑ a, w a * (μ a * 𝓕.hull X (Λ / μ a))| ≤ ε

end RankTwoForms
