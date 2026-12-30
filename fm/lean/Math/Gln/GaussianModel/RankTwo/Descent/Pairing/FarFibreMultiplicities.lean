import Gln.GaussianModel.RankTwo.Descent.Module

namespace RankTwoForms.Descent.Presented.Meaning
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] {S : GenericSurface Ω} {Y : Presented k S} {f : SitedFieldEmbedding S.const.lin k} (M : Y.Meaning f)

def HasWeakHull (μ ν : ℝ) : Prop := ∀ ε > 0, ∃ Λ, ∀ η > 0, ∃ᶠ z in atTop, ∃ s, IsBox S z η (S.prod s) ∧ M.Spans s (z ^ 2 / μ) (Λ * z ^ 2) ((ν / μ - ε) * z ^ 2)

structure HasSpread (θ : ℝ) : Prop where
  mem : θ ∈ Set.Ioc 0 (1 / 2)
  lower : M.HasWeakHull ((1 - θ) ^ 2) ((1 - θ) ^ 2 - θ ^ 2)
  upper : M.HasWeakHull ((1 + θ) ^ 2) (1 - θ ^ 2)

end RankTwoForms.Descent.Presented.Meaning
