import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι)

structure Level (X : ∀ n, Sys (Ω n)) : Prop where
  pos : 0 < (NS.cls 𝓕 X).vol
  le : (NS.cls 𝓕 X).vol ≤ 𝓕.hull X (NS.cls 𝓕 X).vol

structure LevelIn (N A C : ∀ n, (Ω n).Sub Unit) : Prop extends IsIdeal 𝓕 fun n => subsystemClassMk (C n) (N n) (A n), Level 𝓕 fun n => sys (C n) (A n)

end RankTwoForms.Hybrid
