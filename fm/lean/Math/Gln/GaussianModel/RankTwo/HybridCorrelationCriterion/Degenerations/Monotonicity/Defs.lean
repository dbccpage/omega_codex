import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.SeveralSurfaces
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass
variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] {f : SitedFieldEmbedding E k} {f' : SitedFieldEmbedding E k'} {R : Set Site} {n : ℕ}

def Deg.Takes (δ : Deg f f' R) (X : Sys (MultiSurfaceFunctions n k)) (X' : Sys (MultiSurfaceFunctions n k')) : Prop :=
  ∃ N Y, On Rᶜ N ∧ On Rᶜ Y ∧ sys N Y = X ∧ sys (δ.upow _ N) (δ.upow _ Y) = X' ∧ X'.rank = X.rank

end RankTwoForms.Hybrid
