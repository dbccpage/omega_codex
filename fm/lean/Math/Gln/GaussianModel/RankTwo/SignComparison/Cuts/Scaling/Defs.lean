import Gln.GaussianModel.RankTwo.Descent.CoefficientFields
import Gln.GaussianModel.RankTwo.Descent.DirectImageModel

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Descent

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

structure Dilation (A B : Coeff S) (t : ℝ) where
  pos : 0 < t
  emb : SitedFieldEmbedding A.k B.k
  map : PartialFieldEmb A.surf.V.field (Fun B.k)
  map_const {ι : Type} [Finite ι] (X : A.k.Sub ι) : map (Fun.const _ X) = Fun.const _ (emb X)
  map_fn {ι : Type} [Finite ι] (X : Ω.Sub ι) : map (fn S A.f X) = fn S B.f (S.act (.of t t) X)

namespace Dilation
variable {A B : Coeff S} {t : ℝ} (d : Dilation A B t)

abbrev sys (X : Sys (Fun A.k)) : Sys (Fun B.k) := X.map d.map.toPPoint

def Acts (g : A.surf.Prim →ₗᵢ[ℝ] B.surf.Prim) : Prop :=
  ∀ ⦃X⦄, A.surf.Fixed X → B.surf.Fixed (d.sys X) ∧ B.surf.cls (d.sys X) = t • ((A.surf.cls X).1, g (A.surf.cls X).2)

end Dilation
end RankTwoForms.Same.Cuts
