import Gln.GaussianModel.SteinbergRankThree.Surface.RankEquivalence
import Gln.GaussianModel.SteinbergRankThree.Frames.BaseChange.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Model
namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass

variable [Datum] {Z Z' : Flow} {K K' Ω : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] [Tensor Ω] [Complete Ω] [IsRich Ω] {W : Weil Z}
  {W' : Weil Z'} {σ : Action Z K} {σ' : Action Z' K'} {𝓜 : Model W σ} {𝓜' : Model W' σ'} {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var}
  {N : NearModel W σ v} {j : SitedFieldEmbedding K K'} {f : Z' →ₜ* Z}

theorem ComesFrom.likeAt (c : 𝓜.ComesFrom N) : 𝓜.S.LikeAt S 𝓜.cm N.cm :=
  .trans (c.hom.source_likeAt c.bound_eq.symm c.nhd_eq.symm 𝓜.frames_eq.ge 𝓜.rational fun y T m ψ => by
    rw [c.hom_emb (𝓜.rational y T m ψ), c.emb_K (𝓜.v.subset m), c.pt_cm]) (S.full_likeAt _)

theorem ComesFrom.like (c : 𝓜.ComesFrom N) : 𝓜.S.Like S := c.likeAt.like

namespace Extends
variable (e : 𝓜.Extends 𝓜' j f)
include e

theorem likeAt : 𝓜'.S.LikeAt 𝓜.S 𝓜'.cm 𝓜.cm := by simpa only [Function.comp_def, e.pt_cm] using e.target_likeAt e.frames_eq.le 𝓜.cm
theorem like : 𝓜'.S.Like 𝓜.S := e.likeAt.like
theorem ideals : 𝓜.S.Ideals → 𝓜'.S.Ideals := e.like.ideals
theorem tested_map : 𝓜.ModelHasUniformTests → 𝓜'.ModelHasUniformTests := e.likeAt.hasUniformTests_of_likeAt

end Extends
end SteinbergRankThree.Model
