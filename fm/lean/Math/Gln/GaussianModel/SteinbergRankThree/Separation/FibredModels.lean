import Gln.GaussianModel.SteinbergRankThree.Separation.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.Main
import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Lamination
import Gln.GaussianModel.SteinbergRankThree.Frames.LaminationAxioms

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms

variable [Datum] {Z Z' : GaussianFoundations.Flow} {σ : Scale} {M M' K : Lin} [Tensor M] [Complete M] [Tensor M'] [Complete M'] {W : Weil Z} {ρ : Action Z M}
  {𝓜 : Model W ρ}

variable (𝓜) in
structure Model.Fibred : Prop where
  coords : 𝓜.HasCoords
  modelHasUniformTests₂ : 𝓜.ModelHasUniformTests
  ideals : 𝓜.S.Ideals

theorem Model.Fibred.separated (h : 𝓜.Fibred) : 𝓜.Separated := 𝓜.separated h.coords h.modelHasUniformTests₂ h.ideals

theorem Model.Extends.fibred {ρ' : Action Z' M'} {f : Z' →ₜ* Z} {onto pos} {𝓜' : Model (W.comap f onto pos) ρ'} {j : SitedFieldEmbedding M M'} (e : 𝓜.Extends 𝓜' j f)
    (act : ∀ z (X : M.Sub Unit), ρ' z (j X) = j (ρ (f z) X)) (h : 𝓜.Fibred) : 𝓜'.Fibred :=
  ⟨e.hasCoords act h.coords, e.tested_map h.modelHasUniformTests₂, e.ideals h.ideals⟩

theorem GenericPointFieldData.fibred [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K] {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀)
    (i : S₀.Ideals) {near grids} (c : 𝓜.ComesFrom (R.nearModel near grids)) : 𝓜.Fibred :=
  have l : 𝓜.S.LikeAt S₀ 𝓜.cm CMPoint.toLam := c.likeAt.trans ((R.e.target_likeAt R.image_eq.le _).trans (S₀.full_likeAt _))
  ⟨R.hasCoords c, l.hasUniformTests_of_likeAt (R.lam ▸ Lam.hasUniformTests_lamination K _), l.ideals i⟩

end SteinbergRankThree
