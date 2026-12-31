import Gln.GaussianModel.SteinbergRankThree.Frames.Lamination.Descent
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Model
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.FrameBoxes
import Gln.GaussianModel.SteinbergRankThree.Picard.Defs
noncomputable section
namespace SteinbergRankThree.Model.ComesFrom
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} {R : GenericPointFieldData W ρ j S₀} {near : R.symmetries.NearFrames}
  {grids : S₀.HasGrids CMPoint.toLam} {𝓜 : Model W ρ} (c : 𝓜.ComesFrom (R.nearModel near grids))
include c

theorem bound_lam : 𝓜.S.bound = S₀.bound := c.bound_eq.trans R.e.bound_eq
theorem nhd_lam : 𝓜.S.nhd = S₀.nhd := c.nhd_eq.trans R.e.nhd_eq

theorem exists_hom : ∃ f : 𝓜.v.toGround.Hom S₀.full.ground, ∀ {ι : Type} [Finite ι] (X : M.Sub ι), f.emb (𝓜.const X) = j X := by
  have k {ι : Type} [Finite ι] (X : M.Sub ι) := 𝓜.const_eq.ge (𝓜.const.range_self X)
  have e {ι : Type} [Finite ι] (X : M.Sub ι) : c.hom.emb (𝓜.const X) = R.e.emb (j X) := (c.hom_emb (k X)).trans (c.emb_const X)
  obtain ⟨f, h, -⟩ := Surface.Ext.Faithful.exists_hom ⟨R.const_eq, R.image_eq, R.isCopy _ _⟩ S₀.isFull_full c.hom c.bound_eq c.nhd_eq
    (by rintro _ _ _ ⟨_, x, rfl⟩; obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le x; exact R.const_eq.ge ⟨j X, trivial, (e X).symm⟩)
    fun _ m => c.values (𝓜.v.subset m)
  exact ⟨f, fun X => R.e.emb.eq_iff.1 ((h (k X)).trans (e X))⟩

theorem laminated : ∃ L : 𝓜.base.LaminationFrames j, L.S = S₀ := by
  obtain ⟨f, e⟩ := c.exists_hom
  obtain ⟨_, ⟨F, -⟩, -⟩ := R.lam ▸ S₀.exists_frame one_pos
  exact ⟨⟨F.label, S₀, R.lam, Lam.boxed S₀ R.lam, c.bound_lam, c.nhd_lam, f, e⟩, rfl⟩

end SteinbergRankThree.Model.ComesFrom
