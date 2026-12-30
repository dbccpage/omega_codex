import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Symmetries
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.SpecialValues
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Equicontinuity
import Gln.GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs

noncomputable section
namespace SteinbergRankThree.GenericPointFieldData
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι]

@[simps toSymmetries] def setting (h : R.symmetries.Generates) : R.v.Setting W.pairs := ⟨R.symmetries, R.values, R.still, h⟩

@[simps toRationalField emb cm] def nearModel (near : R.symmetries.NearFrames) (grids : S₀.HasGrids CMPoint.toLam) : NearModel W ρ R.v where
  toRationalField := R.symmetries.toRationalField
  emb := R.emb
  const_eq := rfl
  act_emb := R.act_emb
  scaling_eq _ := rfl
  act_translate e := R.act_translate e
  near := near
  cm := R.cm
  separates := R.separates R.lam
  grids := R.grids grids
  dense_G := R.dense_G R.lam
  moves := R.moves

end SteinbergRankThree.GenericPointFieldData
