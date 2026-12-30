import Gln.GaussianModel.SteinbergRankThree.Frames.ApproximateRationality
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GroundField

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

theorem GenericPointFieldData.nearFrames [Datum] {O : Origin} {T : O.Stretch} {𝒱 : Ultrafilter ℕ} {𝔊 : Ground T 𝒱} {S₀ : Surface 𝔊.K 𝔾 Lam.Point}
    {Z : GaussianFoundations.Flow} {M : Lin} [Tensor M] [Complete M] [IsRich M] {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M 𝔊.K} (R : GenericPointFieldData W ρ j S₀) :
    R.symmetries.NearFrames :=
  let ⟨_, o, n, w, s⟩ := exists_open_window (isCompact_singleton (x := (1 : G)))
  R.nearFrames_of_isotropic (.of (𝔊.labels _ (LeafTransversalData.base_separates w)).some o w.bounded n) (Lam.Label.lower_of _ _ _ _) (s rfl)
    (R.isotropic R.lam) (R.addsOrders R.lam)

end SteinbergRankThree
