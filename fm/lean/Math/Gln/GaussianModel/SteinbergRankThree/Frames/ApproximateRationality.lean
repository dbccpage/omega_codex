import Gln.GaussianModel.SteinbergRankThree.Frames.DegreeReduction
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Main
import Gln.GaussianModel.SteinbergRankThree.Generation.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

theorem Surface.Var.Setting.nearFrames {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P]
    {S : Surface Ω G P} {v : S.Var} [v.Pointed] [v.Twists] {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ) {κ : ℝ}
    (h : R.ThickPointsRational) (k : v.Corrects) (b : HasBalls G) (n : HasConnectedFamily v.frames) (p : 0 < κ) (w : v.HasWronskians κ)
    (d : v.HasPadDegrees κ) : R.NearFrames :=
  R.nearFrames_of_reaches h R.hasFractions k b n fun t _ =>
    (Symmetries.exists_reaches h R.hasFractions k b t).choose_spec.of_one_lt p w (v.hasJetDegrees d p.le) (Symmetries.coarsens h R.hasFractions k b)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point}

instance Surface.AtGeneric.instPointed (X : S₀.AtGeneric) : X.v.Pointed :=
  ⟨X.e.tendsto_generic.frequently <| .of_forall fun x T m ψ => by
    obtain ⟨T, n, rfl⟩ := X.image_eq ▸ X.frames_eq ▸ m
    rw [X.const_eq, X.e.K_eq n]; simp⟩

theorem GenericPointFieldData.nearFrames_of_isotropic {Z : GaussianFoundations.Flow} {M : Lin} [Tensor M] [Complete M] [IsRich M] {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K}
    (R : GenericPointFieldData W ρ j S₀) (L : Lam.Label K Hs Γ G) (low : L.Lower) (one : 1 ∈ L.window) (i : R.v.Isotropic) (o : R.v.AddsOrders) :
    R.symmetries.NearFrames :=
  have ⟨_, k, _, _, p, w, d⟩ := R.forms R.lam L low one
  let X := R.setting R.generates
  X.nearFrames (X.thickPoints X.hasFractions R.hasGrowth k i o) k hasBalls (R.connected (S₀.hasConnectedFamily R.lam)) p w d

end SteinbergRankThree
