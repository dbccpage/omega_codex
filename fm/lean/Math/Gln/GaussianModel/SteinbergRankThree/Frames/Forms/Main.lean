import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Correction.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point}

theorem Surface.AtGeneric.forms (X : S₀.AtGeneric) [X.v.Pointed] (lam : S₀.frames = Lam.frames K) (L : Lam.Label K Hs Γ G) (low : L.Lower)
    (one : 1 ∈ L.window) : X.v.HasCopies ∧ X.v.Corrects ∧ X.v.Twists ∧ ∃ κ > 0, X.v.HasWronskians κ ∧ X.v.HasPadDegrees κ := by
  have copies : X.v.HasCopies := X.hasCopies lam
  have c := (X.hasCarriers lam L low one).corrects copies
  have under : X.e.Under X.v := ⟨X.const_eq.ge, fun m => by rw [X.frames_eq, X.image_eq]; exact ⟨_, m, rfl⟩⟩
  exact ⟨copies, c, Lam.twists under (lam ▸ S₀.subset_full) L one copies c, _, div_pos Lam.rate_pos three_pos, X.hasWronskians L one lam c,
    X.hasPadDegrees lam⟩

end SteinbergRankThree
