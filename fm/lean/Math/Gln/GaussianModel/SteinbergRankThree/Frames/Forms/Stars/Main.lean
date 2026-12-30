import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Stars.FirstOrderTerm
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S₀ : Surface K 𝔾 Lam.Point}

theorem Lam.sharpStars (e : S₀.frames = frames K) : S₀.SharpStars (rate / 3) := fun _ p => (exists_star_sharp K p).imp
  fun _ k ι _ big _ _ m n root leaves _ _ _ i t pt le => ⟨_, iInf_le _, k ι big (e.le m) (e.le <| n ·) root leaves i t pt le⟩

theorem Surface.AtGeneric.hasPadDegrees (X : S₀.AtGeneric) [X.v.Pointed] (e : S₀.frames = Lam.frames K) : X.v.HasPadDegrees (Lam.rate / 3) :=
  ((Lam.sharpStars e).full.generic X.e (X.frames_eq.trans X.image_eq) X.const_eq).degree_le

end SteinbergRankThree
