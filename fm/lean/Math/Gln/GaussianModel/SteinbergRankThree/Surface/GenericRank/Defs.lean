import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField
namespace SteinbergRankThree.Frames
open GaussianFoundations Maass

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P]

structure Wide (S : Frames Ω G P) (T : Frame Ω G P) (ψ : Profile G) : Prop where
  mem : T ∈ S.frames
  wide : S.bound * ψ.peak ≤ T.width

theorem Fits.toWide {S : Frames Ω G P} {T ψ} (f : S.Fits T ψ) : S.Wide T ψ := ⟨f.mem, f.wide⟩

end SteinbergRankThree.Frames
