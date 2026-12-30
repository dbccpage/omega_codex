import Gln.GaussianModel.SteinbergForms.Variety.GroundFields
namespace SteinbergForms.Frames
open GaussianFoundations Maass Cell

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P]

structure Wide (S : Frames Ω G P) (T : Frame Ω G P) (ψ : Cell G) : Prop where
  mem : T ∈ S.frames
  wide : S.bound • ψ.peak ≤ T.width

theorem Fits.toWide {S : Frames Ω G P} {T ψ} (f : S.Fits T ψ) : S.Wide T ψ := ⟨f.mem, f.wide⟩

end SteinbergForms.Frames
