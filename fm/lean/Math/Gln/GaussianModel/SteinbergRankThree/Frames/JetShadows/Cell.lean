import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Defs

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {E E' : Profile G}

structure Frames.IsCell (S : Frames Ω G P) (E : Profile G) : Prop where
  small : tsupport E ⊆ S.nhd
  ne_zero : E ≠ 0

theorem Frames.IsCell.pos {S : Frames Ω G P} (e : S.IsCell E) : 0 < E.area := Divisor.area_pos.2 e.2

theorem Frames.IsCell.mono {S : Frames Ω G P} (e : S.IsCell E) (l : E' ≤ E) (z : E' ≠ 0) : S.IsCell E' := ⟨(Divisor.tsupport_subset l).trans e.1, z⟩

theorem Frames.Fits.isCell {S : Frames Ω G P} {T} (f : S.Fits T E) (z : E ≠ 0) : S.IsCell E := ⟨f.small, z⟩

variable [Complete Ω]

theorem Surface.thin_isCell (S : Surface Ω G P) : ∀ᶠ α in thin G, S.IsCell α := ((thin_support S.nhd_mem).and thin_ne_zero).mono fun _ h => ⟨h.1, h.2⟩

def Surface.Var.stack [IsRich Ω] {S : Surface Ω G P} (v : S.Var) (E : Profile G) (u : Label Ω ℝ) (A : Ω.Sub ι) : Ω.Sub ι := u.integral (v.shade E · A)

end SteinbergRankThree
