import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Defs

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {E E' : Cell G}

structure Frames.IsCell (S : Frames Ω G P) (E : Cell G) : Prop where
  small : E.supp ⊆ S.nhd
  ne_zero : E ≠ 0

theorem Frames.IsCell.pos {S : Frames Ω G P} (e : S.IsCell E) : 0 < E.area := Cell.area_pos.2 e.2

theorem Frames.IsCell.mono {S : Frames Ω G P} (e : S.IsCell E) (l : E' ≤ E) (z : E' ≠ 0) : S.IsCell E' := ⟨(Cell.supp_subset l).trans e.1, z⟩

theorem Frames.Fits.isCell {S : Frames Ω G P} {T} (f : S.Fits T E) (z : E ≠ 0) : S.IsCell E := ⟨f.small, z⟩

theorem Frames.IsCell.scale {S : Frames Ω G P} (e : S.IsCell E) {t : Width} (p : t.Pos) : S.IsCell (t • E) :=
  ⟨(supp_scale_subset ..).trans e.small, area_pos.1 (area_scale p E ▸ mul_pos (G.vol_pos p) e.pos)⟩

variable [Complete Ω]

theorem Variety.thin_isCell (S : Variety Ω G P) : ∀ᶠ α in G.thin, S.IsCell α := ((Cell.thin_support S.nhd_mem).and Cell.thin_ne_zero).mono fun _ h => ⟨h.1, h.2⟩

theorem Variety.thin_nhdsSet (S : Variety Ω G P) : ∀ᶠ α : Cell G in G.thin, S.nhd ∈ 𝓝ˢ α.supp :=
  (Cell.thin_support (interior_mem_nhds.2 S.nhd_mem)).mono fun _ => subset_interior_iff_mem_nhdsSet.1

def Variety.Var.stack [IsRich Ω] {S : Variety Ω G P} (v : S.Var) (E : Cell G) (u : Label Ω ℝ) (A : Ω.Sub ι) : Ω.Sub ι := u.integral (v.shade E · A)

end SteinbergForms
