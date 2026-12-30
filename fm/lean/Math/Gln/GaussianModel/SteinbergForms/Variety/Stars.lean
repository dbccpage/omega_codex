import Gln.GaussianModel.SteinbergForms.Variety.Stars.Multiplicities
noncomputable section
namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {ι : Type} [Fintype ι] {T : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Cell G} {X : Sys Ω} {ε : ℝ} {η w : Width}

structure StarAt (T : Frame Ω G P) (L : ι → Frame Ω G P) (α : ι → Cell G) : Prop where
  root : T ∈ v.frames
  leaf (i) : L i ∈ v.frames
  fits (i) : S.Fits (L i) (α i)
  ne_zero (i) : α i ≠ 0
  wide : S.bound • ∑ i, (α i).peak ≤ T.width

variable {v} in
theorem StarAt.le_hull (s : v.StarAt T L α) (h : T.width + ∑ i, (L i).width = w) (e : 0 < ε) : ∀ᶠ β : Cell G in G.thin, ∀ Λ ≥ 0,
    min Λ (G.vol w) - G.slack w (S.bound • ∑ i, (α i).peak) - ε ≤ β.area * (v.pad T β * ∏ i, v.pad (L i) (α i)).hull v.const (Λ / β.area) :=
  (Leaves.le_hull T.width_pos ⟨s.leaf, s.fits, s.ne_zero⟩ h rfl s.wide e).mono fun _ h => h T s.root rfl

theorem le_hull_pad (m : T ∈ v.frames) (e : 0 < ε) :
    ∀ᶠ β : Cell G in G.thin, G.vol T.width - ε ≤ β.area * (v.pad T β).hull v.const (G.vol T.width / β.area) :=
  (StarAt.le_hull (v := v) (ι := Empty) (L := nofun) (α := nofun) ⟨m, nofun, nofun, nofun, by simp [T.width_pos.le]⟩ rfl e).mono
    fun _ h => by simpa using h _ (G.vol_pos T.width_pos).le

theorem width_pad' {ψ} (m : T ∈ v.frames) (f : S.Fits T ψ) (z : ψ ≠ 0) : v.HasWidth (v.pad T ψ) (3 * T.width) :=
  (width_pad m f z).mono (by grw [two_mul, f.wide]; exact le_of_eq (by ring))

def pads (η : Width) : Filter (Sys Ω × ℝ) := ⨆ (T ∈ v.frames) (_ : T.width = η), G.thin.map fun α => (v.pad T α, 1 / α.area)

variable {v} in
theorem eventually_pads {Q : Sys Ω × ℝ → Prop} :
    (∀ᶠ p in v.pads η, Q p) ↔ ∀ T ∈ v.frames, T.width = η → ∀ᶠ α in G.thin, Q (v.pad T α, 1 / α.area) := by
  simp only [pads, eventually_iSup, eventually_map]

end SteinbergForms.Variety.Var
