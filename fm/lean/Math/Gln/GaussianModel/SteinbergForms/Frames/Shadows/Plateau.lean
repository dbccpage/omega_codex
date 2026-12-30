import Gln.GaussianModel.SteinbergForms.Frames.Shadows.CellNotation

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Cell

variable {G : DimGroup} {s t : Width} {c : ℝ} {V : Set G}

theorem eventually_plateau {p : Cell G → Prop} : (∀ᶠ ψ in G.plateau t, p ψ) ↔ ∀ᶠ f in SteinbergRankThree.plateau G 1, p (t • cube f) := .rfl

instance : (G.plateau t).NeBot := (SteinbergRankThree.plateau_neBot one_pos).map _

theorem plateau_support (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Cell G in G.plateau t, ψ.supp ⊆ V :=
  eventually_plateau.2 ((SteinbergRankThree.plateau_support n).mono fun f => ((supp_scale_subset ..).trans (supp_cube_subset f)).trans)

theorem plateau_nhdsSet (n : V ∈ 𝓝 1) : ∀ᶠ ψ : Cell G in G.plateau t, V ∈ 𝓝ˢ ψ.supp :=
  (plateau_support (interior_mem_nhds.2 n)).mono fun _ => subset_interior_iff_mem_nhdsSet.1

theorem plateau_peak (p : t.Pos) : ∀ᶠ ψ : Cell G in G.plateau t, ψ.peak = t := by
  refine eventually_plateau.2 (SteinbergRankThree.plateau_peak.mono fun f h => ?_)
  rw [peak_scale p, show (cube f).peak = 1 from funext fun i => ((peak_box_le _ i).trans h.le).antisymm (h.ge.trans (Divisor.peak_le.2 fun u => ?_)), mul_one]
  refine not_lt.1 fun l => ?_
  obtain ⟨a, lo, hi⟩ := exists_between l
  exact lo.not_ge (Cell.le_peak (a := fun _ => a) (mem_cube.2 ⟨fun _ => ((cube f).peak_nonneg i).trans_lt lo, fun _ => hi⟩) i)

theorem plateau_ne_zero (p : t.Pos) : ∀ᶠ ψ in G.plateau t, ψ ≠ 0 := (plateau_peak p).mono fun _ h => peak_pos.1 (h ▸ p)

theorem Scaling.tendsto_app_plateau (τ : Scaling G) : Tendsto τ.app (G.plateau t) (G.plateau (τ.scale * t)) := by
  have h := SteinbergRankThree.Scaling.tendsto_app_plateau (t := 1) ⟨1, τ.aut, one_pos, τ.preserving⟩
  rw [mul_one] at h
  refine tendsto_map'_iff.2 ((tendsto_map.comp h).congr fun f => ?_)
  simp only [Function.comp, mul_comm τ.scale]
  by_cases p : t.Pos
  · rw [τ.app_scale, ← scale_scale p]; congr 1; ext; simp [τ.scale_pos, SteinbergRankThree.Scaling.app]
  · rw [scale_of_not p, τ.app_zero, scale_of_not (t := t * τ.scale) fun q => p fun i => (mul_pos_iff_of_pos_right (τ.scale_pos i)).1 (q i)]

theorem tendsto_scale_plateau (p : s.Pos) : Tendsto (s • ·) (G.plateau t) (G.plateau (s * t)) :=
  tendsto_map'_iff.2 (tendsto_map.congr fun _ => (scale_scale p ..).symm)

theorem Variety.plateau_isCell {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] (S : Variety Ω G P) (p : t.Pos) :
    ∀ᶠ ψ in G.plateau t, S.IsCell ψ := ((plateau_support S.nhd_mem).and (plateau_ne_zero p)).mono fun _ h => ⟨h.1, h.2⟩

end SteinbergForms
