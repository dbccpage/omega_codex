import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.BoxProduct

namespace SteinbergForms
open Maass Filter Topology MeasureTheory Cell

variable {G : DimGroup} {δ : ℝ} {f : Profile G}

theorem Cell.exists_margin_lower (E : Cell G) (d : 0 < δ) : ∃ V ∈ 𝓝 (1 : G), ∀ {t : Width} {ψ : Cell G}, t.Pos → ψ.supp ⊆ V → ψ.peak ≤ δ • t →
    ψ.star.Margin (t • E.lower (δ + δ)) (t • E) ∧ (t • E.lower (δ + δ)).Margin ψ (t • E) := by
  have i := (E.lower δ).inside_lower d
  rw [lower_lower _ d.le d.le] at i
  refine ⟨_, ((continuous_inv.tendsto' 1 1 inv_one).eventually i.eventually_translate).and i.eventually_about, fun {t ψ} p s l => ?_⟩
  obtain ⟨ψ, rfl⟩ : ∃ φ, t • φ = ψ := ⟨_, scale_inv p ψ⟩
  rw [supp_scale p] at s
  rw [peak_scale p] at l
  have add {u x a b} (m : (u, a) ∈ ψ) (h : (x, b) ∈ E.lower δ) : (x, b + a) ∈ E := mem_of_le (mem_lower.1 h).2 ((Cell.pos h).add (Cell.pos m).le) fun j =>
    add_le_add_right (le_max_of_le_left ((Cell.le_peak m j).trans (le_of_mul_le_mul_left ((l j).trans_eq (mul_comm δ _)) (p j)))) _
  exact ⟨scale_star t ψ ▸ Margin.scale (fun u x a b m h => add_comm a b ▸ add (mem_star.1 m) ((s (mem_supp (mem_star.1 m))).1.le (by simpa))) t,
    Margin.scale (fun x u b a h m => add m ((s (mem_supp m)).2.le (by simpa))) t⟩

theorem Cell.area_cube_le_lower (l : ∀ u, f u ≤ 1) (d : 0 ≤ δ) : (cube f).area ≤ ((cube f).lower δ).area + 2 * G.m * δ * volume.real (tsupport f) := by
  have i (f : Profile G) : Integrable fun u => f u ^ (2 * G.m) := Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (f.hasCompactSupport.comp_left (g := (· ^ (2 * G.m))) (zero_pow (by simpa using G.m_pos.ne')))
  have s := (isClosed_tsupport f).measurableSet
  rw [← cube_lower, area_cube, area_cube, ← sub_le_iff_le_add', ← integral_sub (i _) (i _), mul_comm _ (volume.real _), ← smul_eq_mul (volume.real _),
    ← integral_indicator_const _ s]
  refine integral_mono ((i _).sub (i _)) ((integrableOn_const f.hasCompactSupport.measure_ne_top).integrable_indicator s) fun u =>
    Set.le_indicator_apply (fun _ => ?_) fun n => by simp [image_eq_zero_of_notMem_tsupport n]
  have a := f.nonneg u; have b := l u
  grw [le_abs_self (_ - _), abs_pow_sub_pow_le, show |f u - f.lower δ u| ≤ δ by simp; grind, show max |f u| |f.lower δ u| ≤ 1 by simp; grind]
  simp [mul_comm]

theorem plateau_lower (d : 0 ≤ δ) : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1, (1 - 4 * G.m * δ) * (cube f).area ≤ ((cube f).lower δ).area := by
  filter_upwards [SteinbergRankThree.plateau_bounds, plateau_slopes one_pos] with f l h
  linear_combination area_cube_le_lower l.2 d + 2 * G.m * δ * h.2.le

end SteinbergForms
