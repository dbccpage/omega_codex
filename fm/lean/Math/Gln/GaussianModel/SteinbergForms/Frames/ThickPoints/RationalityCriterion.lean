import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.ApproximateMaximisers
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.FlowNearlyConstant

namespace SteinbergForms.Functions.Family

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {R : 𝓕.Family} (m : R.Matched) (h : ∀ t : Width, t.Pos → R.HasApproximations t) {t : Width} {f : Profile G}
  (e : R.Cells (t • cube f)) {A : Fn.Sub Unit} {U : Set Site} {ε : ℝ}
include m h e

theorem exists_sum (c : U.Countable) (o : On U A) (p : 0 < ε) : ∃ (n : ℕ) (b : Fin n → ℝ) (B : Fin n → Fn.Sub Unit), (∀ j, 0 ≤ b j) ∧
    ∀ i Y, (R.v i).field Y → On U Y → |(R.v i).acts ((R.τ i).app (t • cube f)) Y (R.emb i A) - ∑ j, b j * exc Y (R.emb i (B j))| ≤ ε := by
  obtain ⟨σ, m⟩ := m
  have z : t • cube f ≠ 0 := fun z => (e R.nonempty.some).2 (by simp [z])
  have pos := area_pos.2 z
  obtain ⟨n, ψ, g, T, q, l⟩ := exists_tiling f (not_imp_comm.1 (scale_of_not · _) z) (fun t q => (h t q A _ (half_pos p)).and (R.plateau_cells q))
    (mul_pos pos (half_pos p))
  generalize t • cube f = E at *
  choose B b b0 k using fun j => (q j).1 U c o
  refine ⟨n, fun j => (ψ j).area / E.area * b j, fun j => 𝓕.translate (σ (g j)) (B j), fun j => mul_nonneg (div_nonneg (ψ j).area_nonneg pos.le) (b0 j),
    fun i Y y u => ?_⟩
  have w := (T.app (R.τ i)).abs_acts (e i) (fun j => (q j).2 i) y ((R.ρ i).mem A)
  replace k j := k j i _ (((R.v i).act ((R.τ i).aut (g j))⁻¹).on y u)
  have r j : exc Y (R.emb i (𝓕.translate (σ (g j)) (B j))) = exc ((R.v i).act ((R.τ i).aut (g j))⁻¹ Y) (R.emb i (B j)) := by
    rw [(R.ρ i).emb_translate, m]
    nth_rw 1 [← (R.v i).act.apply_inv_apply ((R.τ i).aut (g j)) y]
    exact ((R.v i).act _).exc_apply_apply ((R.v i).act.mem _ y) ((R.ρ i).mem _)
  have s := G.vol_pos (R.τ i).scale_pos
  simp only [Scaling.area_app, mul_assoc, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos s] at w
  replace w := (le_of_mul_le_mul_left w s).trans (mul_le_of_le_one_right (sub_nonneg.2 T.sum_le) ((excess_le_rk₂ ..).trans (by simp)))
  have u := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (s := .univ) fun j _ =>
    (abs_mul (ψ j).area _).trans_le (mul_le_mul (abs_of_nonneg (ψ j).area_nonneg).le (k j) (abs_nonneg _) (ψ j).area_nonneg))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at u
  simp only [r, div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div]
  rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm]
  exact ((abs_sub_le ..).trans (add_le_add w u)).trans (by nlinarith [T.sum_le])

theorem exists_near (A : Fn.Sub Unit) (τ) (p : 0 < ε) : ∃ Z, ∀ i, dist (R.emb i Z) ((R.v i).shade ((R.τ i).app (t • cube f)) τ (R.emb i A)) ≤ ε := by
  have a i := (R.ρ i).mem A
  have q : 0 < ε / 3 := by positivity
  obtain ⟨σ, d, l⟩ := ((eventually_all.2 fun i => (R.v i).eventually_dist_shade (e i) (a i) τ q).and self_mem_nhdsWithin).exists
  obtain ⟨U, c, o⟩ := exists_on A
  obtain ⟨n, b, B, b0, k⟩ := exists_sum m h e c o (half_pos (mul_pos (sub_pos.2 l) q))
  obtain ⟨Z, u, x⟩ := exists_max_mix b0 B U σ
  refine ⟨Z, fun i => (d i _ ?_).trans (by linarith)⟩
  have y := (R.v i).on_shade (e i) (a i) ((R.emb i).on o) σ
  unfold Variety.Var.shortfall
  linarith [x (R.emb i) _ y, (abs_le.1 (k i _ ((R.v i).field_shade (e i) (a i) σ) y)).1, (abs_le.1 (k i _ ((R.ρ i).mem Z) ((R.emb i).on u))).2]

theorem exists_shade (A : Fn.Sub Unit) (τ) : ∃ Y, ∀ i, R.emb i Y = (R.v i).shade ((R.τ i).app (t • cube f)) τ (R.emb i A) := by
  obtain ⟨j⟩ := R.nonempty
  obtain ⟨Y, -, y⟩ : (R.emb j).range ((R.v j).shade ((R.τ j).app (t • cube f)) τ (R.emb j A)) := ((R.emb j).range.closed Unit).closure_subset <|
    Metric.mem_closure_iff.2 fun ε p => have ⟨Z, d⟩ := exists_near m h e A τ (half_pos p)
      ⟨_, SitedFieldEmbedding.range_self _ Z, (dist_comm ..).trans_lt ((d j).trans_lt (half_lt_self p))⟩
  refine ⟨Y, fun i => eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨Z, d⟩ := exists_near m h e A τ (half_pos p)
  have k : dist Z Y ≤ ε / 2 := by simpa [← y] using d j
  grw [dist_triangle_left _ _ (R.emb i Z), d i]; simp; linarith

end SteinbergForms.Functions.Family
