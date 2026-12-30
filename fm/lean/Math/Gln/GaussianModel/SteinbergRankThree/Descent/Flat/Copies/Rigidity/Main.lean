import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Ultrapower.ConstantExtension
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Growth.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Rigidity.RuzsaInequalitySets
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

namespace SteinbergRankThree.Descent.Base.Over

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology

variable {G : HaarGroup} {A : Base G} {B : A.Over}

variable (B) in
def Rigid (X : Sys B.Ω) (δ ε : ℝ) : Prop := ∀ (E : A.Over) (r : B.Hom E) (X' : Sys E.Ω), E.V.Finite X' →
  (∀ Λ ≥ 0, X.hull B.v.const Λ ≤ X'.hull E.v.const Λ + δ * Λ) →
    (∀ M : Sys B.Ω, M.Over B.v.const B.v.field → ∀ Λ ≥ 0, (X' * r.sys M).hull E.v.const Λ ≤ (X * M).hull B.v.const Λ) →
      B.H ⬝ B.V.cls X ≤ E.H ⬝ E.V.cls X' + ε

variable (B) in
theorem eventually_degree_le {X : Sys B.Ω} (x : B.V.Finite X) {w ε : ℝ} (z : 0 < w) (e : 0 < ε) :
    ∀ᶠ p in B.V.pads w, B.H ⬝ B.V.cls (p.1 * X) ≤ w + ε + B.H ⬝ B.V.cls X := by
  obtain ⟨C, c⟩ := B.V.pad_width
  filter_upwards [c w z, (((show Continuous fun a : B.SurfaceClass => B.H ⬝ a by fun_prop).tendsto _).comp (B.v.tower.tendsto_pads z)).eventually_le_const
    (u := w + ε) (by simpa)] with p a b
  rwa [Variety.cls_mul (.of_width a.1) x, dot_add, add_le_add_iff_right]

open Ruzsa Ruzsa.Mean in
theorem eventually_rigid {X : Sys B.Ω} (x : B.V.Finite X) {ε : ℝ} (e : 0 < ε) : ∃ w > 0, ∃ δ > 0, ∀ᶠ p in B.V.pads w, B.Rigid (p.1 * X) δ (9 * ε) := by
  set d := max 0 (B.H ⬝ B.V.cls X - ε) with hd
  obtain ⟨s, s1, s2⟩ : ∃ s > 1, d - ε ≤ d / s ^ 2 :=
    ((show ContinuousAt (fun s : ℝ => d / s ^ 2) 1 by fun_prop (disch := simp)).tendsto.eventually_const_le (by simpa)).exists_gt
  have k : 1 < s ^ 3 := one_lt_pow₀ s1 three_ne_zero
  obtain ⟨w, many, w0, w1⟩ := ((B.v.tower.frequently_lt_hull x (sub_lt_self _ e) k).and_eventually ((eventually_gt_atTop 0).and
    ((tendsto_id.const_mul_atTop (sub_pos.2 k)).eventually_ge_atTop (2 * d)))).exists
  obtain ⟨n, tail⟩ : ∃ n : ℕ, w / 2 * (s ^ 3 * w ^ 2 / ((n + 1) * ε) ^ 2) ≤ ε := (((((tendsto_pow_atTop two_ne_zero).comp
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const e)).const_div_atTop _).const_mul _).eventually_le_const (by simpa)).exists
  obtain ⟨γ, g0, g1⟩ := exists_pos_mul_lt e (w / 2 + radius 0 ε 1 n)
  obtain ⟨M, o, m, m0, hi, lo⟩ := exists_wide (V := B.V) (B.v.isAdditive B.v.tower.small) x w0 e g0
  refine ⟨w, w0, γ / 2, half_pos g0, ?_⟩
  filter_upwards [B.V.pad_over w0, B.V.full (δ := γ / 2 * w ^ 2) w0 (by positivity), many, hi, B.eventually_degree_le x w0 e]
    with p ⟨_, p0⟩ full many hi deg E r Y y ge le
  have := B.V.pads_neBot e
  have late := (eventually_radius_le E.v.tower.isSharp E.v.tower.nef_H E.v.tower.H_dot_H y e e n).and (E.eventually_degree_le y e e)
  obtain ⟨q, ⟨oq, q0⟩, lo, rad, deg'⟩ := ((B.V.pad_over e).and (lo.and (Tendsto.eventually (Ultra.map_pads r ε).le late))).exists
  have ov {Z : Sys B.Ω} (z : Z.Over B.v.const B.v.field) : (r.sys Z).Over E.v.const ⊤ :=
    z.map r.fn.emb B.v.const_le (fun _ => r.fn.const) fun _ _ => trivial
  have b := bounds (S := r.sys q.1) (k := E.v.const) E.v.rich y.over.top (ov o) (ov oq) p0 q0 m0 g0.le (by positivity) (le_of_eq (by field))
    ((le M o (p.2 * (m * (1 + γ) / γ)) (by positivity)).trans hi) (lo.trans ((Ultra.hull_sys r (oq.mul o) (by positivity)).ge.trans_eq
      (congrArg (Sys.hull · _ _) (Sys.map_mul _ B.v.const_le oq o))))
  replace full : p.2 * (w ^ 2 - γ / 2 * w ^ 2) ≤ (p.1 * X).hull B.v.const (p.2 * w ^ 2) :=
    full.trans (Sys.hull_le_mul B.v.rich ‹p.1.Over _ _›.source x.over (by positivity))
  have move {c Λ : ℝ} (l : 0 ≤ Λ) (h : p.2 * (c - γ / 2 * Λ) ≤ (p.1 * X).hull B.v.const (p.2 * Λ)) : c ≤ Y.hull E.v.const (p.2 * Λ) / p.2 + γ * Λ := by
    linear_combination (norm := (apply le_of_eq; field)) (h + ge _ (mul_nonneg p0.le l)) / p.2
  have up : w ^ 2 ≤ s ^ 3 * w ^ 2 := le_mul_of_one_le_left (sq_nonneg _) k.le
  have main := b.le_radius (d := d) (isHull_sys y.over.source p0) g0.le e w0 s1 (le_max_left ..) w1 (move (sq_nonneg _) full) (move (by positivity) (by
    obtain h | h := max_choice 0 (B.H ⬝ B.V.cls X - ε) <;> rw [hd, h]
    · exact le_trans (by rw [mul_zero, add_zero]; gcongr p.2 * (_ - _ * ?_)) (full.trans (Sys.hull_mono (by positivity) (by gcongr)))
    · exact le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) p0.le) many.le)) n
  grw [Mean.radius_le e g0.le] at main
  rw [E.v.tower.variety_const] at rad
  have : B.H ⬝ B.V.cls X - ε ≤ d := le_max_right ..
  linear_combination main + deg + deg' + rad + this + s2 + tail + g1.le

theorem exists_rigid {X : Sys B.Ω} (x : B.V.Finite X) {ε : ℝ} (e : 0 < ε) :
    ∃ T α, B.v.tower.Fits T α ∧ ‖B.V.cls (B.v.pad T α) - T.width • B.H‖ ≤ ε ∧ ∃ δ > 0, B.Rigid (B.v.pad T α * X) δ ε := by
  obtain ⟨w, z, δ, d, h⟩ := eventually_rigid x (ε := ε / 9) (by positivity)
  rw [mul_div_cancel₀ _ (by simp)] at h
  obtain ⟨T, m, rfl⟩ := B.v.exists_frame z
  obtain ⟨α, f, c, h⟩ := ((B.v.tower.thin_fits m).and (((B.v.tower.tendsto_pad m).eventually (Metric.closedBall_mem_nhds _ e)).and
    (B.v.tower.eventually_pads.1 h T m rfl))).exists
  exact ⟨T, α, f, mem_closedBall_iff_norm.1 c, δ, d, h⟩

end SteinbergRankThree.Descent.Base.Over
