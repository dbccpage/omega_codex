import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ProductOverZeros

noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set Metric LFun
variable {f g : ℂ → ℂ} {u : ℂ}

theorem order_ne_top (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := fun h =>
  ne (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => d.analyticAt z) analyticOnNhd_const (analyticOrderAt_eq_top.1 h)) 0)

theorem exists_factor (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (z : ℂ) :
    ∃ (k : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g z ≠ 0 ∧ ∀ u, f u = (u - z) ^ k * g u := by
  obtain ⟨g, a, n, e⟩ := (d.analyticAt z).analyticOrderAt_ne_top.1 (order_ne_top d ne z)
  generalize analyticOrderNatAt f z = k at e
  refine ⟨k, fun u => if u = z then g z else f u / (u - z) ^ k, fun u => ?_, by simpa, fun u => ?_⟩ <;> obtain rfl | h := eq_or_ne u z
  · refine a.differentiableAt.congr_of_eventuallyEq (e.mono fun v e => ?_)
    by_cases h : v = u <;> simp [h, e, sub_eq_zero]
  · exact ((d u).fun_div (d := fun u => (u - z) ^ k) (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))).congr_of_eventuallyEq
      ((eventually_ne_nhds h).mono fun v h => by simp [h])
  · simpa using e.eq_of_nhds
  · have := sub_ne_zero.2 h
    simp only [h, ite_false]; field_simp

theorem exists_factors (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (s : Finset ℝ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ γ ∈ s, g γ ≠ 0) ∧ ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * g u := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨f, d, by simp⟩
  | cons z s m ih =>
    obtain ⟨g, dg, n, e⟩ := ih
    obtain ⟨k, G, dG, N, E⟩ := exists_factor dg (right_ne_zero_of_mul (e 0 ▸ ne)) z
    have : analyticOrderNatAt f z = k := ((d.analyticAt z).analyticOrderNatAt_eq_iff (order_ne_top d ne z)).2
      ⟨fun u => (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * G u, Differentiable.analyticAt (by fun_prop) _,
        mul_ne_zero (Finset.prod_ne_zero_iff.2 fun γ h => pow_ne_zero _ (sub_ne_zero.2 (mod_cast (ne_of_mem_of_not_mem h m).symm))) N,
        .of_forall fun u => by rw [e, E, smul_eq_mul]; ring⟩
    exact ⟨G, dG, (Finset.forall_mem_cons _ _).2 ⟨N, fun γ h => right_ne_zero_of_mul (E γ ▸ n γ h)⟩,
      fun u => by rw [Finset.prod_cons, this, e, E]; ring⟩

theorem differentiableAt_logDeriv (d : Differentiable ℂ g) (ne : g u ≠ 0) : DifferentiableAt ℂ (logDeriv g) u := (d.deriv u).div (d u) ne

theorem deriv_logDeriv_factors {s : Finset ℝ} {n : ℝ → ℕ} (d : Differentiable ℂ g) (e : ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ n γ) * g u)
    (ne : g u ≠ 0) (out : ∀ γ ∈ s, u ≠ γ) : deriv (logDeriv f) u = deriv (logDeriv g) u - ∑ γ ∈ s, n γ / (u - γ) ^ 2 := by
  have := (HasDerivAt.fun_sum fun γ h => (((hasDerivAt_id' u).sub_const _).fun_inv (sub_ne_zero.2 (out γ h))).const_mul (n γ : ℂ)).fun_add
    (differentiableAt_logDeriv d ne).hasDerivAt
  refine (this.congr_of_eventuallyEq ?_).deriv.trans (by simp [div_eq_mul_inv, neg_add_eq_sub])
  filter_upwards [d.continuous.continuousAt.eventually_ne ne, s.eventually_all.2 fun γ h => eventually_ne_nhds (out γ h)] with v ne out
  have k (γ) (h : γ ∈ s) := pow_ne_zero (n γ) (sub_ne_zero.2 (out γ h))
  rw [funext e, logDeriv_fun_mul v (Finset.prod_ne_zero_iff.2 k) ne (by fun_prop) (d v),
    logDeriv_fun_prod (f := fun (γ : ℝ) (u : ℂ) => (u - γ) ^ n γ) k (by fun_prop)]
  congr 2; ext γ
  rw [logDeriv_fun_pow (by fun_prop)]; simp [logDeriv_apply]

theorem norm_deriv_logDeriv_le {R ε : ℝ} (d : Differentiable ℂ g) (p : 0 < ε) (near : 4 * ‖u‖ < R) (ne : ∀ v ∈ ball 0 R, g v ≠ 0)
    (le : ∀ v, ‖v‖ = 2 * R → ‖g v‖ ≤ Real.exp (ε * R ^ 2) * ‖g 0‖) : ‖deriv (logDeriv g) u‖ ≤ 128 * ε := by
  have r : 0 < R := by linarith [norm_nonneg u]
  have small {v} (h : v ∈ closedBall u (R / 4)) : dist v 0 ≤ R - R / 2 := by rw [dist_zero_right]; linarith [norm_le_of_mem_closedBall h]
  have D : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := fun v h => (differentiableAt_logDeriv d (ne v h)).differentiableWithinAt
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := R / 4) (by positivity)
    (D.diffContOnCl_ball fun v h => (small h).trans_lt (by linarith)) fun v h =>
    HeckeCharacters₂.norm_logDeriv_le (M := ε * R ^ 2) d (half_pos r) (by positivity) ne (fun v h => ?_) (small h.le)).trans_eq (by field_simp; ring)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 2 * R)) d.diffContOnCl
    (fun v h => le v (by simpa using frontier_ball_subset_sphere h)) (subset_closure (ball_subset_ball (by linarith) h))

structure Slow (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  ne : f 0 ≠ 0
  real (u : ℂ) : f u = 0 → ∃ γ : ℝ, γ = u
  growth : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ u, ‖u‖ = 2 * R → ‖f u‖ ≤ Real.exp (ε * R ^ 2) * ‖f 0‖

namespace Slow
variable (h : Slow f)
include h

theorem finite (T : ℝ) : {γ : ℝ | |γ| ≤ T ∧ f γ = 0}.Finite := by
  suffices {u | ‖u‖ ≤ T ∧ f u = 0}.Finite by simpa using this.preimage Complex.ofReal_injective.injOn
  by_contra i
  obtain ⟨u, -, a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact i (isCompact_closedBall 0 T) fun u m => by simpa using m.1
  exact h.ne (congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => h.entire.analyticAt z) analyticOnNhd_const
    ((accPt_iff_frequently_nhdsNE.1 a).mono fun _ m => m.2)) 0)

theorem tendsto (ne : f u ≠ 0) : Tendsto (fun R : ℕ => ∑ γ ∈ (h.finite R).toFinset, analyticOrderNatAt f γ / (u - γ) ^ 2) atTop
    (𝓝 (-deriv (logDeriv f) u)) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  filter_upwards [h.growth (ε / 129) (by positivity), tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * ‖u‖)] with R le near
  obtain ⟨g, d, n, e⟩ := exists_factors h.entire h.ne (h.finite R).toFinset
  have mem {γ} := (h.finite R).mem_toFinset (a := γ)
  rw [deriv_logDeriv_factors (u := u) d e (right_ne_zero_of_mul (e u ▸ ne)) fun γ m k => ne (k ▸ (mem.1 m).2), dist_eq_norm, neg_sub, sub_sub_cancel]
  refine (norm_deriv_logDeriv_le (ε := ε / 129) d (by positivity) near (fun v m z => ?_) fun v m => ?_).trans_lt (by linarith)
  · have : f v = 0 := by rw [e, z, mul_zero]
    obtain ⟨γ, rfl⟩ := h.real v this
    exact n γ (mem.2 ⟨by simpa using m.out.le, this⟩) z
  · refine le_of_mul_le_mul_left (le_trans ?_ ((le v m).trans_eq ?_)) (norm_pos_iff.2 (left_ne_zero_of_mul (e 0 ▸ h.ne)))
    · simp only [e v, norm_mul, norm_prod, norm_pow]
      gcongr with γ k
      have : ‖(γ : ℂ)‖ ≤ R := by simpa using (mem.1 k).1
      rw [zero_sub, norm_neg]; linarith [norm_sub_norm_le v γ]
    · rw [e 0, norm_mul]; ring

theorem eventually (t : Finset ℝ) : ∀ᶠ R : ℕ in atTop, ∀ γ ∈ (h.finite R).toFinset ∪ t, γ ∉ (h.finite R).toFinset →
    analyticOrderNatAt f γ = 0 := by
  filter_upwards [t.eventually_all.2 fun γ _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop |γ|] with R l γ m n
  by_contra z
  exact n ((h.finite R).mem_toFinset.2 ⟨l γ ((Finset.mem_union.1 m).resolve_left n), apply_eq_zero_of_analyticOrderNatAt_ne_zero z⟩)

theorem sparse : Sparse fun γ => analyticOrderNatAt f γ := by
  refine ⟨fun T => (h.finite T).subset fun γ m => ⟨m.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Nat.cast_ne_zero.1 m.2)⟩,
    summable_of_sum_le (fun _ => by positivity) fun t => ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (h.tendsto h.ne)) ?_⟩
  filter_upwards [h.eventually t] with R k
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := (h.finite R).toFinset)) fun _ _ _ => by positivity).trans ?_
  rw [← Finset.sum_subset Finset.subset_union_left fun γ a b => by simp [k γ a b], Function.comp, Complex.re_sum]
  gcongr with γ m
  have : γ ≠ 0 := by rintro rfl; simp [h.ne] at m
  rw [zero_sub, neg_sq, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.norm_natCast, Complex.natCast_re]
  gcongr; simp

theorem tsum_eq (ne : f u ≠ 0) : ∑' γ : ℝ, analyticOrderNatAt f γ / (u - γ) ^ 2 = -deriv (logDeriv f) u := by
  refine tendsto_nhds_unique (fun U m => ?_) (h.tendsto ne)
  obtain ⟨t, l⟩ := eventually_atTop.1 ((h.sparse.summable_mul small_sq u).hasSum m)
  refine (h.eventually t).mono fun R k => ?_
  dsimp only
  rw [Finset.sum_subset Finset.subset_union_left fun γ a b => by simp [k γ a b]]
  exact l _ Finset.subset_union_right

end Slow
end GaussianFoundations.Zeros.Zeta
