import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Hadamard
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Metric Finset GaussianFoundations.Zeros.Zeta
open GaussianFoundations.Zeros.LFun (IsEntireOfOrderOne)

variable {f g : ℂ → ℂ} {u : ℂ}

theorem finite_zeros (d : Differentiable ℂ f) (ne : f ≠ 0) (R : ℝ) : {u | ‖u‖ ≤ R ∧ f u = 0}.Finite := by
  by_contra i
  obtain ⟨u, -, a⟩ := Set.Infinite.exists_accPt_of_subset_isCompact i (isCompact_closedBall 0 R) fun u m => by simpa using m.1
  exact ne (AnalyticOnNhd.eq_of_frequently_eq (fun z _ => d.analyticAt z) analyticOnNhd_const ((accPt_iff_frequently_nhdsNE.1 a).mono fun _ m => m.2))

namespace Hadamard

theorem exists_factors (d : Differentiable ℂ f) (ne : f 0 ≠ 0) (s : Finset ℂ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ γ ∈ s, g γ ≠ 0) ∧ ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * g u := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨f, d, by simp⟩
  | cons z s m ih =>
    obtain ⟨g, dg, n, e⟩ := ih
    obtain ⟨k, G, dG, N, E⟩ := exists_factor dg (right_ne_zero_of_mul (e 0 ▸ ne)) z
    have : analyticOrderNatAt f z = k := ((d.analyticAt z).analyticOrderNatAt_eq_iff (order_ne_top d ne z)).2
      ⟨fun u => (∏ γ ∈ s, (u - γ) ^ analyticOrderNatAt f γ) * G u, Differentiable.analyticAt (by fun_prop) _,
        mul_ne_zero (prod_ne_zero_iff.2 fun γ h => pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_of_not_mem h m).symm)) N,
        .of_forall fun u => by rw [e, E, smul_eq_mul]; ring⟩
    exact ⟨G, dG, (forall_mem_cons _ _).2 ⟨N, fun γ h => right_ne_zero_of_mul (E γ ▸ n γ h)⟩, fun u => by rw [prod_cons, this, e, E]; ring⟩

theorem deriv_factors {s : Finset ℂ} {n : ℂ → ℕ} (d : Differentiable ℂ g) (e : ∀ u, f u = (∏ γ ∈ s, (u - γ) ^ n γ) * g u)
    (ne : g u ≠ 0) (out : ∀ γ ∈ s, u ≠ γ) : deriv (logDeriv f) u = deriv (logDeriv g) u - ∑ γ ∈ s, n γ / (u - γ) ^ 2 := by
  have := (HasDerivAt.fun_sum fun γ h => (((hasDerivAt_id' u).sub_const _).fun_inv (sub_ne_zero.2 (out γ h))).const_mul (n γ : ℂ)).fun_add
    (differentiableAt_logDeriv d ne).hasDerivAt
  refine (this.congr_of_eventuallyEq ?_).deriv.trans (by simp [div_eq_mul_inv, neg_add_eq_sub])
  filter_upwards [d.continuous.continuousAt.eventually_ne ne, s.eventually_all.2 fun γ h => eventually_ne_nhds (out γ h)] with v ne out
  have k (γ) (h : γ ∈ s) := pow_ne_zero (n γ) (sub_ne_zero.2 (out γ h))
  rw [funext e, logDeriv_fun_mul v (prod_ne_zero_iff.2 k) ne (by fun_prop) (d v), logDeriv_fun_prod (f := fun γ u : ℂ => (u - γ) ^ n γ) k (by fun_prop)]
  congr 2; ext γ
  rw [logDeriv_fun_pow (by fun_prop)]; simp [logDeriv_apply]

theorem disc (d : Differentiable ℂ f) (ne : f 0 ≠ 0) {R M : ℝ} (r : 0 < R) (p : 0 < M) {s : Finset ℂ} (mem : ∀ {γ}, γ ∈ s ↔ ‖γ‖ ≤ R ∧ f γ = 0)
    (le : ∀ v, ‖v‖ = 3 * R → ‖f v‖ ≤ Real.exp M * ‖f 0‖) :
    ∑ γ ∈ s, (analyticOrderNatAt f γ : ℝ) ≤ 2 * M ∧ ‖∑ γ ∈ s, analyticOrderNatAt f γ / (0 - γ) ^ 2 - -deriv (logDeriv f) 0‖ ≤ 128 * (M / R ^ 2) := by
  obtain ⟨g, k, n, e⟩ := exists_factors d ne s
  have zero := right_ne_zero_of_mul (e 0 ▸ ne)
  have bound {v} (l : ‖v‖ < 3 * R) : ‖g v‖ ≤ Real.exp M * ‖g 0‖ / 2 ^ ∑ γ ∈ s, analyticOrderNatAt f γ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 3 * R)) k.diffContOnCl (fun v m => ?_) (subset_closure (by simpa))
    replace m : ‖v‖ = 3 * R := by simpa using frontier_ball_subset_sphere m
    rw [le_div_iff₀' (by positivity), ← prod_pow_eq_pow_sum]
    refine le_of_mul_le_mul_left (le_trans ?_ ((le v m).trans_eq (by rw [e 0, norm_mul]; ring))) (norm_pos_iff.2 (left_ne_zero_of_mul (e 0 ▸ ne)))
    simp only [e v, norm_mul, norm_prod, norm_pow, ← mul_assoc, ← prod_mul_distrib, ← mul_pow]
    gcongr with γ k
    rw [zero_sub, norm_neg]; linarith [norm_sub_norm_le v γ, (mem.1 k).1]
  constructor
  · have := bound (v := 0) (by simpa)
    rw [le_div_iff₀' (by positivity), mul_le_mul_iff_left₀ (by simpa), ← Real.log_le_iff_le_exp (by positivity), Real.log_pow] at this
    rw [← Nat.cast_sum]; nlinarith [Real.log_two_gt_d9, (∑ γ ∈ s, analyticOrderNatAt f γ).cast_nonneg (α := ℝ)]
  rw [deriv_factors k e zero fun γ m k => ne (k ▸ (mem.1 m).2), neg_sub, sub_sub_cancel]
  refine norm_deriv_logDeriv_le (R := R) k (by positivity) (by simpa) (fun v m z => n v (mem.2 ⟨by simpa using m.out.le, by rw [e, z, mul_zero]⟩) z) fun v m => ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  exact (bound (by linarith)).trans (div_le_self (by positivity) (one_le_pow₀ one_le_two))

theorem at_zero (h : IsEntireOfOrderOne f) (ne : f 0 ≠ 0) : HasSum (fun γ => analyticOrderNatAt f γ / (0 - γ) ^ 2) (-deriv (logDeriv f) 0) := by
  obtain ⟨s, mem⟩ : ∃ s : ℕ → Finset ℂ, ∀ {k γ}, γ ∈ s k ↔ ‖γ‖ ≤ 4 ^ k ∧ f γ = 0 :=
    ⟨fun k => (finite_zeros h.1 (fun e => ne (congrFun e 0)) (4 ^ k)).toFinset, by simp⟩
  obtain ⟨M, p, le⟩ : ∃ M > 0, ∀ (k : ℕ) v, ‖v‖ = 3 * 4 ^ k → ‖f v‖ ≤ Real.exp (M * 8 ^ k) * ‖f 0‖ := by
    obtain ⟨C, b⟩ := h.2 2⁻¹ (by simp)
    obtain ⟨M, p, l⟩ := ((eventually_gt_atTop 0).and ((Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.2 ne)).eventually_ge_atTop C)).exists
    refine ⟨M + 8, by positivity, fun k v e => ?_⟩
    have : ‖v‖ ^ (1 + 2⁻¹ : ℝ) ≤ 8 ^ (k + 1) := by
      grw [e, show (3 : ℝ) ≤ 4 by norm_num, ← pow_succ', ← Real.rpow_pow_comm (by simp)]; norm_num
    grw [b, l, this, mul_right_comm, ← Real.exp_add, pow_succ', add_mul]
    gcongr; exact le_mul_of_one_le_right p.le (one_le_pow₀ (by simp))
  have key (k : ℕ) := disc h.1 ne (by positivity) (by positivity) (mem (k := k)) (le k)
  have all (t : Finset ℂ) : ∀ᶠ k in atTop, ∀ γ ∈ s k ∪ t, γ ∉ s k → analyticOrderNatAt f γ = 0 := by
    filter_upwards [t.eventually_all.2 fun γ _ => (tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by simp)).eventually_ge_atTop ‖γ‖] with k l γ m n
    exact by_contra fun z => n (mem.2 ⟨l γ ((mem_union.1 m).resolve_left n), apply_eq_zero_of_analyticOrderNatAt_ne_zero z⟩)
  have sum : Summable fun γ => analyticOrderNatAt f γ / (0 - γ) ^ 2 := by
    have anti : Antitone fun k => ∑ γ ∈ s k, ‖analyticOrderNatAt f γ / (0 - γ) ^ 2‖ + 32 * M / 2 ^ k := antitone_nat_of_succ_le fun k => by
      have : ∑ γ ∈ s (k + 1) \ s k, ‖analyticOrderNatAt f γ / (0 - γ) ^ 2‖ ≤ 2 * (M * 8 ^ (k + 1)) / (4 ^ k) ^ 2 := by
        grw [← (key (k + 1)).1, sum_div]
        refine (sum_le_sum fun γ m => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity)
        rw [Finset.mem_sdiff, mem, mem] at m
        rw [zero_sub, neg_sq, norm_div, norm_pow, Complex.norm_natCast]; gcongr; grind
      grw [← sum_sdiff (s₁ := s k) fun γ m => mem.2 ((mem.1 m).imp_left (·.trans (pow_le_pow_right₀ (by simp) k.le_succ))), this, pow_right_comm,
        show (4 : ℝ) ^ 2 = 8 * 2 by norm_num, mul_pow]
      apply le_of_eq; field_simp; ring
    refine .of_norm (summable_of_sum_le (c := ∑ γ ∈ s 0, ‖analyticOrderNatAt f γ / (0 - γ) ^ 2‖ + 32 * M / 2 ^ 0) (fun _ => norm_nonneg _) fun t => ?_)
    · obtain ⟨k, z⟩ := (all t).exists
      refine (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := s k)) fun _ _ _ => norm_nonneg _).trans ?_
      rw [← sum_subset subset_union_left fun γ a b => by simp [z γ a b]]
      exact (le_add_of_nonneg_right (by positivity)).trans (anti k.zero_le)
  convert sum.hasSum using 1
  refine tendsto_nhds_unique (l := atTop) (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k => (key k).2) ?_)) fun U m => ?_
  · simpa [mul_div_assoc, pow_right_comm (4 : ℝ) _ 2, ← div_pow] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 4 ^ 2 : ℝ)) (by norm_num) (by norm_num)).const_mul M).const_mul 128
  obtain ⟨t, l⟩ := eventually_atTop.1 (sum.hasSum m)
  refine (all t).mono fun k z => ?_
  dsimp only
  rw [sum_subset subset_union_left fun γ a b => by simp [z γ a b]]
  exact l _ subset_union_right

end Hadamard

theorem hadamard (h : IsEntireOfOrderOne f) (ne : f u ≠ 0) : HasSum (fun γ => analyticOrderNatAt f γ / (u - γ) ^ 2) (-deriv (logDeriv f) u) := by
  have k := Hadamard.at_zero (f := fun z => f (z + u)) (by simpa using Automorphic.Curve.orderOne_mul h Automorphic.Curve.orderOne_one (-u)) (by simpa)
  have order (z) : analyticOrderAt (fun z => f (z + u)) z = analyticOrderAt f (z + u) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := (· + u)) (by fun_prop) (by simp)
  rw [show (logDeriv fun z => f (z + u)) = fun z => logDeriv f (z + u) by ext; simp [logDeriv_apply, deriv_comp_add_const], deriv_comp_add_const] at k
  exact (Equiv.addRight u).hasSum_iff.1 (by simpa [analyticOrderNatAt, order, Function.comp_def] using k)

end SteinbergForms.Analysis
