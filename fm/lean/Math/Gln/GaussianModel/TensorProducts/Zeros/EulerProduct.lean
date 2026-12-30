import Gln.GaussianModel.TensorProducts.Zeros.LaplaceTransform

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Topology Complex Set Statement Metric
open GaussianFoundations.HeckeCharacters₂ (primed isOpen_re)

theorem exists_primitive {H : ℂ → ℂ} (d : DifferentiableOn ℂ H {s | 1 / 2 < s.re}) : ∃ G : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re → HasDerivAt G (H s) s := by
  let B (r : ℝ) := ball (r + 1 / 2 : ℂ) r
  choose g one der using fun r => (d.mono (s := B r) fun s m => by
    have := (abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 m))).1
    simp at this ⊢; linarith).isExactOn_ball.with_val_at 1 0
  have mem (s : ℂ) (l : 1 / 2 < s.re) : ∀ᶠ r in atTop, s ∈ B r := by
    filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_mul_const (sub_pos.2 l)).eventually_gt_atTop (((s.re - 1 / 2) ^ 2 + s.im ^ 2) / 2)] with r pos big
    refine mem_ball_iff_norm.2 (lt_of_pow_lt_pow_left₀ 2 pos ?_)
    simp [Complex.sq_norm, normSq_apply] at big ⊢; linarith
  choose! r x y using fun s l => ((mem s l).and (mem 1 one_half_lt_one)).exists
  refine ⟨fun s => g (r s) s, fun s l => (der (r s) s (x s l)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_re _).mem_nhds l, isOpen_ball.mem_nhds (x s l)] with z k m
  exact IsOpen.eqOn_of_deriv_eq (s := B (r z) ∩ B (r s)) (isOpen_ball.inter isOpen_ball) ((convex_ball ..).inter (convex_ball ..)).isPreconnected
    (fun w m => (der _ w m.1).differentiableAt.differentiableWithinAt) (fun w m => (der _ w m.2).differentiableAt.differentiableWithinAt)
    (fun w m => (der _ w m.1).deriv.trans (der _ w m.2).deriv.symm) ⟨y z k, y s l⟩ (by simp [one]) ⟨x z k, m⟩

variable {J : Type} [Fintype J] {S : Set Primes} {β : Primes → J → ℂ} {s : ℂ}

theorem mem_slit (l : 1 < s.re) (t : ℝ) : s - (1 + t * I) ∈ slitPlane := .inl (by simpa)

theorem exists_logarithm {a : Primes → ℂ} {A} (l : ∀ p, ‖a p‖ ≤ A) (h : a ∘ place ∈ continues) : ∃ (G : ℂ → ℂ) (T : Finset ℝ) (c : ℝ → ℂ),
    DifferentiableOn ℂ G {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 < s.re → HasSum (fun p => a p / (p.val : ℂ) ^ s) (G s - ∑ t ∈ T, log (s - (1 + t * I)) * c t) := by
  obtain ⟨H, d, F, f, e⟩ := h
  obtain ⟨G, der⟩ := exists_primitive d
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 f
  let b (m : ℕ) := if m.Prime then a (place m) else 0
  have conv {s : ℂ} (k : 1 < s.re) : LSeries.abscissaOfAbsConv b < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_le_const ⟨A, fun m _ => .trans (by unfold b; split_ifs <;> simp) (l (place m))⟩).trans_lt (mod_cast k)
  have (s : ℂ) (k : 1 < s.re) : HasDerivAt (fun s => LSeries b s + G s + ∑ t ∈ c.support, log (s - (1 + t * I)) * c t) 0 s := by
    refine (((LSeries_hasDerivAt (conv k)).add (der s (by linarith))).add (.fun_sum fun t _ => (((hasDerivAt_id s).sub_const _).clog (mem_slit k t)).mul_const (c t))).congr_deriv ?_
    rw [show LSeries.logMul b = primed (a ∘ place) by ext; simp [b, primed], (e s k).LSeries_eq]
    simp [Finsupp.sum, mul_comm]
  obtain ⟨K, const⟩ := (isOpen_re 1).exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt _).isPreconnected
    (fun s k => (this s k).differentiableAt.differentiableWithinAt) fun s k => (this s k).deriv
  refine ⟨(K - G ·), c.support, c, fun s k => ((der s k).const_sub K).differentiableAt.differentiableWithinAt, fun s k => ?_⟩
  convert (val_injective.hasSum_iff fun m o => ?_).2 (LSeriesSummable_of_abscissaOfAbsConv_lt_re (conv k)).LSeriesHasSum using 1
  · ext p; simp [LSeries.term_of_ne_zero (prime_val p).ne_zero, b, prime_val]
  · linear_combination -const s k
  simp [LSeries.term, b, show ¬m.Prime from fun p => o ⟨_, val_place p⟩]

theorem exists_rest {x : Primes → ℂ} (l : ∀ p, ‖x p‖ ≤ 1) : ∃ R : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re →
    DifferentiableAt ℂ R s ∧ HasSum (fun p => log (1 - x p / (p.val : ℂ) ^ s)⁻¹ - x p / (p.val : ℂ) ^ s) (R s) ∧ ∀ p, 1 - x p / (p.val : ℂ) ^ s ≠ 0 := by
  refine ⟨fun s => ∑' p, (log (1 - x p / (p.val : ℂ) ^ s)⁻¹ - x p / (p.val : ℂ) ^ s), fun s h => ?_⟩
  obtain ⟨σ, half, h⟩ := exists_between h
  have r : ((2 : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  have a (p) {s : ℂ} (h : σ < s.re) : ‖x p / (p.val : ℂ) ^ s‖ ≤ ((p.val : ℝ) ^ σ)⁻¹ := by
    have := (prime_val p).pos
    grw [norm_div, norm_natCast_cpow_of_pos this, l, one_div]; gcongr; exact mod_cast this
  have b (p) {s : ℂ} (h : σ < s.re) : ‖x p / (p.val : ℂ) ^ s‖ ≤ (2 ^ σ)⁻¹ :=
    (a p h).trans (inv_anti₀ (by positivity) (Real.rpow_le_rpow two_pos.le (mod_cast (prime_val p).two_le) (by linarith)))
  have slit (p) {s : ℂ} (h : σ < s.re) : 1 - x p / (p.val : ℂ) ^ s ∈ slitPlane := mem_slitPlane_of_norm_lt_one ((norm_neg _).trans_lt ((b p h).trans_lt r))
  have sum := (((Real.summable_nat_rpow_inv.2 (by linarith : 1 < σ * 2)).comp_injective val_injective).mul_right (1 - (2 ^ σ)⁻¹)⁻¹).div_const 2
  have le (p) (s : ℂ) (h : σ < s.re) : ‖log (1 - x p / (p.val : ℂ) ^ s)⁻¹ - x p / (p.val : ℂ) ^ s‖ ≤ ((p.val : ℝ) ^ (σ * 2))⁻¹ * (1 - (2 ^ σ)⁻¹)⁻¹ / 2 := by
    have := sub_pos.2 ((b p h).trans_lt r)
    have := sub_pos.2 r
    rw [Real.rpow_mul (by simp), Real.rpow_two, ← inv_pow]
    grw [norm_log_one_sub_inv_sub_self_le ((b p h).trans_lt r)]; gcongr; exacts [a p h, b p h]
  refine ⟨(differentiableOn_tsum_of_summable_norm sum (fun p s h => DifferentiableAt.differentiableWithinAt ?_) (isOpen_re σ) le).differentiableAt ((isOpen_re σ).mem_nhds h),
    (sum.of_norm_bounded (le · s h)).hasSum, fun p => slitPlane_ne_zero (slit p h)⟩
  have ne : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prime_val p).ne_zero
  have d := (differentiableAt_const (x p)).fun_div ((differentiableAt_id (x := s)).const_cpow (.inl ne)) (cpow_ne_zero_iff.2 (.inl ne))
  have z := slitPlane_ne_zero (slit p h)
  refine (((d.const_sub 1).fun_inv z).clog ?_).sub d
  simpa only [mem_slitPlane_iff, inv_re, inv_im, div_pos_iff_of_pos_right (normSq_pos.2 z), id, div_ne_zero_iff, neg_ne_zero, and_iff_left (normSq_pos.2 z).ne'] using slit p h

theorem isRiemann_of_continues (f : S.Finite) (l : ∀ p ∉ S, ∀ j, ‖β p j‖ ≤ 1) (h : (fun p => ∑ j, β (place p) j) ∈ continues) : IsRiemann S β := by
  classical
  let x (j p) := if p ∈ S then 0 else β p j
  have le (j p) : ‖x j p‖ ≤ 1 := by unfold x; split_ifs <;> simp [*]
  obtain ⟨G, T, c, d, e⟩ := exists_logarithm (a := fun p => ∑ j, x j p) (fun p => norm_sum_le_of_le _ fun j _ => le j p) <|
    continues_congr (a := fun p => ∑ j, β p j) h (f.eventually_cofinite_notMem.mono fun p o => by simp [x, o])
  choose R der sum ne using fun j => exists_rest (le j)
  refine ⟨fun s => exp (∑ j, R j s + G s), T, c, fun s k => ⟨((DifferentiableAt.fun_sum fun j _ => der j s k).add (d.differentiableAt ((isOpen_re _).mem_nhds k))).cexp,
    exp_ne_zero _⟩, fun s k => ?_⟩
  have half := one_half_lt_one.trans k
  have := ((hasSum_sum (s := .univ) fun j _ => sum j s half).add (e s k)).cexp
  simp only [Function.comp_def, Finset.sum_div, Finset.sum_sub_distrib, sub_add_cancel] at this
  simp only [← add_sub_assoc, exp_sub, exp_sum, ← cpow_def_of_ne_zero (slitPlane_ne_zero (mem_slit k _)), exp_log (inv_ne_zero (ne _ s half _))] at this
  exact ((hasProd_subtype_iff_of_mulSupport_subset (s := {p | p ∉ S}) (Function.mulSupport_subset_iff'.2 fun p m => by simp [x, not_not.1 m])).2 this).congr_fun
    fun p => by simp [x, p.2.out]

theorem _root_.GaussianTensorProducts.Statement.IsRiemann.hasNoZeros (h : IsRiemann S β) : HasNoZeros S β := fun U L conn right half m e s mem lt => by
  obtain ⟨F, T, c, d, e'⟩ := h
  have an := DifferentiableOn.analyticOnNhd (fun s k => (d s k).1.differentiableWithinAt) (isOpen_re (1 / 2))
  let E (s) := F s * exp (-∑ t ∈ T, log (s - (1 + t * I)) * c t)
  have eq (s : ℂ) (k : 1 < s.re) : L s = E s := ((e s k).unique (e' s k)).trans (by simp [E, exp_neg, exp_sum, cpow_def_of_ne_zero (slitPlane_ne_zero (mem_slit k _)), div_eq_mul_inv])
  let W (s) := deriv F s / F s - ∑ t ∈ T, 1 / (s - (1 + t * I)) * c t
  have ode (s : ℂ) (k : 1 < s.re) : deriv L s = W s * L s := by
    obtain ⟨x, y⟩ := d s (by linarith)
    rw [EventuallyEq.deriv_eq (eventually_of_mem ((isOpen_re 1).mem_nhds k) eq), eq s k]
    refine (x.hasDerivAt.mul (HasDerivAt.fun_sum (u := T) fun t _ => (((hasDerivAt_id s).sub_const _).clog (mem_slit k t)).mul_const (c t)).neg.cexp).deriv.trans ?_
    simp only [W, E, Pi.neg_apply, id, sub_mul (_ / F s), ← mul_assoc, div_mul_cancel₀ _ y]; ring
  have near : ∀ᶠ z : ℂ in 𝓝[≠] 2, 1 < z.re := nhdsWithin_le_nhds ((isOpen_re 1).mem_nhds (by simp))
  have two : (2 : ℂ) ∈ U := right (by simp)
  have same := meromorphicOrderAt_eq_top_iff.1 <| MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (f := deriv L - W * L)
    (m.deriv.sub (.mul (fun z k => have := (an z (half k)).meromorphicAt; by fun_prop) m)) conn.2 two mem
    (meromorphicOrderAt_eq_top_iff.2 (near.mono fun z k => sub_eq_zero.2 (ode z k)))
  obtain ⟨n, ord⟩ := WithTop.ne_top_iff_exists.1 <| m.meromorphicOrderAt_ne_top_of_isPreconnected conn.2 two mem <|
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (m 2 two)).2 (near.mono fun z k => eq z k ▸ mul_ne_zero (d z (by linarith)).2 (exp_ne_zero _))
  have w : AnalyticAt ℂ W s := ((an s (half mem)).deriv.div (an s (half mem)) (d s (half mem)).2).sub <| T.analyticAt_fun_sum fun t _ =>
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (ne_of_apply_ne re (by simpa [sub_eq_zero] using lt.ne))).mul analyticAt_const
  by_contra z
  have := (meromorphicOrderAt_deriv_eq_sub_one (n := n) (Int.cast_ne_zero.2 fun e => z (by simp [← ord, e])) ord.symm).symm.trans
    ((meromorphicOrderAt_congr (same.mono fun _ => sub_eq_zero.1)).trans (meromorphicOrderAt_mul w.meromorphicAt (m s mem)))
  have := WithTop.coe_le_coe.1 (ord.trans_le ((le_add_of_nonneg_left w.meromorphicOrderAt_nonneg).trans this.ge))
  omega

end GaussianTensorProducts.Zeros
