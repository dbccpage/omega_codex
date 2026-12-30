import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Tensor
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.LengthLaw
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {a b e f : E} {a' : E'} {s s' r ε : ℝ} {n : ℕ} {ι : Type*}

theorem IsPow.rank_eq (p : IsPow a n b) : ‖b‖ = ‖a‖ ^ n := by
  induction p with
  | zero => simp
  | succ g _ h i => simp [h.rank_mul, i, pow_succ]

theorem IsPow.rks_zero_eq (p : IsPow a n b) (h : 0 ≤ v a) : rks 0 b = rks 0 a ^ n := by
  induction p with
  | zero => simp [rks_one]
  | succ g p k i => simp [rks_zero_mul k (p.v_nonneg h) (by simpa), i, pow_succ]

theorem IsPow.law_eq (p : IsPow a n b) : law b = (Measure.pi fun _ : Fin n => law a).map fun e => ∑ i, e i := by
  induction p with
  | zero =>
    rw [← Measure.map_id (μ := law (1 : E)), Measure.map_congr (f := id) (g := fun _ => 0) ((within_iff_law.1 within_one).mono (by simp))]
    simp
  | @succ n b g _ h i =>
    rw [h.comm.eq, law_mul h.symm, law_smul, i]
    have := ((MeasurePreserving.id (law a)).prod (Measurable.measurePreserving (f := fun e : Fin n → EReal => ∑ i, e i) (by fun_prop) _)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => law a) 0)
    rw [← this.map_eq, Measure.map_map (by fun_prop) this.measurable]
    simp [comp_def, Fin.sum_univ_succ, Fin.tail]

namespace Valued.LengthLaw
open ProbabilityTheory

def clamp (s s' : ℝ) (e : EReal) : ℝ := e.rec s (fun x => min (max x s) s') s'

@[fun_prop] theorem measurable_clamp : Measurable (clamp s s') := EReal.measurable_of_measurable_real (by simp only [clamp, EReal.rec_coe]; fun_prop)
theorem clamp_mem (l : s ≤ s') (e : EReal) : clamp s s' e ∈ Icc s s' := by induction e <;> simp [clamp, l]
theorem memLp_clamp (l : s ≤ s') (a : E) : MemLp (clamp s s') 2 (law a) := memLp_of_bounded (.of_forall (clamp_mem l)) (by fun_prop) 2

theorem integral_clamp (l : s ≤ s') (a : E) : ∫ e, clamp s s' e ∂law a = s' - area s s' a := by
  have : area s s' a = ∫ e, s' - clamp s s' e ∂law a := by
    rw [area, intervalIntegral.integral_of_le l, integral_eq_lintegral_of_nonneg_ae (.of_forall (rks_nonneg · a)) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun e => sub_nonneg.2 (clamp_mem l e).2) (by fun_prop)]
    simp only [← law_Iic, ← setLIntegral_congr Ico_ae_eq_Ioc]
    refine congrArg _ ((lintegral_measure (law a) (P := fun r e => e ≤ r) (measurableSet_le (by fun_prop) (by fun_prop)) measurableSet_Ico).trans
      (lintegral_congr fun e => ?_))
    induction e with
    | coe x =>
      rw [show {r : ℝ | (x : EReal) ≤ r} ∩ Ico s s' = Ico (max x s) s' by ext; simp [and_assoc]]
      simp [clamp, ← max_sub_sub_left]
    | _ => simp [clamp]
  simp [this, integral_sub (integrable_const _) ((memLp_clamp l a).integrable one_le_two)]

theorem sum_clamp (l : s ≤ s') (a : E) (n : ℕ) : letI μ := Measure.pi fun _ : Fin n => law a; letI S (e : Fin n → EReal) := ∑ i, clamp s s' (e i)
    MemLp S 2 μ ∧ ∫ e, S e ∂μ = n * (s' - area s s' a) ∧ variance S μ ≤ n * (s' - s) ^ 2 := by
  have m (i : Fin n) : MemLp (fun e : Fin n → EReal => clamp s s' (e i)) 2 (.pi fun _ => law a) :=
    (memLp_clamp l a).comp_measurePreserving (measurePreserving_eval (fun _ => law a) i)
  refine ⟨memLp_finsetSum _ fun i _ => m i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => (m i).integrable one_le_two]
    simp [integral_comp_eval (μ := fun _ : Fin n => law a) measurable_clamp.aestronglyMeasurable, integral_clamp l, mul_sub]
  · rw [← Finset.sum_fn, variance_sum_pi fun _ => memLp_clamp l a, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    gcongr
    nlinarith [variance_le_sq_of_bounded (μ := law a) (.of_forall (clamp_mem l)) (by fun_prop), sq_nonneg (s' - s)]

theorem chebyshev (p : IsPow a n b) (h : Within s s' a) (q : 0 < ε) {A : Set EReal} (m : MeasurableSet A)
    (k : ∀ x : ℝ, ↑x ∈ A → ε ≤ |x - n * mean a|) : law b A ≤ .ofReal (n * (s' - s) ^ 2 / ε ^ 2) := by
  obtain ⟨x, y, z⟩ := sum_clamp h.le_bound a n
  grw [← z, ← meas_ge_le_variance_div_sq x q, y, area, ← h.mean_eq, p.law_eq, Measure.map_apply (by fun_prop) m]
  refine measure_mono_ae ?_
  filter_upwards [ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => law a) i).ae (within_iff_law.1 h)] with e w u
  have c (e : EReal) (w : e ∈ Icc (s : EReal) s') : clamp s s' e = e := by induction e <;> simp_all [clamp]
  have d : ((∑ i, clamp s s' (e i) : ℝ) : EReal) = ∑ i, e i :=
    (map_sum (⟨⟨Real.toEReal, rfl⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).trans (Finset.sum_congr rfl fun i _ => c _ (w i))
  exact k _ (d ▸ u)

theorem sub_sum_le (S : Finset ι) (e : ι → EReal) (t : ℝ) :
    (t - ∑ i ∈ S, e i).toENNReal ≤ .ofReal (t - ∑ i ∈ S, clamp s s' (e i)) + ∑ i ∈ S, (s - e i).toENNReal := by
  have h (t : ℝ) (e f : EReal) : (t - (e + f)).toENNReal ≤ (s - e).toENNReal + ((t - clamp s s' e : ℝ) - f).toENNReal := by
    induction e <;> induction f <;> simp [← EReal.coe_sub, ← EReal.coe_add, clamp]
    rw [show ∀ x : ℝ, ENNReal.ofReal (s - x) = .ofReal (max (s - x) 0) by simp]
    exact le_trans (ENNReal.ofReal_le_ofReal (by grind)) ENNReal.ofReal_add_le
  induction S using Finset.cons_induction generalizing t with
  | empty => simp
  | cons i S _ k => simp only [Finset.sum_cons]; grw [h, k, sub_sub, add_left_comm]

theorem poleAt_isPow (p : IsPow a n b) (l : s ≤ s') : poleAt (n * (s' - area s s' a)) b ≤ .ofReal ((s' - s) * √n) + n * poleAt s a := by
  obtain ⟨x, y, z⟩ := sum_clamp l a n
  rw [poleAt_eq_lintegral, p.law_eq, lintegral_map (by fun_prop) (by fun_prop)]
  refine (lintegral_mono fun e => sub_sum_le (s := s) (s' := s') ..).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ (by fun_prop)]
  gcongr ?_ + ?_
  · rw [variance_eq_integral x.aemeasurable, y] at z
    have m := (x.sub (memLp_const (n * (s' - area s s' a)))).abs
    have k := variance_eq_sub m ▸ variance_nonneg _ _
    simp only [Pi.pow_apply, Pi.abs_apply, Pi.sub_apply, sq_abs] at k
    refine le_trans ?_ ((ofReal_integral_eq_lintegral_ofReal (m.integrable one_le_two) (.of_forall fun _ => abs_nonneg _)).ge.trans ?_)
    · exact lintegral_mono fun e => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_sub_comm ..).le)
    · refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.2 l) (by simp)))
      simp only [Pi.abs_apply, Pi.sub_apply, mul_pow, Real.sq_sqrt n.cast_nonneg]
      linarith
  · simp [fun i => (measurePreserving_eval (fun _ : Fin n => law a) i).lintegral_comp (f := fun e => (s - e).toENNReal) (by fun_prop),
      poleAt_eq_lintegral]

theorem isPow_inverse (p : IsPow a n b) : IsPow (Ring.inverse a) n (Ring.inverse b) := by
  induction p with
  | zero => simp
  | succ g _ h i =>
    rw [h.comm.eq, Ring.mul_inverse_rev' h.symm.comm, ← smul_inverse]
    exact i.succ g (by rw [smul_inverse]; apart)

theorem tendsto_sqrt_div (r : ℝ) : Tendsto (fun n : ℕ => r * √n / n) atTop (𝓝 0) := by
  simpa [mul_div_assoc, Real.sqrt_div_self] using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul r

end Valued.LengthLaw

theorem IsPow.le_lenTo (p : IsPow a n b) (h : 0 ≤ v a) (q : 0 ≤ r) (s : ℝ) : min (n * lenTo r a) s - r * √n ≤ lenTo s b := by
  have k := poleAt_isPow p q
  rw [poleAt_eq_zero.2 h, mul_zero, add_zero, ← lenTo_eq q, poleAt_eq_sub_lenTo (p.v_nonneg h), sub_zero,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  linarith [lenTo_le_add b (min_le_left (n * lenTo r a) s), lenTo_mono b (min_le_right (n * lenTo r a) s)]

theorem IsPow.rks_le (p : IsPow a n b) (h : Within s s' a) (q : 0 < ε) : rks (n * mean a - ε) b ≤ n * (s' - s) ^ 2 / ε ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← law_Iic]
  exact chebyshev p h q measurableSet_Iic fun x l => le_abs.2 (.inr (by linarith [EReal.coe_le_coe_iff.1 l]))

theorem IsPow.le_rks (p : IsPow a n b) (h : Within s s' a) (q : 0 < ε) : 1 - rks (n * mean a + ε) b ≤ n * (s' - s) ^ 2 / ε ^ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← law_Ioi]
  exact chebyshev p h q measurableSet_Ioi fun x l => le_abs.2 (.inl (by linarith [EReal.coe_lt_coe_iff.1 l]))

theorem IsPow.poleAt_le_sqrt (p : IsPow a n b) (q : 0 ≤ r) (l : s ≤ r - (poleAt r a).toReal) :
    poleAt (n * s) b ≤ .ofReal (2 * r * √n) + n * poleAt (-r) a := by
  rcases eq_or_ne n 0 with rfl | z
  · simp [IsPow.zero_iff.1 p, ← pole_eq_poleAt]
  by_cases h : poleAt (-r) a = ∞
  · simp [h, z]
  refine le_trans (poleAt_mono b ?_) ((poleAt_isPow p (neg_le_self q)).trans_eq (by ring_nf))
  gcongr
  linarith [toReal_poleAt (poleAt_ne_top.1 h) (neg_le_self q), (poleAt (-r) a).toReal_nonneg]

theorem IsPow.poleAt_mean_le (p : IsPow a n b) (h : HasMean a) (q : 0 ≤ r) :
    poleAt (n * mean a) b ≤ .ofReal (2 * r * √n) + n * (poleAt (-r) a + poleAt (-r) (Ring.inverse a)) := by
  grw [poleAt_le_add (n * (r - (poleAt r a).toReal)), p.poleAt_le_sqrt q le_rfl, mul_add, add_assoc, ← mul_sub, mean_eq_add h q, add_sub_cancel_left,
    rks_le_one, mul_one, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_toReal_le, ENNReal.ofReal_natCast]

section
variable {b : ℕ → E} (p : ∀ n, IsPow a n (b n))
include p

theorem tendsto_rks_isPow_zero (h : pole a ≠ ∞) (l : s < ell a) : Tendsto (fun n : ℕ => rks (n * s) (b n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x l => .of_forall fun _ => l.trans_le (rks_nonneg ..), fun ε q => ?_⟩
  obtain ⟨t, l, k⟩ := EReal.exists_between_coe_real l
  replace l : s < t := mod_cast l
  have d := half_pos (mul_pos (sub_pos.2 l) q)
  obtain ⟨r, x, y, z⟩ := ((eventually_ge_atTop 0).and (((tendsto_ell h).eventually_const_lt k).and
    (((tendsto_poleAt_atBot h).comp tendsto_neg_atTop_atBot).eventually_le_const (ENNReal.ofReal_pos.2 d)))).exists
  filter_upwards [(tendsto_sqrt_div (2 * r)).eventually_lt_const d, eventually_gt_atTop 0] with n w o
  have m := (le_add_self.trans (add_le_poleAt (mul_le_mul_of_nonneg_left l.le n.cast_nonneg) (b n))).trans
    ((p n).poleAt_le_sqrt x (EReal.coe_le_coe_iff.1 y.le))
  rw [comp_apply] at z
  grw [z, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at m
  rw [div_lt_iff₀ (by positivity)] at w
  exact lt_of_mul_lt_mul_left (by linarith) (mul_nonneg n.cast_nonneg (sub_pos.2 l).le)

theorem tendsto_rks_isPow_one (h : HasMean a) (l : mean a < s) : Tendsto (fun n : ℕ => rks (n * s) (b n)) atTop (𝓝 1) := by
  have := (tendsto_rks_isPow_zero (s := -s) (fun n => isPow_inverse (p n)) h.inverse.pole
    (by simpa [h.inverse.ell_eq, mean_inverse (isUnit_of_len h.len)])).const_sub 1
  rw [sub_zero] at this
  exact this.squeeze tendsto_const_nhds (fun n => sub_le_iff_le_add.2
    (le_rks_add_rks_inverse (Ring.mul_inverse_cancel _ ((p n).isUnit (isUnit_of_len h.len))) (by simp))) fun _ => rks_le_one ..

end

end QuaternionForms
