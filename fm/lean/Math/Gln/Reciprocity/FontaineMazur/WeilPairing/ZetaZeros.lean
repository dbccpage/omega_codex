import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Hadamard

open Complex Filter MeasureTheory Set Topology Asymptotics
open scoped ENNReal

namespace FontaineMazurTheory.Weil

namespace Zeta

variable {f g : ℂ → ℂ}

def ordinates (f : ℂ → ℂ) : Set ℝ := {t | f (1 / 2 + t * I) = 0}

theorem injective_line : Function.Injective fun t : ℝ => 1 / 2 + t * I :=
  fun s t h => by simpa using h

theorem criticalZeros_eq (f : ℂ → ℂ) : criticalZeros f = .sum fun t : ordinates f =>
    (analyticOrderNatAt f (1 / 2 + t.1 * I) : ℝ≥0∞) • .dirac t.1 := by
  ext s hs
  rw [criticalZeros, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  refine (tsum_subtype_eq_of_support_subset fun t ht => ?_).symm
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero fun h => ht (by simp only [h]; simp)

theorem mul_sub_one_ne_zero {s : ℂ} (hs : s.re ∈ Ioo 0 1) : s * (s - 1) ≠ 0 :=
  mul_ne_zero (ne_zero_of_re_pos hs.1) (sub_ne_zero.2 (ne_of_apply_ne re hs.2.ne))

theorem criticalZeros_congr {u : ℂ → ℂ} (hg : Differentiable ℂ g) (hu : Differentiable ℂ u)
    (h : ∀ s : ℂ, s.re ∈ Ioo 0 1 → u s ≠ 0 ∧ f s = g s * (u s / (s * (s - 1)))) :
    criticalZeros f = criticalZeros g := by
  suffices ∀ s : ℂ, s.re ∈ Ioo 0 1 → analyticOrderAt f s = analyticOrderAt g s by
    unfold criticalZeros analyticOrderNatAt
    congr with t : 1
    rw [this _ (by norm_num)]
  intro s hs
  have unit : AnalyticAt ℂ (fun s => u s / (s * (s - 1))) s :=
    (hu.analyticAt s).div (by fun_prop) (mul_sub_one_ne_zero hs)
  have near : f =ᶠ[𝓝 s] g * fun s => u s / (s * (s - 1)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds hs] with z hz using (h z hz).2
  rw [analyticOrderAt_congr near, analyticOrderAt_mul (hg.analyticAt s) unit,
    unit.analyticOrderAt_eq_zero.2 (div_ne_zero (h s hs).1 (mul_sub_one_ne_zero hs)), add_zero]

namespace IsOrderOne

theorem countable_ordinates (hf : IsOrderOne f) : (ordinates f).Countable := hf.countable_zeros.preimage injective_line

theorem isClosed_ordinates (hf : IsOrderOne f) : IsClosed (ordinates f) :=
  isClosed_eq (hf.differentiable.continuous.comp (by fun_prop)) continuous_const

theorem sFinite (hf : IsOrderOne f) : SFinite (criticalZeros f) := by
  have := hf.countable_ordinates.to_subtype
  rw [criticalZeros_eq]
  infer_instance

theorem ae_mem_ordinates (hf : IsOrderOne f) : ∀ᵐ t ∂criticalZeros f, t ∈ ordinates f := by
  have := hf.countable_ordinates.to_subtype
  rw [criticalZeros_eq, Measure.ae_sum_iff]
  exact fun t => Measure.ae_smul_measure (by simp) _

theorem integrable (hf : IsOrderOne f) {a : ℝ} (ha : 1 < a) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-a)) (criticalZeros f) := by
  have := hf.countable_ordinates.to_subtype
  rw [criticalZeros_eq]
  refine integrable_sum_dirac (by simp) ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun t => ?_)
    ((((hf.summable ha).comp_injective injective_line).comp_injective Subtype.val_injective).div_const (2 ^ (-a)))
  simp only [Function.comp, ENNReal.toReal_natCast, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.norm_of_nonneg (by positivity), ← Real.div_rpow (by positivity) zero_le_two]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have : ‖1 / 2 + t.1 * I‖ ≤ 1 / 2 + |t.1| := (norm_add_le _ _).trans (by simp)
  linarith [abs_nonneg t.1]

end IsOrderOne

theorem exists_norm_mellin_le {f : ℝ → ℂ} {p : ℝ} (hp : 0 < p) (hf : LocallyIntegrableOn f (Ioi 0))
    (top : f =O[atTop] fun t => Real.exp (-p * t)) (bot : ∀ r : ℝ, f =O[𝓝[>] 0] (· ^ r)) :
    ∃ C ≥ 0, ∀ R ≥ 1, ∀ s : ℂ, s.re ∈ Icc 0 R → ‖mellin f s‖ ≤ Real.exp (R * (C + Real.log R)) := by
  have continuous : Continuous fun t => Real.exp (p / 2 * t) := by fun_prop
  have converges : MellinConvergent (fun t => Real.exp (p / 2 * t) • f t) 0 := by
    refine mellinConvergent_of_isBigO_rpow_exp (b := -1) (half_pos hp)
      (hf.continuousOn_smul isOpen_Ioi.isLocallyClosed continuous.continuousOn) ?_ ?_ (by simp)
    · refine ((isBigO_refl (fun t => Real.exp (p / 2 * t)) _).smul top).congr_right fun t => ?_
      rw [smul_eq_mul, ← Real.exp_add]
      ring_nf
    · exact ((continuous.continuousWithinAt.tendsto.isBigO_one ℝ).smul (bot _)).congr_right fun t => one_smul _ _
  obtain ⟨M, hM⟩ : ∃ M, ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (0 - 1 : ℂ) • Real.exp (p / 2 * t) • f t‖ = M := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ by positivity
  refine ⟨|Real.log (p / 2)| + M, by positivity, fun R hR s hs => ?_⟩
  have R0 : 0 < R := by linarith
  refine (norm_integral_le_of_norm_le
    ((Integrable.norm converges).const_mul (Real.exp (R * (|Real.log (p / 2)| + Real.log R)))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_def_of_pos ht, Real.norm_eq_abs, Real.abs_exp,
      ← mul_assoc, ← Real.exp_add, sub_re, one_re, zero_re]
    gcongr
    obtain low | high := le_total (Real.log t) 0
    · have : 0 ≤ R * (|Real.log (p / 2)| + Real.log R) + p / 2 * t := by positivity [Real.log_nonneg hR]
      nlinarith [hs.1]
    · have := Real.log_le_self (x := p / 2 * t / R) (by positivity)
      rw [Real.log_div (by positivity) R0.ne', Real.log_mul (by positivity) ht.ne', le_div_iff₀ R0] at this
      nlinarith [hs.2, neg_abs_le (Real.log (p / 2))]
  · rw [integral_const_mul, hM, add_right_comm, mul_add _ _ M, Real.exp_add]
    gcongr
    nlinarith [Real.add_one_le_exp (R * M)]

noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem isOrderOne_xi : IsOrderOne xi := by
  have := differentiable_completedZeta₀
  refine ⟨by unfold xi; fun_prop, by simp [xi], fun a ha => ?_⟩
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  obtain ⟨p, hp, top⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
  obtain ⟨C, C0, hC⟩ := exists_norm_mellin_le hp P.hf_modif_int ((isBigO_ofReal_left.2 top).congr' (by
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [WeakFEPair.f_modif, ht, ht.not_gt, P, HurwitzZeta.hurwitzEvenFEPair]) .rfl)
    P.isStrongFEPair_toStrongFEPair.hf_zero
  refine ⟨3 + C + 1 / (a - 1), fun R hR z hz => ?_⟩
  have R0 : 0 < R := by linarith
  have half (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 2 * R) :
      ‖completedRiemannZeta₀ s‖ ≤ Real.exp (R * (C + Real.log R)) := by
    refine le_trans ?_ (hC R hR (s / 2) (by rw [div_ofNat_re]; constructor <;> linarith))
    change ‖mellin P.f_modif (s / 2) / 2‖ ≤ _
    simp
  have re := abs_le.1 ((abs_re_le_norm z).trans hz)
  have bound : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (R * (C + Real.log R)) := by
    obtain h | h := le_total 0 z.re
    · exact half z h (by linarith)
    · rw [← completedRiemannZeta₀_one_sub]
      apply half <;> rw [sub_re, one_re] <;> linarith
  have le := Real.add_one_le_exp R
  have main : ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤ Real.exp (R + R + R * (C + Real.log R)) := by
    rw [Real.exp_add, Real.exp_add]
    exact norm_mul_le_of_le (norm_mul_le_of_le (by linarith) ((norm_sub_le_of_le hz norm_one.le).trans le)) bound
  have one : 1 ≤ Real.exp (R + R + R * (C + Real.log R)) := Real.one_le_exp (by positivity [Real.log_nonneg hR])
  calc _ ≤ Real.exp R * Real.exp (R + R + R * (C + Real.log R)) :=
        (norm_add_le_of_le main norm_one.le).trans (by nlinarith)
    _ = Real.exp ((3 + C) * R + R * Real.log R) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp ((3 + C) * R ^ a + R * (R ^ (a - 1) / (a - 1))) := by
        gcongr
        exacts [Real.self_le_rpow_of_one_le hR ha.le, Real.log_le_rpow_div R0.le (by linarith)]
    _ = _ := by
        rw [Real.rpow_sub_one R0.ne']
        congr 1
        field

theorem riemannZeta_eq_xi_mul {s : ℂ} (hs : s.re ∈ Ioo 0 1) : riemannZeta s = xi s * ((Gammaℝ s)⁻¹ / (s * (s - 1))) := by
  obtain ⟨h₀, h₁⟩ := mul_ne_zero_iff.1 (mul_sub_one_ne_zero hs)
  rw [riemannZeta_def_of_ne_zero h₀, completedRiemannZeta_eq, xi, ← neg_sub s 1]
  field

theorem zeros_eq_xi : zeros = criticalZeros xi :=
  criticalZeros_congr isOrderOne_xi.differentiable differentiable_Gammaℝ_inv fun _ hs =>
    ⟨inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs.1), riemannZeta_eq_xi_mul hs⟩

instance sFinite_zeros : SFinite zeros := zeros_eq_xi ▸ isOrderOne_xi.sFinite

theorem ae_riemannZeta_eq_zero : ∀ᵐ t : ℝ ∂zeros, riemannZeta (1 / 2 + t * I) = 0 := by
  filter_upwards [zeros_eq_xi ▸ isOrderOne_xi.ae_mem_ordinates] with t (ht : _ = _)
  rw [riemannZeta_eq_xi_mul (by norm_num), ht, zero_mul]

end Zeta

theorem integrable_zeros {a : ℝ} (ha : 1 < a) : Integrable (fun t : ℝ => (1 + |t|) ^ (-a)) zeros :=
  Zeta.zeros_eq_xi ▸ Zeta.isOrderOne_xi.integrable ha

end FontaineMazurTheory.Weil
