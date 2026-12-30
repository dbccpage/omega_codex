import Gln.Reciprocity.FontaineMazur.WeilPairing.RegularFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Gamma

open MeasureTheory Real Set Filter Topology Asymptotics

namespace FontaineMazurTheory.Weil

open Zeta (one_sub_exp_pos inv_one_sub_exp_le)

variable {u t : ℝ} {A B D E : ℝ → ℝ}

noncomputable def archConst : ℝ := log (4 * π) + eulerMascheroniConstant

noncomputable def archKernel (D : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (D (u + t) + exp (-t) * (D (u - t) - 2 * D u)) / (1 - exp (-2 * t))

theorem archConst_pos : 0 < archConst :=
  add_pos (log_pos (by linarith [two_le_pi])) (one_half_pos.trans one_half_lt_eulerMascheroniConstant)

theorem archTerm_eq (D : ℝ → ℝ) (u : ℝ) :
    archTerm D u = exp u * (archConst * D u + ∫ t in Ioi 0, archKernel D u t) := rfl

theorem archKernel_smul (c : ℝ) (D : ℝ → ℝ) (u t : ℝ) : archKernel (c • D) u t = c * archKernel D u t := by
  simp only [archKernel, Pi.smul_apply, smul_eq_mul]
  ring

theorem archKernel_add (D E : ℝ → ℝ) (u t : ℝ) :
    archKernel (D + E) u t = archKernel D u t + archKernel E u t := by
  simp only [archKernel, Pi.add_apply]
  ring

@[simp] theorem archTerm_smul (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : archTerm (c • D) u = c * archTerm D u := by
  simp only [archTerm_eq, archKernel_smul, integral_const_mul, Pi.smul_apply, smul_eq_mul]
  ring

theorem archTerm_translate (a : ℝ) (D : ℝ → ℝ) (u : ℝ) :
    archTerm (translate a D) u = exp a * archTerm D (u - a) := by
  have (t : ℝ) : archKernel (translate a D) u t = archKernel D (u - a) t := by
    simp only [archKernel, translate_apply]
    ring_nf
  simp only [archTerm_eq, this, translate_apply, ← mul_assoc, ← exp_add, add_sub_cancel]

theorem archTerm_reflect (D : ℝ → ℝ) (u : ℝ) : archTerm (reflect D) u = exp u * archTerm D (-u) := by
  have (t : ℝ) : archKernel (reflect D) u t = exp (-u) * archKernel D (-u) t := by
    rw [archKernel, archKernel, ← mul_div_assoc]
    congr 1
    simp only [reflect, neg_add', show -(u - t) = -u + t by ring, exp_add, exp_sub, exp_neg]
    field
  simp only [archTerm_eq, this, integral_const_mul, reflect]
  ring

theorem integrableOn_div_one_sub_exp {N : ℝ → ℝ} (hN : IntegrableOn N (Ioi 0)) (h : N =O[𝓝 0] fun t => t) :
    IntegrableOn (fun t => N t / (1 - exp (-2 * t))) (Ioi 0) := by
  obtain ⟨K, hK, h⟩ := h.exists_pos
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  have near : Integrable ((Ioo 0 δ).indicator fun _ : ℝ => K) :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  refine ((hN.norm.mul_const (1 + (2 * δ)⁻¹)).add near.integrableOn).mono'
    (hN.aemeasurable.div (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_div, norm_of_nonneg (one_sub_exp_pos ht).le, div_eq_mul_inv, Pi.add_apply]
  grw [inv_one_sub_exp_le ht]
  obtain small | large := lt_or_ge t δ
  · have : ‖N t‖ ≤ K * t := by simpa [abs_of_pos ht] using h (y := t) (by simpa [abs_of_pos ht])
    have : ‖N t‖ * (2 * t)⁻¹ ≤ K := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    rw [indicator_of_mem (show t ∈ Ioo 0 δ from ⟨ht, small⟩)]
    have : 0 ≤ ‖N t‖ * (2 * δ)⁻¹ := by positivity
    linarith
  · rw [indicator_of_notMem fun h => h.2.not_ge large, add_zero]
    gcongr

theorem Regular.integrableOn_archKernel (hD : Regular D) (h : (fun v => D v - D u) =O[𝓝 u] fun v => v - u) :
    IntegrableOn (archKernel D u) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hD.exists_abs_le
  have := hD.measurable
  refine integrableOn_div_one_sub_exp ((hD.integrable.comp_add_left u).integrableOn.add
    ((integrableOn_exp_neg_Ioi 0).mul_bdd (c := C + ‖2 * D u‖) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t => norm_sub_le_of_le (hC _) le_rfl))) ?_
  have up : (fun t => D (u + t) - D u) =O[𝓝 0] fun t => t := by
    simpa [Function.comp_def] using h.comp_tendsto ((continuous_const_add u).tendsto' 0 u (add_zero u))
  have down : (fun t => D (u - t) - D u) =O[𝓝 0] fun t => t := by
    simpa [Function.comp_def] using (h.comp_tendsto ((continuous_sub_left u).tendsto' 0 u (sub_zero u))).neg_right
  have smooth : DifferentiableAt ℝ (fun t => exp (-t)) 0 := by fun_prop
  have first : (fun t => exp (-t) - 1) =O[𝓝 0] fun t => t := by simpa using smooth.isBigO_sub
  have second : (fun t => exp (-t) * (D (u - t) - D u)) =O[𝓝 0] fun t => t := by
    simpa using (smooth.continuousAt.tendsto.isBigO_one ℝ).mul down
  exact ((up.add second).sub (first.const_mul_left (D u))).congr_left fun t => by ring

theorem archTerm_add_of_integrableOn (hD : IntegrableOn (archKernel D u) (Ioi 0))
    (hE : IntegrableOn (archKernel E u) (Ioi 0)) : archTerm (D + E) u = archTerm D u + archTerm E u := by
  simp only [archTerm_eq, archKernel_add, integral_add hD hE, Pi.add_apply]
  ring

theorem archTerm_add (hD : Regular D) (hE : Regular E) (hD' : DifferentiableAt ℝ D u) (hE' : DifferentiableAt ℝ E u) :
    archTerm (D + E) u = archTerm D u + archTerm E u :=
  archTerm_add_of_integrableOn (hD.integrableOn_archKernel hD'.isBigO_sub) (hE.integrableOn_archKernel hE'.isBigO_sub)

theorem archTerm_nonneg (h0 : 0 ≤ D) (h : D u = 0) : 0 ≤ archTerm D u := by
  simp only [archTerm, h, mul_zero, zero_add, sub_zero]
  exact mul_nonneg (exp_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun t ht =>
    div_nonneg (add_nonneg (h0 _) (mul_nonneg (exp_nonneg _) (h0 _))) (one_sub_exp_pos ht).le)

theorem integral_Ioi_add_sub {g : ℝ → ℝ} (hg : Integrable g) (u : ℝ) :
    ∫ t in Ioi 0, g (u + t) + g (u - t) = ∫ v, g v := by
  have := integral_comp_neg_Ioi 0 fun t => g (u + t)
  simp only [← sub_eq_add_neg, neg_zero] at this
  have up := hg.comp_add_left u
  rw [integral_add up.integrableOn (hg.comp_sub_left u).integrableOn, this, add_comm,
    intervalIntegral.integral_Iic_add_Ioi up.integrableOn up.integrableOn, integral_add_left_eq_self]

theorem abs_archTerm_le {g : ℝ → ℝ} (hg : Integrable g) (le : ∀ v, exp (min u v) * |B v| ≤ g v) {w : ℝ} (hw : 0 < w)
    (h : ∀ v, |v - u| < w → B v = 0) : |archTerm B u| ≤ (1 + (2 * w)⁻¹) * ∫ v, g v := by
  have zero := h u (by simpa)
  rw [archTerm_eq, zero, mul_zero, zero_add, ← integral_Ioi_add_sub hg u, ← integral_const_mul, ← integral_const_mul,
    ← norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hg.comp_add_left u).add (hg.comp_sub_left u)).const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  grw [← le, ← le]
  obtain small | large := lt_or_ge t w
  · simp [archKernel, zero, h (u + t) (by simpa [abs_of_pos ht]), h (u - t) (by simpa [abs_of_pos ht])]
  have pos := one_sub_exp_pos ht
  rw [archKernel, zero, mul_zero, sub_zero, min_eq_left (by linarith), min_eq_right (by linarith), norm_eq_abs, abs_mul,
    abs_exp, abs_div, abs_of_pos pos, div_eq_mul_inv]
  calc _ ≤ exp u * ((|B (u + t)| + |exp (-t) * B (u - t)|) * (1 + (2 * w)⁻¹)) := by
        gcongr
        exacts [abs_add_le _ _, (inv_one_sub_exp_le ht).trans (by gcongr)]
    _ = _ := by
        rw [abs_mul, abs_exp, exp_sub, exp_neg]
        ring

theorem abs_archTerm_le_two_mul {g : ℝ → ℝ} (hg : Integrable g) (le : ∀ v, exp (min u v) * |B v| ≤ g v)
    (h : ∀ v, |v - u| < log 2 → B v = 0) : |archTerm B u| ≤ 2 * ∫ v, g v := by
  refine (abs_archTerm_le hg le (log_pos one_lt_two) h).trans
    (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun v => le_trans (by positivity) (le v)))
  linarith [inv_le_one_of_one_le₀ (a := 2 * log 2) (by linarith [log_two_gt_d9])]

theorem archTerm_add_le (hA : Regular A) (hB : Regular B) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (h : ∀ v, |v - u| < log 2 → A v + B v = 0) : archTerm (A + B) u ≤ 2 * (wt A + exp u * deg B) := by
  rw [wt, deg, ← integral_const_mul, ← integral_add hA.integrable_exp_mul (hB.integrable.const_mul _)]
  refine le_of_abs_le (abs_archTerm_le_two_mul (hA.integrable_exp_mul.add (hB.integrable.const_mul _)) (fun v => ?_) h)
  have : 0 ≤ A v := hA0 v
  have : 0 ≤ B v := hB0 v
  rw [Pi.add_apply, abs_of_nonneg (by positivity), mul_add]
  gcongr <;> simp

theorem archTerm_le_of_above (hB : Regular B) (h0 : 0 ≤ B) (h : ∀ v, v < u + log 2 → B v = 0) :
    archTerm B u ≤ 2 * exp u * deg B := by
  simpa [mul_assoc] using archTerm_add_le (u := u) .zero hB le_rfl h0 fun v hv => by
    simpa using h v (by linarith [(abs_lt.1 hv).2])

theorem archTerm_le_of_below (hB : Regular B) (h0 : 0 ≤ B) (h : ∀ v, u - log 2 < v → B v = 0) :
    archTerm B u ≤ 2 * wt B := by
  simpa using archTerm_add_le (u := u) hB .zero h0 le_rfl fun v hv => by
    simpa using h v (by linarith [(abs_lt.1 hv).1])

theorem exists_log_majorant {K : ℝ} (hK : 1 ≤ K) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    (∫ t in Ioi 0, g t) ≤ log K + 3 ∧ ∀ t > 0, min 1 (K * t) * (2 * exp (-t) / (1 - exp (-2 * t))) ≤ g t := by
  have pos : 0 < K⁻¹ := by positivity
  let k (t : ℝ) := 2 * exp (-t) / (1 - exp (-2 * t))
  have square (t : ℝ) : 1 - exp (-2 * t) = (1 - exp (-t)) * (1 + exp (-t)) := by
    rw [show -2 * t = -t + -t by ring, exp_add]
    ring
  have nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ k t := div_nonneg (by positivity) (one_sub_exp_pos ht).le
  have primitive (t : ℝ) (ht : t ∈ Ici K⁻¹) : HasDerivAt (fun t => log (1 - exp (-t)) - log (1 + exp (-t))) (k t) t := by
    have : 0 < 1 - exp (-t) := by simpa using pos.trans_le ht
    refine ((((hasDerivAt_neg t).exp.const_sub 1).log this.ne').sub
      (((hasDerivAt_neg t).exp.const_add 1).log (by positivity))).congr_deriv ?_
    simp only [k, square]
    field
  have limit := ((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).log (by simp)).sub
    ((tendsto_exp_neg_atTop_nhds_zero.const_add 1).log (by simp))
  let g (t : ℝ) := if t ≤ K⁻¹ then K else k t
  have near : EqOn (fun _ => K) g (Ioc 0 K⁻¹) := fun t ht => (if_pos ht.2).symm
  have far : EqOn k g (Ioi K⁻¹) := fun t ht => (if_neg (not_le.2 ht)).symm
  have i₁ : IntegrableOn g (Ioc 0 K⁻¹) := (integrableOn_const (by simp)).congr_fun near measurableSet_Ioc
  have i₂ := (integrableOn_Ioi_deriv_of_nonneg' primitive (fun t ht => nonneg (pos.trans ht)) limit).congr_fun far
    measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi pos.le]
  refine ⟨g, i₁.union i₂, ?_, fun t ht => ?_⟩
  · rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i₁ i₂, ← setIntegral_congr_fun measurableSet_Ioc near,
      ← setIntegral_congr_fun measurableSet_Ioi far,
      integral_Ioi_of_hasDerivAt_of_nonneg' primitive (fun t ht => nonneg (pos.trans ht)) limit]
    have lt : exp (-K⁻¹) < 1 := by simpa using pos
    have := inv_one_sub_exp_le (half_pos pos)
    rw [neg_mul, mul_div_cancel₀ _ two_ne_zero, inv_inv] at this
    have := log_le_log (inv_pos.2 (sub_pos.2 lt)) (this.trans (by linarith : _ ≤ 2 * K))
    rw [log_inv, log_mul two_ne_zero (by positivity)] at this
    rw [setIntegral_const, volume_real_Ioc_of_le pos.le, sub_zero, sub_zero, add_zero, smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]
    linarith [log_two_lt_d9, log_le_sub_one_of_pos (x := 1 + exp (-K⁻¹)) (by positivity)]
  · simp only [g]
    split_ifs
    · have : t * k t ≤ 1 := by
        have eq : 1 - exp (-2 * t) = sinh t * (2 * exp (-t)) := by
          rw [square, sinh_eq, exp_neg]
          field
        rw [← mul_div_assoc, div_le_one (one_sub_exp_pos ht), eq]
        gcongr
        exact self_le_sinh_iff.2 ht.le
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (nonneg ht)).trans ?_
      nlinarith
    · exact mul_le_of_le_one_left (nonneg ht) (min_le_left _ _)

theorem le_archTerm {K M : ℝ} (h0 : 0 ≤ D) (hK : 1 ≤ K) (hM : D u ≤ M) (h : ∀ v, D u - D v ≤ M * (K * |v - u|)) :
    -(exp u * (M * (log K + 3))) ≤ archTerm D u := by
  have hu : 0 ≤ D u := h0 u
  have M0 := hu.trans hM
  rw [archTerm_eq, ← mul_neg]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (mul_nonneg archConst_pos.le hu) ?_) (exp_nonneg _)
  by_cases integrable : IntegrableOn (archKernel D u) (Ioi 0)
  swap
  · rw [integral_undef integrable, neg_nonpos]
    positivity [log_nonneg hK]
  obtain ⟨g, hg, total, le⟩ := exists_log_majorant hK
  grw [← total, ← integral_const_mul, ← integral_neg]
  refine setIntegral_mono_on (hg.const_mul M).neg integrable measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have drop (v : ℝ) (hv : |v - u| = t) : D u - D v ≤ M * min 1 (K * t) := by
    rw [mul_min_of_nonneg _ _ M0, ← hv]
    exact le_min (by linarith [show 0 ≤ D v from h0 v]) (h v)
  have up := drop (u + t) (by simpa using ht.le)
  have down := drop (u - t) (by simpa using ht.le)
  grw [← le t ht, archKernel, ← mul_div_assoc, ← mul_div_assoc, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ (one_sub_exp_pos ht).le
  have : exp (-t) * D (u + t) ≤ D (u + t) := mul_le_of_le_one_left (h0 _) (by simpa using ht.le)
  nlinarith [exp_pos (-t)]

theorem Regular.integrable_archKernel (hD : Regular D) :
    Integrable (fun p : ℝ × ℝ => exp (p.1 / 2) * archKernel D p.1 p.2) (volume.prod (volume.restrict (Ioi 0))) := by
  have measurable := hD.measurable
  let f (u : ℝ) := exp (u / 2) * D u
  have hf : Integrable f := by
    simpa only [f, div_eq_inv_mul] using hD.integrable_exp_const_mul (σ := 2⁻¹) (by norm_num)
  obtain ⟨C, hC⟩ := hD
  have V : VariationLE C f := hC.variation
  have eq (u t : ℝ) : exp (u / 2) * archKernel D u t = exp (-t / 2) * (1 - exp (-2 * t))⁻¹ *
      ((f (u + t) - f u) + (f (u + -t) - f u) + 2 * (1 - exp (-t / 2)) * f u) := by
    rw [archKernel, div_eq_mul_inv _ (1 - _), show exp (-t) = exp (-t / 2) * exp (-t / 2) by rw [← exp_add, add_halves],
      sub_eq_add_neg u t]
    generalize (1 - exp (-2 * t))⁻¹ = a
    simp only [f, add_div, exp_add, neg_div, exp_neg]
    field
  have both : AEStronglyMeasurable (fun p : ℝ × ℝ => exp (p.1 / 2) * archKernel D p.1 p.2)
      (volume.prod (volume.restrict (Ioi 0))) := Measurable.aestronglyMeasurable (by unfold archKernel; fun_prop)
  have two (t : ℝ) := (V.integrable_sub t).fun_add (V.integrable_sub (-t))
  have triangle {g k : ℝ → ℝ} (hg : Integrable g) (hk : Integrable k) :
      ∫ u, |g u + k u| ≤ (∫ u, |g u|) + ∫ u, |k u| :=
    (integral_mono (hg.add hk).abs (hg.abs.add hk.abs) fun _ => abs_add_le _ _).trans (integral_add hg.abs hk.abs).le
  refine (integrable_prod_iff' both).2 ⟨.of_forall fun t => ?_, ?_⟩
  · simp only [eq]
    exact ((two t).add (hf.const_mul _)).const_mul _
  refine ((exp_neg_integrableOn_Ioi 0 (b := 4⁻¹) (by norm_num)).mul_const (4 * (2 * C + ∫ u, |f u|))).mono'
    both.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have pos := one_sub_exp_pos ht
  have C0 := hC.nonneg
  have small : |2 * (1 - exp (-t / 2))| ≤ t :=
    abs_le.2 ⟨by linarith [exp_le_one_iff.2 (by linarith : -t / 2 ≤ 0)], by linarith [add_one_le_exp (-t / 2)]⟩
  have total : ∫ u, |(f (u + t) - f u) + (f (u + -t) - f u) + 2 * (1 - exp (-t / 2)) * f u| ≤
      t * (2 * C + ∫ u, |f u|) := by
    grw [triangle (two t) (hf.const_mul _), triangle (V.integrable_sub t) (V.integrable_sub (-t)), V.integral_abs_sub_le,
      V.integral_abs_sub_le]
    simp only [abs_mul _ (f _), integral_const_mul, abs_neg, abs_of_pos ht]
    grw [small]
    linarith
  rw [norm_of_nonneg (by positivity)]
  simp only [eq, norm_eq_abs, abs_mul, integral_const_mul, abs_exp, abs_inv, abs_of_pos pos]
  calc _ ≤ exp (-t / 2) * (1 + (2 * t)⁻¹) * (t * (2 * C + ∫ u, |f u|)) := by grw [total, inv_one_sub_exp_le ht]
    _ = exp (-t / 2) * (t / 4 + 1 / 8) * (4 * (2 * C + ∫ u, |f u|)) := by field
    _ ≤ exp (-t / 2) * exp (t / 4) * (4 * (2 * C + ∫ u, |f u|)) := by
        gcongr
        linarith [add_one_le_exp (t / 4)]
    _ = _ := by
        rw [← exp_add]
        ring_nf

theorem Regular.ae_integrableOn_archKernel (hD : Regular D) : ∀ᵐ u, IntegrableOn (archKernel D u) (Ioi 0) :=
  hD.integrable_archKernel.prod_right_ae.mono fun u h => (integrable_const_mul_iff (exp_ne_zero (u / 2)).isUnit _).1 h

theorem integrable_archKernel_mul (hD : Regular D) (hE : Regular E) :
    Integrable (Function.uncurry fun u t => exp u * E u * archKernel D u t) (volume.prod (volume.restrict (Ioi 0))) := by
  have := hE.measurable
  obtain ⟨C, hC⟩ := hE
  refine (hD.integrable_archKernel.mul_bdd (g := fun p => exp (p.1 / 2) * E p.1) (c := C)
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)).congr (.of_forall fun p => ?_)
  · grw [norm_eq_abs, abs_mul, abs_exp, hC.abs_le, mul_left_comm, exp_half_mul_envelope]
    exact mul_le_of_le_one_right hC.nonneg (by simp)
  · simp only [Function.uncurry]
    rw [mul_mul_mul_comm, ← exp_add, add_halves]
    ring

theorem integrable_exp_mul_shift_mul (hD : Regular D) (hE : Regular E) (t : ℝ) :
    Integrable fun u => exp u * (D (u + t) * E u) := by
  obtain ⟨C, hC⟩ := hD.exists_abs_le
  simpa only [mul_left_comm] using hE.integrable_exp_mul.bdd_mul (f := fun u => D (u + t))
    (hD.measurable.comp (measurable_add_const t)).aestronglyMeasurable (.of_forall fun u => hC _)

theorem archTerm_mul_eq (D E : ℝ → ℝ) (u : ℝ) : archTerm D u * E u =
    archConst * (exp u * (D u * E u)) + ∫ t in Ioi 0, exp u * E u * archKernel D u t := by
  rw [archTerm_eq, integral_const_mul]
  ring

theorem integrable_archTerm_mul (hD : Regular D) (hE : Regular E) : Integrable fun u => archTerm D u * E u := by
  simp only [archTerm_mul_eq]
  exact .add (.const_mul (by simpa using integrable_exp_mul_shift_mul hD hE 0) _)
    (integrable_archKernel_mul hD hE).integral_prod_left

theorem integral_mul_archKernel (hD : Regular D) (hE : Regular E) (t : ℝ) : ∫ u, exp u * E u * archKernel D u t =
    ((∫ u, exp u * (D (u + t) * E u)) + (∫ u, exp u * (E (u + t) * D u)) - 2 * exp (-t) * ∫ u, exp u * (D u * E u)) /
      (1 - exp (-2 * t)) := by
  have h₀ : Integrable fun u => exp u * (D u * E u) := by simpa using integrable_exp_mul_shift_mul hD hE 0
  have h₁ := integrable_exp_mul_shift_mul hD hE t
  have h₂ := (integrable_exp_mul_shift_mul hE hD t).comp_sub_right t
  rw [← integral_sub_right_eq_self (fun u => exp u * (E (u + t) * D u)) t, ← integral_add h₁ h₂, ← integral_const_mul,
    ← integral_sub (h₁.fun_add h₂) (h₀.const_mul _), ← integral_div]
  congr with u
  rw [archKernel, sub_add_cancel, exp_sub, exp_neg]
  ring

theorem integrableOn_archForm (hD : Regular D) (hE : Regular E) : IntegrableOn (fun t =>
    ((∫ u, exp u * (D (u + t) * E u)) + (∫ u, exp u * (E (u + t) * D u)) - 2 * exp (-t) * ∫ u, exp u * (D u * E u)) /
      (1 - exp (-2 * t))) (Ioi 0) :=
  (integrable_archKernel_mul hD hE).integral_prod_right.congr (.of_forall (integral_mul_archKernel hD hE))

theorem archForm_eq (hD : Regular D) (hE : Regular E) :
    archForm D E = archConst * (∫ u, exp u * (D u * E u)) + ∫ t in Ioi 0,
      ((∫ u, exp u * (D (u + t) * E u)) + (∫ u, exp u * (E (u + t) * D u)) - 2 * exp (-t) * ∫ u, exp u * (D u * E u)) /
        (1 - exp (-2 * t)) := by
  simp only [archForm, archTerm_mul_eq, ← integral_mul_archKernel hD hE]
  rw [← integral_integral_swap (integrable_archKernel_mul hD hE), ← integral_const_mul]
  exact integral_add (.const_mul (by simpa using integrable_exp_mul_shift_mul hD hE 0) _)
    (integrable_archKernel_mul hD hE).integral_prod_left

theorem archForm_comm (hD : Regular D) (hE : Regular E) : archForm D E = archForm E D := by
  rw [archForm_eq hD hE, archForm_eq hE hD, show ∫ u, exp u * (D u * E u) = ∫ u, exp u * (E u * D u) by simp [mul_comm]]
  congr with t
  ring

theorem archForm_add_right (hA : Regular A) (hD : Regular D) (hE : Regular E) :
    archForm A (D + E) = archForm A D + archForm A E := by
  simp only [archForm, Pi.add_apply, mul_add]
  exact integral_add (integrable_archTerm_mul hA hD) (integrable_archTerm_mul hA hE)

theorem archForm_add_left (hD : Regular D) (hE : Regular E) (hA : Regular A) :
    archForm (D + E) A = archForm D A + archForm E A := by
  rw [archForm_comm (hD.add hE) hA, archForm_add_right hA hD hE, archForm_comm hA hD, archForm_comm hA hE]

@[simp] theorem archForm_smul_left (c : ℝ) (D E : ℝ → ℝ) : archForm (c • D) E = c * archForm D E := by
  simp only [archForm, archTerm_smul, mul_assoc, integral_const_mul]

@[simp] theorem archForm_smul_right (c : ℝ) (D E : ℝ → ℝ) : archForm D (c • E) = c * archForm D E := by
  simp only [archForm, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem archForm_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, A u = 0 ∨ B u = 0) : 0 ≤ archForm A B :=
  integral_nonneg fun u => (h u).elim (fun h => mul_nonneg (archTerm_nonneg hA h) (hB u)) fun h => by simp [h]

theorem archForm_le (hA : Regular A) (hB : Regular B) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) {c : ℝ}
    (hAc : ∀ v, c < v → A v = 0) (hBc : ∀ v, v < c + log 2 → B v = 0) : archForm A B ≤ 2 * wt A * deg B := by
  rw [deg, ← integral_const_mul]
  refine integral_mono (integrable_archTerm_mul hA hB) (hB.integrable.const_mul _) fun u => ?_
  obtain low | high := lt_or_ge u (c + log 2)
  · simp [hBc u low]
  · exact mul_le_mul_of_nonneg_right (archTerm_le_of_below hA hA0 fun v hv => hAc v (by linarith)) (hB0 u)

end FontaineMazurTheory.Weil
