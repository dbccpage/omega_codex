import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.LatticeFunctions
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel

noncomputable section
namespace Automorphic.Plain.Eigen
open UpperHalfPlane MeasureTheory Maass.Automorphic.Lift
open scoped MatrixGroups NNReal
variable {f f' : ℍ → ℝ} {k : ℝ → ℝ} {p : ℕ}

def gauge (g : G) : ℝ := apart I ↑(g⁻¹ • I)

theorem gauge_inv (g : G) : gauge g⁻¹ = gauge g := by
  simp only [gauge, apart_eq, inv_inv]; rw [← dist_smul g⁻¹, inv_smul_smul, _root_.dist_comm]

theorem coe_point (g : G) : ((g⁻¹ • I : ℍ) : ℂ) = ⟨-(g 0 0 * g 0 1 + g 1 0 * g 1 1) / (g 0 0 ^ 2 + g 1 0 ^ 2), 1 / (g 0 0 ^ 2 + g 1 0 ^ 2)⟩ := by
  rw [coe_specialLinearGroup_apply, ← congrArg (· / (g 0 0 ^ 2 + g 1 0 ^ 2)) (det_eq g)]
  apply Complex.ext <;> simp [Matrix.adjugate_fin_two, Complex.div_re, Complex.div_im, Complex.normSq] <;> ring

theorem gauge_eq (g : G) : gauge g = ∑ i, ∑ j, g i j ^ 2 - 2 := by
  have n := (g⁻¹ • I).2.ne'
  simp only [coe_point, ne_eq, one_div, inv_eq_zero] at n
  simp [gauge, apart, coe_point]; field_simp
  linear_combination -(g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * det_eq g

@[fun_prop] theorem continuous_gauge : Continuous gauge := by rw [funext gauge_eq]; fun_prop

theorem support_gauge (t : Test k) : HasCompactSupport fun g => k (gauge g) :=
  .intro (isProperMap_smul_I.isCompact_preimage (t.support I)) fun g h => by
    rw [← gauge_inv, gauge, inv_inv]; exact image_eq_zero_of_notMem_tsupport (f := fun w : ℍ => k (apart I w)) h

theorem invariant_smear (h : Invariant 1 f) (k) : Invariant 1 (smear k f) := fun γ m z =>
  (smear_smul k f (γ.mapGL ℝ) z).trans (congrArg (smear k · z) (funext (h γ m)))

theorem exists_density : ∃ c : ℝ≥0, volume.map (fun g : G => g • I) = c • volume := by
  have m := isProperMap_smul_I.continuous.measurable
  let ν := volume.map fun g : G => g • I
  have : IsFiniteMeasureOnCompacts ν := ⟨fun s c => (Measure.map_apply m c.measurableSet).trans_lt (isProperMap_smul_I.isCompact_preimage c).measure_lt_top⟩
  exact eq_smul_volume ν fun r => by
    rw [Measure.map_map (continuous_const_smul r).measurable m]
    simpa [Function.comp_def, mul_smul] using ((m.measurePreserving _).comp (measurePreserving_mul_left volume r)).map_eq

theorem lift_smear : ∃ c : ℝ≥0, ∀ {k f}, Test k → Modular f → ∀ Λ, lift (smear k f) Λ = c * ∫ g, k (gauge g) * lift f (g • Λ) := by
  have m := isProperMap_smul_I.continuous.measurable
  obtain ⟨c, e⟩ := exists_density
  have z : c ≠ 0 := left_ne_zero_of_smul (e.symm.trans_ne ((Measure.map_ne_zero_iff m.aemeasurable).2 (NeZero.ne _)))
  refine ⟨c⁻¹, fun {k f} t h Λ => ?_⟩
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective Λ
  have i : ∫ w, k (apart I w) * f (b⁻¹ • w) ∂volume.map (fun g : G => g • I) = _ := integral_map m.aemeasurable
    ((t.smooth₂.continuous I).mul (h.2.comp (continuous_const_smul b⁻¹))).aestronglyMeasurable
  rw [e, integral_smul_nnreal_measure, ← eq_inv_smul_iff₀ z] at i
  rw [lift_mk (invariant_smear h.1 k), ← integral_inv_eq_self]
  refine ((smear_smul k f (b⁻¹.mapGL ℝ) I).trans i).trans ?_
  simp [lift_mk h.1, gauge, mul_smul, NNReal.smul_def]

theorem Modular.smear (h : Modular f) (t : Test k) : Modular (smear k f) := by
  obtain ⟨C, b⟩ := h.3
  refine ⟨invariant_smear h.1 k, (t.isSmooth h.2).continuous, ∫ w : ℍ, ‖k (apart I w)‖ * C, fun z => ?_⟩
  rw [← z.toSL2R_smul_I]
  erw [smear_smul k f (z.toSL2R.mapGL ℝ)]
  exact norm_integral_le_of_norm_le (((t.smooth₂.continuous I).integrable_of_hasCompactSupport (t.support I)).norm.mul_const C)
    (.of_forall fun _ => norm_mul_le_of_le le_rfl (b _))

theorem smear_hecke (t : Test k) (c : Continuous f) (P : p.Prime) : smear k (heckeSum p f) = heckeSum p (smear k f) := funext fun z => by
  have s (g : G) : smear k f (g • z) = ∫ w : ℍ, k (apart z w) * f (g • w) := smear_smul k f (g.mapGL ℝ) z
  have i (g : G) : Integrable fun w : ℍ => k (apart z w) * f (g • w) :=
    ((t.smooth₂.continuous z).mul (by fun_prop)).integrable_of_hasCompactSupport (t.support z).mul_right
  rw [smear]
  simp only [heckeSum_eq P, s, mul_add, Finset.mul_sum]
  rw [integral_add (i _) (integrable_finsetSum _ fun _ _ => i _), integral_finsetSum _ fun _ _ => i _]

theorem integral_swap (t : Test k) {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {F : X → G → ℝ} (m : Measurable (Function.uncurry F))
    {C} (b : ∀ x g, ‖F x g‖ ≤ C) : ∫ x, (∫ g, k (gauge g) * F x g) ∂μ = ∫ g, k (gauge g) * ∫ x, F x g ∂μ := by
  simp only [← integral_const_mul]
  exact integral_integral_swap ((((t.1.continuous.comp continuous_gauge).integrable_of_hasCompactSupport (support_gauge t)).comp_snd μ).mul_bdd
    m.aestronglyMeasurable (.of_forall fun _ => b _ _))

theorem Modular.smear_symm (h : Modular f) (h' : Modular f') (t : Test k) :
    ∫ Λ, lift (Maass.Automorphic.Lift.smear k f) Λ * lift f' Λ = ∫ Λ, lift f Λ * lift (Maass.Automorphic.Lift.smear k f') Λ := by
  obtain ⟨c, e⟩ := lift_smear
  have s {f f'} (h : Modular f) (h' : Modular f') := integral_swap t (μ := volume) (F := fun Λ g => lift f (g • Λ) * lift f' Λ)
    (Continuous.measurable (by have := h.lifted; have := h'.lifted; fun_prop)) fun _ _ => norm_mul_le_of_le (h.3.choose_spec _) (h'.3.choose_spec _)
  simp only [mul_comm (lift f _)]
  simp only [e t h, e t h', mul_assoc, ← integral_mul_const]
  rw [integral_const_mul, integral_const_mul, s h h', s h' h, ← integral_inv_eq_self]
  congr! 3 with g
  rw [gauge_inv, ← integral_smul_eq_self _ (g := g)]
  simp only [inv_smul_smul, mul_comm]

scoped instance instIsOpenPosMeasureUpperHalfPlaneVolume_gaussianModel : (volume : Measure ℍ).IsOpenPosMeasure := ⟨fun U o n h => by
  obtain ⟨c, e⟩ := exists_density
  have m := isProperMap_smul_I.continuous
  refine (o.preimage m).measure_ne_zero volume (n.preimage fun z => ⟨_, z.toSL2R_smul_I⟩) ?_
  simp [← Measure.map_apply m.measurable o.measurableSet, e, h]⟩

theorem exists_smear_ne (c : Continuous f) (n : f ≠ 0) : ∃ k, Test k ∧ smear k f ≠ 0 := by
  obtain ⟨z, n⟩ := Function.ne_iff.1 n
  obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff.1 (((c.mul_const (f z)).tendsto z).eventually_const_lt (mul_self_pos.2 n))
  have d : 0 < 2 * ε.cosh - 2 := by linarith [Real.one_lt_cosh.2 a.ne']
  have t := test_bump (2 * ε.cosh - 2)
  refine ⟨_, t, Function.ne_iff.2 ⟨z, left_ne_zero_of_mul (b := f z) (ne_of_gt ?_)⟩⟩
  rw [smear, ← integral_mul_const]
  refine (((t.smooth₂.continuous z).mul c).mul_const _).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) (t.support z).mul_right.mul_right (fun w => ?_)
    (mul_ne_zero (mul_ne_zero (expNegInvGlue.pos_of_pos (by simp [apart]; positivity)).ne' n) n)
  obtain l | l := lt_or_ge (dist w z) ε
  · exact (mul_nonneg (expNegInvGlue.nonneg _) (b l).le).trans_eq (mul_assoc ..).symm
  · have : ε.cosh ≤ (dist z w).cosh := Real.cosh_le_cosh.2 (abs_le_abs_of_nonneg a.le (_root_.dist_comm z w ▸ l))
    simp [bump_eq_zero (u := apart z w) (abs_le_abs_of_nonneg d.le (by rw [apart_eq]; linarith))]

theorem gauge_sub_le (g h : G) : |gauge (g * h) - gauge g| ≤ (size (g * h) + size g) * (size g * move h) := by
  have := size_pos g
  have := size_pos (g * h)
  have e : nrm ((g * h).1 - g.1) ≤ size g * move h := by simpa [mul_sub] using! nrm_mul_le g.1 (h.1 - 1)
  grw [← e]
  simp only [gauge_eq, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, nrm, Finset.mul_sum, sq_sub_sq]
  exact norm_sum_le_of_le (E := ℝ) _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le (norm_add_le_of_le (abs_le_size ..) (abs_le_size ..)) le_rfl

theorem smear_sub_le (t : Test k) : ∃ R, ∃ C ≥ 0, ∀ {f}, Modular f → ∀ h Λ, move h ≤ 64 →
    |lift (smear k f) (h • Λ) - lift (smear k f) Λ| ≤ C * move h * ∫ g in {g | size g ≤ R}, ‖lift f (g • Λ)‖ := by
  obtain ⟨c, e⟩ := lift_smear
  obtain ⟨L, l⟩ := t.1.lipschitzWith_of_hasCompactSupport t.2 (by simp)
  obtain ⟨R, p, r⟩ := ((support_gauge t).image continuous_size).bddAbove.exists_ge 0
  have z (g) (a : R < size g) : k (gauge g) = 0 := by_contra fun n => (r _ ⟨g, subset_closure n, rfl⟩).not_gt a
  refine ⟨R * 66, c * (L * ((R * 66 * 66 + R * 66) * (R * 66))), by positivity, fun {f} m h Λ a => ?_⟩
  have s : size h ≤ 66 := by have : nrm (h.1 - 1 + 1) ≤ move h + size 1 := nrm_add_le ..; simp at this; rw [size]; linarith
  have i (h) : Integrable fun g => k (gauge (g * h)) * lift f (g • Λ) := Continuous.integrable_of_hasCompactSupport
    (by have := m.lifted; have := l.continuous; fun_prop) ((support_gauge t).comp_homeomorph (.mulRight h)).mul_right
  rw [e t m, e t m, ← integral_mul_right_eq_self _ h⁻¹]
  simp only [mul_smul, inv_smul_smul]
  rw [← mul_sub, ← integral_sub (i _) (by simpa using i 1), abs_mul, c.abs_eq, mul_assoc, mul_assoc, ← integral_const_mul, ← integral_const_mul (_ * _),
    ← integral_indicator (isCompact_size_le _).measurableSet]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (G := ℝ) (IntegrableOn.integrable_indicator (ContinuousOn.integrableOn_compact (isCompact_size_le _)
    (by have := m.lifted; fun_prop)) (isCompact_size_le _).measurableSet) (.of_forall fun g => ?_)) c.2
  have := size_pos g
  have := move_nonneg h
  by_cases b : size g ≤ R * 66
  · rw [Set.indicator_of_mem (by exact b), ← sub_mul, norm_mul]
    grw [l.norm_sub_le, Real.norm_eq_abs, gauge_sub_le, move_inv, size_mul_le, size_inv, s, b, b]
    apply le_of_eq; ring
  · have := size_mul_le (g * h⁻¹) h
    rw [inv_mul_cancel_right] at this
    simp [b, z g (by linarith), z (g * h⁻¹) (by nlinarith [size_pos (g * h⁻¹)])]

end Automorphic.Plain.Eigen
