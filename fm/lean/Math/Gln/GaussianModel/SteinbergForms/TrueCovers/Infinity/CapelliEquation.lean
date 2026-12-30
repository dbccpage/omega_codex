import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CayleyOperator
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Norm.Transitivity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteinbergForms.Actual.Cayley
open Statement Filter Topology Matrix MeasureTheory ComplexConjugate
open Module (finrank)
open scoped ContDiff Matrix.Norms.Operator

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {f g γ : Matrix (Fin n) (Fin n) 𝕜 → ℂ} {y : Matrix (Fin n) (Fin n) 𝕜} {e : Fin n → ℂ} {u v : 𝕜 → ℂ} {s t : ℂ}

theorem contDiff_det {r} : ContDiff 𝕜 r (det : Matrix (Fin n) (Fin n) 𝕜 → 𝕜) := by
  rw [funext (f := det) det_apply']
  exact .sum fun π _ => contDiff_const.mul (contDiff_prod fun j _ => (entryLinearMap 𝕜 𝕜 (π j) j).toContinuousLinearMap.contDiff)

structure IsGerm (f : Matrix (Fin n) (Fin n) 𝕜 → ℂ) (e : Fin n → ℂ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  capelli (s : ℂ) : cayley (fun A => inc (1 + A).det ^ s * f A) 0 = (∏ i, (s + e i + (n - 1) / 2)) * f 0

theorem IsGerm.congr (h : IsGerm f e) (k : f =ᶠ[𝓝 0] g) : IsGerm g e :=
  ⟨h.1.congr_of_eventuallyEq k.symm, fun s => by rw [← k.eq_of_nhds, ← h.2]; exact cayley_congr (.mul .rfl k.symm)⟩

theorem IsGerm.const_mul (h : IsGerm f e) (c) : IsGerm (fun A => c * f A) e :=
  ⟨contDiffAt_const.mul h.1, fun s => by simp only [mul_left_comm _ c, cayley_const_mul, h.2]⟩

def Shifts (u : 𝕜 → ℂ) (s : ℂ) : Prop := ∀ ⦃n⦄ ⦃f : Matrix (Fin n) (Fin n) 𝕜 → ℂ⦄ ⦃e⦄, IsGerm f e → IsGerm (fun A => u (1 + A).det * f A) (e · + s)

theorem tendsto_det : Tendsto (fun A : Matrix (Fin n) (Fin n) 𝕜 => (1 + A).det) (𝓝 0) (𝓝 1) := (continuous_const_add 1).matrix_det.tendsto' _ _ (by simp)

theorem eventually_slit : ∀ᶠ z : 𝕜 in 𝓝 1, inc z ∈ Complex.slitPlane :=
  (contDiff_inc (r := 0)).continuous.tendsto 1 (Complex.isOpen_slitPlane.mem_nhds (by simp))

theorem Shifts.congr (h : Shifts u s) (k : u =ᶠ[𝓝 1] v) (e : s = t) : Shifts v t :=
  fun _ _ _ p => e ▸ (h p).congr (.mul (k.comp_tendsto tendsto_det) .rfl)

theorem Shifts.mul (h : Shifts u s) (k : Shifts v t) : Shifts (fun z => u z * v z) (t + s) := fun _ _ _ p => by simpa only [mul_assoc, add_assoc] using h (k p)

theorem shifts_one : Shifts (fun _ : 𝕜 => 1) 0 := fun _ _ _ => by simp

theorem smooth_cpow (h : ContDiff ℝ ∞ u) (o : u 1 = 1) (s : ℂ) : ContDiffAt ℝ ∞ (fun A : Matrix (Fin n) (Fin n) 𝕜 => u (1 + A).det ^ s) 0 :=
  ((analyticAt_id.cpow (analyticAt_const (v := s)) (by simp [o])).contDiffAt.restrict_scalars ℝ).comp 0
    (h.comp ((contDiff_det.restrict_scalars ℝ).comp (contDiff_const.add contDiff_id))).contDiffAt

theorem shifts_cpow (s : ℂ) : Shifts (fun z : 𝕜 => inc z ^ s) s := fun n f e h => ⟨(smooth_cpow contDiff_inc (map_one _) s).mul h.1, fun t => by
  refine (cayley_congr ((tendsto_det.eventually eventually_slit).mono fun A m => ?_)).trans ((h.2 (t + s)).trans ?_)
  · simp only [Complex.cpow_add _ _ (Complex.slitPlane_ne_zero m), mul_assoc]
  · simp [add_assoc t, add_comm s]⟩

theorem shifts_conj_cpow (s : ℂ) : Shifts (fun z : 𝕜 => conj (inc z) ^ s) ((2 - finrank ℝ 𝕜) * s) := by
  obtain ⟨i, d⟩ | ⟨i, d⟩ := real_or_complex 𝕜
  · exact (shifts_cpow s).congr (.of_forall (by simp [inc_apply, RCLike.im_eq_zero i])) (by norm_num [d])
  let C : 𝕜 →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap ∘L RCLike.map 𝕜 ℂ
  refine fun n f e h => ⟨(smooth_cpow C.contDiff (by simp [C]) s).mul h.1, fun t => ?_⟩
  simp only [mul_left_comm (_ ^ t)]
  rw [cayley_flat_mul _ ((smooth_cpow contDiff_inc (map_one _) t).mul h.1), h.2]; simp [d]
  filter_upwards [tendsto_det.eventually eventually_slit] with A m
  obtain ⟨L, l⟩ : DifferentiableAt 𝕜 (fun A : Matrix (Fin n) (Fin n) 𝕜 => (1 + A).det) A :=
    (contDiff_det.differentiable one_ne_zero _).comp A (differentiableAt_id.const_add 1)
  have p : HasFDerivAt (fun A : Matrix (Fin n) (Fin n) 𝕜 => conj (inc (1 + A).det)) _ A := C.hasFDerivAt.comp A (l.restrictScalars ℝ)
  have q := (Complex.hasStrictDerivAt_cpow_const (c := s) (x := conj (inc (1 + A).det)) (by simpa [Complex.mem_slitPlane_iff] using m)).hasDerivAt
  refine ⟨(q.comp_hasFDerivAt A p :).differentiableAt, fun a b => (entryDeriv_comp q p.differentiableAt).trans (mul_eq_zero_of_right _ ?_)⟩
  have : L (single a b RCLike.I) = RCLike.I * L (single a b 1) := by rw [← smul_eq_mul, ← map_smul]; simp
  rw [entryDeriv_eq p, wirtingerLinearPart]
  exact div_eq_zero_iff.2 (.inl (by apply Complex.ext <;> simp [C, this, i]))

theorem shifts_inc : Shifts (inc (𝕜 := 𝕜)) 1 := by simpa using shifts_cpow (𝕜 := 𝕜) 1
theorem shifts_conj : Shifts (fun z : ℂ => conj z) 0 := by simpa using shifts_conj_cpow (𝕜 := ℂ) 1

theorem shifts_norm (s : ℂ) : Shifts (fun z : 𝕜 => ((‖z‖ ^ finrank ℝ 𝕜 : ℝ) : ℂ) ^ s) s := by
  refine ((shifts_cpow (finrank ℝ 𝕜 * s / 2)).mul (shifts_conj_cpow (finrank ℝ 𝕜 * s / 2))).congr (eventually_slit.mono fun z m => ?_) ?_
  · have ne := Complex.slitPlane_ne_zero m
    simp only [← norm_inc z]
    generalize inc z = z at m ne
    rw [Complex.cpow_def_of_ne_zero ne, Complex.cpow_def_of_ne_zero (by simpa), Complex.cpow_def_of_ne_zero (by simp [ne]), ← Complex.exp_add,
      Complex.log_conj _ (Complex.slitPlane_arg_ne_pi m), ← add_mul, Complex.add_conj, Complex.log_re, ← Complex.ofReal_log (by positivity), Real.log_pow]
    push_cast; ring_nf
  · obtain ⟨-, d⟩ | ⟨-, d⟩ := real_or_complex 𝕜 <;> rw [d] <;> push_cast <;> ring

theorem IsGerm.at_unit (h : IsGerm (fun A => f (y * (1 + A))) e) (u : IsUnit y) :
    ContDiffAt ℝ ∞ f y ∧ inc y.det * cayley f y = (∏ i, (e i + (n - 1) / 2)) * f y := by
  lift y to (Matrix (Fin n) (Fin n) 𝕜)ˣ using u
  have s : ContDiffAt ℝ ∞ f y := by
    have e (B) : y.1 * (1 + (y⁻¹.1 * B - 1)) = B := by rw [add_comm, sub_add_cancel, Units.mul_inv_cancel_left]
    exact (ContDiffAt.comp (g := fun A => f (y.1 * (1 + A))) (f := fun B => y⁻¹.1 * B - 1) y.1
      (by simpa only [Units.inv_mul, sub_self] using h.1) ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun B => congrArg f (e B).symm)
  have := h.2 0
  simp only [Complex.cpow_zero, one_mul] at this
  rw [cayley_translate (f := fun A => f (y.1 * A)), cayley_mul_left (by simpa)] at this
  exact ⟨s, by simpa using this⟩

def density (y : Matrix (Fin n) (Fin n) 𝕜) : NNReal := ((‖y.det‖₊ ^ finrank ℝ 𝕜) ^ n)⁻¹

theorem abs_norm_eq (z : 𝕜) : |Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜 := by
  have := Measure.addHaar_image_linearMap (E := 𝕜) .addHaar (Algebra.lmul ℝ 𝕜 z) (Metric.closedBall 0 1)
  rwa [show Algebra.lmul ℝ 𝕜 z '' _ = _ from smul_unitClosedBall (E := 𝕜) z, Measure.addHaar_closedBall' _ _ (norm_nonneg z),
    ENNReal.mul_left_inj (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne, ENNReal.ofReal_eq_ofReal_iff (by positivity) (abs_nonneg _), eq_comm] at this

theorem abs_det_mulRight : |(LinearMap.mulRight ℝ y).det⁻¹| = density y := by
  have : (LinearMap.mulRight 𝕜 y).det = y.det ^ n := by
    refine .trans (congrArg LinearMap.det ?_) ((LinearMap.det_pi fun _ : Fin n => toLin' yᵀ).trans (by simp))
    exact LinearMap.ext fun A => funext fun i => (mulVec_transpose y (A i)).symm
  rw [show LinearMap.mulRight ℝ y = (LinearMap.mulRight 𝕜 y).restrictScalars ℝ from rfl, LinearMap.det_restrictScalars, this]
  simp [density, abs_norm_eq]

variable [MeasurableSpace (Matrix (Fin n) (Fin n) 𝕜)] [BorelSpace (Matrix (Fin n) (Fin n) 𝕜)] (μ : Measure (Matrix (Fin n) (Fin n) 𝕜)) [μ.IsAddHaarMeasure]

theorem measurable_density : Measurable (density (n := n) (𝕜 := 𝕜)) := ((continuous_id.matrix_det.nnnorm.pow _).pow _).measurable.inv

theorem map_density (u : IsUnit y) : (μ.withDensity (density ·)).map (· * y) = μ.withDensity (density ·) := by
  have m := (continuous_mul_const y).measurable
  have z : (density y : ℝ) ≠ 0 := by simp [density, (u.map detMonoidHom).ne_zero, show y.det ≠ 0 from (u.map detMonoidHom).ne_zero]
  have e : μ.map (· * y) = _ := μ.map_linearMap_addHaar_eq_smul_addHaar (f := .mulRight ℝ y) (by simpa [← abs_det_mulRight] using z)
  refine Measure.ext_of_lintegral _ fun f k => ?_
  have := lintegral_map (μ := μ) (measurable_density.coe_nnreal_ennreal.fun_mul k) m
  have mul (x) : density (x * y) = density y * density x := by simp [density, mul_pow]
  simp only [e, abs_det_mulRight, ENNReal.ofReal_coe_nnreal, lintegral_smul_measure, mul, ENNReal.coe_mul, mul_assoc,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, smul_eq_mul] at this
  rw [lintegral_map k m, lintegral_withDensity_eq_lintegral_mul _ measurable_density.coe_nnreal_ennreal k,
    lintegral_withDensity_eq_lintegral_mul _ measurable_density.coe_nnreal_ennreal (by exact k.comp m)]
  exact ((ENNReal.mul_right_inj (by simpa using z) ENNReal.coe_ne_top).1 this).symm

theorem integral_capelli (h : ∀ y, IsUnit y → IsGerm (fun A => f (y * (1 + A))) e) (s : ContDiff ℝ ∞ γ) (c : HasCompactSupport γ) (u : ∀ y ∈ tsupport γ, IsUnit y) :
    ∫ y, cayley γ y * (inc y.det * f y) ∂μ.withDensity (density ·) = ∫ y, (∏ i, ((n - 1) / 2 - e i)) * (γ y * f y) ∂μ.withDensity (density ·) := by
  have k (y) (m : y ∈ tsupport γ) := IsGerm.at_unit (f := fun y => (density y : ℝ) * (inc y.det * f y))
    (((shifts_norm (-n) (shifts_inc (h y (u y m)))).const_mul ((density y : ℝ) * inc y.det)).congr <| .of_forall fun A => by
      simp only [density, Complex.cpow_neg, Complex.cpow_natCast, det_mul, map_mul, nnnorm_mul]; push_cast; ring) (u y m)
  simp only [integral_withDensity_eq_integral_smul measurable_density, NNReal.smul_def, Complex.real_smul, mul_left_comm _ (cayley γ _)]
  rw [integral_cayley μ s c fun y m => (k y m).1, ← integral_const_mul]
  congr 1 with y
  by_cases m : y ∈ tsupport γ
  swap; · simp [image_eq_zero_of_notMem_tsupport m]
  have : ∏ i, ((n - 1) / 2 - e i) = (-1) ^ n * ∏ i, (e i + 1 + -n + (n - 1) / 2) := by
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]; congr! 1; ring
  refine mul_left_cancel₀ (a := inc y.det) (((u y m).map detMonoidHom).map inc).ne_zero ?_
  rw [this]; linear_combination (-1) ^ n * γ y * (k y m).2

end SteinbergForms.Actual.Cayley
