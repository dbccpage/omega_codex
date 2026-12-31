import Gln.GaussianModel.Ramanujan.Stability.Variation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace RamanujanBound.Stability
open CategoryTheory Limits Real Set MeasureTheory Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [IsTriangulated D']
  (σ : Stability D) {τ : Stability D'} {θ a b w : ℝ} {A B C E : D}

def meas (E : D) : Measure ℝ := (σ.monotone_mass_lo E).stieltjesFunction.measure

private theorem limits (E : D) :
    Tendsto (σ.monotone_mass_lo E).stieltjesFunction atBot (𝓝 0) ∧ Tendsto (σ.monotone_mass_lo E).stieltjesFunction atTop (𝓝 (σ.mass E)) := by
  obtain ⟨R, -, h⟩ := σ.exists_between E
  have m := σ.monotone_mass_lo E
  constructor <;> refine tendsto_const_nhds.congr' ?_
  · filter_upwards [eventually_lt_atBot (-R)] with x l
    exact ((σ.mass_nonneg _).trans (m.le_rightLim le_rfl)).antisymm ((m.rightLim_le l).trans (σ.mass_lo_eq_zero.2 h.1).le)
  · filter_upwards [eventually_ge_atTop R] with x l
    exact ((σ.mass_iso h.2.loIso).ge.trans (m.le_rightLim l)).antisymm ((m.rightLim_le (lt_add_one x)).trans (σ.mass_lo_le ..))

theorem meas_univ (E : D) : σ.meas E univ = .ofReal (σ.mass E) := by rw [meas, StieltjesFunction.measure_univ _ (limits σ E).1 (limits σ E).2, sub_zero]

instance : IsFiniteMeasure (σ.meas E) := ⟨by simp [meas_univ]⟩

@[simp] theorem meas_real_univ (E : D) : (σ.meas E).real univ = σ.mass E := by simp [Measure.real, meas_univ]

theorem tendsto_mass_lo (θ : ℝ) (E : D) : Tendsto (fun a => σ.mass (σ.lo a E)) (𝓝[>] θ) (𝓝 ((σ.meas E).real (Iic θ))) := by
  have m := σ.monotone_mass_lo E
  rw [Measure.real, meas, StieltjesFunction.measure_Iic _ (limits σ E).1, sub_zero, Monotone.stieltjesFunction_eq,
    ENNReal.toReal_ofReal ((σ.mass_nonneg _).trans (m.le_rightLim le_rfl))]
  exact m.tendsto_rightLim θ

theorem meas_unique {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ θ, Tendsto (fun a => σ.mass (σ.lo a E)) (𝓝[>] θ) (𝓝 (μ.real (Iic θ)))) :
    σ.meas E = μ :=
  Measure.ext_of_Iic _ _ fun θ => measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _) |>.1 (tendsto_nhds_unique (σ.tendsto_mass_lo θ E) (h θ))

theorem meas_cuts (t : σ.Cuts θ A E B) : σ.meas E = σ.meas A + σ.meas B := σ.meas_unique fun a => by
  rw [measureReal_add_apply]; exact ((σ.tendsto_mass_lo a A).add (σ.tendsto_mass_lo a B)).congr fun b => (σ.mass_cuts (t.lo b)).symm

theorem meas_iso (e : A ≅ B) : σ.meas A = σ.meas B :=
  σ.meas_unique fun a => (σ.tendsto_mass_lo a B).congr fun b => (σ.mass_iso ((σ.loFunctor b).mapIso e)).symm

theorem meas_eq_zero : σ.meas E = 0 ↔ IsZero E := by
  rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, meas_real_univ, mass_eq_zero]

theorem meas_lo_le (θ : ℝ) (E : D) : σ.meas (σ.lo θ E) ≤ σ.meas E := σ.meas_cuts (σ.cuts θ E) ▸ Measure.le_add_right le_rfl

theorem meas_hi_le (θ : ℝ) (E : D) : σ.meas (σ.hi θ E) ≤ σ.meas E := σ.meas_cuts (σ.cuts θ E) ▸ Measure.le_add_left le_rfl

theorem ae_of_below (h : σ.below θ E) : ∀ᵐ t ∂σ.meas E, t ≤ θ := by
  have : (σ.meas E).real (Iic θ) = σ.mass E := tendsto_nhds_unique (σ.tendsto_mass_lo θ E)
    (tendsto_nhdsWithin_congr (fun a l => (σ.mass_iso (h.mono (le_of_lt l)).loIso).symm) tendsto_const_nhds)
  change σ.meas E (Iic θ)ᶜ = 0
  rw [← measureReal_eq_zero_iff, measureReal_compl measurableSet_Iic]; simp [this]

theorem ae_of_above (h : σ.above θ E) : ∀ᵐ t ∂σ.meas E, θ ≤ t := by
  have k (q : ℚ) : ∀ᵐ t ∂σ.meas E, q < θ → (q : ℝ) < t := eventually_imp_distrib_left.2 fun l => by
    have : (σ.meas E).real (Iic q) = 0 := tendsto_nhds_unique (σ.tendsto_mass_lo q E)
      (tendsto_const_nhds.congr' (eventually_of_mem (Ioc_mem_nhdsGT l) fun a l => (σ.mass_lo_eq_zero.2 (h.mono l.2)).symm))
    rw [measureReal_eq_zero_iff] at this
    simpa [ae_iff, Iic] using this
  filter_upwards [ae_all_iff.2 k] with t k using le_of_forall_rat_lt_imp_le fun q l => (k q l).le

theorem ae_of_between (h : σ.Between a b E) : ∀ᵐ t ∂σ.meas E, t ∈ Icc a b := (σ.ae_of_above h.1).and (σ.ae_of_below h.2)

theorem ae_abs_le (h : σ.Between (θ - w) (θ + w) E) : ∀ᵐ t ∂σ.meas E, |t - θ| ≤ w :=
  (σ.ae_of_between h).mono fun _ ⟨_, _⟩ => abs_le.2 ⟨by linarith, by linarith⟩

theorem integrable {V : Type*} [NormedAddCommGroup V] {f : ℝ → V} (h : Continuous f) (E : D) : Integrable f (σ.meas E) := by
  obtain ⟨R, -, k⟩ := σ.exists_between E
  rw [← Measure.restrict_eq_self_of_ae_mem (σ.ae_of_between k)]; exact h.integrableOn_Icc

theorem integral_cuts {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} (t : σ.Cuts θ A E B) (h : Continuous f) :
    ∫ t, f t ∂σ.meas E = ∫ t, f t ∂σ.meas A + ∫ t, f t ∂σ.meas B := by
  rw [σ.meas_cuts t, integral_add_measure (σ.integrable h A) (σ.integrable h B)]

theorem mass_mul_le_integral {f : ℝ → ℝ} {c : ℝ} (h : Integrable f (σ.meas E)) (k : ∀ᵐ t ∂σ.meas E, c ≤ f t) : σ.mass E * c ≤ ∫ t, f t ∂σ.meas E := by
  simpa using integral_mono_ae (integrable_const c) h k

private theorem near (h : σ.Between (θ - w) (θ + w) E) :
    ‖∫ t, Complex.exp (t * Complex.I) ∂σ.meas E - σ.mass E * Complex.exp (θ * Complex.I)‖ ≤ w * σ.mass E := by
  have := norm_integral_le_of_norm_le_const (μ := σ.meas E) (f := fun t => Complex.exp (t * Complex.I) - Complex.exp (θ * Complex.I)) (C := w) ?_
  · rw [integral_sub (σ.integrable (by fun_prop) E) (integrable_const _)] at this; simpa using this
  filter_upwards [σ.ae_abs_le h] with t l
  rw [show Complex.exp (t * .I) - Complex.exp (θ * .I) = (Complex.exp (.I * (t - θ : ℝ)) - 1) * Complex.exp (θ * .I) by
    rw [sub_mul, ← Complex.exp_add]; push_cast; ring_nf, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans l

theorem Z_eq_integral (E : D) : σ.Z E = ∫ t, Complex.exp (t * Complex.I) ∂σ.meas E := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun w => 2 * w * σ.mass E)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT pi_div_two_pos] with w ⟨p, q⟩
  refine σ.le_mass_of_thin (φ := fun E => ‖σ.Z E - ∫ t, Complex.exp (t * Complex.I) ∂σ.meas E‖) p (fun _ A E B t => ?_) (fun θ E h => ?_) E
  · rw [σ.additive t.1, σ.integral_cuts t (by fun_prop), add_sub_add_comm]; exact norm_add_le ..
  have h : σ.Between (θ - w) (θ + w) E := h.mono
  have m := σ.mass_nonneg E
  have : ‖σ.Z E - σ.mass E * Complex.exp (θ * Complex.I)‖ ≤ w * σ.mass E := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [show ‖σ.Z E - σ.mass E * Complex.exp (θ * Complex.I)‖ ^ 2 = ‖σ.Z E‖ ^ 2 + σ.mass E ^ 2 - 2 * σ.mass E * σ.proj θ E by
      simp [Complex.sq_norm, Complex.normSq_apply, proj]; linear_combination σ.mass E ^ 2 * cos_sq_add_sin_sq θ]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (σ.norm_Z_le E) 2, mul_le_mul_of_nonneg_left (σ.mass_mul_cos_le' h p.le q) m,
      mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := w)) (sq_nonneg (σ.mass E))]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (σ.mass E * Complex.exp (θ * Complex.I)) _).trans ?_
  rw [norm_sub_rev (_ * _)]; linarith [near σ h]

theorem norm_Z_sub_le (h : σ.Between (θ - w) (θ + w) E) : ‖σ.Z E - σ.mass E * Complex.exp (θ * Complex.I)‖ ≤ w * σ.mass E :=
  σ.Z_eq_integral E ▸ near σ h

theorem proj_eq_integral (θ : ℝ) (E : D) : σ.proj θ E = ∫ t, cos (t - θ) ∂σ.meas E := by
  rw [proj_eq_re, Z_eq_integral, ← integral_const_mul]
  refine (integral_re (𝕜 := ℂ) (σ.integrable (by fun_prop) E)).symm.trans (integral_congr_ae (.of_forall fun t => ?_))
  simp [Complex.exp_re, Complex.exp_im, cos_sub]; ring

theorem mass_mul_cos_le (h : σ.Between (θ - w) (θ + w) E) (l : w ≤ π) : σ.mass E * cos w ≤ σ.proj θ E :=
  σ.proj_eq_integral θ E ▸ σ.mass_mul_le_integral (σ.integrable (by fun_prop) E)
    ((σ.ae_abs_le h).mono fun t k => cos_abs (t - θ) ▸ cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) l k)

theorem isZero_of_ae (h : ∀ᵐ _ ∂σ.meas E, False) : IsZero E := σ.meas_eq_zero.1 (by simpa using h)

theorem above_of_ae (h : ∀ᵐ t ∂σ.meas E, θ < t) : σ.above θ E := isZero_lo.1 <| σ.isZero_of_ae <| by
  filter_upwards [ae_mono (σ.meas_lo_le θ E) h, σ.ae_of_below (σ.below_lo θ E)] with t p q using q.not_gt p

theorem below_of_forall_gt (h : ∀ a > θ, σ.below a E) : σ.below θ E := by
  rw [← isZero_hi]; by_contra n
  obtain ⟨z, t, ⟨p, q⟩, e⟩ := σ.proj_sector ((h (θ + π / 2) (by angles)).between_hi θ) n
  obtain ⟨-, s, ⟨p', q'⟩, e'⟩ := σ.proj_sector ((h ((θ + t) / 2) (by angles)).between_hi θ) n
  exact (cos_lt_cos_of_nonneg_of_le_pi (by angles) (by angles) (by angles)).ne (mul_left_cancel₀ z.ne' ((e θ).symm.trans (e' θ)))

theorem below_iff_ae : σ.below θ E ↔ ∀ᵐ t ∂σ.meas E, t ≤ θ :=
  ⟨σ.ae_of_below, fun h => σ.below_of_forall_gt fun a l => isZero_hi.1 <| σ.isZero_of_ae <| by
    filter_upwards [ae_mono (σ.meas_hi_le a E) h, σ.ae_of_above (σ.above_hi a E)] with t p q using (q.trans p).not_gt l⟩

theorem countable_atoms (E : D) : {θ | σ.meas E {θ} ≠ 0}.Countable := by
  simpa [pos_iff_ne_zero] using Measure.countable_meas_level_set_pos (μ := σ.meas E) measurable_id

theorem ae_no_atom (E : D) : ∀ᵐ θ, σ.meas E {θ} = 0 := (σ.countable_atoms E).measure_zero _

theorem restrict_Ioi (θ : ℝ) (E : D) : (σ.meas (σ.hi θ E)).restrict (Ioi θ) = (σ.meas E).restrict (Ioi θ) := by
  have : σ.meas (σ.lo θ E) (Ioi θ) = 0 := compl_Iic (a := θ) ▸ σ.ae_of_below (σ.below_lo θ E)
  rw [σ.meas_cuts (σ.cuts θ E), Measure.restrict_add, Measure.restrict_eq_zero.2 this, zero_add]

theorem restrict_Iio (θ : ℝ) (E : D) : (σ.meas (σ.lo θ E)).restrict (Iio θ) = (σ.meas E).restrict (Iio θ) := by
  have : σ.meas (σ.hi θ E) (Iio θ) = 0 := compl_Ici (a := θ) ▸ σ.ae_of_above (σ.above_hi θ E)
  rw [σ.meas_cuts (σ.cuts θ E), Measure.restrict_add, Measure.restrict_eq_zero.2 this, add_zero]

theorem meas_lo_mem (θ : ℝ) (E : D) : σ.meas (σ.lo θ E) ∈ Icc ((σ.meas E).restrict (Iio θ)) ((σ.meas E).restrict (Iic θ)) :=
  ⟨σ.restrict_Iio θ E ▸ Measure.restrict_le_self,
    (Measure.restrict_eq_self_of_ae_mem (s := Iic θ) (σ.ae_of_below (σ.below_lo θ E))).ge.trans (Measure.restrict_mono le_rfl (σ.meas_lo_le θ E))⟩

theorem meas_hi_mem (θ : ℝ) (E : D) : σ.meas (σ.hi θ E) ∈ Icc ((σ.meas E).restrict (Ioi θ)) ((σ.meas E).restrict (Ici θ)) :=
  ⟨σ.restrict_Ioi θ E ▸ Measure.restrict_le_self,
    (Measure.restrict_eq_self_of_ae_mem (s := Ici θ) (σ.ae_of_above (σ.above_hi θ E))).ge.trans (Measure.restrict_mono le_rfl (σ.meas_hi_le θ E))⟩

theorem meas_lo (h : σ.meas E {θ} = 0) : σ.meas (σ.lo θ E) = (σ.meas E).restrict (Iic θ) :=
  (σ.meas_lo_mem θ E).2.antisymm (Measure.restrict_congr_set (Iio_ae_eq_Iic' h) ▸ (σ.meas_lo_mem θ E).1)

theorem meas_hi (h : σ.meas E {θ} = 0) : σ.meas (σ.hi θ E) = (σ.meas E).restrict (Ioi θ) :=
  (σ.meas_hi_mem θ E).1.antisymm' (Measure.restrict_congr_set (Ioi_ae_eq_Ici' h) ▸ (σ.meas_hi_mem θ E).2)

theorem Z_lo (h : σ.meas E {θ} = 0) : σ.Z (σ.lo θ E) = ∫ t in Iic θ, Complex.exp (t * Complex.I) ∂σ.meas E := by rw [Z_eq_integral, σ.meas_lo h]

private theorem mass_mem {s t : Set ℝ} (h : σ.meas A ∈ Icc ((σ.meas E).restrict s) ((σ.meas E).restrict t)) :
    σ.mass A ∈ Icc ((σ.meas E).real s) ((σ.meas E).real t) := by
  rw [← meas_real_univ]
  exact ⟨ENNReal.toReal_mono (measure_ne_top _ _) (by simpa using h.1 univ), ENNReal.toReal_mono (measure_ne_top _ _) (by simpa using h.2 univ)⟩

theorem mass_lo_mem (θ : ℝ) (E : D) : σ.mass (σ.lo θ E) ∈ Icc ((σ.meas E).real (Iio θ)) ((σ.meas E).real (Iic θ)) := mass_mem σ (σ.meas_lo_mem θ E)

theorem mass_hi_mem (θ : ℝ) (E : D) : σ.mass (σ.hi θ E) ∈ Icc ((σ.meas E).real (Ioi θ)) ((σ.meas E).real (Ici θ)) := mass_mem σ (σ.meas_hi_mem θ E)

theorem meas_map {F : D → D'} {z : ℂ} (h : ∀ ⦃θ A E B⦄, σ.Cuts θ A E B → τ.Cuts (θ + a) (F A) (F E) (F B)) (k : ∀ E, τ.Z (F E) = z * σ.Z E) (E : D) :
    τ.meas (F E) = ‖z‖₊ • (σ.meas E).map (· + a) := τ.meas_unique fun θ => by
  have : Tendsto (· - a) (𝓝[>] θ) (𝓝[>] (θ - a)) := (continuous_sub_right a).continuousWithinAt.tendsto_nhdsWithin fun _ => by simp
  rw [measureReal_nnreal_smul_apply, map_measureReal_apply (by fun_prop) measurableSet_Iic, preimage_add_const_Iic]
  refine (((σ.tendsto_mass_lo _ E).comp this).const_mul _).congr fun b => ?_
  simpa [σ.mass_map h k] using (τ.mass_iso (h (σ.cuts (b - a) E)).loIso).symm

theorem meas_shift (E : D) (n : ℤ) : σ.meas (E⟦n⟧) = (σ.meas E).map (· - n * π) := by
  simpa [sub_eq_add_neg] using σ.meas_map (τ := σ) (F := (·⟦n⟧)) (a := -(n * π)) (z := (-1) ^ n.natAbs) (fun _ _ _ _ t => t.shift n)
    (fun E => by simp [σ.additive.shift, Units.smul_def]) E

@[simp] theorem mass_shift (E : D) (n : ℤ) : σ.mass (E⟦n⟧) = σ.mass E := by
  rw [← meas_real_univ, meas_shift, map_measureReal_apply (by fun_prop) .univ]; simp

end RamanujanBound.Stability
