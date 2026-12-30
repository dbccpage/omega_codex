import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.TestFunctions

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped ContDiff FourierTransform BoundedContinuousFunction Real NNReal ENNReal

namespace FontaineMazurTheory.Zeros.Spectrum

structure HasOrderOne (T : (ℝ → ℂ) → ℂ) : Prop where
  add : ∀ {g h}, IsComplexTest g → IsComplexTest h → T (g + h) = T g + T h
  smul : ∀ {g}, IsComplexTest g → ∀ c : ℂ, T (c • g) = c * T g
  bound : ∀ {q}, IsComplexTest q → ∃ C, ∀ k M, ContDiff ℝ ∞ k → (∀ u, ‖k u‖ ≤ M * |u|) → ‖T (k * q)‖ ≤ C * M

def Tempered (Z : Measure ℝ) : Prop := Integrable (fun t => ((1 + |t|) ^ 4)⁻¹) Z

variable {T : (ℝ → ℂ) → ℂ} {q k : ℝ → ℂ} {Z : Measure ℝ}

theorem Tempered.integrable_fourier (hZ : Tempered Z) (hq : IsComplexTest q) : Integrable (𝓕 q) Z :=
  let ⟨C, hC⟩ := hq.exists_decay 4
  (hZ.mul_const C).mono' hq.continuous_fourier.aestronglyMeasurable (.of_forall fun t => (le_inv_mul_iff₀ (by positivity)).2 (hC t))

theorem Tempered.isFiniteMeasureOnCompacts (hZ : Tempered Z) : IsFiniteMeasureOnCompacts Z := by
  refine ⟨fun S hS => ?_⟩
  obtain ⟨R, pos, hR⟩ := hS.isBounded.exists_pos_norm_le
  refine (measure_mono fun t ht => ?_).trans_lt (hZ.measure_ge_lt_top (ε := ((1 + R) ^ 4)⁻¹) (by positivity))
  have : |t| ≤ R := hR t ht
  change (_ : ℝ) ≤ _
  gcongr

namespace HasOrderOne

theorem split (hT : HasOrderOne T) (hq : IsComplexTest q) (hk : ContDiff ℝ ∞ k) (c : ℂ) :
    T (k * q) = T ((fun u => k u - c) * q) + c * T q := by
  rw [← hT.smul hq, ← hT.add (hq.mul_left (by fun_prop)) (hq.smul c)]
  exact congrArg T (funext fun u => by simp [sub_mul])

theorem exists_extension (hT : HasOrderOne T) (hq : IsComplexTest q) : ∃ β : (ℝ →ᵇ ℂ) →L[ℂ] ℂ,
    ∀ k (f : ℝ →ᵇ ℂ), ContDiff ℝ ∞ k → (∀ u : ℝ, u * f u = k u - k 0) → T (k * q) = β f + k 0 * T q := by
  obtain ⟨C, hC⟩ := hT.bound hq
  have add (f g : ℝ →ᵇ ℂ) : ofReal * ⇑(f + g) = ofReal * f + ofReal * g := mul_add ofReal f g
  have smul (c : ℂ) (f : ℝ →ᵇ ℂ) : ofReal * ⇑(c • f) = c • (ofReal * f) := mul_smul_comm c ofReal f
  let S : Submodule ℂ (ℝ →ᵇ ℂ) :=
    { carrier := {f | ContDiff ℝ ∞ (ofReal * ⇑f)}
      zero_mem' := show ContDiff ℝ ∞ (ofReal * 0) by rw [mul_zero]; exact contDiff_const
      add_mem' := fun {f g} hf hg => show ContDiff ℝ ∞ _ by rw [add]; exact ContDiff.add hf hg
      smul_mem' := fun c f hf => show ContDiff ℝ ∞ _ by rw [smul]; exact ContDiff.const_smul c hf }
  let l : S →ₗ[ℂ] ℂ :=
    { toFun := fun f => T (ofReal * f.1 * q)
      map_add' := fun f g => by rw [Submodule.coe_add, add, add_mul, hT.add (hq.mul_left f.2) (hq.mul_left g.2)]
      map_smul' := fun c f => by rw [Submodule.coe_smul, smul, smul_mul_assoc, hT.smul (hq.mul_left f.2)]; rfl }
  obtain ⟨β, eq, -⟩ := exists_extension_norm_eq S (l.mkContinuous C fun f => hC _ _ f.2 fun u =>
    (norm_mul_le_of_le (norm_real u).le (f.1.norm_coe_le_norm u)).trans_eq (mul_comm _ _))
  refine ⟨β, fun k f hk hf => ?_⟩
  replace hf : ofReal * f = fun u => k u - k 0 := funext hf
  rw [hT.split hq hk (k 0), ← hf, eq ⟨f, show ContDiff ℝ ∞ _ by rw [hf]; fun_prop⟩]
  rfl

theorem integral_fourier_mul_apply_wave_mul (hT : HasOrderOne T) (hq : IsComplexTest q) : (Continuous fun t => T (realLineCharacter t * q)) ∧
    ∀ {k}, IsComplexTest k → (Integrable fun t => 𝓕 k t * T (realLineCharacter t * q)) ∧ ∫ t, 𝓕 k t * T (realLineCharacter t * q) = T (k * q) := by
  obtain ⟨β, hβ⟩ := hT.exists_extension hq
  have small (a b u : ℝ) : ‖∫ s in a..b, realLineCharacter s u‖ ≤ |b - a| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => (norm_realLineCharacter s u).le
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ →ᵇ ℂ, ∀ t u, c t u = ∫ s in 0..t, realLineCharacter s u :=
    ⟨fun t => .ofNormedAddCommGroup _ (by fun_prop) _ (small 0 t), fun _ _ => rfl⟩
  have bound (t) : ‖c t‖ ≤ 1 + |t| := (BoundedContinuousFunction.norm_le (by positivity)).2 fun u => by grw [hc, small]; simp
  have continuous : Continuous c := by
    refine (LipschitzWith.mk_one fun s t => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun u => ?_).continuous
    have : Continuous fun s => realLineCharacter s u := by fun_prop
    rw [hc, hc, dist_eq_norm, intervalIntegral.integral_interval_sub_left (this.intervalIntegrable ..) (this.intervalIntegrable ..)]
    exact small ..
  have value (t u : ℝ) : u * (2 * π * I * c t u) = realLineCharacter t u - 1 := by
    obtain rfl | ne := eq_or_ne u 0
    · simp
    have eq (s : ℝ) : realLineCharacter s u = exp (u * (2 * π * I) * s) := by rw [realLineCharacter]; push_cast; ring_nf
    simp only [hc, eq]
    rw [integral_exp_mul_complex (by simpa), ← mul_assoc, mul_div_cancel₀ _ (by simpa)]
    simp
  let γ := (2 * π * I) • β
  have eq (t : ℝ) : T (realLineCharacter t * q) = γ (c t) + T q := by
    simpa [γ] using hβ _ ((2 * π * I) • c t) (contDiff_oscillation t) (by simpa using value t)
  simp only [eq, mul_add]
  refine ⟨by fun_prop, fun {k} hk => ?_⟩
  have := hk.continuous_fourier
  have integrable : Integrable fun t => 𝓕 k t • c t := (hk.integrable_pow_mul 1).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t => by grw [norm_smul, bound, pow_one, mul_comm])
  have first := γ.integrable_comp integrable
  have comm := γ.integral_comp_comm integrable
  simp only [map_smul, smul_eq_mul] at first comm
  refine ⟨first.add (hk.integrable_fourier.mul_const _), ?_⟩
  rw [integral_add first (hk.integrable_fourier.mul_const _), comm, integral_mul_const, hk.integral_fourier,
    hβ k ((2 * π * I) • ∫ t, 𝓕 k t • c t) hk.1 fun u => ?_, map_smul]
  · rfl
  have comm := (BoundedContinuousFunction.evalCLM ℂ u).integral_comp_comm integrable
  simp only [map_smul, BoundedContinuousFunction.evalCLM_apply, smul_eq_mul] at comm
  rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, ← comm, ← integral_const_mul, ← integral_const_mul, ← hk.inversion u,
    ← hk.integral_fourier, ← integral_sub (hk.integrable_fourier.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t => (norm_realLineCharacter t u).le)) hk.integrable_fourier]
  congr with t
  linear_combination 𝓕 k t * value t u

end HasOrderOne

theorem integral_withDensity_ofReal {w : ℝ → ℝ} (hw : Measurable w) (h0 : ∀ t, 0 ≤ w t) (μ : Measure ℝ) (f : ℝ → ℂ) :
    ∫ t, f t ∂μ.withDensity (fun t => .ofReal (w t)) = ∫ t, w t * f t ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [h0]

theorem exists_weak_limit {ρ : ℕ → ℝ → ℝ} (measurable : ∀ n, Measurable (ρ n)) (h0 : ∀ n t, 0 ≤ ρ n t) {C : ℝ≥0}
    (le : ∀ n, ∫⁻ t, .ofReal (ρ n t / (1 + |t|) ^ 3) ≤ C) : ∃ Z, Tempered Z ∧
    ∀ {k}, IsComplexTest k → ∀ {y}, Tendsto (fun n => ∫ t, 𝓕 k t * ρ n t) atTop (𝓝 y) → y = ∫ t, 𝓕 k t ∂Z := by
  let ν (n : ℕ) : Measure ℝ := volume.withDensity fun t => .ofReal (ρ n t / (1 + |t|) ^ 4)
  have tail (n j : ℕ) {A : Set ℝ} (hA : ∀ t ∈ A, (j : ℝ) ≤ |t|) : ν n A ≤ (1 / (j + 1) * C : ℝ≥0) := by
    grw [withDensity_apply', ENNReal.coe_mul, ← le n, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine (setLIntegral_mono (by fun_prop) fun t ht => ?_).trans (setLIntegral_le_lintegral A _)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), pow_succ, ← div_div, ← one_div_mul_eq_div]
    have := h0 n t
    push_cast
    gcongr ENNReal.ofReal (1 / ?_ * _)
    linarith [hA t ht]
  have total (n) : ν n univ ≤ C := by simpa using tail n 0 (A := univ) (by simp)
  let μ (n) : FiniteMeasure ℝ := ⟨ν n, ⟨(total n).trans_lt ENNReal.coe_lt_top⟩⟩
  obtain ⟨m, -, limit⟩ := (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (u := fun j => 1 / (j + 1) * C) C
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C) (fun j => isCompact_closedBall (0 : ℝ) j)
    (.inl inferInstance)).ultrafilter_le_nhds' ((Ultrafilter.of atTop).map μ) <| Ultrafilter.mem_map.2 <| univ_mem' fun n =>
      ⟨ENNReal.toNNReal_mono ENNReal.coe_ne_top (total n), fun j =>
        ENNReal.toNNReal_mono ENNReal.coe_ne_top (tail n j fun t ht => le_of_lt (by simpa using ht))⟩
  refine ⟨(m : Measure ℝ).withDensity fun t => .ofReal ((1 + |t|) ^ 4), ?_, fun {k} hk y hy => ?_⟩
  · refine (integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)).2
      ((integrable_const 1).congr (.of_forall fun t => ?_))
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), inv_mul_cancel₀ (by positivity)]
  obtain ⟨B, hB⟩ := hk.exists_decay 4
  have := hk.continuous_fourier
  rw [integral_withDensity_ofReal (by fun_prop) fun _ => by positivity]
  refine tendsto_nhds_unique ((hy.mono_left (Ultrafilter.of_le _)).congr fun n => ?_)
    ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ (μs := μ)).1 limit
      (.ofNormedAddCommGroup (fun t => ((1 + |t|) ^ 4 : ℝ) * 𝓕 k t) (by fun_prop) B fun t => by
        grw [norm_mul, Complex.norm_of_nonneg (by positivity), hB]))
  refine Eq.trans ?_ (integral_withDensity_ofReal (by fun_prop) (fun t => div_nonneg (h0 n t) (by positivity)) _ _).symm
  congr with t
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ (by positivity), mul_comm]

theorem peetre_inequality (t y : ℝ) : 1 + |t - y| ≤ (1 + |y|) * (1 + |t|) := by
  nlinarith [abs_sub t y, abs_nonneg t, abs_nonneg y]

theorem exists_lintegral_le {φ : ℝ → ℝ} (hφ : Measurable φ) (φ0 : ∀ t, 0 ≤ φ t) (ne : ¬φ =ᵐ[volume] 0) (B : ℝ) :
    ∃ C : ℝ≥0, ∀ ρ : ℝ → ℝ, Measurable ρ → (∀ t, 0 ≤ ρ t) →
      (∀ s, (Integrable fun t => φ (t - s) * ρ t) ∧ ∫ t, φ (t - s) * ρ t ≤ B * (1 + |s|)) →
      ∫⁻ t, .ofReal (ρ t / (1 + |t|) ^ 3) ≤ C := by
  have pos : ∫⁻ y, .ofReal (φ y / (1 + |y|) ^ 3) ≠ 0 := fun zero => ne <| by
    filter_upwards [(lintegral_eq_zero_iff (by fun_prop)).1 zero] with y hy
    exact le_antisymm (by simpa using (div_le_iff₀ (by positivity)).1 (ENNReal.ofReal_eq_zero.1 hy)) (φ0 y)
  have finite := (integrable_inv_sq.const_mul B).lintegral_lt_top.ne
  obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.1 (ENNReal.div_ne_top finite pos)
  refine ⟨C, fun ρ hρ ρ0 le => le_of_le_of_eq ((ENNReal.le_div_iff_mul_le (.inl pos) (.inr finite)).2 ?_) hC.symm⟩
  rw [← lintegral_lintegral_mul (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫⁻ t, ∫⁻ s, .ofReal (φ (t - s) * ρ t / (1 + |s|) ^ 3) := lintegral_mono fun t => by
        refine (lintegral_mono fun y => ?_).trans_eq (lintegral_sub_left_eq_self _ t)
        have := φ0 y
        have := ρ0 t
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm, div_mul_div_comm, ← mul_pow, sub_sub_cancel]
        gcongr
        exact peetre_inequality t y
    _ ≤ _ := by
        rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
        refine lintegral_mono fun s => ?_
        grw [← ofReal_integral_eq_lintegral_ofReal ((le s).1.div_const _)
          (.of_forall fun t => div_nonneg (mul_nonneg (φ0 _) (ρ0 _)) (by positivity)), integral_div, (le s).2]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by field))

theorem HasOrderOne.exists_measure (hT : HasOrderOne T) (positive : ∀ {q}, IsConvSquare q → T q = ‖T q‖) :
    ∃ Z, Tempered Z ∧ ∀ {k}, IsComplexTest k → T k = ∫ t, 𝓕 k t ∂Z := by
  obtain ⟨q, hq, one⟩ := exists_isConvSquare
  obtain ⟨L, hL⟩ := hq.test.1.lipschitzWith_of_hasCompactSupport hq.test.2 (by simp)
  let Q (n : ℕ) (u : ℝ) := q (u / (n + 1))
  have hQ (n) : IsConvSquare (Q n) := hq.comp_div (by positivity)
  have near (n : ℕ) (u : ℝ) : ‖Q n u - 1‖ ≤ L * (1 / (n + 1)) * |u| := by
    grw [← one, hL.norm_sub_le, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos (n.cast_add_one_pos (α := ℝ)), mul_assoc,
      one_div_mul_eq_div]
  have real (n t) := (positive ((hQ n).realLineCharacter_mul t)).symm
  have commutes (n) := hT.integral_fourier_mul_apply_wave_mul (hQ n).test
  obtain ⟨B, hB⟩ := hT.bound hq.test
  obtain ⟨C, hC⟩ := exists_lintegral_le hq.test.continuous_fourier.norm.measurable (fun _ => norm_nonneg _)
    (fun zero => one_ne_zero (one.symm.trans (hq.test.integral_fourier.symm.trans
      (integral_eq_zero_of_ae (zero.mono fun _ => norm_eq_zero.1))))) (|B| * (L + 2 * π) + ‖T q‖)
  obtain ⟨Z, hZ, limit⟩ := exists_weak_limit (fun n => (commutes n).1.norm.measurable) (fun _ _ => norm_nonneg _) fun n =>
    hC _ (commutes n).1.norm.measurable (fun _ => norm_nonneg _) fun s => by
      obtain ⟨integrable, eq⟩ := (commutes n).2 (hq.realLineCharacter_mul s).test
      simp only [fourier_realLineCharacter_mul] at integrable eq
      refine ⟨by simpa using integrable.norm, ?_⟩
      have smooth : ContDiff ℝ ∞ (realLineCharacter s * Q n) := ((hQ n).realLineCharacter_mul s).test.1
      have small := hB _ (L + 2 * π * |s|) (smooth.sub (contDiff_const (c := 1))) fun u => by
        have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_self zero_le_one (by simp)
        grw [norm_sub_le_norm_sub_add_norm_sub _ (realLineCharacter s u), Pi.mul_apply, ← mul_sub_one, norm_mul, norm_realLineCharacter, near,
          norm_wave_sub_one_le, this]
        linarith
      refine (re_le_norm (ofReal _)).trans ?_
      simp only [← integral_complex_ofReal, ofReal_mul, real, ← hq.fourier_eq]
      grw [eq, mul_right_comm, hT.split hq.test smooth 1, norm_add_le, small, one_mul]
      have : B * (L + 2 * π * |s|) ≤ |B| * (L + 2 * π * |s|) := by gcongr; exact le_abs_self B
      have : 0 ≤ |B| * (L * |s| + 2 * π) + ‖T q‖ * |s| := by positivity
      linarith
  refine ⟨Z, hZ, fun {k} hk => limit hk ?_⟩
  obtain ⟨A, hA⟩ := hT.bound hk
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L : ℝ)).const_mul A))
  simp only [real]
  rw [((commutes n).2 hk).2, mul_comm k, hT.split hk (hQ n).test.1 1, one_mul, add_sub_cancel_right]
  exact hA _ _ ((hQ n).test.1.sub contDiff_const) (near n)

end FontaineMazurTheory.Zeros.Spectrum
