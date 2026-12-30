import Mathlib

noncomputable section

open MeasureTheory Complex Set Filter Topology
open scoped ContDiff FourierTransform ComplexConjugate SchwartzMap Real

namespace FontaineMazurTheory.Zeros.Spectrum

structure IsComplexTest (g : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  hasCompactSupport : HasCompactSupport g

def realLineCharacter (t u : ℝ) : ℂ := exp ((2 * π * t * u : ℝ) * I)

def adj (g : ℝ → ℂ) (u : ℝ) : ℂ := conj (g (-u))

def lineConv (g h : ℝ → ℂ) (u : ℝ) : ℂ := ∫ v, g v * h (u - v)

variable {g h : ℝ → ℂ} {R : ℝ}

@[local fun_prop] theorem contDiff_ofReal' : ContDiff ℝ ∞ ofReal := ofRealCLM.contDiff

@[fun_prop] theorem contDiff_oscillation (t : ℝ) : ContDiff ℝ ∞ (realLineCharacter t) := by unfold realLineCharacter; fun_prop

@[fun_prop] theorem continuous_realLineCharacter {X : Type*} [TopologicalSpace X] {t u : X → ℝ} (ht : Continuous t) (hu : Continuous u) :
    Continuous fun x => realLineCharacter (t x) (u x) := by unfold realLineCharacter; fun_prop

@[simp] theorem norm_realLineCharacter (t u : ℝ) : ‖realLineCharacter t u‖ = 1 := norm_exp_ofReal_mul_I _

@[simp] theorem realLineCharacter_zero (t : ℝ) : realLineCharacter t 0 = 1 := by simp [realLineCharacter]

theorem realLineCharacter_congr {t u t' u' : ℝ} (h : t * u = t' * u') : realLineCharacter t u = realLineCharacter t' u' := by simp only [realLineCharacter, mul_assoc, h]

theorem wave_mul_wave {t u t' u' t'' u'' : ℝ} (h : t * u + t' * u' = t'' * u'') : realLineCharacter t u * realLineCharacter t' u' = realLineCharacter t'' u'' := by
  simp only [realLineCharacter, ← exp_add, ← add_mul, ← ofReal_add, mul_assoc, ← mul_add, h]

theorem conj_realLineCharacter (t u : ℝ) : conj (realLineCharacter t u) = realLineCharacter t (-u) := by simp [realLineCharacter, ← exp_conj, conj_ofNat]

theorem norm_wave_sub_one_le (t u : ℝ) : ‖realLineCharacter t u - 1‖ ≤ 2 * π * |t| * |u| := by
  rw [realLineCharacter, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simp [abs_of_pos Real.pi_pos])

theorem fourier_eq_integral_wave_mul (g : ℝ → ℂ) (t : ℝ) : 𝓕 g t = ∫ u, realLineCharacter (-t) u * g u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr with u
  rw [realLineCharacter, smul_eq_mul]
  ring_nf

theorem fourier_realLineCharacter_mul (g : ℝ → ℂ) (s t : ℝ) : 𝓕 (realLineCharacter s * g) t = 𝓕 g (t - s) := by
  simp only [fourier_eq_integral_wave_mul, Pi.mul_apply, ← mul_assoc]
  congr with u
  rw [wave_mul_wave (t'' := -(t - s)) (u'' := u) (by ring)]

theorem fourier_adj (g : ℝ → ℂ) (t : ℝ) : 𝓕 (adj g) t = conj (𝓕 g t) := by
  rw [fourier_eq_integral_wave_mul, fourier_eq_integral_wave_mul, ← integral_conj, ← integral_neg_eq_self]
  simp [adj, conj_realLineCharacter]

theorem fourier_comp_div (g : ℝ → ℂ) (hR : 0 < R) (t : ℝ) : 𝓕 (fun u => g (u / R)) t = R * 𝓕 g (R * t) := by
  have := Measure.integral_comp_div (fun u => realLineCharacter (-(R * t)) u * g u) R
  rw [abs_of_pos hR, real_smul] at this
  rw [fourier_eq_integral_wave_mul, fourier_eq_integral_wave_mul, ← this]
  congr with u
  exact congrArg (· * _) (realLineCharacter_congr (by field))

theorem integrable_inv_sq : Integrable fun t : ℝ => ((1 + |t|) ^ 2)⁻¹ :=
  (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).congr (.of_forall fun t => by
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.norm_eq_abs])

namespace IsComplexTest

theorem of_bump (b : ContDiffBump (0 : ℝ)) : IsComplexTest fun u => b u :=
  ⟨contDiff_ofReal'.comp b.contDiff, b.hasCompactSupport.comp_left ofReal_zero⟩

protected theorem continuous (hg : IsComplexTest g) : Continuous g := hg.1.continuous

protected theorem integrable (hg : IsComplexTest g) : Integrable g := hg.continuous.integrable_of_hasCompactSupport hg.2

theorem add (hg : IsComplexTest g) (hh : IsComplexTest h) : IsComplexTest (g + h) := ⟨hg.1.add hh.1, hg.2.add hh.2⟩

theorem mul_left (hg : IsComplexTest g) (hh : ContDiff ℝ ∞ h) : IsComplexTest (h * g) := ⟨hh.mul hg.1, hg.2.mul_left⟩

theorem smul (hg : IsComplexTest g) (c : ℂ) : IsComplexTest (c • g) := hg.mul_left contDiff_const

theorem comp_div (hg : IsComplexTest g) (hR : R ≠ 0) : IsComplexTest fun u => g (u / R) :=
  ⟨hg.1.comp (by fun_prop), hg.2.comp_homeomorph (.mulRight₀ R⁻¹ (inv_ne_zero hR))⟩

protected theorem star (hg : IsComplexTest g) : IsComplexTest (star g) :=
  ⟨conjCLE.contDiff.comp hg.1, hg.2.comp_left (star_zero ℂ)⟩

theorem comp_neg (hg : IsComplexTest g) : IsComplexTest fun u => g (-u) :=
  ⟨hg.1.comp contDiff_neg, hg.2.comp_homeomorph (.neg ℝ)⟩

protected theorem adj (hg : IsComplexTest g) : IsComplexTest (adj g) := hg.comp_neg.star

protected theorem lineConv (hg : IsComplexTest g) (hh : IsComplexTest h) : IsComplexTest (lineConv g h) :=
  ⟨hh.2.contDiff_convolution_right (.mul ℝ ℂ) hg.integrable.locallyIntegrable hh.1, hg.2.convolution (.mul ℝ ℂ) hh.2⟩

theorem fourier_lineConv (hg : IsComplexTest g) (hh : IsComplexTest h) (t : ℝ) : 𝓕 (lineConv g h) t = 𝓕 g t * 𝓕 h t :=
  Real.fourier_mul_convolution_eq hg.integrable hh.integrable t

theorem fourier_square (hg : IsComplexTest g) (t : ℝ) : 𝓕 (lineConv g (adj g)) t = (‖𝓕 g t‖ ^ 2 : ℝ) := by
  rw [hg.fourier_lineConv hg.adj, fourier_adj, mul_conj', ofReal_pow]

theorem continuous_fourier (hg : IsComplexTest g) : Continuous (𝓕 g) := (𝓕 (hg.2.toSchwartzMap hg.1)).continuous

theorem integrable_fourier (hg : IsComplexTest g) : Integrable (𝓕 g) := (𝓕 (hg.2.toSchwartzMap hg.1)).integrable

theorem exists_decay (hg : IsComplexTest g) (n : ℕ) : ∃ C, ∀ t, (1 + |t|) ^ n * ‖𝓕 g t‖ ≤ C := by
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl (𝓕 (hg.2.toSchwartzMap hg.1))
  simp only [norm_iteratedFDeriv_zero] at this
  exact ⟨_, this⟩

theorem integrable_pow_mul (hg : IsComplexTest g) (n : ℕ) : Integrable fun t => (1 + |t|) ^ n * ‖𝓕 g t‖ := by
  obtain ⟨C, hC⟩ := hg.exists_decay (n + 2)
  have := hg.continuous_fourier
  refine (integrable_inv_sq.const_mul C).mono' (by fun_prop) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), le_mul_inv_iff₀ (by positivity), mul_right_comm, ← pow_add]
  exact hC t

theorem inversion (hg : IsComplexTest g) (u : ℝ) : ∫ t, 𝓕 g t * realLineCharacter t u = g u := by
  rw [← hg.integrable.fourierInv_fourier_eq hg.integrable_fourier hg.continuous.continuousAt, Real.fourierInv_eq_fourier_neg,
    fourier_eq_integral_wave_mul]
  congr with t
  rw [mul_comm, realLineCharacter_congr (t' := - -u) (u' := t) (by ring)]

theorem integral_fourier (hg : IsComplexTest g) : ∫ t, 𝓕 g t = g 0 := by simpa using hg.inversion 0

end IsComplexTest

theorem lineConv_wave_mul_adj (g : ℝ → ℂ) (t : ℝ) : lineConv (realLineCharacter t * g) (adj (realLineCharacter t * g)) = realLineCharacter t * lineConv g (adj g) := by
  ext u
  simp only [lineConv, adj, Pi.mul_apply, ← integral_const_mul, map_mul, conj_realLineCharacter]
  congr with v
  rw [mul_mul_mul_comm, wave_mul_wave (t'' := t) (u'' := u) (by ring)]

theorem square_smul (g : ℝ → ℂ) (c : ℂ) : lineConv (c • g) (adj (c • g)) = (c * conj c) • lineConv g (adj g) := by
  ext u
  simp only [lineConv, adj, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, map_mul, mul_mul_mul_comm c (g _)]

theorem adj_square (g : ℝ → ℂ) : adj (lineConv g (adj g)) = lineConv g (adj g) := by
  ext u
  simp only [adj, lineConv, ← integral_conj]
  rw [← integral_sub_right_eq_self _ u]
  simp [mul_comm]

def IsConvSquare (q : ℝ → ℂ) : Prop := ∃ g, IsComplexTest g ∧ lineConv g (adj g) = q

namespace IsConvSquare

theorem test (hg : IsConvSquare g) : IsComplexTest g := let ⟨_, h, eq⟩ := hg; eq ▸ h.lineConv h.adj

theorem fourier_eq (hg : IsConvSquare g) (t : ℝ) : 𝓕 g t = ‖𝓕 g t‖ := by
  obtain ⟨h, hh, rfl⟩ := hg
  simp [hh.fourier_square]

theorem realLineCharacter_mul (hg : IsConvSquare g) (t : ℝ) : IsConvSquare (realLineCharacter t * g) :=
  let ⟨h, hh, eq⟩ := hg
  ⟨_, hh.mul_left (contDiff_oscillation t), by rw [lineConv_wave_mul_adj, eq]⟩

theorem smul (hg : IsConvSquare g) (hR : 0 ≤ R) : IsConvSquare ((R : ℂ) • g) :=
  let ⟨h, hh, eq⟩ := hg
  ⟨_, hh.smul (√R : ℝ), by rw [square_smul, eq, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt hR]⟩

theorem comp_div (hg : IsConvSquare g) (hR : 0 < R) : IsConvSquare fun u => g (u / R) := by
  obtain ⟨h, hh, rfl⟩ := hg
  convert smul ⟨_, hh.comp_div hR.ne', rfl⟩ (inv_pos.2 hR).le with u
  simp only [Pi.smul_apply, lineConv, adj, neg_div, sub_div, Measure.integral_comp_div (fun v => h v * conj (h (-(u / R - v))))]
  simp [abs_of_pos hR, hR.ne']

end IsConvSquare

theorem exists_isConvSquare : ∃ q, IsConvSquare q ∧ q 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) := default
  have pos : 0 < ∫ v, b v * b v := (b.continuous.mul b.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    b.hasCompactSupport.mul_left (fun _ => mul_self_nonneg _) (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  refine ⟨_, .smul ⟨_, .of_bump b, rfl⟩ (inv_pos.2 pos).le, ?_⟩
  simp only [Pi.smul_apply, lineConv, adj, zero_sub, neg_neg, conj_ofReal, ← ofReal_mul, integral_complex_ofReal, smul_eq_mul,
    inv_mul_cancel₀ pos.ne', ofReal_one]

end FontaineMazurTheory.Zeros.Spectrum
