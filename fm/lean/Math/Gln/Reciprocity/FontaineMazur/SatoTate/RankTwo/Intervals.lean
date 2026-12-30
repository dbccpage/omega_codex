import Gln.Reciprocity.FontaineMazur.SatoTate.StatementRankTwo
import Gln.Reciprocity.FontaineMazur.SatoTate.Mean

noncomputable section

open NumberField IsDedekindDomain Filter Topology Real Set intervalIntegral
open Polynomial (Sequence Chebyshev.T Chebyshev.U)

namespace FontaineMazurTheory.SatoTate

variable {F : Type} [Field F] [NumberField F] {S T : Set (HeightOneSpectrum (𝓞 F))} {a b c m m' : ℝ}
  {u v e y t : HeightOneSpectrum (𝓞 F) → ℝ} {p g : ℝ → ℝ}

def HasRealMean (u : HeightOneSpectrum (𝓞 F) → ℝ) (m : ℝ) : Prop := HasNaturalMean (fun 𝔭 => u 𝔭) m

theorem hasRealMean_iff :
    HasRealMean u m ↔ Tendsto (fun X => (∑ 𝔭 ∈ smallPrimes F X, u 𝔭) / (smallPrimes F X).card) atTop (𝓝 m) := by
  rw [HasRealMean, hasNaturalMean_iff_smallPrimes, ← tendsto_ofReal_iff]
  simp

theorem hasNaturalDensity_iff : HasNaturalDensity S c ↔ HasRealMean (S.indicator 1) c := by
  classical
  rw [hasRealMean_iff]
  refine tendsto_congr fun X => ?_
  simp only [indicator_apply, Pi.one_apply, Finset.sum_boole, ← ncard_coe_finset]
  congr 3 <;> ext <;> simp [and_comm]

namespace HasRealMean

theorem const (c : ℝ) : HasRealMean (fun _ : HeightOneSpectrum (𝓞 F) => c) c := HasNaturalMean.const _

theorem add (h : HasRealMean u m) (h' : HasRealMean v m') : HasRealMean (fun 𝔭 => u 𝔭 + v 𝔭) (m + m') := by
  simpa [HasRealMean] using HasNaturalMean.add h h'

theorem const_mul (h : HasRealMean u m) (c : ℝ) : HasRealMean (fun 𝔭 => c * u 𝔭) (c * m) := by
  simpa [HasRealMean] using HasNaturalMean.const_mul h c

theorem congr (h : HasRealMean u m) (eq : ∀ᶠ 𝔭 in cofinite, u 𝔭 = v 𝔭) (same : m = m') : HasRealMean v m' :=
  same ▸ HasNaturalMean.congr h (eq.mono fun _ => congrArg _)

theorem squeeze {low high : ℕ → HeightOneSpectrum (𝓞 F) → ℝ} {l h : ℕ → ℝ} (hl : ∀ n, HasRealMean (low n) (l n))
    (hh : ∀ n, HasRealMean (high n) (h n)) (tl : Tendsto l atTop (𝓝 m)) (th : Tendsto h atTop (𝓝 m))
    (below : ∀ n 𝔭, low n 𝔭 ≤ u 𝔭) (above : ∀ n 𝔭, u 𝔭 ≤ high n 𝔭) : HasRealMean u m := by
  simp only [hasRealMean_iff] at hl hh ⊢
  refine tendsto_order.2 ⟨fun c lt => ?_, fun c lt => ?_⟩
  · obtain ⟨n, hn⟩ := (tl.eventually_const_lt lt).exists
    exact ((hl n).eventually_const_lt hn).mono fun X h => h.trans_le (by gcongr; apply below)
  · obtain ⟨n, hn⟩ := (th.eventually_lt_const lt).exists
    exact ((hh n).eventually_lt_const hn).mono fun X h => lt_of_le_of_lt (by gcongr; apply above) h

end HasRealMean

theorem HasNaturalDensity.congr (h : HasNaturalDensity S c) (same : ∀ᶠ 𝔭 in cofinite, 𝔭 ∈ S ↔ 𝔭 ∈ T) :
    HasNaturalDensity T c :=
  hasNaturalDensity_iff.2 ((hasNaturalDensity_iff.1 h).congr (same.mono fun _ h => indicator_eq_indicator h rfl) rfl)

namespace RankTwo

def HasAngularMean (e y : HeightOneSpectrum (𝓞 F) → ℝ) (p g : ℝ → ℝ) : Prop :=
  HasRealMean (fun 𝔭 => e 𝔭 * g (y 𝔭)) (∫ x in 0..π, g (cos x) * p x)

theorem hasAngularMean_polynomial (hp : Continuous p) (Q : Sequence ℝ) (h : ∀ n, HasAngularMean e y p (Q n).eval)
    (q : Polynomial ℝ) : HasAngularMean e y p q.eval := by
  have mem : q ∈ Submodule.span ℝ (range Q) := (Q.span fun i => by simp).ge trivial
  induction mem using Submodule.span_induction with
  | mem _ mem => exact mem.elim fun n eq => eq ▸ h n
  | zero => simpa [HasAngularMean] using HasRealMean.const (F := F) 0
  | add q q' _ _ h h' =>
    refine (HasRealMean.add h h').congr (by simp [mul_add]) ?_
    rw [← integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)]
    simp [add_mul]
  | smul c q _ h => exact (HasRealMean.const_mul h c).congr (by simp [mul_left_comm]) (by simp [mul_assoc])

def trapezoid (a b c : ℝ) (n : ℕ) (z : ℝ) : ℝ := max 0 (min 1 (c + n * min (z - a) (b - z)))

@[fun_prop] theorem continuous_trapezoid (a b c : ℝ) (n : ℕ) : Continuous (trapezoid a b c n) := by
  unfold trapezoid; fun_prop

theorem trapezoid_mem (a b c : ℝ) (n : ℕ) (z : ℝ) : trapezoid a b c n z ∈ Icc 0 1 := by simp [trapezoid]

theorem eventually_trapezoid_eq {z : ℝ} (ha : z ≠ a) (hb : z ≠ b) (c : ℝ) :
    ∀ᶠ n in atTop, trapezoid a b c n z = if z ∈ Icc a b then 1 else 0 := by
  split_ifs with mem
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (r := min (z - a) (b - z))
      (by grind)).eventually_ge_atTop (1 - c)] with n hn
    rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (r := min (z - a) (b - z))
      (by grind)).eventually_le_atBot (-c)] with n hn
    exact max_eq_left (min_le_of_right_le (by linarith))

theorem tendsto_integral_trapezoid (hp : Continuous p) (ha : -1 ≤ a) (le : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    Tendsto (fun n => ∫ x in 0..π, trapezoid a b c n (cos x) * p x) atTop (𝓝 (∫ x in arccos b..arccos a, p x)) := by
  have : ∫ x in arccos b..arccos a, p x = ∫ x in 0..π, (Ioc (arccos b) (arccos a)).indicator p x := by
    rw [integral_of_le pi_pos.le, integral_of_le (arccos_le_arccos le), MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc (arccos_nonneg b) (arccos_le_pi a))]
  rw [this]
  refine tendsto_integral_filter_of_dominated_convergence (‖p ·‖) (.of_forall fun n => by fun_prop)
    (.of_forall fun n => .of_forall fun x _ => ?_) (hp.norm.intervalIntegrable ..) ?_
  · rw [norm_mul, norm_of_nonneg (trapezoid_mem ..).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (trapezoid_mem ..).2
  filter_upwards [MeasureTheory.Measure.ae_ne _ (arccos a), MeasureTheory.Measure.ae_ne _ (arccos b)] with x xa xb mem
  rw [uIoc_of_le pi_pos.le] at mem
  have eq := arccos_cos mem.1.le mem.2
  have first := strictAntiOn_arccos.le_iff_ge (cos_mem_Icc x) ⟨ha, le.trans hb⟩
  have second := strictAntiOn_arccos.le_iff_ge ⟨ha.trans le, hb⟩ (cos_mem_Icc x)
  refine tendsto_nhds_of_eventually_eq ((eventually_trapezoid_eq (a := a) (b := b) (z := cos x) (by grind) (by grind) c).mono
    fun n hn => ?_)
  rw [hn, indicator_apply, boole_mul]
  exact if_congr (by grind) rfl rfl

section

variable (hp : Continuous p) (bound : ∀ x, |p x| ≤ 1) (he : ∀ 𝔭, e 𝔭 ∈ Icc 0 1) (Q : Sequence ℝ)
include hp bound he

theorem hasAngularMean_continuous (hy : ∀ᶠ 𝔭 in cofinite, y 𝔭 ∈ Icc (-1) 1) (h : ∀ n, HasAngularMean e y p (Q n).eval)
    (hg : Continuous g) : HasAngularMean e y p g := by
  refine HasNaturalMean.of_near fun ε pos => ?_
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg.continuousOn (ε / π) (by positivity)
  have near {z c} (hz : z ∈ Icc (-1) 1) (hc : |c| ≤ 1) : ‖g z * c - q.eval z * c‖ ≤ ε / π := by
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans (hq z hz).le
  refine ⟨_, _, hasAngularMean_polynomial hp Q h q, ?_, hy.mono fun 𝔭 mem => ?_⟩ <;>
    rw [← Complex.ofReal_sub, Complex.norm_real]
  · rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)]
    refine (norm_integral_le_of_norm_le_const fun x _ => near (cos_mem_Icc x) (bound x)).trans ?_
    simp [abs_of_pos pi_pos]
  · simp only [mul_comm (e 𝔭)]
    exact (near mem (by grind)).trans (div_le_self pos.le (by linarith [two_le_pi]))

theorem hasRealMean_interval (ht : ∀ᶠ 𝔭 in cofinite, |t 𝔭| ≤ 2) (h : ∀ n, HasAngularMean e (t · / 2) p (Q n).eval)
    (ha : -2 ≤ a) (le : a ≤ b) (hb : b ≤ 2) :
    HasRealMean (fun 𝔭 => e 𝔭 * if t 𝔭 ∈ Icc a b then 1 else 0) (∫ x in arccos (b / 2)..arccos (a / 2), p x) := by
  have mean (c n) := hasAngularMean_continuous hp bound he Q (ht.mono (by grind)) h (continuous_trapezoid (a / 2) (b / 2) c n)
  have limit := tendsto_integral_trapezoid (a := a / 2) (b := b / 2) hp (by linarith) (by linarith) (by linarith)
  refine .squeeze (mean 0) (mean 1) (limit 0) (limit 1) (fun n 𝔭 => ?_) (fun n 𝔭 => ?_) <;>
    refine mul_le_mul_of_nonneg_left ?_ (he 𝔭).1 <;> clear mean limit h he bound <;> split_ifs with mem
  · exact (trapezoid_mem ..).2
  · exact max_le le_rfl (min_le_of_right_le (add_nonpos le_rfl (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (by grind))))
  · exact le_max_of_le_right (le_min le_rfl (le_add_of_nonneg_right (mul_nonneg n.cast_nonneg (by grind))))
  · exact (trapezoid_mem ..).1

end

theorem integral_cos_nat_mul (n : ℕ) : ∫ x in 0..π, cos (n * x) = if n = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · rw [integral_comp_mul_left cos (Nat.cast_ne_zero.2 h)]
    simp

theorem integral_semicircle (ha : -2 ≤ a) (le : a ≤ b) (hb : b ≤ 2) :
    ∫ x in arccos (b / 2)..arccos (a / 2), 2 * sin x ^ 2 / π = ∫ x in a..b, √(4 - x ^ 2) / (2 * π) := by
  have change := integral_comp_mul_deriv (a := arccos (a / 2)) (b := arccos (b / 2)) (g := fun x => √(4 - x ^ 2) / (2 * π))
    (fun x _ => (hasDerivAt_cos x).mul_const 2) (by fun_prop) (by fun_prop)
  rw [cos_arccos (by linarith) (by linarith), cos_arccos (by linarith) (by linarith), div_mul_cancel₀ _ two_ne_zero,
    div_mul_cancel₀ _ two_ne_zero] at change
  rw [← change, integral_symm, ← integral_neg]
  refine integral_congr fun x mem => ?_
  have pos := sin_nonneg_of_mem_Icc (uIcc_subset_Icc ⟨arccos_nonneg _, arccos_le_pi _⟩ ⟨arccos_nonneg _, arccos_le_pi _⟩ mem)
  have : 4 - (cos x * 2) ^ 2 = (2 * sin x) ^ 2 := by linarith [sin_sq_add_cos_sq x]
  simp only [Function.comp_apply, this]
  rw [sqrt_sq (by positivity)]
  ring

theorem semicircle_of_means (ht : ∀ᶠ 𝔭 in cofinite, |t 𝔭| ≤ 2)
    (h : ∀ n : ℕ, n ≠ 0 → HasRealMean (fun 𝔭 => (Chebyshev.U ℝ n).eval (t 𝔭 / 2)) 0) (ha : -2 ≤ a) (le : a ≤ b) (hb : b ≤ 2) :
    HasNaturalDensity {𝔭 | t 𝔭 ∈ Icc a b} (∫ x in a..b, √(4 - x ^ 2) / (2 * π)) := by
  refine hasNaturalDensity_iff.2 ((hasRealMean_interval (e := fun _ => 1) (by fun_prop) (fun x => ?_) (by simp)
    ⟨fun n => Chebyshev.U ℝ n, by simp⟩ ht (fun n => ?_) ha le hb).congr (by simp [indicator_apply]) (integral_semicircle ha le hb))
  · rw [abs_of_nonneg (by positivity), div_le_one pi_pos]
    linarith [sin_sq_le_one x, two_le_pi]
  have eq (x) : (Chebyshev.U ℝ n).eval (cos x) * (2 * sin x ^ 2 / π) = (cos (n * x) - cos ((n + 2 : ℕ) * x)) / π := by
    have := Polynomial.Chebyshev.U_real_cos x n
    push_cast at this ⊢
    rw [show n * x = (n + 1) * x - x by ring, show (n + 2) * x = (n + 1) * x + x by ring, cos_sub, cos_add, ← this]
    ring
  simp only [HasAngularMean, eq, one_mul]
  rw [integral_div, integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    integral_cos_nat_mul, integral_cos_nat_mul]
  by_cases zero : n = 0
  · simpa [zero] using HasRealMean.const (F := F) 1
  · simpa [zero] using h n zero

theorem arcsineMeasure_of_means (ht : ∀ᶠ 𝔭 in cofinite, |t 𝔭| ≤ 2) (he : ∀ 𝔭, e 𝔭 ∈ Icc 0 1) (share : HasRealMean e c) (hc : |c| ≤ 1)
    (zero : ∀ᶠ 𝔭 in cofinite, e 𝔭 = 1 ∨ t 𝔭 = 0)
    (h : ∀ n : ℕ, n ≠ 0 → HasRealMean (fun 𝔭 => e 𝔭 * (Chebyshev.T ℝ n).eval (t 𝔭 / 2)) 0) (ha : -2 ≤ a) (le : a ≤ b) (hb : b ≤ 2) :
    HasNaturalDensity {𝔭 | t 𝔭 ∈ Icc a b} (c * (arcsin (b / 2) - arcsin (a / 2)) / π + if a ≤ 0 ∧ 0 ≤ b then 1 - c else 0) := by
  refine hasNaturalDensity_iff.2 (((hasRealMean_interval (p := fun _ => c / π) continuous_const (fun _ => ?_) he
    ⟨fun n => Chebyshev.T ℝ n, by simp⟩ ht (fun n => ?_) ha le hb).add
    (((HasRealMean.const 1).add (share.const_mul (-1))).const_mul (if a ≤ 0 ∧ 0 ≤ b then 1 else 0))).congr (zero.mono ?_) ?_)
  · rw [abs_div, abs_of_pos pi_pos, div_le_one pi_pos]
    linarith [two_le_pi]
  · simp only [HasAngularMean, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, integral_mul_const, integral_cos_nat_mul]
    split_ifs with zero
    · exact share.congr (by simp [zero]) (by field)
    · simpa using h n zero
  · rintro 𝔭 (eq | eq) <;> simp only [indicator_apply, mem_setOf_eq, mem_Icc, eq, Pi.one_apply] <;> ring
  · simp only [integral_const, arccos, smul_eq_mul]
    split_ifs <;> ring

end RankTwo

end FontaineMazurTheory.SatoTate
