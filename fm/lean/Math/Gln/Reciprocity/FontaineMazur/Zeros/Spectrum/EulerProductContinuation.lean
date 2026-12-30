import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Poles
import Gln.Reciprocity.FontaineMazur.Primes.Contour
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.ExplicitFormula

noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace FontaineMazurTheory.Zeros.Spectrum

open Weil (IsTest transform block conv Regular)
open Weil.Zeta (integrable_mul_cexp)

variable {ι : Type} {ρ : ι → ℂ} {a : ℕ → ℂ} {m : ℕ} {E E' : ℝ → ℝ}

theorem transform_deriv_test (hE : IsTest E) (z : ℂ) : transform (deriv E) z = -z * transform E z := by
  have := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun u : ℝ => ((hE.differentiable u).hasDerivAt.ofReal_comp.mul ((hasDerivAt_id' (u : ℂ)).const_mul z).cexp.comp_ofReal).congr_deriv
      (by simp [mul_assoc])) ((integrable_mul_cexp hE.deriv z).fun_add ((integrable_mul_cexp hE z).mul_const z)) (integrable_mul_cexp hE z)
  rw [integral_add (integrable_mul_cexp hE.deriv z) ((integrable_mul_cexp hE z).mul_const z), integral_mul_const] at this
  unfold transform
  linear_combination this

theorem decays_transform (hE : IsTest E) : Decays (transform E) := by
  refine ⟨Primes.differentiable_transform_test hE, fun R => ?_⟩
  generalize 4 = n
  induction n generalizing E with
  | zero =>
    refine ⟨∫ u, ‖E u * Real.exp (R * |u|)‖, fun z hz => ?_⟩
    rw [pow_zero, one_mul]
    refine norm_integral_le_of_norm_le (hE.integrable_mul (by fun_prop)).norm (.of_forall fun u => ?_)
    simp only [norm_mul, norm_real, norm_exp, re_mul_ofReal, Real.norm_eq_abs, Real.abs_exp]
    grw [le_abs_self (z.re * u), abs_mul, hz]
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih hE
    obtain ⟨C', hC'⟩ := ih hE.deriv
    refine ⟨C + C', fun z hz => ?_⟩
    grw [← hC z hz, ← hC' z hz, transform_deriv_test hE, norm_mul, norm_neg, ← abs_im_le_norm z]
    exact le_of_eq (by ring)

theorem exists_log_eq_zero (hE : IsTest E) : ∃ N, ∀ k ∉ Finset.range N, E (Real.log k) = 0 := by
  simpa using (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hE.eventually_atTop

variable (ρ a m) in
def remainder (E : ℝ → ℝ) (s : ℂ) : ℂ := m * (transform E (0 - s) + transform E (1 - s)) - ∑' i, transform E (ρ i - s) -
  ∑' k : ℕ, E (Real.log k) * LSeries.term a s k

theorem differentiable_remainder (hρ : IsZeroFamily ρ) (hE : IsTest E) : Differentiable ℂ (remainder ρ a m E) := by
  have := (decays_transform hE).1
  refine .fun_sub (.fun_sub (by fun_prop) (hρ.differentiable_tsum (decays_transform hE))) ?_
  obtain ⟨N, hN⟩ := exists_log_eq_zero hE
  have (s : ℂ) := tsum_eq_sum (L := .unconditional ℕ) (s := .range N) (f := fun k : ℕ => E (Real.log k) * LSeries.term a s k)
    fun k hk => by simp [hN k hk]
  simp only [this]
  exact .fun_sum fun k _ s => (LSeries.hasDerivAt_term a k s).differentiableAt.const_mul _

theorem remainder_add (hρ : IsZeroFamily ρ) (hE : IsTest E) (hE' : IsTest E') (s : ℂ) :
    remainder ρ a m (E + E') s = remainder ρ a m E s + remainder ρ a m E' s := by
  have add (z) : transform (E + E') z = transform E z + transform E' z := by
    simp only [transform, Pi.add_apply, ofReal_add, add_mul, integral_add (integrable_mul_cexp hE z) (integrable_mul_cexp hE' z)]
  have finite {E} (hE : IsTest E) : Summable fun k : ℕ => E (Real.log k) * LSeries.term a s k :=
    let ⟨N, hN⟩ := exists_log_eq_zero hE
    summable_of_ne_finset_zero (s := .range N) fun k hk => by simp [hN k hk]
  simp only [remainder, add, Pi.add_apply, ofReal_add, add_mul, (finite hE).tsum_add (finite hE'),
    (hρ.summable_comp (decays_transform hE) s).tsum_add (hρ.summable_comp (decays_transform hE') s)]
  ring

theorem exists_plateaux : ∃ (κ : ℂ → ℂ) (P : ℝ → ℝ → ℝ → ℝ), Decays κ ∧ κ 0 = 1 ∧ P 0 0 = 0 ∧
    (∀ x y, IsTest (P x y) ∧ 0 ≤ P x y ∧ P x y ≤ block (x + 1 / 4) (y + 1)) ∧ (∀ x ≥ 0, P 0 x + P x (x + 1) = P 0 (x + 1)) ∧
    (∀ y, ∀ u ∈ Icc (1 / 2) y, P 0 y u = 1) ∧ ∀ y ≥ 0, ∀ z ≠ 0, transform (P 0 y) z = κ z / -z * (1 - exp (z * y)) := by
  obtain ⟨ψ, hψ, ψ0, one, low, high⟩ := Weil.exists_test_deg_eq_one (a := 1 / 4) (b := 1 / 2) (by norm_num)
  have mean (c : ℝ) : ∫ v, ψ v * c = c := by rw [integral_mul_const, ← Weil.deg, one, one_mul]
  have support (v) : ψ v = 0 ∨ 1 / 4 < v ∧ v < 1 / 2 := by grind
  have locally (x y) := (Regular.block x y).integrable.locallyIntegrable
  refine ⟨transform ψ, fun x y => conv ψ (block x y), decays_transform hψ, by simp [Weil.transform_at_zero, one],
    by ext; simp [conv, block], fun x y => ⟨hψ.isTest_conv (locally x y) (Weil.IsStep.block x y).hasCompactSupport,
      Weil.conv_nonneg ψ0 (Weil.block_nonneg x y), fun u => ?_⟩, fun x hx => ?_, fun y u hu => ?_, fun y hy z hz => ?_⟩
  · refine (integral_mono (hψ.integrable_conv (locally x y) u) (hψ.integrable.mul_const _) fun v => ?_).trans (mean _).le
    obtain h | h := support v
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (by simp only [Weil.block_apply]; grind) (ψ0 v)
  · dsimp only
    rw [← hψ.conv_add_right (locally _ _) (locally _ _), Weil.block_add_block hx (by simp)]
  · refine (integral_congr_ae (.of_forall fun v => ?_)).trans (mean 1)
    have := support v
    simp only [Weil.block_apply]
    grind
  · have : Integrable fun u : ℝ => block 0 y u * exp (z * u) := by
      refine ((Continuous.integrableOn_Ioc (f := fun u : ℝ => exp (z * u)) (a := 0) (b := y) (by fun_prop)).integrable_indicator
        measurableSet_Ioc).congr (.of_forall fun u => ?_)
      by_cases h : u ∈ Ioc 0 y <;> simp [block, h]
    rw [Weil.transform_conv (integrable_mul_cexp hψ z) this, Weil.transform_block hy hz, ofReal_zero, mul_zero, exp_zero]
    field

theorem exists_continuesOn (hρ : IsZeroFamily ρ) (ha : a =O[⊤] ⇑ArithmeticFunction.vonMangoldt) {C : ℝ} (C0 : 0 ≤ C)
    (small : ∀ (n : ℕ) E, IsTest E → 0 ≤ E → E ≤ block (n + 1 / 4) (n + 1 + 1) → ∀ s, 0 < s.re →
      ‖remainder ρ a m E s‖ ≤ C * Real.exp (n * -s.re)) :
    ∃ M, ContinuesOn (fun s => (s - 1) ^ m * LSeries.ofLogDeriv a s) M {s | 0 < s.re} := by
  obtain ⟨κ, P, hκ, one, empty, hP, add, flat, value⟩ := exists_plateaux
  replace small (n : ℕ) := small n _ (hP n (n + 1)).1 (hP ..).2.1 (hP ..).2.2
  have geometric {σ : ℝ} (h : 0 < σ) := (Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos h)).mul_left C
  let G (s : ℂ) := ∑' n : ℕ, remainder ρ a m (P n (n + 1)) s
  have hG (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ G s := by
    obtain ⟨σ, pos, lt⟩ := exists_between hs
    have half : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
    exact (differentiableOn_tsum_of_summable_norm (geometric pos) (fun n => (differentiable_remainder hρ (hP ..).1).differentiableOn)
      half fun n z (hz : σ < z.re) => (small n z (pos.trans hz)).trans (by gcongr)).differentiableAt (half.mem_nhds lt)
  have total (s : ℂ) (hs : 1 < s.re) :
      G s = m * (κ (0 - s) / (s - 0) + κ (1 - s) / (s - 1)) - ∑' i, κ (ρ i - s) / (s - ρ i) - LSeries a s := by
    have pos := one_pos.trans hs
    have sums (N : ℕ) : ∑ n ∈ Finset.range N, remainder ρ a m (P n (n + 1)) s = remainder ρ a m (P 0 N) s := by
      induction N with
      | zero => simp [empty, remainder, transform]
      | succ N ih => rw [Finset.sum_range_succ, ih, ← remainder_add hρ (hP ..).1 (hP ..).1, add _ N.cast_nonneg, Nat.cast_succ]
    have less {z : ℂ} (hz : z.re ≤ 1) : ‖exp (z - s)‖ < 1 := by simpa [norm_exp] using hz.trans_lt hs
    have eq {z : ℂ} (hz : z.re ≤ 1) (N : ℕ) : transform (P 0 N) (z - s) = κ (z - s) / (s - z) * (1 - exp (z - s) ^ N) := by
      rw [value _ N.cast_nonneg _ (sub_ne_zero.2 (ne_of_apply_ne re (hz.trans_lt hs).ne)), neg_sub, ← exp_nat_mul, mul_comm (z - s),
        ofReal_natCast]
    have limit {z : ℂ} (hz : z.re ≤ 1) : Tendsto (fun N : ℕ => transform (P 0 N) (z - s)) atTop (𝓝 (κ (z - s) / (s - z))) := by
      simpa [eq hz] using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (less hz)).const_sub 1).const_mul (κ (z - s) / (s - z))
    have line (i) : (ρ i).re ≤ 1 := by linarith [hρ.re_eq i]
    refine tendsto_nhds_unique (((geometric pos).of_norm_bounded fun n => small n s pos).hasSum.tendsto_sum_nat.congr sums)
      (((((limit (by simp)).add (limit (by simp))).const_mul _).sub ?_).sub ?_)
    · refine tendsto_tsum_of_dominated_convergence ((hρ.summable_div hκ hs).norm.mul_right (1 + 1)) (fun i => limit (line i))
        (.of_forall fun N i => ?_)
      grw [eq (line i), norm_mul, norm_sub_le, norm_one, norm_pow, (less (line i)).le, one_pow]
    · refine tendsto_tsum_of_dominated_convergence (Summable.norm (LSeriesSummable_of_isBigO_vonMangoldt ha hs))
        (fun k => tendsto_const_nhds.congr' ?_) (.of_forall fun N k => ?_)
      · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log k)] with N hN
        by_cases hk : IsPrimePow k
        · rw [flat _ _ ⟨by linarith [Real.log_two_gt_d9, Real.log_le_log (y := k) two_pos (mod_cast hk.two_le)], hN⟩, ofReal_one, one_mul]
        · simp [LSeries.term, LSeries.eq_zero_of_isBigO_vonMangoldt ha hk]
      · rw [norm_mul, Complex.norm_of_nonneg ((hP ..).2.1 _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (((hP ..).2.2 _).trans (indicator_le_self' (by simp) _))
  obtain ⟨d, hd, split⟩ := hκ.exists_regular_part one
  refine exists_continuesOn_of_balls fun c r inside => exists_continuesOn_ball hρ hκ one
    (G := fun s => G s - m * (κ (0 - s) / s + d (1 - s))) (fun s hs => ?_) fun s hs => ?_
  · have := hκ.1
    have := ne_zero_of_re_pos (inside hs)
    exact ((hG s (inside hs)).fun_sub (by fun_prop (disch := assumption))).differentiableWithinAt
  have ne : s - 1 ≠ 0 := ne_zero_of_re_pos (by simpa)
  refine ⟨mul_ne_zero (pow_ne_zero _ ne) (exp_ne_zero _),
    ((((hasDerivAt_id' s).sub_const 1).fun_pow m).fun_mul (LSeries.hasDerivAt_ofLogDeriv ha hs)).congr_deriv ?_⟩
  have power : m * (s - 1) ^ (m - 1) = m * (s - 1) ^ m / (s - 1) := by cases m <;> simp [pow_succ, ne, mul_div_assoc]
  rw [total s hs, split s 1 (sub_ne_zero.1 ne), sub_zero, power]
  ring

end FontaineMazurTheory.Zeros.Spectrum
