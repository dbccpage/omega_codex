import Gln.Reciprocity.FontaineMazur.WeilPairing.Conductor.NoContinuousSpectrum
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

open MeasureTheory Real Set Filter Topology Module

namespace FontaineMazurTheory.Weil

open Zeta

variable {D E : ℝ → ℝ}

namespace Conductor

noncomputable def bothWays (D : ℝ → ℝ) (k : ℕ) : ℝ := D (log k) + D (-log k) / k

theorem bothWays_nonneg (h0 : 0 ≤ D) (k : ℕ) : 0 ≤ bothWays D k := add_nonneg (h0 _) (div_nonneg (h0 _) k.cast_nonneg)

theorem exists_bothWays_eq_zero (hD : IsTest D) : ∃ N, ∀ k ≥ N, bothWays D k = 0 := by
  have limit := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.1
  filter_upwards [limit.eventually hD.eventually_atTop, limit.eventually hD.comp_neg.eventually_atTop] with k h h'
  simp_all [bothWays]

theorem summable_bothWays (hD : IsTest D) (a : ℕ → ℝ) : Summable fun k => a k * bothWays D k :=
  let ⟨N, hN⟩ := exists_bothWays_eq_zero hD
  summable_of_ne_finset_zero (s := .range N) fun k hk => by rw [hN k (by simpa using hk), mul_zero]

theorem symmetrised_le (le : D ≤ wide) {v : ℝ} (hv : 0 ≤ v) : D v + exp (-v) * D (-v) ≤ 2 * exp (-4⁻¹ * v) := by
  have up := exp_min_mul_wide_le v
  have down := exp_min_mul_wide_le (-v)
  rw [min_eq_left hv, exp_zero, abs_of_nonneg hv] at up
  rw [min_eq_right (by linarith), abs_neg, abs_of_nonneg hv] at down
  grw [le v, le (-v)]
  linarith

theorem tsum_eq_sum_primesBelow {f : ℕ → ℝ} {N : ℕ} (h : ∀ k, f k ≠ 0 → IsPrimePow k ∧ k < N) :
    ∑' k, f k = ∑ p ∈ N.primesBelow, ∑ j ∈ Finset.range N, f (p ^ (j + 1)) := by
  rw [← Finset.sum_product', ← Finset.sum_image (g := fun x : ℕ × ℕ => x.1 ^ (x.2 + 1))]
  · refine tsum_eq_sum fun k => not_imp_comm.1 fun ne => ?_
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).1 (h k ne).1
    have small := (h _ ne).2
    have := Nat.lt_pow_self hp.one_lt (n := j)
    exact Finset.mem_image.2 ⟨(p, j - 1), Finset.mem_product.2
      ⟨Nat.mem_primesBelow.2 ⟨(Nat.le_self_pow hj.ne' p).trans_lt small, hp⟩, by simp; omega⟩, by simp [Nat.sub_add_cancel hj]⟩
  · intro x hx y hy eq
    exact Prod.ext_iff.2 ((Nat.prime_of_mem_primesBelow (Finset.mem_product.1 hx).1).pow_inj
      (Nat.prime_of_mem_primesBelow (Finset.mem_product.1 hy).1) eq)

def GoodSumLE (bad : Finset ℕ) (a : ℕ → ℝ) (D : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∉ bad) → ∀ N,
    ∑ p ∈ s, ∑ j ∈ Finset.range N, a (p ^ (j + 1)) * bothWays D (p ^ (j + 1)) ≤ y

theorem exists_tsum_le (bad : Finset ℕ) {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Icc 0 (ArithmeticFunction.vonMangoldt k)) :
    ∃ C, ∀ D y, IsTest D → 0 ≤ D → D ≤ wide → GoodSumLE bad a D y → ∑' k, a k * bothWays D k ≤ C + y := by
  refine ⟨∑ p ∈ bad, ∑' j : ℕ, log p * (2 * exp (-4⁻¹ * log p) ^ (j + 1)), fun D y hD h0 le good => ?_⟩
  obtain ⟨N, hN⟩ := exists_bothWays_eq_zero hD
  rw [tsum_eq_sum_primesBelow (N := N) fun k ne => ⟨ArithmeticFunction.vonMangoldt_pos_iff.1
    (((ha k).1.lt_of_ne' (left_ne_zero_of_mul ne)).trans_le (ha k).2), not_le.1 (mt (hN k) (right_ne_zero_of_mul ne))⟩,
    ← Finset.sum_filter_add_sum_filter_not _ (· ∈ bad)]
  refine add_le_add ?_ (good _ (by simp +contextual [Nat.mem_primesBelow]) N)
  refine le_trans (Finset.sum_le_sum fun p hp => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2) fun _ _ _ => by positivity)
  have prime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.1 hp).1
  have pos : 0 < log p := log_pos (mod_cast prime.one_lt)
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Summable.sum_le_tsum (.range N) (fun _ _ => by positivity)
    ((((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (exp_nonneg _) (by simpa))).mul_left _).mul_left _))
  refine mul_le_mul ((ha _).2.trans_eq ?_) ?_ (bothWays_nonneg h0 _) pos.le
  · rw [ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero, ArithmeticFunction.vonMangoldt_apply_prime prime]
  have := symmetrised_le le (log_natCast_nonneg (p ^ (j + 1)))
  rw [exp_neg, exp_log (mod_cast pow_pos prime.pos _), inv_mul_eq_div] at this
  rwa [← exp_nat_mul, mul_left_comm, ← log_pow, ← Nat.cast_pow]

theorem signTerm_nonneg (h0 : 0 ≤ D) : 0 ≤ signTerm D :=
  integral_nonneg fun _ => mul_nonneg (by positivity) (add_nonneg (h0 _) (mul_nonneg (exp_nonneg _) (h0 _)))

theorem signTerm_le (h0 : 0 ≤ D) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) (le : ∀ v > 0, D v + exp (-v) * D (-v) ≤ g v) :
    signTerm D ≤ ∫ v in Ioi 0, g v := by
  have nonneg (v) : 0 ≤ D v + exp (-v) * D (-v) := add_nonneg (h0 _) (mul_nonneg (exp_nonneg _) (h0 _))
  refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (by positivity) (nonneg v)) hg ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact (mul_le_of_le_one_left (nonneg v) (inv_le_one_of_one_le₀ (by simpa using exp_nonneg _))).trans (le v hv)

end Conductor

open Conductor

variable (F : Type) [Field F] [NumberField F]

theorem isTestLinear_fieldPairing : IsTestLinear (fieldPairing F) := by
  refine ⟨fun hD hE => ?_, fun hD c => ?_⟩
  · simp only [fieldPairing_eq F, hD, hE, hD.add hE, deg_add hD.regular hE.regular, wt_add hD.regular hE.regular,
      hat_add hD.regular hE.regular, Complex.add_re,
      integral_add (explicitFormula_and_integrable F hD).2 (explicitFormula_and_integrable F hE).2]
    ring
  · simp only [fieldPairing_eq F, hD, hD.smul c, deg_smul, wt_smul, hat_smul, Complex.re_ofReal_mul, integral_const_mul]
    ring

theorem fieldPairing_reflect (hD : IsTest D) : fieldPairing F (reflect D) = fieldPairing F D := by
  simp [fieldPairing_eq F, hD, hD.reflect, hat_reflect, add_comm]

theorem field_vonMangoldt_nonneg (k : ℕ) : 0 ≤ NumberField.vonMangoldt F k := Finset.sum_nonneg fun v _ => v.1.logNorm_pos.le

def ThetaNonneg (T : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ C, ∀ E, IsTest E → ∀ q, q = conv E (reflect E) → 0 ≤ T q ∧ T (conv q q) ≤ C * T q ^ 2

theorem eq_fieldPairing {L : (ℝ → ℝ) → ℝ} (hL : IsTestLinear L) (symm : ∀ D, IsTest D → L (reflect D) = L D) {bad : Finset ℕ}
    (same : ∀ D, IsTest D → 0 ≤ D → D 0 = 0 → GoodSumLE bad (fun k => NumberField.vonMangoldt F k / finrank ℚ F) D (L D))
    (other : ∀ D, IsTest D → 0 ≤ D →
      GoodSumLE bad (fun k => ArithmeticFunction.vonMangoldt k - NumberField.vonMangoldt F k / finrank ℚ F) D (pairing D 0 - L D))
    (theta : ThetaNonneg fun D => deg D + wt D - finrank ℚ F * L D) (hD : IsTest D) :
    finrank ℚ F * L D = fieldPairing F D := by
  have pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  let B (D : ℝ → ℝ) := fieldPairing F D - finrank ℚ F * L D
  have hF := isTestLinear_fieldPairing F
  have hB : IsTestLinear B := ⟨fun hD hE => by simp only [B, hF.add hD hE, hL.add hD hE]; ring,
    fun hD c => by simp only [B, hF.smul hD, hL.smul hD]; ring⟩
  have between (k : ℕ) : NumberField.vonMangoldt F k / finrank ℚ F ∈ Icc 0 (ArithmeticFunction.vonMangoldt k) :=
    ⟨div_nonneg (field_vonMangoldt_nonneg F k) pos.le, (div_le_iff₀' pos).2 (NumberField.vonMangoldt_le F k)⟩
  obtain ⟨C₁, h₁⟩ := exists_tsum_le bad between
  obtain ⟨C₂, h₂⟩ := exists_tsum_le bad fun k => ⟨sub_nonneg.2 (between k).2, sub_le_self _ (between k).1⟩
  have expand (D) : B D = finrank ℚ F * ((∑' k, NumberField.vonMangoldt F k / finrank ℚ F * bothWays D k) + archTerm D 0 - L D) -
      NumberField.InfinitePlace.nrComplexPlaces F * signTerm D - log |(NumberField.discr F : ℝ)| * D 0 := by
    simp only [B, fieldPairing, div_mul_eq_mul_div, tsum_div_const, ← bothWays.eq_1]
    field
  have decay := exp_neg_integrableOn_Ioi 0 (b := 4⁻¹) (by norm_num)
  have lower (D) (hD : IsTest D) (h0 : 0 ≤ D) (le : D ≤ wide) : finrank ℚ F * -C₂ -
      NumberField.InfinitePlace.nrComplexPlaces F * (∫ v in Ioi 0, 2 * exp (-4⁻¹ * v)) -
      log |(NumberField.discr F : ℝ)| * wide 0 ≤ B D := by
    have := h₂ D _ hD h0 le (other D hD h0)
    simp only [sub_mul, (summable_bothWays hD _).tsum_sub (summable_bothWays hD _), pairing, finiteTerm, exp_zero, one_mul,
      zero_add, zero_sub, ← bothWays.eq_1] at this
    have log0 : 0 ≤ log |(NumberField.discr F : ℝ)| := by simpa using log_intCast_nonneg _
    rw [expand]
    gcongr _ * ?_ - _ * ?_ - _ * ?_
    exacts [by linarith, signTerm_le h0 (decay.const_mul 2) fun v hv => symmetrised_le le hv.le, le 0]
  have upper (D) (hD : IsTest D) (h0 : 0 ≤ D) (le : D ≤ wide) (zero : ∀ v, |v| ≤ 1 → D v = 0) :
      B D ≤ finrank ℚ F * (C₁ + (1 + (2 * 1)⁻¹) * ∫ v, exp (-4⁻¹ * |v|)) := by
    have origin := zero 0 (by simp)
    have integrable : Integrable fun v : ℝ => exp (-4⁻¹ * |v|) := .of_integral_ne_zero <| by
      rw [integral_comp_abs (f := fun v => exp (-4⁻¹ * v)), integral_exp_mul_Ioi (by norm_num)]
      simp
    have arch := abs_archTerm_le (B := D) (u := 0) integrable
      (fun v => by grw [abs_of_nonneg (h0 v), le v, exp_min_mul_wide_le]) one_pos fun v hv => zero v (by simpa using hv.le)
    grw [expand, origin, ← signTerm_nonneg h0, h₁ D _ hD h0 le (same D hD h0 origin), le_of_abs_le arch]
    linarith
  obtain ⟨K, hK⟩ := exists_bound hB lower upper
  obtain ⟨C, theta⟩ := theta
  have order := isOrderOne_dedekindXi F
  have zero := eq_zero_of_theta (T := fun D => deg D + wt D - finrank ℚ F * L D) hB hK (integrable_fieldZeros F one_lt_two)
    order.isClosed_ordinates order.countable_ordinates order.ae_mem_ordinates
    (fun D hD => by simp only [B, fieldPairing_eq F hD]; ring) theta (hD.add hD.reflect)
    (by rw [reflect_add, reflect_reflect, add_comm])
  rw [hB.add hD hD.reflect] at zero
  simp only [B, fieldPairing_reflect F hD, symm D hD] at zero
  linarith

theorem le_fieldPairing {K M : ℝ} (hD : IsTest D) (h0 : 0 ≤ D) (hK : 1 ≤ K) (hM : D 0 ≤ M) (h : ∀ v, D 0 - D v ≤ M * (K * |v|)) :
    finrank ℚ F * -(M * (NumberField.logRootDiscr F + log K + 4)) ≤ fieldPairing F D := by
  have pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have M0 : 0 ≤ M := (h0 0).trans hM
  have odd : archTerm (fun v => exp (-|v|) * D v) 0 = archTerm D 0 - signTerm D := by
    have sign : Integrable fun v => (1 + exp (-v))⁻¹ * (D v + exp (-v) * D (-v)) :=
      ((isTest_symmetrised hD).mul_left (.inv (by fun_prop) fun v => by positivity)).integrable
    simp only [archTerm_eq, abs_zero, neg_zero, exp_zero, one_mul, add_sub_assoc, signTerm]
    rw [← integral_sub (hD.regular.integrableOn_archKernel (hD.differentiable 0).isBigO_sub) sign.integrableOn]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    have square : 1 - exp (-2 * t) = (1 - exp (-t)) * (1 + exp (-t)) := by
      rw [show -2 * t = -t + -t by ring, exp_add]
      ring
    have : 0 < 1 - exp (-t) := by simpa
    simp only [archKernel, zero_add, zero_sub, abs_neg, abs_of_pos ht, abs_zero, neg_zero, exp_zero, square]
    field
  have arch := le_archTerm (D := fun v => exp (-|v|) * D v) (u := 0) (K := 2 * K) (M := M)
    (fun v => mul_nonneg (exp_nonneg _) (h0 v)) (by linarith) (by simpa) fun v => by
      have one : exp (-|v|) ≤ 1 := by simp
      have first : exp (-|v|) * (D 0 - D v) ≤ M * (K * |v|) := by grw [h v, one, one_mul]
      have second : D 0 * (1 - exp (-|v|)) ≤ M * (K * |v|) :=
        mul_le_mul hM (by nlinarith [add_one_le_exp (-|v|), abs_nonneg v]) (by linarith) M0
      simp only [abs_zero, neg_zero, exp_zero, sub_zero]
      linarith
  rw [odd, exp_zero, log_mul two_ne_zero (by positivity)] at arch
  replace arch : signTerm D - M * (log K + 4) ≤ archTerm D 0 := by nlinarith [log_two_lt_d9]
  have places : (NumberField.InfinitePlace.nrComplexPlaces F : ℝ) ≤ finrank ℚ F :=
    mod_cast (by linarith [NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F] : _ ≤ finrank ℚ F)
  have log0 : 0 ≤ log |(NumberField.discr F : ℝ)| := by simpa using log_intCast_nonneg _
  have sign := signTerm_nonneg h0
  calc _ = 0 + finrank ℚ F * (signTerm D - M * (log K + 4)) - finrank ℚ F * signTerm D - log |(NumberField.discr F : ℝ)| * M := by
        rw [NumberField.logRootDiscr]
        field
    _ ≤ _ := by
        rw [fieldPairing]
        gcongr ?_ + _ * ?_ - ?_ * _ - _ * ?_
        exact tsum_nonneg fun k => mul_nonneg (field_vonMangoldt_nonneg F k) (bothWays_nonneg h0 k)

end FontaineMazurTheory.Weil
