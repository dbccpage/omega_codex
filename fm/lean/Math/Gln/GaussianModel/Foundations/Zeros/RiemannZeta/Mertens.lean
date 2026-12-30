import Gln.GaussianModel.Foundations.Zeros.AnalyticHypotheses

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {ξ : ℝ}

theorem primeDensity_pos (h : 0 < ξ) : 0 < 1 - exp (-2 * ξ) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))

private theorem density : EqOn (fun ξ => (ENNReal.ofReal (1 - exp (-2 * ξ))⁻¹).toReal • f ξ)
    (fun ξ => (1 - exp (-2 * ξ))⁻¹ • f ξ) (Ioi 0) := fun _ h =>
  congrArg (· • _) (ENNReal.toReal_ofReal (inv_pos.2 (primeDensity_pos h)).le)

theorem integrable_primeMeasure : Integrable f primeMeasure ↔ IntegrableOn (fun ξ => (1 - exp (-2 * ξ))⁻¹ • f ξ) (Ioi 0) ∧
    Summable fun n : ℕ => vonMangoldt n * ‖f (log n)‖ := by
  rw [primeMeasure, integrable_add_measure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
    integrable_sum_dirac_iff (by simp)]
  exact and_congr (integrableOn_congr_fun density measurableSet_Ioi) (by simp [vonMangoldt_nonneg])

theorem integral_primeMeasure [CompleteSpace E] (h : Integrable f primeMeasure) :
    ∫ ξ, f ξ ∂primeMeasure = (∫ ξ in Ioi 0, (1 - exp (-2 * ξ))⁻¹ • f ξ) + ∑' n : ℕ, vonMangoldt n • f (log n) := by
  obtain ⟨a, b⟩ := integrable_add_measure.1 h
  rw [primeMeasure, integral_add_measure a b, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp),
    integral_sum_measure b, setIntegral_congr_fun measurableSet_Ioi density]
  simp [vonMangoldt_nonneg]

end

instance : SFinite primeMeasure := by unfold primeMeasure; infer_instance

theorem log_two_le_of_vonMangoldt {n : ℕ} (h : vonMangoldt n ≠ 0) : log 2 ≤ log n :=
  log_le_log two_pos (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h).two_le)

theorem primeMeasure_ae_pos : ∀ᵐ ξ ∂primeMeasure, 0 < ξ := by
  refine ae_add_measure_iff.2 ⟨withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioi), Measure.ae_sum_iff.2 fun n => ?_⟩
  by_cases h : vonMangoldt n = 0
  · simp [h]
  · exact Measure.ae_smul_measure (by simpa using (log_pos one_lt_two).trans_le (log_two_le_of_vonMangoldt h)) _

theorem primeMeasure_singleton (ξ : ℝ) : primeMeasure {ξ} = ∑' n : ℕ, if log n = ξ then ENNReal.ofReal (vonMangoldt n) else 0 := by
  simp [primeMeasure, Pi.single_apply]

theorem primeMeasure_log {n : ℕ} (h : n ≠ 0) : primeMeasure {log n} = .ofReal (vonMangoldt n) := by
  rw [primeMeasure_singleton, tsum_eq_single n fun k ne => ?_]
  · simp
  obtain rfl | p := k.eq_zero_or_pos
  · simp
  exact ite_eq_right_iff.2 fun e => (ne (mod_cast log_injOn_pos (by simpa) (by simp; omega) e)).elim

theorem mem_Ioc_floor_exp {n : ℕ} {L : ℝ} (h : vonMangoldt n ≠ 0) : n ∈ Finset.Ioc 0 ⌊exp L⌋₊ ↔ log n ≤ L := by
  have := (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 h).pos
  rw [Finset.mem_Ioc, Nat.le_floor_iff (exp_nonneg _), log_le_iff_le_exp (by positivity), and_iff_right this]

theorem primeMeasure_lt_top {K : Set ℝ} (c : IsCompact K) (s : K ⊆ Ioi 0) : primeMeasure K < ⊤ := by
  suffices Integrable (K.indicator fun _ => (1 : ℝ)) primeMeasure by simpa [integrable_indicator_iff c.measurableSet] using this
  obtain ⟨L, l⟩ := c.bddAbove
  refine integrable_primeMeasure.2 ⟨?_, summable_of_ne_finset_zero (s := .Ioc 0 ⌊exp L⌋₊) fun n h => ?_⟩
  · simp only [← indicator_smul_apply K fun ξ => (1 - exp (-2 * ξ))⁻¹]
    exact ((((ContinuousOn.inv₀ (by fun_prop) fun _ h => (primeDensity_pos (s h)).ne').smul continuousOn_const).integrableOn_compact
      c).integrable_indicator c.measurableSet).integrableOn
  · contrapose! h
    exact (mem_Ioc_floor_exp (left_ne_zero_of_mul h)).2 (l (by simpa using right_ne_zero_of_mul h))

theorem mertens_nat {N : ℕ} (h : N ≠ 0) : |∑ n ∈ .Ioc 0 N, vonMangoldt n / n - log N| ≤ log 4 + 4 := by
  have p : (0 : ℝ) < N := by positivity
  have e : log N.factorial = ∑ n ∈ .Ioc 0 N, vonMangoldt n * (N / n : ℕ) := by
    rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ArithmeticFunction.vonMangoldt_mul_zeta]
    clear h p
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ioc_succ_top N.zero_le, ← ih, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]; rfl
  have a : log N.factorial ≤ N * ∑ n ∈ .Ioc 0 N, vonMangoldt n / n := by
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (mul_le_mul_of_nonneg_left Nat.cast_div_le vonMangoldt_nonneg).trans_eq (by ring)
  have b : N * ∑ n ∈ .Ioc 0 N, vonMangoldt n / n ≤ log N.factorial + Chebyshev.psi N := by
    rw [e, Finset.mul_sum, Chebyshev.psi, Nat.floor_natCast, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N / n : ℝ)).le (vonMangoldt_nonneg (n := n))
    rw [Nat.floor_div_eq_div] at this
    linear_combination this
  have c : log N.factorial ≤ N * log N := log_pow N N ▸ log_le_log (by positivity) (mod_cast N.factorial_le_pow)
  have := Stirling.le_log_factorial_stirling h
  have := Chebyshev.psi_le_const_mul_self p.le
  have : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
  have : 0 ≤ N * log 4 := by positivity
  have := log_natCast_nonneg N
  exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) p, le_of_mul_le_mul_left (by linarith) p⟩

theorem mertens : ∃ C, ∀ x ≥ (1 : ℝ), |∑ n ∈ .Ioc 0 ⌊x⌋₊, vonMangoldt n / n - log x| ≤ C := by
  refine ⟨log 4 + 4 + log 2, fun x h => ?_⟩
  have p := Nat.floor_pos.2 h
  refine (abs_sub_le _ _ _).trans (add_le_add (mertens_nat p.ne') ?_)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (log_le_log (by positivity) (Nat.floor_le (by linarith)))), sub_le_iff_le_add,
    ← log_mul two_ne_zero (by positivity)]
  exact log_le_log (by linarith) (by linarith [Nat.lt_floor_add_one x, Nat.one_le_cast (α := ℝ).2 p])

theorem summable_vonMangoldt_not_prime : Summable fun n : ℕ => if n.Prime then 0 else vonMangoldt n / n :=
  (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr fun n => by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim _ (0 : ZMod 1), ite_div]

theorem mertens_primes : ∃ C, ∀ x ≥ (1 : ℝ), |∑ p ∈ .Ioc 0 ⌊x⌋₊ with p.Prime, log p / p - log x| ≤ C := by
  obtain ⟨C, h⟩ := mertens
  have p (n : ℕ) : 0 ≤ if n.Prime then 0 else vonMangoldt n / n := ite_nonneg le_rfl (div_nonneg vonMangoldt_nonneg n.cast_nonneg)
  refine ⟨C + ∑' n : ℕ, if n.Prime then 0 else vonMangoldt n / n, fun x l => le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add (h x l)
    ((Finset.abs_sum_of_nonneg fun n _ => p n).trans_le (summable_vonMangoldt_not_prime.sum_le_tsum (.Ioc 0 ⌊x⌋₊) fun n _ => p n))))⟩
  rw [sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_filter]
  congr 3; ext n
  split_ifs with h <;> simp [ArithmeticFunction.vonMangoldt_apply_prime, h]

theorem integrableOn_primeMeasure {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ} (p : 0 < a) (c : ContinuousOn f (Icc a b)) :
    IntegrableOn f (Icc a b) primeMeasure :=
  c.integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Icc le_rfl (primeMeasure_lt_top isCompact_Icc fun _ h => p.trans_le h.1).ne

theorem mertens_measure : ∃ C, ∀ L ≥ (0 : ℝ), |(∫ ξ in Icc (1 / 4) L, exp (-ξ) ∂primeMeasure) - L| ≤ C := by
  obtain ⟨C, h⟩ := mertens
  have p := primeDensity_pos (ξ := 1 / 4) (by norm_num)
  refine ⟨(∫ ξ in Ioi 0, (1 - exp (-2 * (1 / 4)))⁻¹ * exp (-ξ)) + C, fun L l => ?_⟩
  rw [← integral_indicator measurableSet_Icc, integral_primeMeasure
    ((integrableOn_primeMeasure (by norm_num) (by fun_prop)).integrable_indicator measurableSet_Icc), add_sub_assoc]
  refine norm_add_le_of_le (E := ℝ) (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _) (.of_forall fun ξ => ?_))
    (le_trans (le_of_eq (congrArg abs ?_)) (h _ (one_le_exp l)))
  · by_cases m : ξ ∈ Icc (1 / 4) L
    · have := primeDensity_pos (ξ := ξ) (by linarith [m.1])
      rw [indicator_of_mem m, smul_eq_mul, norm_of_nonneg (by positivity)]
      gcongr (1 - exp ?_)⁻¹ * _; linarith [m.1]
    · rw [indicator_of_notMem m, smul_zero, norm_zero]; positivity
  · rw [log_exp, sum_eq_tsum_indicator (L := .unconditional ℕ)]
    congr 2; ext n
    by_cases z : vonMangoldt n = 0
    · simp [indicator_apply, z]
    have := (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos
    have : 1 / 4 ≤ log n := by linarith [log_two_le_of_vonMangoldt z, log_two_gt_d9]
    simp only [indicator_apply, Finset.mem_coe, mem_Ioc_floor_exp z, mem_Icc, this, true_and]
    rw [exp_neg, exp_log (by positivity)]; simp [div_eq_mul_inv]

end GaussianFoundations.Zeros
