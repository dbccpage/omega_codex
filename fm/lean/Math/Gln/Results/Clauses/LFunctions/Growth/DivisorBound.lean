import Mathlib

set_option autoImplicit false

open Complex Filter ArithmeticFunction

namespace MainClauses.ArithmeticGeometry.Growth

theorem divisor_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨P, hP⟩ := exists_nat_ge (Real.exp ε⁻¹)
  have hδ : 0 < ε * Real.log 2 := mul_pos hε (Real.log_pos one_lt_two)
  set c : ℝ := max 1 (ε * Real.log 2)⁻¹ with hc
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : 1 ≤ c * (ε * Real.log 2) := by
    calc (1 : ℝ) = (ε * Real.log 2)⁻¹ * (ε * Real.log 2) := (inv_mul_cancel₀ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  have key : ∀ p k : ℕ, 2 ≤ p → ((k : ℝ) + 1) ≤ (if p < P then c else 1) * ((p : ℝ) ^ k) ^ ε := by
    intro p k hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 : (k : ℝ) * (ε * Real.log p) + 1 ≤ ((p : ℝ) ^ k) ^ ε := by
      rw [Real.rpow_def_of_pos (pow_pos hp0 k), Real.log_pow]
      have := Real.add_one_le_exp ((k : ℝ) * Real.log p * ε)
      linarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    split_ifs with h
    · have h2 : ε * Real.log 2 ≤ ε * Real.log p :=
        mul_le_mul_of_nonneg_left (Real.log_le_log two_pos hp2) hε.le
      have h3 : 1 ≤ c * (ε * Real.log p) := hc2.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c by linarith)
      have h5 := mul_le_mul_of_nonneg_left h3 hk
      nlinarith
    · have hPp : (P : ℝ) ≤ p := by exact_mod_cast not_lt.mp h
      have h2 : ε⁻¹ ≤ Real.log p := (Real.le_log_iff_exp_le hp0).mpr (hP.trans hPp)
      have h3 : 1 ≤ ε * Real.log p := by
        calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hε.le
      have h5 := mul_le_mul_of_nonneg_left h3 hk
      linarith
  refine ⟨c ^ P, by positivity, fun n hn => ?_⟩
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    simp [Finsupp.prod]
  have hpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity), ← hn']
  have hcc : ∏ p ∈ n.primeFactors, (if p < P then c else 1) ≤ c ^ P := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    refine pow_le_pow_right₀ hc1 ?_
    calc _ ≤ (Finset.range P).card := Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P := Finset.card_range P
  rw [Nat.card_divisors hn]
  push_cast
  calc _ ≤ ∏ p ∈ n.primeFactors, ((if p < P then c else 1) * ((p : ℝ) ^ n.factorization p) ^ ε) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => key p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = _ * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcc (by positivity)

theorem exists_completelyMultiplicative (z : Nat.Primes → ℂ) (hz : ∀ p, ‖z p‖ ≤ 1) :
    ∃ χ : ℕ →*₀ ℂ, (∀ p : Nat.Primes, χ p = z p) ∧ ∀ n, ‖χ n‖ ≤ 1 := by
  classical
  let w : ℕ → ℂ := fun p => if h : p.Prime then z ⟨p, h⟩ else 0
  have hw : ∀ p, ‖w p‖ ≤ 1 := by
    intro p
    simp only [w]
    split_ifs
    · exact hz _
    · simp
  refine ⟨⟨⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => w p ^ k, by simp⟩, by simp, ?_⟩, ?_, ?_⟩
  · intro m n
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hm, hn, mul_ne_zero hm hn, ite_false]
    rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index' (by simp) (fun a b c => pow_add _ _ _)]
  · rintro ⟨p, hp⟩
    show (if p = 0 then 0 else p.factorization.prod fun p k => w p ^ k) = _
    rw [ite_eq_right hp.ne_zero, hp.factorization, Finsupp.prod_single_index (by simp), pow_one]
    simp only [w, hp, dite_eq_left]
  · intro n
    show ‖(if n = 0 then 0 else n.factorization.prod fun p k => w p ^ k : ℂ)‖ ≤ 1
    split_ifs
    · simp
    · rw [Finsupp.prod, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw p)

theorem norm_logCoeff_le (χ : ℕ →*₀ ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) (n : ℕ) : ‖χ n * Λ n / Real.log n‖ ≤ 1 := by
  rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
    Real.norm_of_nonneg (Real.log_natCast_nonneg n)]
  refine div_le_one_of_le₀ ?_ (Real.log_natCast_nonneg n)
  exact (mul_le_of_le_one_left vonMangoldt_nonneg (hχ n)).trans vonMangoldt_le_log

theorem degree_one (χ : ℕ →*₀ ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries χ s = exp (LSeries (fun n => χ n * Λ n / Real.log n) s) ∧
      HasProd (fun p : Nat.Primes => (1 - χ p * ((p : ℕ) : ℂ) ^ (-s))⁻¹) (LSeries χ s) := by
  have hs0 := ne_zero_of_one_lt_re hs
  obtain ⟨G, hG, hGs⟩ : ∃ G : ℕ →*₀ ℂ, (∀ n : ℕ, G n = (n : ℂ) ^ (-s)) ∧ Summable fun n => ‖G n‖ :=
    ⟨riemannZetaSummandHom hs0, fun _ => rfl, summable_riemannZetaSummand hs⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ →*₀ ℂ, ∀ n, F n = χ n * G n :=
    ⟨{ toFun := fun n => χ n * G n
       map_zero' := by simp
       map_one' := by simp
       map_mul' := fun m n => by simp only [map_mul]; ring }, fun _ => rfl⟩
  have hsum : Summable fun n => ‖F n‖ := by
    refine hGs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [hF, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ n)
  have hL : LSeries χ s = ∑' n, F n := by
    rw [LSeries_def₀ (map_zero χ)]
    exact tsum_congr fun n => by rw [hF, hG, cpow_neg, div_eq_mul_inv]
  have hP := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  rw [← hL] at hP
  simp only [hF, hG] at hP
  refine ⟨?_, hP⟩
  rw [hL, ← EulerProduct.exp_tsum_primes_log_eq_tsum hsum]
  refine congrArg exp ?_
  have hlt (p : Nat.Primes) : ‖F p‖ < 1 := hsum.of_norm.norm_lt_one (f := F.toMonoidHom) p.prop.one_lt
  obtain ⟨f, hfe⟩ : ∃ f : ℕ → ℂ, ∀ n, f n = χ n * Λ n / Real.log n * G n := ⟨_, fun _ => rfl⟩
  have hf : Summable f := by
    refine hGs.of_norm_bounded fun n => ?_
    rw [hfe, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_logCoeff_le χ hχ n)
  have hsupp : Function.support f ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by rw [hfe, vonMangoldt_eq_zero_iff.mpr h]; simp)
  have hL' : LSeries (fun n => χ n * Λ n / Real.log n) s = ∑' n, f n := by
    rw [LSeries_def₀ (by simp)]
    exact tsum_congr fun n => by rw [hfe, hG, cpow_neg, div_eq_mul_inv]
  rw [hL', tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsupp]
  refine tsum_congr fun p ↦ ?_
  rw [← (hasSum_taylorSeries_neg_log' (hlt p)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have h0 : ((Real.log (p : ℕ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.prop.log_ne_zero
  have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h2 : Real.log (((p : ℕ) ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log (p : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; rfl
  rw [← map_pow, hF, hfe, vonMangoldt_apply_pow k.succ_ne_zero, vonMangoldt_apply_prime p.prop, h2, ofReal_mul,
    ofReal_add, ofReal_natCast, ofReal_one]
  field_simp

end MainClauses.ArithmeticGeometry.Growth
