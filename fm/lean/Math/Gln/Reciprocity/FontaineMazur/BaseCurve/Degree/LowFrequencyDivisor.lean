import Mathlib

noncomputable section

open Real Filter Topology Finset

namespace FontaineMazurTheory.BaseCurve.Degree

theorem exists_sum_log_div_mul_exp_le : ∃ M ≥ (0 : ℝ), ∀ (s : Finset ℕ) (T : ℝ),
    (∀ p ∈ s, T ≤ log p) → ∑ p ∈ s, log p / p * exp (-log p / 2) ≤ M * exp (-T / 4) := by
  have hs : Summable fun p : ℕ => 8 * (p : ℝ) ^ (-(9 / 8) : ℝ) :=
    (summable_nat_rpow.2 (by norm_num)).mul_left 8
  refine ⟨∑' p : ℕ, 8 * (p : ℝ) ^ (-(9 / 8) : ℝ), tsum_nonneg fun _ => by positivity, fun s T h => ?_⟩
  calc _ ≤ ∑ p ∈ s, 8 * (p : ℝ) ^ (-(9 / 8) : ℝ) * exp (-T / 4) := sum_le_sum fun p hp => ?_
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      exact hs.sum_le_tsum s fun _ _ => by positivity
  rcases p.eq_zero_or_pos with rfl | pos
  · simp
  have pos' : (0 : ℝ) < p := by exact_mod_cast pos
  have h8 : log p ≤ 8 * exp (log p / 8) := by linarith [add_one_le_exp (log p / 8)]
  calc _ ≤ 8 * exp (log p / 8) / exp (log p) * exp (-log p / 2) := by rw [exp_log pos']; gcongr
    _ = 8 * exp (log p / 8 - log p + -log p / 2) := by rw [exp_add, exp_sub]; ring
    _ ≤ 8 * exp (log p * (-(9 / 8)) + -T / 4) := by gcongr 8 * exp ?_; linarith [h p hp]
    _ = _ := by rw [exp_add, rpow_def_of_pos pos']; ring

theorem exists_sum_log_div_mul_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (le : ∀ u, f u ≤ K * exp (u / 2)) :
    ∃ M ≥ (0 : ℝ), ∀ (s : Finset ℕ) (T x : ℝ), (∀ p ∈ s, T ≤ log p) →
      ∑ p ∈ s, log p / p * f (x - log p) ≤ M * exp (x / 2 - T / 4) := by
  obtain ⟨M, hM, h⟩ := exists_sum_log_div_mul_exp_le
  refine ⟨K * M, by positivity, fun s T x hs => ?_⟩
  calc _ ≤ ∑ p ∈ s, K * exp (x / 2) * (log p / p * exp (-log p / 2)) := sum_le_sum fun p _ => by
        calc _ ≤ log p / p * (K * exp ((x - log p) / 2)) := by gcongr; exact le _
          _ = _ := by rw [sub_eq_add_neg, add_div, exp_add]; ring
    _ ≤ K * exp (x / 2) * (M * exp (-T / 4)) := by rw [← mul_sum]; gcongr; exact h s T hs
    _ = _ := by rw [sub_eq_add_neg, exp_add, neg_div]; ring

theorem exists_sum_exp_neg_abs_le : ∃ M ≥ (0 : ℝ), ∀ (s : Finset ℤ) (u L : ℝ), 1 / 2 ≤ L →
    ∑ i ∈ s, exp (-|u + i * L| / 4) ≤ M := by
  have geometric : Summable fun n : ℕ => exp ((1 - n) / 8) := by
    refine ((summable_exp_nat_mul_iff (a := -1 / 8)).2 (by norm_num) |>.mul_left (exp (1 / 8))).congr
      fun n => ?_
    rw [← exp_add]; congr 1; ring
  have hs : Summable fun i : ℤ => exp ((1 - |(i : ℝ)|) / 8) :=
    .of_nat_of_neg (by simpa using geometric) (by simpa using geometric)
  refine ⟨∑' i : ℤ, exp ((1 - |(i : ℝ)|) / 8), tsum_nonneg fun _ => by positivity, fun s u L hL => ?_⟩
  have pos : 0 < L := by linarith
  calc _ ≤ ∑ i ∈ s.map (addRightEmbedding ⌊u / L⌋), exp ((1 - |(i : ℝ)|) / 8) := ?_
    _ ≤ _ := hs.sum_le_tsum _ fun _ _ => by positivity
  rw [sum_map]
  refine sum_le_sum fun i _ => exp_le_exp.2 ?_
  have h1 : |u + i * L| = |i + u / L| * L := by
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos]; congr 1; field_simp; ring
  have h2 : |(i + ⌊u / L⌋ : ℝ)| ≤ |i + u / L| + 1 := abs_le.2
    ⟨by linarith [neg_abs_le (i + u / L), Int.lt_floor_add_one (u / L)],
      by linarith [le_abs_self (i + u / L), Int.floor_le (u / L)]⟩
  simp only [addRightEmbedding_apply, Int.cast_add]
  nlinarith [abs_nonneg (i + u / L)]

theorem eventually_mul_exp_le (M : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M * exp (-c * n) ≤ ε * ((n : ℝ) ^ 3)⁻¹ := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc).comp
    tendsto_natCast_atTop_atTop).const_mul M
  filter_upwards [h.eventually_le_const (by simpa using hε), eventually_gt_atTop 0] with n hn pos
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simp only [Function.comp, rpow_ofNat] at hn
  linarith

def harmonicSpan (n : ℕ) : ℝ := ∑ k ∈ Ico n (n ^ 2), (k : ℝ)⁻¹

theorem harmonicSpan_nonneg (n : ℕ) : 0 ≤ harmonicSpan n := sum_nonneg fun _ _ => by positivity

theorem tendsto_harmonicSpan : Tendsto harmonicSpan atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc log n = ∑ k ∈ Ico n (n ^ 2), (log ((k + 1 : ℕ) : ℝ) - log (k : ℝ)) := by
        rw [sum_Ico_sub (fun k : ℕ => log (k : ℝ)) (by nlinarith)]; simp; ring
    _ ≤ _ := sum_le_sum fun k hk => ?_
  have pos : (0 : ℝ) < k := by exact_mod_cast hn.trans (mem_Ico.1 hk).1
  rw [← log_div (by positivity) pos.ne']
  exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by push_cast; field_simp; ring)

def spreadWeight (n k : ℕ) : ℝ := (harmonicSpan n)⁻¹ * (k : ℝ)⁻¹

theorem spreadWeight_nonneg (n k : ℕ) : 0 ≤ spreadWeight n k := by
  have := harmonicSpan_nonneg n
  unfold spreadWeight; positivity

theorem eventually_sum_spreadWeight : ∀ᶠ n in atTop, ∑ k ∈ Ico n (n ^ 2), spreadWeight n k = 1 := by
  filter_upwards [tendsto_harmonicSpan.eventually_gt_atTop 0] with n hn
  simp only [spreadWeight, ← mul_sum]
  exact inv_mul_cancel₀ hn.ne'

def spread (ν : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ Ico n (n ^ 2), spreadWeight n k * ν (u + k)

def primeRange (n : ℕ) : Finset ℕ :=
  {p ∈ Iic ⌊exp (8 * (n : ℝ) ^ 2)⌋₊ | p.Prime ∧ (n : ℝ) / 2 ≤ log p}

theorem mem_primeRange {n p : ℕ} :
    p ∈ primeRange n ↔ p.Prime ∧ (n : ℝ) / 2 ≤ log p ∧ log p ≤ 8 * (n : ℝ) ^ 2 := by
  simp only [primeRange, mem_filter, mem_Iic, Nat.le_floor_iff (exp_pos _).le]
  by_cases hp : p.Prime
  · rw [log_le_iff_le_exp (by exact_mod_cast hp.pos)]; tauto
  · tauto

variable {ν : ℝ → ℝ} {K : ℝ}

theorem spread_nonneg (h : 0 ≤ ν) (n : ℕ) : 0 ≤ spread ν n := fun _ =>
  sum_nonneg fun k _ => mul_nonneg (spreadWeight_nonneg n k) (h _)

theorem spread_eq_zero (vanish : ∀ u, 0 < u → ν u = 0) {n : ℕ} {u : ℝ} (h : -n < u) :
    spread ν n u = 0 := sum_eq_zero fun k hk => by
  have : (n : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
  rw [vanish _ (by linarith), mul_zero]

theorem eventually_abs_mul_spread_le (nonneg : 0 ≤ ν) (vanish : ∀ u, 0 < u → ν u = 0) (hK : 0 ≤ K)
    (le : ∀ u, ν u ≤ K * exp (u / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, |u| * spread ν n u ≤ ε := by
  obtain ⟨M, -, hM⟩ := exists_sum_exp_neg_abs_le
  have small := tendsto_harmonicSpan.inv_tendsto_atTop.mul_const (4 * K * M)
  filter_upwards [small.eventually_le_const (by simpa using hε), eventually_ge_atTop 1] with n hn one u
  have h0 := harmonicSpan_nonneg n
  have term (k) (hk : k ∈ Ico n (n ^ 2)) : |u| * (k : ℝ)⁻¹ * ν (u + k) ≤ 4 * K * exp (-|u + k| / 4) := by
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast one.trans (mem_Ico.1 hk).1
    rcases lt_or_ge 0 (u + k) with h | h
    · rw [vanish _ h, mul_zero]; positivity
    have : |u| * (k : ℝ)⁻¹ ≤ 4 * exp (-(u + k) / 4) := by
      refine le_trans (b := 1 - (u + k)) ?_ (by linarith [add_one_le_exp (-(u + k) / 4)])
      rw [abs_of_nonpos (by linarith), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ 4 * exp (-(u + k) / 4) * (K * exp ((u + k) / 2)) :=
          mul_le_mul this (le _) (nonneg _) (by positivity)
      _ = 4 * K * exp (-(u + k) / 4 + (u + k) / 2) := by rw [exp_add]; ring
      _ = _ := by rw [abs_of_nonpos h]; congr 2; ring
  calc _ = (harmonicSpan n)⁻¹ * ∑ k ∈ Ico n (n ^ 2), |u| * (k : ℝ)⁻¹ * ν (u + k) := by
        simp only [spread, spreadWeight, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ (harmonicSpan n)⁻¹ * (4 * K * M) := by
        gcongr
        refine (sum_le_sum term).trans ?_
        rw [← mul_sum]
        gcongr
        simpa using hM ((Ico n (n ^ 2)).map Nat.castEmbedding) u 1 (by norm_num)
    _ ≤ ε := hn

theorem eventually_le_sum_spread (nonneg : 0 ≤ ν) (vanish : ∀ u, 0 < u → ν u = 0) (hK : 0 ≤ K)
    (le : ∀ u, ν u ≤ K * exp (u / 2)) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (primes : ∀ x ≥ 0, ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧
      1 - C * exp (-c * x) ≤ ∑ p ∈ s, log p / p * ν (x - log p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ n / 8 →
      1 - ε * ((n : ℝ) ^ 3)⁻¹ ≤ ∑ p ∈ primeRange n, log p / p * spread ν n (u - log p) := by
  obtain ⟨M, M0, hM⟩ := exists_sum_log_div_mul_le hK le
  filter_upwards [eventually_sum_spreadWeight, eventually_mul_exp_le C (half_pos hc) (half_pos hε),
    eventually_mul_exp_le M one_pos (half_pos hε), eventually_ge_atTop 1] with n total e1 e2 one u hu
  replace one : (1 : ℝ) ≤ n := by exact_mod_cast one
  obtain ⟨lo, hi⟩ := abs_le.1 hu
  have term (k) (hk : k ∈ Ico n (n ^ 2)) :
      1 - ε * ((n : ℝ) ^ 3)⁻¹ ≤ ∑ p ∈ primeRange n, log p / p * ν (u + k - log p) := by
    have k1 : (n : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
    have k2 : (k : ℝ) < n ^ 2 := by exact_mod_cast (mem_Ico.1 hk).2
    obtain ⟨s, prime, hs⟩ := primes (u + k) (by linarith)
    rw [← sum_filter_add_sum_filter_not s fun p => log p ≤ 8 * (n : ℝ) ^ 2] at hs
    have tail := hM {p ∈ s | ¬log p ≤ 8 * (n : ℝ) ^ 2} (8 * (n : ℝ) ^ 2) (u + k)
      fun p hp => (not_le.1 (mem_filter.1 hp).2).le
    have main : ∑ p ∈ s with log (p : ℕ) ≤ 8 * (n : ℝ) ^ 2, log p / p * ν (u + k - log p) ≤
        ∑ p ∈ primeRange n, log p / p * ν (u + k - log p) := by
      rw [← sum_filter_ne_zero]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
        mul_nonneg (by positivity) (nonneg _)
      simp only [mem_filter] at hp
      refine mem_primeRange.2 ⟨prime p hp.1.1, not_lt.1 fun lt => hp.2 ?_, hp.1.2⟩
      rw [vanish _ (by linarith), mul_zero]
    have b1 : C * exp (-c * (u + k)) ≤ C * exp (-(c / 2) * n) := by gcongr C * exp ?_; nlinarith
    have b2 : M * exp ((u + k) / 2 - 8 * (n : ℝ) ^ 2 / 4) ≤ M * exp (-1 * n) := by
      gcongr M * exp ?_; nlinarith
    linarith
  calc _ = ∑ k ∈ Ico n (n ^ 2), spreadWeight n k * (1 - ε * ((n : ℝ) ^ 3)⁻¹) := by
        rw [← sum_mul, total, one_mul]
    _ ≤ ∑ k ∈ Ico n (n ^ 2), spreadWeight n k * ∑ p ∈ primeRange n, log p / p * ν (u + k - log p) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (term k hk) (spreadWeight_nonneg n k)
    _ = _ := by
        simp only [spread, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by rw [sub_add_eq_add_sub]; ring

end FontaineMazurTheory.BaseCurve.Degree
