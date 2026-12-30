import Mathlib

namespace Maass.Automorphic.Series
open Filter Topology Set Real

theorem summable_primes {g : ℕ → ℝ} (h : Summable g) : Summable fun p : Nat.Primes => g p := h.comp_injective Nat.Primes.coe_nat_injective

theorem abs_log_factor_le {g : ℕ → ℝ} {x : ℝ} (p : ∀ k, 0 ≤ g k) (o : g 0 = 1) (l : x ≤ 1 / 2) (b : ∀ k, g k ≤ x ^ k) :
    0 < ∑' k, g k ∧ |log (∑' k, g k) - g 1| ≤ 2 * x ^ 2 := by
  have u := p 1
  have v : g 1 ≤ x := by simpa using b 1
  have z := u.trans v
  have S := (summable_geometric_of_lt_one z (by linarith)).of_nonneg_of_le p b
  have e := (hasSum_nat_add_iff' 2).2 S.hasSum
  have m := e.nonneg fun _ => p _
  have n := hasSum_le (fun k => (b _).trans (by rw [pow_add]; gcongr)) e (hasSum_geometric_two.mul_right (x ^ 2))
  rw [Finset.sum_range_succ, Finset.sum_range_one, o] at m n
  have w : 0 < ∑' k, g k := by linarith
  have : (∑' k, g k)⁻¹ ≤ 1 - g 1 + g 1 ^ 2 := by grw [← sub_nonneg.1 m]; field_simp; linarith [pow_nonneg u 3]
  exact ⟨w, abs_le.2 ⟨by nlinarith [one_sub_inv_le_log_of_pos w], by linarith [log_le_sub_one_of_pos w]⟩⟩

theorem log_series {q : ℕ → ℝ} (h : ∀ n, 0 ≤ q n) (o : q 1 = 1) (m : ∀ {m n}, m.Coprime n → q (m * n) = q m * q n) {K : ℝ}
    (b : ∀ p : ℕ, p.Prime → ∃ x ∈ Icc 0 K, 2 * x ≤ p ∧ ∀ k, q (p ^ k) ≤ x ^ k) :
    ∃ C, ∀ s > (1 : ℝ), Summable (fun n => q n * n ^ (-s)) → |log (∑' n, q n * n ^ (-s)) - ∑' p : Nat.Primes, q p * (p : ℝ) ^ (-s)| ≤ C := by
  have T : Summable fun p : Nat.Primes => 2 * (K / p) ^ 2 :=
    (((summable_nat_pow_inv.2 one_lt_two).mul_left (2 * K ^ 2)).comp_injective Nat.Primes.coe_nat_injective).congr fun p => by dsimp; ring
  refine ⟨∑' p : Nat.Primes, 2 * (K / p) ^ 2, fun s l S => ?_⟩
  let g (n : ℕ) := q n * n ^ (-s)
  have k (p : Nat.Primes) : 0 < ∑' k, g (p ^ k) ∧ ‖log (∑' k, g (p ^ k)) - g p‖ ≤ 2 * (K / p) ^ 2 := by
    obtain ⟨x, ⟨u, v⟩, w, b⟩ := b p p.2
    have z := p.2.pos
    have e := abs_log_factor_le (g := fun k => g (p ^ k)) (x := x / p) (fun k => mul_nonneg (h _) (by positivity)) (by simp [g, o])
      (by field_simp; linarith) fun k => by
        rw [div_pow, div_eq_mul_inv, ← rpow_neg_one, ← Nat.cast_pow]
        exact mul_le_mul (b k) (rpow_le_rpow_of_exponent_le (mod_cast pow_pos z k) (by linarith)) (by positivity) (by positivity)
    rw [pow_one] at e
    exact ⟨e.1, e.2.trans (by gcongr)⟩
  have e := (T.of_norm_bounded fun p => (k p).2).hasSum.add (summable_primes S).hasSum
  have P := EulerProduct.eulerProduct_hasProd (f := g) (by simp [g, o]) (fun c => by simp [g, m c, mul_rpow]; ring) S.norm
    (by simp [g, zero_rpow (show -s ≠ 0 by linarith)])
  rw [P.unique (hasProd_of_hasSum_log (fun p => (k p).1) (e.congr_fun fun p => (sub_add_cancel ..).symm)), log_exp, add_sub_cancel_right]
  exact tsum_of_norm_bounded T.hasSum fun p => (k p).2

theorem prime_zeta_le : ∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' p : Nat.Primes, (p : ℝ) ^ (-s) ≤ C - log (s - 1) := by
  obtain ⟨C, h⟩ := log_series (q := fun _ => 1) (K := 1) (by simp) rfl (by simp) fun p P => ⟨1, by simp [P.two_le]⟩
  refine ⟨C + 1, ?_⟩
  filter_upwards [(tendsto_sub_mul_tsum_nat_rpow.log one_ne_zero).eventually_le_const (u := 1) (by simp),
    tendsto_sub_mul_tsum_nat_rpow.eventually_ne one_ne_zero, self_mem_nhdsWithin] with s u v (l : 1 < s)
  have k := (abs_le.1 (h s l (by simpa))).1
  rw [log_mul (left_ne_zero_of_mul v) (right_ne_zero_of_mul v)] at u
  simp only [one_mul, one_div, ← rpow_neg (Nat.cast_nonneg _)] at k u
  linarith

theorem sum_windows_le {u : Finset Nat.Primes} {c s : ℝ} (l : 1 < s) (o : ∀ p ∈ u, 1 ≤ log p)
    (h : ∀ k : ℕ, ∑ p ∈ u with ⌊log (p : Nat.Primes)⌋₊ = k, log p / p ≤ c) : ∑ p ∈ u, (p : ℝ) ^ (-s) ≤ (log s - log (s - 1)) * c := by
  have z : 0 ≤ c := le_trans (by positivity) (h 0)
  have e : HasSum (fun k : ℕ => s⁻¹ ^ k / k) (log s - log (s - 1)) := by
    rw [← hasSum_nat_add_iff' 1, ← neg_sub _ (log s), ← log_div (by linarith) (by positivity), sub_div, div_self (by positivity)]
    simpa using hasSum_pow_div_log_of_abs_lt_one (x := s⁻¹) (by rw [abs_of_pos (by positivity)]; exact inv_lt_one_of_one_lt₀ l)
  rw [← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem fun p : Nat.Primes => ⌊log p⌋₊]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_le_hasSum _ (fun _ _ => by positivity) (e.mul_right c))
  grw [← h k, Finset.mul_sum]
  refine Finset.sum_le_sum fun p i => ?_
  obtain ⟨i, j⟩ := Finset.mem_filter.1 i
  have := p.2.pos
  have : 0 < k := j ▸ Nat.floor_pos.2 (o p i)
  have v : k ≤ log p := j ▸ Nat.floor_le (by positivity)
  grw [← v]
  rw [div_mul_div_cancel₀ (by positivity), rpow_le_iff_le_log (by positivity) (by positivity), log_div (by positivity) (by positivity), log_pow, log_inv]
  nlinarith [log_le_sub_one_of_pos (one_pos.trans l), k.cast_nonneg (α := ℝ)]

theorem share_of_mean {a : ℕ → ℝ} {A C : ℝ} (b : ∀ p, p.Prime → |a p| ≤ A)
    (m : ∀ s ∈ Ioc (1 : ℝ) 2, |∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s) + log (s - 1)| ≤ C) :
    ∃ c > 0, ∃ᶠ t : ℝ in atTop, ∃ s : Finset Nat.Primes, (∀ p ∈ s, log p ∈ Ico t (t + 1) ∧ 1 / 2 ≤ |a p|) ∧ c ≤ ∑ p ∈ s, log p / p := by
  refine ⟨1 / 4 / (A ^ 2 + 1), by positivity, ?_⟩
  by_contra! h
  obtain ⟨T, h⟩ := (h.and (eventually_ge_atTop 1)).exists_forall_of_atTop
  have F : {p : Nat.Primes | ¬T + 1 ≤ log p}.Finite := Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (p := fun n : ℕ => T + 1 ≤ log n)
    (Nat.cofinite_eq_atTop ▸ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _)
  obtain ⟨D, d⟩ := prime_zeta_le
  have t : Tendsto (fun s : ℝ => log (s - 1)) (𝓝[>] 1) atBot := tendsto_log_nhdsGT_zero.comp
    (((continuous_sub_right 1).tendsto' _ _ (sub_self _)).inf (by simp))
  obtain ⟨s, d, t, i⟩ := (d.and ((t.eventually_le_atBot (-2 * (C + D / 4 + (A ^ 2 + 1) * F.toFinset.card + 1))).and (Ioc_mem_nhdsGT one_lt_two))).exists
  suffices ∑' p : Nat.Primes, a p ^ 2 * (p : ℝ) ^ (-s) ≤
      (D - log (s - 1)) / 4 + (A ^ 2 + 1) * ((log s - log (s - 1)) * (1 / 4 / (A ^ 2 + 1)) + F.toFinset.card) by
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ (by positivity)] at this
    linarith [(abs_le.1 (m s i)).1, log_le_sub_one_of_pos (one_pos.trans i.1), i.2]
  refine tsum_le_of_sum_le (fun _ => by dsimp; positivity) fun u => ?_
  trans (∑ p ∈ u, (p : ℝ) ^ (-s)) / 4 + (A ^ 2 + 1) * ∑ p ∈ u with 1 / 2 ≤ |a (p : Nat.Primes)|, (p : ℝ) ^ (-s)
  · rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    split_ifs with k
    · grw [← sq_abs, b p p.2]; linarith
    · grw [← sq_abs, le_of_not_ge k]; linarith
  rw [← (u.filter _).sum_filter_add_sum_filter_not fun p => T + 1 ≤ log p]
  gcongr
  · exact ((Nat.Primes.summable_rpow.2 (neg_lt_neg i.1)).sum_le_tsum _ fun _ _ => by positivity).trans d
  · refine sum_windows_le i.1 (fun p j => by linarith [(h T le_rfl).2, (Finset.mem_filter.1 j).2]) fun k => ?_
    obtain l | l := le_or_gt T k
    · refine ((h k l).1 _ fun p j => ?_).le
      simp only [Finset.mem_filter] at j
      exact ⟨(Nat.floor_eq_iff (by positivity)).1 j.2, j.1.1.2⟩
    · rw [Finset.filter_false_of_mem fun p j e => by linarith [e ▸ Nat.lt_floor_add_one (log p), (Finset.mem_filter.1 j).2], Finset.sum_empty]; positivity
  · grw [Finset.sum_le_card_nsmul _ _ 1 fun (p : Nat.Primes) _ => rpow_le_one_of_one_le_of_nonpos (mod_cast p.2.pos) (by linarith [i.1]), nsmul_one]
    gcongr
    exact fun p j => F.mem_toFinset.2 (Finset.mem_filter.1 j).2

end Maass.Automorphic.Series
