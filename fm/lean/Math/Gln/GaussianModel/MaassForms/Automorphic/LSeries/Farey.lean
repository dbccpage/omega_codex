import Mathlib

namespace Maass.Automorphic.Series
open Finset Filter MeasureTheory

theorem card_congruent_le (L k : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ i j, P i → P j → (k : ℤ) ∣ j - i) :
    (#{i ∈ range L | P i} : ℝ) ≤ L / k + 1 := by
  have e : #{i ∈ range L | P i} ≤ #(range (L / k + 1)) := card_le_card_of_injOn (· / k)
    (fun i m => mem_range_succ_iff.2 (Nat.div_le_div_right (mem_range.1 (mem_filter.1 m).1).le))
    fun i m j n e => Nat.ext_div_modEq e (Nat.modEq_of_dvd (h i j (mem_filter.1 m).2 (mem_filter.1 n).2))
  grw [e, card_range, Nat.cast_succ, Nat.cast_div_le]

theorem card_coprime_ge (M B : ℤ) {A : ℕ} (a : 0 < A) (L : ℕ) :
    L ^ 2 / 16 - 5 * (A + L) ≤ (#{p ∈ range L ×ˢ range L | Int.gcd (A + p.1) (M * (B + p.2) + 1) = 1} : ℝ) := by
  have e := card_filter_add_card_filter_not (s := range L ×ˢ range L) fun p => Int.gcd (A + p.1) (M * (B + p.2) + 1) = 1
  rw [card_product, card_range, ← Nat.cast_inj (R := ℝ)] at e
  push_cast at e
  suffices (#{p ∈ range L ×ˢ range L | ¬Int.gcd (A + p.1) (M * (B + p.2) + 1) = 1} : ℝ) ≤ 5 / 4 * L ^ 2 * (3 / 4) + 5 * (A + L) by linarith
  let t (k : ℕ) := (range L).filter (fun i : ℕ => (k : ℤ) ∣ A + i) ×ˢ (range L).filter fun j : ℕ => (k : ℤ) ∣ M * (B + j) + 1
  calc _ ≤ (#((Ioc 1 (A + L + 1)).biUnion t) : ℝ) := by
        gcongr; intro p i
        simp only [mem_filter, mem_product, mem_range, mem_biUnion, mem_Ioc, t] at i ⊢
        have u := Int.gcd_pos_of_ne_zero_left (a := A + p.1) (M * (B + p.2) + 1) (by omega)
        have v := Int.gcd_le_left (a := A + p.1) (M * (B + p.2) + 1) (by omega)
        exact ⟨Int.gcd (A + p.1) (M * (B + p.2) + 1), by omega, ⟨i.1.1, Int.gcd_dvd_left ..⟩, i.1.2, Int.gcd_dvd_right ..⟩
    _ ≤ ∑ k ∈ Ioc 1 (A + L + 1), (#(t k) : ℝ) := mod_cast card_biUnion_le
    _ ≤ ∑ k ∈ Ioc 1 (A + L + 1), (5 / 4 * L ^ 2 * ((k : ℝ) ^ 2)⁻¹ + 5) := sum_le_sum fun k _ => by
        have u := card_congruent_le L k (fun i => (k : ℤ) ∣ A + i) fun i j u v => by simpa using v.sub u
        have v := card_congruent_le L k (fun j => (k : ℤ) ∣ M * (B + j) + 1) fun i j ⟨u, p⟩ ⟨v, q⟩ =>
          ⟨u * (B + j) - v * (B + i), by linear_combination (B + j) * p - (B + i) * q⟩
        grw [card_product, Nat.cast_mul, u, v]
        linear_combination sq_nonneg ((L : ℝ) / k / 2 - 2)
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        gcongr
        · grw [← sum_Ioc_consecutive _ one_le_two (by omega), sum_Ioc_inv_sq_le_sub two_ne_zero (by omega), sub_le_self _ (by positivity)]
          norm_num [show Ioc 1 2 = {2} from rfl]
        · simp [mul_comm]

theorem exists_primitive {M : ℕ} (m : M ≠ 0) {α ε : ℝ} (a : 0 < α) (e : 0 < ε) (β : ℝ) :
    ∃ ρ > 0, ∀ᶠ X : ℝ in atTop, ∃ s : Finset (ℤ × ℤ), ρ * X ^ 2 ≤ #s ∧
      ∀ p ∈ s, IsCoprime p.1 p.2 ∧ (p.1 : ZMod M) = 0 ∧ (p.2 : ZMod M) = 1 ∧
        (p.1 : ℝ) ∈ Set.Ico (α * X) ((α + ε) * X) ∧ (p.2 : ℝ) ∈ Set.Ico (β * X) ((β + ε) * X) := by
  have m : (0 : ℝ) < M := by positivity
  obtain ⟨α, a', rfl⟩ : ∃ x > 0, M * x = α := ⟨α / M, by positivity, by field_simp⟩
  obtain ⟨β, rfl⟩ : ∃ x, M * x = β := ⟨β / M, by field_simp⟩
  obtain ⟨ε, e', rfl⟩ : ∃ x > 0, 2 * M * x = ε := ⟨ε / M / 2, by positivity, by field_simp⟩
  refine ⟨ε ^ 2 / 32, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((M + 1) / (M * ε)), eventually_ge_atTop (160 * (α + ε + 2) / ε ^ 2)] with X x u v
  rw [div_le_iff₀ (by positivity)] at u v
  have A := Nat.ceil_lt_add_one (a := α * X) (by positivity)
  have L := Nat.ceil_lt_add_one (a := ε * X) (by positivity)
  have k := card_coprime_ge M ⌈β * X⌉ (A := ⌈α * X⌉₊) (by positivity) ⌈ε * X⌉₊
  rw [← card_image_of_injective (f := fun p : ℕ × ℕ => ((M * (⌈α * X⌉₊ + p.1), M * (⌈β * X⌉ + p.2) + 1) : ℤ × ℤ)) _
    (fun p q => by simp [Prod.ext_iff, ‹M ≠ 0›])] at k
  refine ⟨_, le_trans ?_ k, forall_mem_image.2 fun p i => ?_⟩
  · have l : (ε * X) ^ 2 ≤ (⌈ε * X⌉₊ : ℝ) ^ 2 := by gcongr; exact Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_left v (zero_le_one.trans x)]
  simp only [mem_filter, mem_product, mem_range, Nat.lt_ceil] at i
  refine ⟨.mul_left ⟨-(⌈β * X⌉ + p.2), 1, by ring⟩ (Int.isCoprime_iff_gcd_eq_one.2 i.2), by simp, by simp, ⟨?_, ?_⟩, ?_, ?_⟩ <;> push_cast
  · linear_combination (M : ℝ) * (Nat.le_ceil (α * X) + p.1.cast_nonneg (α := ℝ))
  · linarith [mul_lt_mul_of_pos_left (add_lt_add A i.1.1) m]
  · linear_combination (M : ℝ) * (Int.le_ceil (β * X) + p.2.cast_nonneg (α := ℝ))
  · linarith [mul_lt_mul_of_pos_left (add_lt_add (Int.ceil_lt_add_one (β * X)) i.1.2) m]

theorem farey {H : ℝ → ℝ} (C : Continuous H) (P : ∀ x, 0 ≤ H x) {s : Finset (ℤ × ℤ)} {h r : ℝ} (l : 0 ≤ h)
    (cop : ∀ p ∈ s, IsCoprime p.1 p.2) (near : ∀ p ∈ s, ∀ q ∈ s, p.2 - q.2 < p.1 ∧ h * p.1 * q.1 ≤ 1)
    (big : ∀ p ∈ s, ∀ a b : ℤ, a * p.2 - b * p.1 = 1 → ∀ x ∈ Set.Ioc 0 h, r ≤ H (a / p.1 + x)) : #s * (h * r) ≤ ∫ x in (0 : ℝ)..1, H x := by
  have c p (i : p ∈ s) : 0 < p.1 := by simpa using (near p i p i).1
  have c' p (i : p ∈ s) : (0 : ℝ) < p.1 := mod_cast c p i
  have k p (i : p ∈ s) : ∃ a b : ℤ, a * p.2 - b * p.1 = 1 ∧ (0 : ℝ) ≤ a ∧ (a : ℝ) + 1 ≤ p.1 := by
    obtain ⟨b, a, e⟩ := cop p i
    exact ⟨a % p.1, -b - a / p.1 * p.2, by rw [Int.emod_def]; linear_combination e, mod_cast Int.emod_nonneg _ (c p i).ne',
      mod_cast Int.emod_lt_of_pos _ (c p i)⟩
  choose! a b e u v using k
  let J (p : ℤ × ℤ) := Set.Ioc (a p / p.1 : ℝ) (a p / p.1 + h)
  have le p (i : p ∈ s) q (j : q ∈ s) x (m : x ∈ J p) (n : x ∈ J q) : a p * q.1 ≤ a q * p.1 := by
    have := c' p i; have := c' q j
    have k := m.1.trans_le n.2
    field_simp at k
    rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]; push_cast; linarith [(near p i q j).2]
  calc _ = ∑ p ∈ s, ∫ _ in J p, r := by simp [J, l]
    _ ≤ ∑ p ∈ s, ∫ x in J p, H x := sum_le_sum fun p i => setIntegral_mono_on continuous_const.integrableOn_Ioc C.integrableOn_Ioc measurableSet_Ioc
      fun x m => by simpa using big p i _ _ (e p i) (x - a p / p.1) ⟨sub_pos.2 m.1, sub_le_iff_le_add'.2 m.2⟩
    _ = ∫ x in ⋃ p ∈ s, J p, H x := by
      refine (integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) (fun p i q j w => Set.disjoint_left.2 fun x m n => w ?_)
        fun _ _ => C.integrableOn_Ioc).symm
      have k := (le p i q j x m n).antisymm (le q j p i x n m)
      have t : p.1 = q.1 := Int.dvd_antisymm (c p i).le (c q j).le ⟨a q * p.2 - b p * q.1, by linear_combination p.2 * k - q.1 * e p i⟩
        ⟨a p * q.2 - b q * p.1, by linear_combination -q.2 * k - p.1 * e q j⟩
      rw [t, mul_left_inj' (c q j).ne'] at k
      refine Prod.ext t (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := p.1) ⟨b p * q.2 - b q * p.2, ?_⟩
        (abs_sub_lt_iff.2 ⟨(near p i q j).1, t ▸ (near q j p i).1⟩)))
      linear_combination q.2 * e p i - p.2 * e q j - p.2 * q.2 * k + b q * p.2 * t
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set C.integrableOn_Ioc (.of_forall P) (.of_forall (Set.iUnion₂_subset fun p i =>
        Set.Ioc_subset_Ioc (div_nonneg (u p i) (c' p i).le) ?_))
      rw [div_add' _ _ _ (c' p i).ne', div_le_one (c' p i)]
      nlinarith [u p i, v p i, (near p i p i).2]

end Maass.Automorphic.Series
