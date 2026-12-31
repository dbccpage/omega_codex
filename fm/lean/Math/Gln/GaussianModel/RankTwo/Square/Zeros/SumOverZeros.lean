import Mathlib

noncomputable section
namespace RankTwoForms.FewZeros
open Real Finset
variable {a b x C : ℝ} {d : ℕ}

def decay (a x : ℝ) : ℝ := a / (1 + a * |x|)
def weight (a x : ℝ) : ℝ := decay a x ^ 2 * √(1 + a * |x|)

theorem decay_pos (p : 0 < a) (x) : 0 < decay a x := by unfold decay; positivity
theorem weight_nonneg (a x) : 0 ≤ weight a x := by unfold weight; positivity

theorem le_decay {y : ℝ} (p : 0 < a) (l : y ≤ C * a) (k : y * |x| ≤ C) : y ≤ 2 * C * decay a x := by
  rw [decay, ← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith

theorem sum_weight (p : 0 < a) (l : a ≤ 1) (F : Finset ℤ) : ∑ n ∈ F, weight a n ≤ 6 * a := by
  have k (N : ℕ) : ∑ n ∈ range (N + 1), weight a n ≤ 3 * a - 2 * a / √(1 + a * N) := by
    induction N with
    | zero => simp [weight, decay]; nlinarith
    | succ N h =>
      have u := sq_sqrt (by positivity : 0 ≤ 1 + a * N); have v := sq_sqrt (by positivity : 0 ≤ 1 + a * (N + 1 : ℕ))
      have u0 : 0 < √(1 + a * N) := by positivity
      have le : √(1 + a * N) ≤ √(1 + a * (N + 1 : ℕ)) := by gcongr; simp
      grw [sum_range_succ, h, weight, decay, Nat.abs_cast]
      generalize √(1 + a * N) = x, √(1 + a * (N + 1 : ℕ)) = y at *
      have v0 := u0.trans_le le
      rw [← v]; field_simp
      obtain rfl : a = y ^ 2 - x ^ 2 := by rw [u, v]; push_cast; ring
      linarith [show 0 ≤ (y - x) ^ 2 * (2 * y + x) by positivity]
  have j := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => weight a n) (subset_range_sup_succ (F.image Int.natAbs)) fun _ _ _ => weight_nonneg ..
  have i := j.trans ((k _).trans (sub_le_self _ (by positivity)))
  calc _ = ∑ n ∈ F, weight a n.natAbs := by simp [weight, decay]
    _ ≤ 2 * ∑ n ∈ F.image Int.natAbs, weight a n := by
      rw [Finset.sum_comp (fun n : ℕ => weight a n), mul_sum]
      refine sum_le_sum fun n _ => (nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonneg_right (mod_cast ?_) (weight_nonneg ..))
      exact (card_le_card fun _ => by simp [Int.natAbs_eq_iff]).trans (card_le_two (a := (n : ℤ)) (b := -n))
    _ ≤ _ := by linarith

def Counted (C : ℝ) (n : (Fin d → ℤ) → ℝ → ℕ) : Prop := ∀ k, ∀ X ≥ (1 : ℝ), (∀ i, |(k i : ℝ)| ≤ X) → ∀ T, |T| ≤ X → ∀ F : Finset ℝ,
  (∀ t ∈ F, |t - T| ≤ 1 / 2) → ∑ t ∈ F, (n k t : ℝ) ≤ C * (1 + log X)

variable {n : (Fin d → ℤ) → ℝ → ℕ} (h : Counted C n) (c : 0 ≤ C) (a0 : 0 < a) (a1 : a ≤ 1) (b0 : 0 < b) (b1 : b ≤ 1)
include a0 a1 b0 b1

theorem log_sides_nonpos : log (a * b ^ d) ≤ 0 := log_nonpos (by positivity) ((mul_le_of_le_one_right a0.le (pow_le_one₀ b0.le b1)).trans a1)

include h c

theorem Counted.sum_near (k) (T : ℝ) {F : Finset ℝ} (near : ∀ t ∈ F, |t - T| ≤ 1 / 2) :
    ∑ t ∈ F, n k t * (decay a t * ∏ i, decay b (k i)) ^ 2 ≤ 8 * C * (1 - log (a * b ^ d)) * ((∏ i, weight b (k i)) * weight a T) := by
  let P := ∏ i, (1 + |(k i : ℝ)|)
  let Y := √(1 + a * |T|) * ∏ i, √(1 + b * |(k i : ℝ)|)
  have p : 1 ≤ P := one_le_prod₀ (by simp)
  have y : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (by simp; positivity) (one_le_prod₀ fun _ _ => by simp; positivity)
  have t := abs_nonneg T
  have le : (1 + |T|) * P * (a * b ^ d) ≤ Y ^ 2 := by
    rw [mul_mul_mul_comm, mul_pow, ← prod_pow, ← Fin.prod_const d b, ← prod_mul_distrib]
    gcongr ?_ * ∏ i, ?_ with i <;> rw [sq_sqrt (by positivity)] <;> linarith
  have lg : 1 + log ((1 + |T|) * P) ≤ 2 * (1 - log (a * b ^ d)) * Y := by
    have := log_le_log (by positivity) le
    rw [log_mul (by positivity) (by positivity), log_pow Y, Nat.cast_ofNat] at this
    nlinarith [log_le_sub_one_of_pos (one_pos.trans_le y), log_sides_nonpos (d := d) a0 a1 b0 b1]
  have count := h k ((1 + |T|) * P) (by nlinarith) (fun i => by
    have : ∏ i ∈ {i}, (1 + |(k i : ℝ)|) ≤ P := prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => by positivity) (by simp)
    rw [prod_singleton] at this; nlinarith) T (by nlinarith) F near
  have pos := prod_pos (s := univ) fun i _ => decay_pos b0 (k i)
  calc _ ≤ ∑ t ∈ F, n k t * (2 * decay a T * ∏ i, decay b (k i)) ^ 2 := sum_le_sum fun t m => by
        have := decay_pos a0 t; gcongr
        rw [decay, decay, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_left_comm 2]; gcongr a * ?_
        nlinarith [abs_sub_abs_le_abs_sub T t, abs_sub_comm T t, near t m, abs_nonneg t]
    _ ≤ _ := by grw [← sum_mul, count, lg]; simp only [weight, prod_mul_distrib, prod_pow, Y]; exact le_of_eq (by ring)

theorem Counted.sum_le (F : Finset ((Fin d → ℤ) × ℝ)) :
    ∑ x ∈ F, n x.1 x.2 * (decay a x.2 * ∏ i, decay b (x.1 i)) ^ 2 ≤ 48 * 6 ^ d * C * (a * b ^ d * (1 - log (a * b ^ d))) := by
  let B := Fintype.piFinset fun i => F.image (·.1 i)
  have o : 0 ≤ 1 - log (a * b ^ d) := by linarith [log_sides_nonpos (d := d) a0 a1 b0 b1]
  calc _ ≤ ∑ k ∈ B, ∑ t ∈ F.image Prod.snd, n k t * (decay a t * ∏ i, decay b (k i)) ^ 2 := by
        rw [← sum_product']
        exact sum_le_sum_of_subset_of_nonneg (fun x m => mem_product.2 ⟨Fintype.mem_piFinset.2 fun _ => mem_image_of_mem _ m, mem_image_of_mem _ m⟩) fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ B, ∑ T ∈ (F.image Prod.snd).image round, 8 * C * (1 - log (a * b ^ d)) * ((∏ i, weight b (k i)) * weight a T) := sum_le_sum fun k _ =>
      (sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem round) _).ge.trans (sum_le_sum fun T _ =>
        h.sum_near c a0 a1 b0 b1 k T fun t m => (mem_filter.1 m).2 ▸ abs_sub_round t)
    _ ≤ 8 * C * (1 - log (a * b ^ d)) * ((∏ _ : Fin d, 6 * b) * (6 * a)) := by
      simp only [← mul_sum, ← sum_mul]
      rw [← prod_univ_sum _ fun _ (n : ℤ) => weight b n]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => weight_nonneg ..) fun _ _ => sum_weight b0 b1 _)
        (sum_weight a0 a1 _) (sum_nonneg fun _ _ => weight_nonneg ..) (by positivity)) (by positivity)
    _ = _ := by rw [Fin.prod_const]; ring

end RankTwoForms.FewZeros
