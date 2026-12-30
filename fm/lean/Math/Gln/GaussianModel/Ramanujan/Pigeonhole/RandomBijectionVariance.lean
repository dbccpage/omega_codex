import Mathlib

namespace RamanujanBound.Pigeon
open Finset Function Equiv
open scoped BigOperators

variable {σ c : Type} [Fintype σ] [DecidableEq σ] [Fintype c] [Nonempty c]

theorem expect_swap (F : Perm σ → ℝ) (i k : σ) : 𝔼 π, F (π * Equiv.swap i k) = 𝔼 π, F π := Fintype.expect_equiv (.mulRight _) _ _ fun _ => rfl

theorem expect_perm (f : σ → ℝ) (i : σ) : 𝔼 π : Perm σ, f (π i) = 𝔼 j, f j := by
  have : Nonempty σ := ⟨i⟩
  calc _ = 𝔼 k, 𝔼 π : Perm σ, f (π k) := by rw [expect_congr (s := (univ : Finset σ)) rfl fun k _ => (expect_swap _ i k).symm]; simp
    _ = _ := by rw [expect_comm, expect_congr rfl fun (π : Perm σ) _ => Fintype.expect_equiv π _ f fun _ => rfl, Fintype.expect_const]

theorem expect_perm_mul {f g : σ → ℝ} (p : ∀ j, 0 ≤ f j * g j) {i k : σ} (n : i ≠ k) :
    (Fintype.card σ - 1) * 𝔼 π : Perm σ, f (π i) * g (π k) ≤ Fintype.card σ * ((𝔼 j, f j) * 𝔼 j, g j) := calc
  _ = ∑ _l ∈ univ.erase i, 𝔼 π : Perm σ, f (π i) * g (π k) := by rw [sum_erase_eq_sub (mem_univ _)]; simp [sub_mul]
  _ = ∑ l ∈ univ.erase i, 𝔼 π : Perm σ, f (π i) * g (π l) := sum_congr rfl fun l m => by
    rw [← expect_swap _ k l]; simp [swap_apply_of_ne_of_ne n (ne_of_mem_erase m).symm]
  _ ≤ ∑ l, 𝔼 π : Perm σ, f (π i) * g (π l) := by
    rw [sum_erase_eq_sub (mem_univ _)]; exact sub_le_self _ (expect_nonneg fun _ _ => p _)
  _ = _ := by
    simp only [← expect_sum_comm, ← mul_sum, Equiv.sum_comp _ g, ← expect_mul, expect_perm f]
    rw [← Fintype.card_mul_expect]; ring

theorem expect_update (F : (σ → c) → ℝ) (j : σ) : 𝔼 v, F v = 𝔼 v, 𝔼 w, F (update v j w) := by
  rw [← expect_product', univ_product_univ, Fintype.expect_bijective (fun p : (σ → c) × c => (update p.1 j p.2, p.1 j))
    (Involutive.bijective fun _ => by simp) _ (F ·.1) fun _ => rfl, ← univ_product_univ, expect_product]
  simp

theorem expect_eval (f : c → ℝ) (j : σ) : 𝔼 v : σ → c, f (v j) = 𝔼 w, f w := by rw [expect_update _ j]; simp

theorem expect_eval_mul (f g : c → ℝ) {j k : σ} (n : j ≠ k) : 𝔼 v : σ → c, f (v j) * g (v k) = (𝔼 w, f w) * 𝔼 w, g w := by
  rw [expect_update _ k]; simp [n, ← mul_expect, ← expect_mul, expect_eval]

theorem variance_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : σ → Ω → ℝ) (lo : ∀ i ω, 0 ≤ F i ω) (hi : ∀ i ω, F i ω ≤ 1)
    (h : Pairwise fun i k => (Fintype.card σ - 1) * 𝔼 ω, F i ω * F k ω ≤ Fintype.card σ * ((𝔼 ω, F i ω) * 𝔼 ω, F k ω)) :
    ∃ m : ℝ, 𝔼 ω, (∑ i, (F i ω - F i ω ^ 2) + (∑ i, F i ω - m) ^ 2) ≤ Fintype.card σ := by
  obtain ⟨μ, e⟩ : ∃ μ : σ → ℝ, ∀ i, 𝔼 ω, F i ω = μ i := ⟨_, fun _ => rfl⟩
  have μ0 (i) : 0 ≤ μ i := e i ▸ expect_nonneg fun _ _ => lo ..
  have μ1 (i) : μ i ≤ 1 := e i ▸ expect_le univ_nonempty fun _ _ => hi ..
  have cov (i k) : 𝔼 ω, (F i ω - μ i) * (F k ω - μ k) = 𝔼 ω, F i ω * F k ω - μ i * μ k := by
    simp [sub_mul, mul_sub, expect_sub_distrib, ← mul_expect, ← expect_mul, e]
  refine ⟨∑ i, μ i, ?_⟩
  simp only [← sum_sub_distrib, sq, sum_mul_sum, expect_add_distrib, expect_sum_comm, cov, expect_sub_distrib, e]
  rw [← sum_add_distrib]
  refine (sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  have : ∑ k ∈ univ.erase i, (𝔼 ω, F i ω * F k ω - μ i * μ k) ≤ μ i := by
    obtain z | z := (univ.erase i).eq_empty_or_nonempty
    · rw [z]; exact μ0 i
    rw [← card_mul_expect, mul_expect, cast_card_erase_of_mem (mem_univ _), card_univ]
    refine expect_le z fun k m => ?_
    have := h (ne_of_mem_erase m).symm
    simp only [e] at this; linarith [mul_le_of_le_one_right (μ0 i) (μ1 k)]
  rw [sum_erase_eq_sub (mem_univ _)] at this; linarith [sq_nonneg (μ i - 1)]

theorem variance_slots (x : σ → σ → c → ℝ) (lo : ∀ i j v, 0 ≤ x i j v) (hi : ∀ i j v, x i j v ≤ 1) : ∃ m : ℝ, 𝔼 π : Perm σ, 𝔼 v : σ → c,
    (∑ i, (x i (π i) (v (π i)) - x i (π i) (v (π i)) ^ 2) + (∑ i, x i (π i) (v (π i)) - m) ^ 2) ≤ Fintype.card σ := by
  have := variance_le (fun i (p : Perm σ × (σ → c)) => x i (p.1 i) (p.2 (p.1 i))) (by simp [lo]) (by simp [hi])
  simp only [← univ_product_univ, expect_product] at this
  refine this fun i k n => ?_
  simp only [expect_eval, fun (π : Perm σ) (f g : c → ℝ) => expect_eval_mul f g (π.injective.ne n), fun i => expect_perm (fun j => 𝔼 w, x i j w) i]
  exact expect_perm_mul (f := fun j => 𝔼 w, x i j w) (g := fun j => 𝔼 w, x k j w)
    (fun _ => mul_nonneg (expect_nonneg fun _ _ => lo ..) (expect_nonneg fun _ _ => lo ..)) n

end RamanujanBound.Pigeon
