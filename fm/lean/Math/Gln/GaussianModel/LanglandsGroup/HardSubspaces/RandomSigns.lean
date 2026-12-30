import Mathlib

noncomputable section
namespace LanglandsGroupTheory.Hard
open Finset Function
open scoped BigOperators

variable {I V κ : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype κ] {M z : ℝ}

theorem expect_update (g : (I → V) → ℝ) (i : I) : 𝔼 σ, g σ = 𝔼 σ, 𝔼 v, g (update σ i v) := by
  have : Involutive fun p : (I → V) × V => (update p.1 i p.2, p.1 i) := fun p => by simp
  have := Fintype.expect_bijective _ this.bijective _ (g ·.1) fun _ => rfl
  simpa only [← univ_product_univ, expect_product, Fintype.expect_const] using this.symm

theorem expect_mul_indep (f : V → ℝ) {g : (I → V) → ℝ} {i : I} (h : ∀ σ v, g (update σ i v) = g σ) : 𝔼 σ, f (σ i) * g σ = (𝔼 v, f v) * 𝔼 σ, g σ := by
  rw [expect_update _ i]; simp only [update_self, h, ← expect_mul, ← mul_expect]

theorem expect_sq_sum {f : I → V → ℝ} (z : ∀ i, 𝔼 v, f i v = 0) (s : Finset I) : 𝔼 σ : I → V, (∑ i ∈ s, f i (σ i)) ^ 2 = ∑ i ∈ s, 𝔼 v, f i v ^ 2 := by
  simp only [sq, sum_mul_sum, expect_sum_comm]; refine sum_congr rfl fun i m => ?_
  rw [sum_eq_single_of_mem i m fun j _ n => by rw [expect_mul_indep (f i) (by simp [n]), z, zero_mul]]
  simpa using expect_mul_indep (fun v => f i v * f i v) (g := fun _ => 1) (i := i) (by simp)

def dot (x y : κ → Bool) : ℝ := ∑ l, if x l = y l then 1 else -1

theorem dot_not (x y : κ → Bool) : dot (fun l => !x l) y = -dot x y := by
  rw [dot, dot, ← sum_neg_distrib]; exact sum_congr rfl fun l _ => by cases x l <;> cases y l <;> simp

theorem expect_odd [DecidableEq κ] {f : ℝ → ℝ} (odd : ∀ z, f (-z) = -f z) (y : κ → Bool) : 𝔼 x, f (dot x y) = 0 := by
  have := Fintype.expect_bijective _ (Involutive.bijective (f := fun (x : κ → Bool) l => !x l) fun _ => by simp) _ (fun x => f (dot x y)) fun _ => rfl
  simp only [dot_not, odd, expect_neg_distrib] at this; linarith

theorem expect_sq_dot [DecidableEq κ] (y : κ → Bool) : 𝔼 x, dot x y ^ 2 = Fintype.card κ := by
  unfold dot; rw [expect_sq_sum (f := fun l v => if v = y l then 1 else -1) fun l => by rw [Fintype.expect_eq_sum_div_card]; cases y l <;> simp]
  simp [-Fintype.univ_bool]

theorem expect_sq_sum_dot [DecidableEq κ] (y : I → κ → Bool) : 𝔼 σ : I → κ → Bool, (∑ i, dot (σ i) (y i)) ^ 2 = Fintype.card I * Fintype.card κ := by
  rw [expect_sq_sum (f := fun i x => dot x (y i)) fun i => expect_odd (f := id) (fun _ => rfl) _]; simp [expect_sq_dot]

theorem expect_dot_pow_four : ∀ {n : ℕ} (y : Fin n → Bool), 𝔼 x, dot x y ^ 4 ≤ 3 * (n : ℝ) ^ 2
  | 0, _ => by simp [dot]
  | n + 1, y => by
    have e : 𝔼 x, dot x y ^ 4 = 𝔼 x, (dot x (Fin.tail y) ^ 4 + 6 * dot x (Fin.tail y) ^ 2 + 1) := by
      rw [← Fintype.expect_equiv (Fin.consEquiv fun _ => Bool) _ (fun x => dot x y ^ 4) fun _ => rfl, ← univ_product_univ, expect_product, expect_comm]
      refine expect_congr rfl fun x _ => ?_
      have (b : Bool) : dot (Fin.consEquiv (fun _ => Bool) (b, x)) y = (if b = y 0 then 1 else -1) + dot x (Fin.tail y) := Fin.sum_univ_succ _
      simp only [Fintype.expect_eq_sum_div_card, this]; cases y 0 <;> simp <;> ring
    simp only [e, expect_add_distrib, ← mul_expect, expect_sq_dot, Fintype.expect_const, Fintype.card_fin]; push_cast
    linarith [expect_dot_pow_four (Fin.tail y)]

def trunc (M z : ℝ) : ℝ := if |z| ≤ M then z else 0

theorem trunc_neg : trunc M (-z) = -trunc M z := by simp [trunc, neg_ite]

theorem abs_trunc_le (p : 0 ≤ M) : |trunc M z| ≤ M := by unfold trunc; split_ifs <;> simp [*]

theorem sq_sub_trunc_le (p : 0 < M) : (z - trunc M z) ^ 2 ≤ z ^ 4 / M ^ 2 := by
  unfold trunc; split_ifs with h
  · simp only [sub_self, zero_pow two_ne_zero]; positivity
  · rw [le_div_iff₀ (by positivity), sub_zero, show z ^ 4 = z ^ 2 * |z| ^ 2 by rw [sq_abs]; ring]; gcongr; exact (not_le.1 h).le

theorem expect_abs_sum_le {n : ℕ} (p : 0 < M) (y : I → Fin n → Bool) (s : Finset I) :
    𝔼 σ : I → Fin n → Bool, |∑ i ∈ s, (dot (σ i) (y i) - trunc M (dot (σ i) (y i)))| ≤ 2 * n * √(Fintype.card I) / M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have := expect_mul_sq_le_sq_mul_sq univ (fun σ : I → Fin n → Bool => |∑ i ∈ s, (dot (σ i) (y i) - trunc M (dot (σ i) (y i)))|) fun _ => 1
  simp only [mul_one, one_pow, Fintype.expect_const, sq_abs] at this
  rw [expect_sq_sum (f := fun i x => dot x (y i) - trunc M (dot x (y i))) fun i =>
    expect_odd (f := fun z => z - trunc M z) (fun z => by rw [trunc_neg]; ring) _] at this
  refine this.trans ((sum_le_card_nsmul _ _ (3 * (n : ℝ) ^ 2 / M ^ 2) fun i _ => ?_).trans ?_)
  · refine (expect_le_expect fun x _ => sq_sub_trunc_le p).trans ?_
    rw [← expect_div]; gcongr; exact expect_dot_pow_four _
  · rw [nsmul_eq_mul, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, mul_comm, mul_pow]; gcongr
    exacts [by norm_num, card_le_univ s]

end LanglandsGroupTheory.Hard
