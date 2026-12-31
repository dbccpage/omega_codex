import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic.Local
open Complex Finset Metric
variable {b c : ℕ → ℂ} {x α β : ℂ}

def newton (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∑ i : Fin (k + 1), newton b i * b (k + 1 - i)) / (k + 1)

@[simp] theorem newton_zero : newton b 0 = 1 := by rw [newton]
@[simp] theorem newton_one : newton b 1 = b 1 := by simp [newton]

theorem mul_newton (b) : ∀ k : ℕ, k * newton b k = ∑ i ∈ range k, newton b i * b (k - i)
  | 0 => by simp
  | k + 1 => by rw [newton, sum_range, Nat.cast_succ, mul_div_cancel₀ _ k.cast_add_one_ne_zero]

theorem norm_newton (h : ∀ j, ‖b j‖ ≤ 2) : ∀ k, ‖newton b k‖ ≤ k + 1
  | 0 => by simp
  | k + 1 => by
    have e (n : ℕ) : ∑ i ∈ range n, (i + 1 : ℝ) * 2 = n * (n + 1) := by induction n <;> simp [sum_range_succ, *]; ring
    refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 k.succ_pos)
    rw [← e, ← Complex.norm_natCast, ← norm_mul, mul_newton]
    exact norm_sum_le_of_le _ fun i m => have := mem_range.1 m; norm_mul_le_of_le (norm_newton h i) (h _)

theorem newton_step (h : ∀ j > 0, b j = α ^ j + β ^ j) (k : ℕ) : newton b (k + 2) = (α + β) * newton b (k + 1) - α * β * newton b k := by
  let A (α : ℂ) k := ∑ i ∈ range k, newton b i * α ^ (k - i)
  have step α k : A α (k + 1) = α * (A α k + newton b k) := by
    simp only [A, sum_range_succ, mul_add, mul_sum]; congr 1
    · exact sum_congr rfl fun i m => by rw [Nat.succ_sub (mem_range.1 m).le, pow_succ]; ring
    · simp [mul_comm]
  have e (k : ℕ) : k * newton b k = A α k + A β k := by
    rw [mul_newton, ← sum_add_distrib]; exact sum_congr rfl fun i m => by rw [h _ (by simpa using m), mul_add]
  refine mul_left_cancel₀ (k + 1).cast_add_one_ne_zero ?_
  have e₁ := e (k + 1); have e₂ := e (k + 2); push_cast at *
  linear_combination e₂ - (α + β) * e₁ + α * β * e k + step α (k + 1) + step β (k + 1) - β * step α k - α * step β k

theorem summable_series {C : ℝ} (h : ∀ k : ℕ, ‖c k‖ ≤ C * (k + 1)) (l : ‖x‖ < 1) : Summable fun k => ‖c k * x ^ k‖ :=
  ((summable_choose_mul_geometric_of_norm_lt_one 1 (r := ‖x‖) (by simpa)).mul_left C).of_norm_bounded fun k => by
    simp [← mul_assoc]; grw [h]

theorem hasDerivAt_series {C : ℝ} (h : ∀ k : ℕ, ‖c k‖ ≤ C * (k + 1)) (l : ‖x‖ < 1) :
    ∃ y, HasDerivAt (fun x => ∑' k, c k * x ^ k) y x ∧ HasSum (fun k : ℕ => (k + 1 : ℕ) * c (k + 1) * x ^ k) y := by
  obtain ⟨r, l, l'⟩ := exists_between l
  have p := (norm_nonneg x).trans l.le
  have s := summable_series h (x := r) (by rwa [Complex.norm_of_nonneg p])
  have le (k w) (m : w ∈ ball (0 : ℂ) r) : ‖c k * w ^ k‖ ≤ ‖c k * r ^ k‖ := by simp [abs_of_nonneg p]; grw [mem_ball_zero_iff.1 m]
  refine ⟨_, ((differentiableOn_tsum_of_summable_norm s (by fun_prop) isOpen_ball le).differentiableAt (isOpen_ball.mem_nhds (by simpa))).hasDerivAt, ?_⟩
  simpa [mul_left_comm, mul_assoc] using (hasSum_nat_add_iff' 1).2 (hasSum_deriv_of_summable_norm s (by fun_prop) isOpen_ball le (mem_ball_zero_iff.2 l))

theorem tsum_newton (h : ∀ j, ‖b j‖ ≤ 2) (l : ‖x‖ < 1) : ∑' k, newton b k * x ^ k = exp (∑' j, b j / j * x ^ j) := by
  have n (k : ℕ) : ‖newton b k‖ ≤ 1 * (k + 1) := by simpa using norm_newton h k
  have d x (m : x ∈ ball (0 : ℂ) 1) : HasDerivAt (fun x => (∑' k, newton b k * x ^ k) * exp (-∑' j, b j / j * x ^ j)) 0 x := by
    rw [mem_ball_zero_iff] at m
    obtain ⟨y, d, e⟩ := hasDerivAt_series n m
    obtain ⟨y', d', e'⟩ := hasDerivAt_series (c := fun j => b j / j) (C := 2) (fun k => norm_mul_le_of_le (h k) (by simpa using k.cast_inv_le_one.trans (by simp))) m
    simp only [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _) : (_ : ℂ) ≠ 0)] at e'
    have : (∑' k, newton b k * x ^ k) * y' = y := by
      rw [← e.tsum_eq, ← e'.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_series n m) e'.summable.norm]
      refine tsum_congr fun k => ?_
      rw [mul_newton, sum_mul]
      exact sum_congr rfl fun i m => by rw [mem_range_succ_iff] at m; rw [← pow_mul_pow_sub x m, Nat.succ_sub m]; ring
    exact (d.fun_mul d'.fun_neg.cexp).congr_deriv (by rw [← this]; ring)
  have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected (fun x m => (d x m).differentiableAt.differentiableWithinAt)
    (fun x m => (d x m).deriv) (mem_ball_zero_iff.2 l) (mem_ball_self one_pos)
  simpa [zero_pow_eq, exp_neg, mul_inv_eq_one₀] using this

theorem newton_eq (h : ∀ j > 0, b j = α ^ j + β ^ j) : ∀ k, newton b k = sym α β k
  | 0 => by simp
  | 1 => by simp [h]
  | k + 2 => by rw [newton_step h, sym_add_two, newton_eq h k, newton_eq h (k + 1)]

end Automorphic.Local
