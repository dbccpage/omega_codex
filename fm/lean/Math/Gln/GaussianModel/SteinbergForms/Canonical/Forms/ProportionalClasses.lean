import Gln.GaussianModel.SteinbergForms.Canonical.Langton.ClassesKillDivisor
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Defs

noncomputable section
namespace SteinbergForms.Canonical.Langton.Scale
open Finset Polynomial
open Lifting (beta Nets)

variable (c : Scale) (q : ℕ) {m : ℕ} {P Q : ℝ[X]}

def slant (s : Fin 2) : ℝ := ![-(q : ℝ), 1] (c.swap s) * c.step s

theorem slant_ne [NeZero q] (s) : c.slant q s ≠ 0 := mul_ne_zero (by generalize c.swap s = k; fin_cases k <;> simp [NeZero.ne]) (c.pos s).ne'

theorem sum_slope (h : P.natDegree ≤ m) (t : ℝ) (k) : ∑ a ∈ range (m + 1), Lifting.slope (m + 1) k a * P.eval (a * t) = k.factorial * (P.coeff k * t ^ k) := by
  rw [← comp_C_mul_X_coeff, Lagrange.eq_interpolate (f := P.comp (C t * X)) (s := range (m + 1)) Nat.cast_injective.injOn
    ((degree_lt_iff_coeff_zero ..).2 fun k l => by simp [coeff_eq_zero_of_natDegree_lt (p := P) (n := k) (by grind)])]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, mul_sum, Lifting.slope, eval_comp, eval_mul, eval_C, eval_X, mul_comm t]; congr! 1; ring

theorem beta_mul (p : P.natDegree ≤ m) (r : Q.natDegree ≤ m) : (beta (m + 1) q fun a => P.eval (c.d a 0) * Q.eval (c.d a 1)) =
    ∑ k ∈ range (m + 1), c.slant q 0 ^ k * c.slant q 1 ^ (m - k) * k.factorial * (m - k).factorial * (P.coeff k * Q.coeff (m - k)) := by
  have e (f g : ℕ → ℝ) : (beta (m + 1) q fun a => f (a 0) * g (a 1)) = ∑ k ∈ range (m + 1), (-q) ^ k *
      ((∑ a ∈ range (m + 1), Lifting.slope (m + 1) k a * f a) * ∑ a ∈ range (m + 1), Lifting.slope (m + 1) (m - k) a * g a) := by
    simp only [sum_mul_sum]; simp [beta, mul_sum]; congr! 3; ring
  obtain ⟨x, y⟩ | ⟨x, y⟩ : c.swap 0 = 0 ∧ c.swap 1 = 1 ∨ c.swap 0 = 1 ∧ c.swap 1 = 0 := by generalize c.swap = g; revert g; decide
  · simp only [d_apply, x, y, e (P.eval <| · * c.step 0) (Q.eval <| · * c.step 1), sum_slope p, sum_slope r, slant]; congr! 1; simp [-neg_mul]; ring
  · simp only [d_apply, x, y, mul_comm (P.eval _), e (Q.eval <| · * c.step 1) (P.eval <| · * c.step 0), sum_slope p, sum_slope r, slant]
    rw [← sum_flip]; congr! 1 with k l; rw [Nat.sub_sub_self (by grind)]; simp [-neg_mul]; ring

theorem beta_monomial (p : P.natDegree ≤ m) {j} (l : j ≤ m) : (beta (m + 1) q fun a => P.eval (c.d a 0) * c.d a 1 ^ (m - j)) =
    c.slant q 0 ^ j * c.slant q 1 ^ (m - j) * j.factorial * (m - j).factorial * P.coeff j := by
  have := c.beta_mul q p (Q := X ^ (m - j)) (by simp)
  rw [sum_eq_single_of_mem j (by grind) fun k _ _ => by simp [show m - k ≠ m - j by grind]] at this; simpa using this

theorem agree {c' : Scale} {q' κ κ'} [NeZero q] (e : c.slant q 0 * c'.slant q' 1 = c'.slant q' 0 * c.slant q 1) (k : κ * c.slant q 1 ^ m = κ' * c'.slant q' 1 ^ m) :
    Agree (m + 1) c c' (κ • Filling.farSides (m + 1) q) (κ' • Filling.farSides (m + 1) q') := fun p i a j b => by
  have h (c : Scale) q := c.beta_monomial q (P := X ^ i) (by simpa using Nat.le_of_lt_succ a) (m.sub_le j)
  simp only [eval_pow, eval_X, Nat.sub_sub_self (Nat.le_of_lt_succ b)] at h
  obtain ⟨t, x⟩ : ∃ t, c'.slant q' 1 = t * c.slant q 1 := ⟨_, (div_mul_cancel₀ _ (c.slant_ne q 1)).symm⟩
  have y : c'.slant q' 0 = t * c.slant q 0 := mul_right_cancel₀ (c.slant_ne q 1) (by rw [← e, x]; ring)
  have z : κ = κ' * (t ^ (m - j) * t ^ j) := mul_right_cancel₀ (pow_ne_zero m (c.slant_ne q 1)) (by rw [k, x, pow_sub_mul_pow _ (by omega)]; ring)
  simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, Filling.farSides]; split
  · rw [h, h, x, y, z]; ring
  · simp

theorem exists_ratio [NeZero m] {G} (mem : G ∈ polys (m + 1)) {μ t : ℝ} (diag : ∀ k ≤ 2 * m, (G fun _ => k) = μ * (t + k) ^ (2 * m - 1)) : ∃ A B, A + B = μ ∧
    ∀ (c : Scale) (q) [NeZero q], (∀ x ∈ Nets.window _ (2 * m), (beta (m + 1) q fun a => G (c.d (x + a))) = 0) → c.slant q 1 * A + c.slant q 0 * B = 0 := by
  obtain ⟨P, deg, e⟩ : ∃ P : ℕ → ℝ[X], (∀ j, (P j).natDegree ≤ m) ∧ ∀ x, G x = ∑ j ∈ range (m + 1), (P j).eval (x 0) * x 1 ^ (m - j) := by
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ (fun _ _ _ _ ⟨P, a, b⟩ ⟨Q, c, d⟩ => ⟨P + Q, fun j => natDegree_add_le_of_degree_le (a j) (c j), by simp [b, d, add_mul, sum_add_distrib]⟩)
      (fun r _ _ ⟨P, a, b⟩ => ⟨r • P, fun j => (natDegree_smul_le ..).trans (a j), by simp [b, mul_sum, mul_assoc]⟩) mem
    rintro _ ⟨i, a, j, b, rfl⟩
    exact ⟨fun k => if k = m - j then X ^ i else 0, fun _ => by dsimp; split <;> simp; omega, by simp [apply_ite (eval _), Nat.sub_sub_self (Nat.le_of_lt_succ b)]⟩
  have zero {P : ℝ[X]} {s : ℝ} (p : 0 < s) (l : P.natDegree ≤ 2 * m) (h : ∀ k ≤ 2 * m, P.eval (k * s) = 0) : P = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (f := fun k : Fin (2 * m + 1) => k * s) (fun _ _ => by simp [p.ne', Fin.val_inj]) (h _ ·.is_le) (by simpa)
  have high j k (l : m < k) := coeff_eq_zero_of_natDegree_lt ((deg j).trans_lt l)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne m)
  refine ⟨(P 0).coeff n, (P 1).coeff (n + 1), ?_, fun c q _ h => ?_⟩
  · have := congrArg (coeff · (2 * (n + 1) - 1)) <| zero (P := ∑ j ∈ range (n + 2), P j * X ^ (n + 1 - j) - C μ * (X + C t) ^ (2 * (n + 1) - 1)) one_pos
      ((natDegree_sub_le ..).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun j _ => by grw [natDegree_mul_le, deg, natDegree_X_pow]; omega)
        (by grw [natDegree_C_mul_le, natDegree_pow_X_add_C]; omega))) fun k l => by simp [eval_finsetSum, add_comm _ t, ← diag k l, e]
    simp only [coeff_sub, finsetSum_coeff, coeff_mul_X_pow', coeff_C_mul, coeff_X_add_C_pow] at this
    rw [sum_range_succ', sum_range_succ', sum_eq_zero fun j l => by rw [high _ _ (by grind), ite_self]] at this
    simpa [show 2 * (n + 1) - 1 = n + (n + 1) by omega, sub_eq_zero, add_comm] using this
  have := congrArg (coeff · n) <| zero (P := ∑ j ∈ range (n + 2), C (c.slant q 0 ^ j * c.slant q 1 ^ (n + 1 - j) * j.factorial * (n + 1 - j).factorial) * hasseDeriv j (P j))
    (c.pos 0) (natDegree_sum_le_of_forall_le _ _ fun j _ => by grw [natDegree_C_mul_le, natDegree_hasseDeriv_le, deg]; omega) fun k l => by
      rw [← h (Pi.single (c.swap 0) k) (Nets.mem_window.2 fun _ => by grind), eval_finsetSum]
      simp only [e]; rw [← sum_fn, map_sum]; refine sum_congr rfl fun j b => ?_
      rw [eval_C_mul, ← taylor_coeff, ← c.beta_monomial q (by simpa using deg j) (by grind)]; simp [taylor_eval, add_mul, add_comm]
  simp only [finsetSum_coeff, coeff_C_mul, hasseDeriv_coeff] at this
  rw [sum_range_succ', sum_range_succ', sum_eq_zero fun j _ => by simp [high]] at this
  simp [Nat.factorial_succ] at this
  exact mul_left_cancel₀ (a := c.slant q 1 ^ n * ((n + 1) * n.factorial)) (by have := c.slant_ne q 1; positivity) (by linear_combination this)

end SteinbergForms.Canonical.Langton.Scale
