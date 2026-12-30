import Mathlib

namespace RamanujanBound

open Finset

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (q : R) {n k : ℕ}

def qBinom : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n k + q ^ (k + 1) * qBinom n (k + 1)

@[simp] theorem qBinom_zero (n : ℕ) : qBinom q n 0 = 1 := by cases n <;> rfl

@[simp] theorem qBinom_zero_succ (k : ℕ) : qBinom q 0 (k + 1) = 0 := rfl

theorem qBinom_succ (n k : ℕ) : qBinom q (n + 1) (k + 1) = qBinom q n k + q ^ (k + 1) * qBinom q n (k + 1) := rfl

theorem qBinom_of_lt : ∀ {n k : ℕ}, n < k → qBinom q n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by simp [qBinom_succ, qBinom_of_lt (n := n) (k := k) (by omega), qBinom_of_lt (n := n) (k := k + 1) (by omega)]

@[simp] theorem qBinom_self (n : ℕ) : qBinom q n n = 1 := by
  induction n <;> simp [qBinom_succ, qBinom_of_lt, *]

theorem map_qBinom (f : R →+* S) : ∀ n k : ℕ, f (qBinom q n k) = qBinom (f q) n k
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, k + 1 => by simp [qBinom_succ, map_qBinom f n]

@[simp, norm_cast] theorem cast_qBinom (q n k : ℕ) : ((qBinom q n k : ℕ) : R) = qBinom (q : R) n k := map_qBinom q (Nat.castRingHom R) n k

theorem qBinom_one (n : ℕ) : qBinom q n 1 = ∑ i ∈ range n, q ^ i := by
  induction n with
  | zero => simp
  | succ n ih => rw [qBinom_succ, geom_sum_succ, ih]; simp [add_comm]

theorem qBinom_succ' : ∀ n k : ℕ, qBinom q (n + 1) (k + 1) = q ^ (n - k) * qBinom q n k + qBinom q n (k + 1)
  | n, 0 => by simp [qBinom_one, sum_range_succ, add_comm]
  | 0, k + 1 => by simp [qBinom_succ]
  | n + 1, k + 1 => by
    conv_lhs => rw [qBinom_succ, qBinom_succ' n, qBinom_succ' n]
    rw [qBinom_succ q n, qBinom_succ q n, Nat.add_sub_add_right]
    rcases lt_or_ge n (k + 1) with h | h
    · rw [qBinom_of_lt q h]; ring
    · rw [show n - k = n - (k + 1) + 1 by omega]; ring

theorem qBinom_symm : ∀ {n i j : ℕ}, i + j = n → qBinom q n i = qBinom q n j
  | _, 0, _, h | _, _, 0, h => by subst h; simp
  | n + 1, i + 1, j + 1, h => by
    rw [qBinom_succ, qBinom_succ', qBinom_symm (n := n) (i := i) (j := j + 1) (by omega),
      qBinom_symm (n := n) (i := i + 1) (j := j) (by omega), show n - j = i + 1 by omega, add_comm]

theorem qBinom_absorb : ∀ n k : ℕ, qBinom q (k + 1) 1 * qBinom q (n + 1) (k + 1) = qBinom q (n + 1) 1 * qBinom q n k
  | n, 0 => by simp
  | 0, k + 1 => by simp [qBinom_succ]
  | n + 1, k + 1 => calc
    _ = qBinom q (n + 1) (k + 1) + q * (qBinom q (k + 1) 1 * qBinom q (n + 1) (k + 1)) +
          q ^ (k + 2) * (qBinom q (k + 1 + 1) 1 * qBinom q (n + 1) (k + 1 + 1)) := by
      rw [qBinom_succ q (n + 1), qBinom_succ q (k + 1) 0, qBinom_zero]; ring
    _ = _ := by rw [qBinom_absorb n, qBinom_absorb n, qBinom_succ q (n + 1) 0, qBinom_succ q n k, qBinom_zero]; ring

theorem qBinom_pos (q : ℕ) : ∀ {n k : ℕ}, k ≤ n → 0 < qBinom q n k
  | _, 0, _ => by simp
  | n + 1, k + 1, h => Nat.add_pos_left (qBinom_pos q (n := n) (by omega)) _

theorem prod_eq_sum_qBinom (x : R) {N : ℕ} (h : n ≤ N) :
    ∏ i ∈ range n, (1 + q ^ i * x) = ∑ k ∈ range (N + 1), q ^ k.choose 2 * qBinom q n k * x ^ k := by
  induction n generalizing x N with
  | zero => simp [sum_range_succ']
  | succ n ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : N ≠ 0)
    have e : ∏ i ∈ range (n + 1), (1 + q ^ i * x) =
        ∏ i ∈ range n, (1 + q ^ i * (q * x)) + x * ∏ i ∈ range n, (1 + q ^ i * (q * x)) := by
      simp only [prod_range_succ', pow_succ, mul_assoc]; ring
    rw [e]
    nth_rw 1 [ih (q * x) (N := N + 1) (by omega)]
    rw [ih (q * x) (N := N) (by omega), sum_range_succ' _ (N + 1), sum_range_succ' _ (N + 1), add_right_comm, mul_sum, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun k _ => by rw [qBinom_succ, Nat.choose_succ_succ' k 1, Nat.choose_one_right]; ring
    · simp

end RamanujanBound
