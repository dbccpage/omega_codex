import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset

variable {A B B' : Type} [CommRing A] [Ring B] [Ring B'] [Algebra A B] (n : ℕ) (h : ℕ → B) (i : ℕ)

def rem (k : ℕ) : B := if _ : k < n then if i = k then 1 else 0 else ∑ I : Fin n, rem (k - n + I) * h I
decreasing_by omega

variable {n} in
theorem rem_of_lt {k} (l : k < n) : rem n h i k = if i = k then 1 else 0 := by rw [rem, dite_eq_left l]

theorem rem_add (k) : rem n h i (k + n) = ∑ I ∈ range n, rem n h i (k + I) * h I := by rw [rem, sum_range]; simp

@[elab_as_elim] theorem division_induction {P : ℕ → Prop} (low : ∀ k < n, P k) (step : ∀ k, (∀ I ∈ range n, P (k + I)) → P (k + n)) (k) : P k := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain l | l := lt_or_ge k n; · exact low k l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
  exact step k fun I m => ih _ (by simpa using m)

theorem map_rem (f : B →+* B') (k) : f (rem n h i k) = rem n (fun I => f (h I)) i k :=
  division_induction n (fun k l => by simp [rem_of_lt, l]) (fun k ih => by simpa [rem_add] using sum_congr rfl fun I m => by rw [ih I m]) k

theorem rem_graded {P : ℝ → B → Prop} (zero : ∀ d, P d 0) (add : ∀ d a b, P d a → P d b → P d (a + b)) (one : P 0 1)
    (mul : ∀ d b, ∀ I < n, P d b → P (d + (n - I)) (b * h I)) (k : ℕ) : P (k - i) (rem n h i k) := by
  refine division_induction n (fun k l => ?_) (fun k ih => ?_) k
  · rw [rem_of_lt _ _ l]; split_ifs <;> simp [*]
  · rw [rem_add]
    exact sum_induction _ _ (add _) (zero _) fun I m => by convert mul _ _ I (mem_range.1 m) (ih I m) using 1; push_cast; ring

def step (K : ℕ) : Matrix (Fin K) (Fin K) B :=
  .of fun u v => if v < n then if u = v then 1 else 0 else ∑ I ∈ range n, if u = v - n + I then h I else 0

theorem step_pow {K γ w : ℕ} (z : ∀ I, n ≤ I + γ → h I = 0) (u v : Fin K) (l : v < n + w * γ) : (step n h K ^ w) u v = rem n h u v := by
  induction w generalizing v with
  | zero => simp [rem_of_lt h _ (by simpa using l), Matrix.one_apply, Fin.val_inj]
  | succ w ih =>
    rw [pow_succ]; generalize step n h K ^ w = S at ih
    obtain k | k := lt_or_ge v.1 n; · simpa [Matrix.mul_apply, step, k] using ih v (by omega)
    conv_rhs => rw [← Nat.sub_add_cancel k, rem_add]
    simp only [Matrix.mul_apply, step, Matrix.of_apply, ite_eq_right k.not_gt, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun I m => ?_)
    obtain a | a := le_or_gt n (I + γ); · simp [z I a]
    have b : v - n + I < K := by omega
    rw [Fintype.sum_eq_single ⟨_, b⟩ fun x e => by simp [Fin.val_ne_iff.2 e], ite_eq_left rfl, ih _ (by rw [add_mul] at l; dsimp; omega)]

def res : A[X] →ₗ[A] B := lsum fun k => .toSpanSingleton A B (rem n h i k)

@[simp] theorem res_monomial (k) (a : A) : res n h i (monomial k a) = a • rem n h i k := by simp [res]

@[simp] theorem res_X_pow (k) : res n h i (X ^ k : A[X]) = rem n h i k := by simp [X_pow_eq_monomial]

theorem res_mul_X_pow (f : A[X]) : res n h i (f * X ^ n) = ∑ I ∈ range n, res n h i (f * X ^ I) * h I := by
  induction f using Polynomial.induction_on' with
  | add _ _ a b => simp only [add_mul, map_add, a, b, sum_add_distrib]
  | monomial k a => simp [rem_add, smul_sum]

theorem res_mul (f g : A[X]) : res n h i (f * g) = ∑ v ∈ range n, res n h i (f * X ^ v) * res n h v g := by
  induction g using Polynomial.induction_on' with
  | add _ _ a b => simp only [mul_add, map_add, a, b, sum_add_distrib]
  | monomial k a =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, map_smul, ← smul_sum, res_X_pow]; congr 1
    refine division_induction n (fun k l => by simp [rem_of_lt, l]) (fun k ih => ?_) k
    rw [pow_add, ← mul_assoc, res_mul_X_pow]; simp only [rem_add, mul_sum]
    exact (sum_congr rfl fun I m => by rw [mul_assoc, ← pow_add, ih I m]; simp only [sum_mul, mul_assoc]).trans sum_comm

def root : A[X] →ₐ[A] Matrix (Fin n) (Fin n) B :=
  .ofLinearMap ⟨⟨fun f => .of fun i v => res n h i (f * X ^ v.1), fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp⟩
    (by ext; simp [rem_of_lt, Matrix.one_apply, Fin.val_inj]) fun f g => Matrix.ext fun i v =>
      (congrArg _ (mul_assoc ..)).trans ((res_mul n h i f (g * X ^ v.1)).trans (sum_range _))

theorem root_apply (f : A[X]) (i v) : root n h f i v = res n h i (f * X ^ v.1) := rfl

theorem res_taylor (f : A[X]) (y : A) : res n h i (f * (X - C y) ^ n) = -∑ k ∈ range n, res n h i (f * (X - C y) ^ k) *
    ((y ^ (n - k) * n.choose k) • 1 - ∑ I ∈ range n, (y ^ (I - k) * I.choose k) • h I) := by
  have t {I} (l : I ≤ n) : res n h i (f * X ^ I) = ∑ k ∈ range (n + 1), (y ^ (I - k) * I.choose k) • res n h i (f * (X - C y) ^ k) := by
    conv_lhs => rw [← sub_add_cancel X (C y), add_pow,
      sum_subset (range_mono (Nat.succ_le_succ l)) fun k _ h => by simp [Nat.choose_eq_zero_of_lt (by simpa using h : I < k)], mul_sum, map_sum]
    exact sum_congr rfl fun k _ => by rw [← map_smul]; congr 1; simp [smul_eq_C_mul]; ring
  have := res_mul_X_pow n h i f
  rw [t le_rfl, sum_range_succ, eq_comm, sum_congr rfl fun I m => by rw [t (mem_range.1 m).le, sum_mul], sum_comm, sum_range_succ,
    sum_eq_zero (f := fun I => (y ^ (I - n) * I.choose n) • res n h i (f * (X - C y) ^ n) * h I) fun I m => by simp [Nat.choose_eq_zero_of_lt (mem_range.1 m)]] at this
  simp only [smul_mul_assoc, add_zero] at this
  simp [mul_sub, mul_sum, this]

end RankTwoForms.Integers.Frobenius
