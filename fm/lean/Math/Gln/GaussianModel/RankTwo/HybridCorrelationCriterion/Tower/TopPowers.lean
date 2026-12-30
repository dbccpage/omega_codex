import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace RankTwoForms.Hybrid
open Finset
open scoped Nat

variable {R : Type*} [CommRing R] {x y : R}

theorem add_pow_of_mul_eq_zero (h : x * y = 0) (k : ℕ) : (x + y) ^ (k + 1) = x ^ (k + 1) + y ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k e => rw [pow_succ, e]; linear_combination (x ^ k + y ^ k) * h

theorem sum_pow_of_mul_eq_zero {α : Type*} {x : α → R} (h : Pairwise fun a b => x a * x b = 0) (s : Finset α) (k : ℕ) :
    (∑ a ∈ s, x a) ^ (k + 1) = ∑ a ∈ s, x a ^ (k + 1) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n e => rw [sum_cons, sum_cons, add_pow_of_mul_eq_zero ((mul_sum ..).trans (sum_eq_zero fun b m => h (by grind))), e]

theorem add_pow_of_cube (h : y ^ 3 = 0) (k : ℕ) :
    2 * (x + y) ^ (k + 2) = 2 * x ^ (k + 2) + 2 * (k + 2) * x ^ (k + 1) * y + (k + 2) * (k + 1) * x ^ k * y ^ 2 := by
  induction k with
  | zero => simp; ring
  | succ k e => push_cast; linear_combination (x + y) * e + (k + 2) * (k + 1) * x ^ k * h

theorem add_pow_of_cube' (h : y ^ 3 = 0) (k : ℕ) :
    2 * (x + y) ^ (k + 1) = 2 * x ^ (k + 1) + 2 * (k + 1) * x ^ k * y + (k + 1) * (k * x ^ (k - 1)) * y ^ 2 := by
  obtain _ | k := k
  · simp; ring
  · rw [add_pow_of_cube h]; simp; ring

variable [Algebra ℝ R]

structure IsTower (n : ℕ) (p a E : ℕ → R) (v U : ℕ → ℝ) : Prop where
  ne : ∀ j < n, v j ≠ 0
  start : U 0 = 1
  sq : ∀ j < n, a j ^ 2 = (2 * v j) • p j
  class_pt : ∀ j < n, a j * p j = 0
  ball_pt : ∀ j < n, E j * p j = 0
  orth : ∀ j < n, ∀ i ≤ j, a i * E j = 0
  apart : ∀ j < n, ∀ i < j, E i * E j = 0
  mass : ∀ j < n, E j ^ (2 * j + 2) = ((2 * j + 2)! * (∏ i ∈ range (j + 1), v i) * (U (j + 1) - U j)) • ∏ i ∈ range (j + 1), p i

namespace IsTower
variable {n j : ℕ} {p a E : ℕ → R} {v U : ℕ → ℝ} (h : IsTower n p a E v U)
include h

local notation "N" j:max => ∑ i ∈ range j, (a i - E i)

theorem mul_pt (l : j ≤ n) : (N j) * ∏ i ∈ range j, p i = 0 := (sum_mul ..).trans <| sum_eq_zero fun i m => by
  have k : i < n := by grind
  rw [← mul_prod_erase _ _ m, ← mul_assoc, sub_mul, h.class_pt i k, h.ball_pt i k]; simp

theorem cube (l : j < n) : a j ^ 3 = 0 := by rw [pow_succ', h.sq j l, mul_smul_comm, h.class_pt j l, smul_zero]

theorem split (l : j < n) (k : ℕ) : (N (j + 1)) ^ (k + 1) = (N j + a j) ^ (k + 1) + (-E j) ^ (k + 1) := by
  rw [← add_pow_of_mul_eq_zero, sum_range_succ]
  · ring
  rw [mul_neg, add_mul, sum_mul, h.orth j l j le_rfl, sum_eq_zero fun i m => ?_]
  · simp
  rw [sub_mul, h.orth j l i (by grind), h.apart j l i (by grind), sub_zero]

theorem top (l : j ≤ n) : (N j) ^ (2 * j) = ((2 * j)! * (∏ i ∈ range j, v i) * U j) • ∏ i ∈ range j, p i := by
  induction j with
  | zero => simp [h.start]
  | succ j e =>
    replace e := e (by omega)
    have z : (N j) ^ (2 * j + 1) = 0 := by rw [pow_succ', e, mul_smul_comm, h.mul_pt (by omega), smul_zero]
    have b := add_pow_of_cube (x := N j) (h.cube l) (2 * j)
    rw [pow_succ (N j) (2 * j + 1), z, e, h.sq j l] at b
    refine smul_right_injective R (two_ne_zero (α := ℝ)) ?_
    beta_reduce
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, h.split l, Even.neg_pow ⟨j + 1, by ring⟩, h.mass j l]
    simp only [Algebra.smul_def, Nat.factorial_succ, prod_range_succ, map_mul, map_sub, map_natCast, map_ofNat] at b ⊢
    push_cast at b ⊢
    linear_combination b

theorem curve (l : j ≤ n) : (2 * j : ℕ) * (N j) ^ (2 * j - 1) * ∏ i ∈ Ico j n, p i = ((2 * j)! * ∏ i ∈ range j, v i) • ∑ i ∈ range j,
    ((U i / v i) • (a i * ∏ k ∈ range i, p k) - ((2 * i + 1)! * ∏ k ∈ range (i + 1), v k)⁻¹ • E i ^ (2 * i + 1)) * ∏ k ∈ Ico (i + 1) n, p k := by
  induction j with
  | zero => simp
  | succ j c =>
    have e := h.top (j := j) (by omega)
    replace c := c (by omega)
    have z : (N j) ^ (2 * j + 1) = 0 := by rw [pow_succ', e, mul_smul_comm, h.mul_pt (by omega), smul_zero]
    have b := add_pow_of_cube' (x := N j) (h.cube l) (2 * j)
    rw [z, e, h.sq j l] at b
    rw [prod_eq_prod_Ico_succ_bot l] at c
    refine smul_right_injective R (two_ne_zero (α := ℝ)) ?_
    beta_reduce
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, Nat.add_sub_cancel, h.split l, (odd_two_mul_add_one j).neg_pow, sum_range_succ _ j,
      Nat.factorial_succ (2 * j + 1)]
    have s := congrArg (algebraMap ℝ R) (mul_div_cancel₀ (U j) (h.ne j l))
    have t := congrArg (algebraMap ℝ R) <| mul_inv_cancel₀ (a := (2 * j + 1)! * ∏ k ∈ range (j + 1), v k)
      (mul_ne_zero (mod_cast Nat.factorial_ne_zero _) (prod_ne_zero_iff.2 fun i m => h.ne i (by grind)))
    generalize ((2 * j + 1)! * ∏ k ∈ range (j + 1), v k)⁻¹ = x, U j / v j = y at s t ⊢
    generalize (∑ i ∈ range j, ((U i / v i) • (a i * ∏ k ∈ range i, p k) - ((2 * i + 1)! * ∏ k ∈ range (i + 1), v k)⁻¹ • E i ^ (2 * i + 1)) *
      ∏ k ∈ Ico (i + 1) n, p k) = S, ∏ k ∈ Ico (j + 1) n, p k = P at c ⊢
    simp only [Algebra.smul_def, Nat.factorial_succ, prod_range_succ, map_mul, map_natCast, map_ofNat, map_one] at b c s t ⊢
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at b c t ⊢
    linear_combination (2 * j + 2) * (P * b + (2 * j + 1) * 2 * algebraMap ℝ R (v j) * c + 2 * P * E j ^ (2 * j + 1) * t -
      2 * P * (2 * j + 1) * (2 * j)! * algebraMap ℝ R (∏ i ∈ range j, v i) * (a j * ∏ k ∈ range j, p k) * s)

end IsTower

variable {n : ℕ} {α : Type*} [Fintype α]

def room (l : α → Fin n) (m t : α → ℝ) (v : ℕ → ℝ) (j : ℕ) : ℝ := 1 - ∑ b with l b < j, t b ^ (2 * (l b).1 + 2) * m b / ∏ i ∈ range (l b + 1), v i

@[simp] theorem room_zero (l : α → Fin n) (m t v) : room l m t v 0 = 1 := by simp [room]

theorem sum_level_succ {M : Type*} [AddCommMonoid M] (l : α → Fin n) (f : α → M) (j : ℕ) :
    ∑ b with l b < j + 1, f b = ∑ b with l b < j, f b + ∑ b with l b = j, f b := by
  simp only [sum_filter, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by split_ifs <;> first | omega | simp

theorem room_succ (l : α → Fin n) (m t v) (j : ℕ) :
    room l m t v (j + 1) = room l m t v j - (∑ b with l b = j, t b ^ (2 * j + 2) * m b) / ∏ i ∈ range (j + 1), v i := by
  rw [room, room, sum_level_succ, sub_sub, sum_div]; congr 2; exact sum_congr rfl (by simp +contextual)

structure AreBalls (p a : Fin n → R) (v : ℕ → ℝ) (l : α → Fin n) (m : α → ℝ) (e : α → R) : Prop where
  ne (j : Fin n) : v j ≠ 0
  sq (j) : a j ^ 2 = (2 * v j) • p j
  class_pt (j) : a j * p j = 0
  pt_ball {j b} : j ≤ l b → p j * e b = 0
  orth {j b} : j ≤ l b → a j * e b = 0
  apart : Pairwise fun b c => e b * e c = 0
  mass (b) : e b ^ (2 * (l b).1 + 2) = (-((2 * l b + 2)! * m b)) • ∏ i ∈ Iic (l b), p i

variable [NeZero n]

theorem prod_ofNat {M : Type*} [CommMonoid M] (f : Fin n → M) {s : Finset ℕ} {t : Finset (Fin n)} (l : ∀ i ∈ s, i < n) (h : ∀ i, i ∈ t ↔ i.1 ∈ s) :
    ∏ i ∈ s, f (.ofNat n i) = ∏ i ∈ t, f i :=
  (prod_bij (fun i _ => i.1) (fun i => (h i).1) (fun _ _ _ _ => Fin.ext) (fun i m => ⟨⟨i, l i m⟩, (h _).2 m, rfl⟩) (by simp)).symm

theorem sum_ofNat {M : Type*} [AddCommMonoid M] (f : Fin n → M) {s : Finset ℕ} {t : Finset (Fin n)} (l : ∀ i ∈ s, i < n) (h : ∀ i, i ∈ t ↔ i.1 ∈ s) :
    ∑ i ∈ s, f (.ofNat n i) = ∑ i ∈ t, f i := prod_ofNat (M := Multiplicative M) f l h

namespace AreBalls
variable {p a : Fin n → R} {v : ℕ → ℝ} {l : α → Fin n} {m : α → ℝ} {e : α → R} (h : AreBalls p a v l m e) (t : α → ℝ) {j : Fin n}
include h

theorem isTower : IsTower n (p <| .ofNat n ·) (a <| .ofNat n ·) (fun j => ∑ b with l b = j, t b • e b) v (room l m t v) := by
  refine ⟨?_, room_zero .., ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j k <;> lift j to Fin n using k
  · exact h.ne j
  · simpa using h.sq j
  · exact h.class_pt _
  · rw [mul_comm, mul_sum]; exact sum_eq_zero fun b k => by simp [h.pt_ball (j := j) (b := b) (by grind)]
  · intro i k; lift i to Fin n using by omega
    rw [mul_sum]; exact sum_eq_zero fun b k => by simp [h.orth (j := i) (b := b) (by grind)]
  · intro i k; rw [sum_mul_sum]; exact sum_eq_zero fun b _ => sum_eq_zero fun c _ => by simp [h.apart (i := b) (j := c) (by grind)]
  rw [sum_pow_of_mul_eq_zero fun b c k => by simp [h.apart k], room_succ, sub_sub_cancel_left, mul_neg, mul_assoc,
    mul_div_cancel₀ _ (prod_ne_zero_iff.2 fun i k => h.ne ⟨i, by grind⟩), mul_sum, ← sum_neg_distrib, sum_smul, prod_ofNat p (t := Iic j) (by grind) (by grind)]
  refine sum_congr rfl fun b k => ?_
  obtain rfl : l b = j := by grind
  rw [smul_pow, h.mass]; module

variable (le : ∀ b, l b ≤ j)
include le

omit h in
theorem sum_eq : ∑ i ∈ range (j + 1), (a (.ofNat n i) - ∑ b with l b = i, t b • e b) = ∑ i ∈ Iic j, a i - ∑ b, t b • e b := by
  rw [sum_sub_distrib, sum_ofNat a (t := Iic j) (by grind) (by grind), sum_fiberwise_of_maps_to (by grind)]

theorem top : (∑ i ∈ Iic j, a i - ∑ b, t b • e b) ^ (2 * j.1 + 2) * ∏ i ∈ (Iic j)ᶜ, p i =
    ((2 * j + 2)! * (∏ i ∈ range (j + 1), v i) * room l m t v (j + 1)) • ∏ i, p i := by
  have := (h.isTower t).top (j := j + 1) j.2
  rw [sum_eq t le, prod_ofNat p (t := Iic j) (by grind) (by grind)] at this
  rw [← prod_mul_prod_compl (Iic j), ← smul_mul_assoc]; congr 1

theorem curve : (∑ i ∈ Iic j, a i - ∑ b, t b • e b) ^ (2 * j.1 + 1) * ∏ i ∈ (Iic j)ᶜ, p i = ((2 * j + 1)! * ∏ i ∈ range (j + 1), v i) •
    (∑ i ∈ Iic j, (room l m t v i / v i) • (a i * ∏ k ∈ {i}ᶜ, p k) -
      ∑ b, (t b ^ (2 * (l b).1 + 1) / (∏ k ∈ range (l b + 1), v k) / (2 * l b + 1)!) • (e b ^ (2 * (l b).1 + 1) * ∏ k ∈ (Iic (l b))ᶜ, p k)) := by
  have := (h.isTower t).curve (j := j + 1) j.2
  rw [sum_eq t le, prod_ofNat p (t := (Iic j)ᶜ) (by grind) (by simp), mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ] at this
  refine smul_right_injective R (r := ((2 * (j + 1) : ℕ) : ℝ)) (by positivity) (this.trans ?_)
  rw [show (2 * (j.1 + 1))! = 2 * (j + 1) * (2 * j + 1)! from rfl, Nat.cast_mul _ (_ !), mul_assoc, mul_smul]
  beta_reduce; congr 2
  simp only [sub_mul, sum_sub_distrib]; congr 1
  · rw [← sum_ofNat _ (s := range (j + 1)) (t := Iic j) (by grind) (by grind)]
    refine sum_congr rfl fun i k => ?_
    lift i to Fin n using by grind
    rw [prod_ofNat p (t := Iio i) (by grind) (by simp), prod_ofNat p (t := Ioi i) (by grind) (by simp), Fin.ofNat_val_eq_self, smul_mul_assoc,
      ← Ioi_disjUnion_Iio, prod_disjUnion]
    congr 1; ring
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (j + 1)) (g := fun b => (l b).1) (by grind)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_pow_of_mul_eq_zero fun b c k => by simp [h.apart k], smul_sum, sum_mul]
  refine sum_congr rfl fun b k => ?_
  obtain rfl := (mem_filter.1 k).2
  rw [prod_ofNat p (t := (Iic (l b))ᶜ) (by grind) (by simp), smul_pow, smul_smul, smul_mul_assoc]; congr 1; ring

end AreBalls
end RankTwoForms.Hybrid
