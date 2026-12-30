import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.SumWithHalfTwist
open Matrix

section
variable (R : Type) [Field R] [CharZero R] {l m n : Type}

lemma rat_mul [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : rat R (x * y) = rat R x * rat R y :=
  Matrix.map_mul (f := Rat.castHom R)

lemma rat_sum {A : Type} (s : Finset A) (x : A → Matrix m n ℚ) : rat R (∑ a ∈ s, x a) = ∑ a ∈ s, rat R (x a) := by
  ext; simp [Matrix.sum_apply]

omit [CharZero R] in
lemma rat_one [DecidableEq m] : rat R (1 : Matrix m m ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

omit [CharZero R] in
lemma rat_zero : rat R (0 : Matrix m n ℚ) = 0 := by ext; simp

lemma rat_add (x y : Matrix m n ℚ) : rat R (x + y) = rat R x + rat R y := by ext; simp

omit [CharZero R] in
lemma rat_neg (x : Matrix m n ℚ) : rat R (-x) = -rat R x := by ext; simp

lemma rat_smul (q : ℚ) (x : Matrix m n ℚ) : rat R (q • x) = (q : R) • rat R x := by ext; simp

omit [CharZero R] in
lemma rat_transpose (x : Matrix m n ℚ) : rat R xᵀ = (rat R x)ᵀ := rfl

lemma rat_inj {x y : Matrix m n ℚ} (h : rat R x = rat R y) : x = y := by
  ext i j
  exact Rat.cast_injective (α := R) (congrFun (congrFun h i) j)
end

variable {R : Type} [Field R] {A l m n : Type} [Fintype A] [DecidableEq A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

structure IsSum (I : A → Matrix n m R) (P : A → Matrix m n R) : Prop where
  pi (a b) : P a * I b = if a = b then 1 else 0
  ip : ∑ a, I a * P a = 1

lemma exists_isSum (e : A × m ≃ n) : ∃ (I : A → Matrix n m R) (P : A → Matrix m n R), IsSum I P := by
  refine ⟨fun a => .of fun r c => if r = e (a, c) then 1 else 0, fun a => .of fun c r => if r = e (a, c) then 1 else 0,
    fun a b => ?_, ?_⟩
  · ext c d
    by_cases h : a = b
    · simp [Matrix.mul_apply, h, Matrix.one_apply, eq_comm]
    · simp [Matrix.mul_apply, h, Ne.symm h]
  · ext r s
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [← Fintype.sum_prod_type' (f := fun a c => (if r = e (a, c) then (1 : R) else 0) * if s = e (a, c) then 1 else 0),
      Equiv.sum_comp e fun x => (if r = x then (1 : R) else 0) * if s = x then 1 else 0]
    simp [Matrix.one_apply]

namespace IsSum
variable {I : A → Matrix n m R} {P : A → Matrix m n R} (h : IsSum I P)
include h

lemma left (x : A → Matrix m l R) (a : A) : P a * ∑ b, I b * x b = x a := by
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · rw [← Matrix.mul_assoc, h.pi, ite_eq_left rfl, Matrix.one_mul]
  · intro b _ hb
    rw [← Matrix.mul_assoc, h.pi, ite_eq_right hb.symm, Matrix.zero_mul]
  · simp

lemma right (x : A → Matrix l m R) (a : A) : (∑ b, x b * P b) * I a = x a := by
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.mul_assoc, h.pi, ite_eq_left rfl, Matrix.mul_one]
  · intro b _ hb
    rw [Matrix.mul_assoc, h.pi, ite_eq_right hb, Matrix.mul_zero]
  · simp

lemma ext_right {x y : Matrix l n R} (e : ∀ a, x * I a = y * I a) : x = y := by
  rw [← Matrix.mul_one x, ← Matrix.mul_one y, ← h.ip]
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, e]

lemma ext_left {x y : Matrix n l R} (e : ∀ a, P a * x = P a * y) : x = y := by
  rw [← Matrix.one_mul x, ← Matrix.one_mul y, ← h.ip]
  simp only [Matrix.sum_mul, Matrix.mul_assoc, e]

lemma transpose : IsSum (fun a => (P a)ᵀ) fun a => (I a)ᵀ where
  pi a b := by
    rw [← transpose_mul, h.pi]
    by_cases e : a = b
    · simp [e]
    · simp [e, Ne.symm e]
  ip := by simp only [← transpose_mul, ← transpose_sum, h.ip, transpose_one]

lemma mul_diag (j : A → Matrix m m R) (a : A) : P a * ∑ b, I b * j b * P b = j a * P a := by
  simp only [Matrix.mul_assoc]
  exact h.left (fun b => j b * P b) a

lemma diag_mul (j : A → Matrix m m R) (a : A) : (∑ b, I b * j b * P b) * I a = I a * j a := h.right (fun b => I b * j b) a

lemma mul_form (ψ : A → Matrix m m R) (a : A) : (I a)ᵀ * ∑ b, (P b)ᵀ * ψ b * P b = ψ a * P a := by
  simp only [Matrix.mul_assoc]
  exact h.transpose.left (fun b => ψ b * P b) a

lemma form_mul (ψ : A → Matrix m m R) (a : A) : (∑ b, (P b)ᵀ * ψ b * P b) * I a = (P a)ᵀ * ψ a :=
  h.right (fun b => (P b)ᵀ * ψ b) a

lemma exists_ne {v : n → R} (hv : v ≠ 0) : ∃ a, P a *ᵥ v ≠ 0 := by
  by_contra c
  push Not at c
  apply hv
  rw [← one_mulVec v, ← h.ip]
  simp only [Matrix.sum_mulVec, ← mulVec_mulVec, c, mulVec_zero, Finset.sum_const_zero]

end IsSum

lemma IsSum.map (k : Type) [Field k] [CharZero k] {I : A → Matrix n m ℚ} {P : A → Matrix m n ℚ} (h : IsSum I P) :
    IsSum (fun a => rat k (I a)) fun a => rat k (P a) where
  pi a b := by
    rw [← rat_mul, h.pi]
    split_ifs
    · exact rat_one k
    · exact rat_zero k
  ip := by simp only [← rat_mul, ← rat_sum, h.ip, rat_one]

lemma IsSum.pol {I : A → Matrix n m ℝ} {P : A → Matrix m n ℝ} (h : IsSum I P) {ψ j : A → Matrix m m ℝ} (H : ∀ a, Pol (ψ a) (j a)) :
    Pol (∑ b, (P b)ᵀ * ψ b * P b) (∑ b, I b * j b * P b) where
  sq := h.ext_right fun a => by
    rw [Matrix.mul_assoc, h.diag_mul, ← Matrix.mul_assoc, h.diag_mul, Matrix.mul_assoc, (H a).sq]
    simp
  alt := by
    simp only [transpose_sum, transpose_mul, transpose_transpose, fun a => (H a).alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      Finset.sum_neg_distrib]
  inv := h.ext_right fun a => by
    rw [Matrix.mul_assoc, h.diag_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (I a), h.form_mul, ← Matrix.mul_assoc, ← transpose_mul,
      h.mul_diag, transpose_mul, Matrix.mul_assoc (P a)ᵀ, Matrix.mul_assoc (P a)ᵀ, (H a).inv]
  pos v hv := by
    have e (a : A) : v ⬝ᵥ ((P a)ᵀ * ψ a * P a) *ᵥ (∑ b, I b * j b * P b) *ᵥ v = (P a *ᵥ v) ⬝ᵥ ψ a *ᵥ j a *ᵥ P a *ᵥ v := by
      rw [mulVec_mulVec, Matrix.mul_assoc, h.mul_diag, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        ← mulVec_mulVec, ← mulVec_mulVec]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    simp only [e]
    obtain ⟨a, ha⟩ := h.exists_ne hv
    refine Finset.sum_pos' (fun b _ => ?_) ⟨a, Finset.mem_univ _, (H a).pos _ ha⟩
    by_cases hb : P b *ᵥ v = 0
    · simp [hb]
    · exact ((H b).pos _ hb).le

end AbelianMotives.ClassicalResults₂.HalfTwist₂.SumWithHalfTwist
