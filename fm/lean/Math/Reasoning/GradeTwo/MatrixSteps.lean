import Reasoning.GradeTwo.RationalRepair

namespace Reasoning.GradeTwo.MatrixSteps

open RationalRepair WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

def leftAction (m : Nat) (u : Nat → Q) (A : Nat → Nat → Q) (j : Nat) : Q :=
  sumRange (fun i => u i * A i j) m

theorem left_action_pairing (m n : Nat) (u : Nat → Q) (A : Nat → Nat → Q) (x : Nat → Q) :
    sumRange (fun i => u i * applyMatrix A n x i) m =
      sumRange (fun j => leftAction m u A j * x j) n := by
  unfold sumRange applyMatrix leftAction
  calc
    sum (List.range m) (fun i => u i * sum (List.range n) (fun j => A i j * x j)) =
        sum (List.range m) (fun i => sum (List.range n) (fun j => (u i * A i j) * x j)) := by
      apply sum_congr
      intro i _
      rw [← sum_mul_left]
      exact sum_congr _ _ _ (fun j _ => (Q.mul_assoc _ _ _).symm)
    _ = sum (List.range n) (fun j => sum (List.range m) (fun i => (u i * A i j) * x j)) :=
      sum_swap _ _ _
    _ = sum (List.range n) (fun j => sum (List.range m) (fun i => u i * A i j) * x j) := by
      apply sum_congr
      intro j _
      rw [Q.mul_comm, ← sum_mul_left]
      exact sum_congr _ _ _ (fun i _ => Q.mul_comm _ _)

theorem left_null_refutes (m n : Nat) (A : Nat → Nat → Q) (b u : Nat → Q)
    (ha : ∀ j < n, leftAction m u A j = 0) (hb : sumRange (fun i => u i * b i) m ≠ 0) :
    ¬ ∃ x, ∀ i < m, applyMatrix A n x i = b i := by
  rintro ⟨x, solution⟩
  apply hb
  calc
    sumRange (fun i => u i * b i) m = sumRange (fun i => u i * applyMatrix A n x i) m := by
      apply sum_congr
      intro i hi
      rw [solution i (List.mem_range.mp hi)]
    _ = sumRange (fun j => leftAction m u A j * x j) n := left_action_pairing m n u A x
    _ = 0 := by
      unfold sumRange
      rw [sum_congr _ _ (fun _ => 0) (fun j hj => by rw [ha j (List.mem_range.mp hj), Q.zero_mul])]
      exact sum_zero _

def rowAdd (dest src : Nat) (q : Q) (b : Nat → Q) (i : Nat) : Q :=
  if i = dest then b i + q * b src else b i

theorem row_add_inverse (dest src : Nat) (q : Q) (b : Nat → Q) (h : dest ≠ src) (i : Nat) :
    rowAdd dest src (-q) (rowAdd dest src q b) i = b i := by
  by_cases hi : i = dest
  · subst i
    simp only [rowAdd, if_true, if_neg (Ne.symm h)]
    cring
  · simp only [rowAdd, if_neg hi]

theorem row_add_commutes_with_apply (n dest src : Nat) (q : Q) (A : Nat → Nat → Q)
    (x : Nat → Q) (i : Nat) :
    applyMatrix (fun i j => rowAdd dest src q (fun k => A k j) i) n x i =
      rowAdd dest src q (applyMatrix A n x) i := by
  by_cases hi : i = dest
  · subst i
    simp only [rowAdd, if_true, applyMatrix, Q.add_mul, Q.mul_assoc]
    rw [sum_add, sum_mul_left]
  · simp only [rowAdd, if_neg hi, applyMatrix]

section
open Lean.Grind
variable {F : Type} [Field F]

theorem pivot_isolates (p b : F) (h : p ≠ 0) : b - p * (b / p) = 0 := by
  rw [Field.div_eq_mul_inv, ← Semiring.mul_assoc, CommRing.mul_comm p b, Semiring.mul_assoc,
    Field.mul_inv_cancel h, Semiring.mul_one, Ring.sub_eq_add_neg, AddCommGroup.add_neg_cancel]

theorem inverse_shear (c x y : F) : (x - c*y) + c*y = x := by cring

theorem zero_diagonal_pivot (conj : F → F) (a : F) (ha : a ≠ 0)
    (mapOne : conj 1 = 1) (mapMul : ∀ r s, conj (r*s) = conj r * conj s) :
    a * a⁻¹ + conj a * conj (a⁻¹) = 2 := by
  have h : a * a⁻¹ = 1 := Field.mul_inv_cancel ha
  have hc : conj a * conj (a⁻¹) = 1 := by rw [← mapMul, h, mapOne]
  rw [h, hc]
  exact (Semiring.ofNat_succ (α := F) 1).symm

end

end Reasoning.GradeTwo.MatrixSteps
