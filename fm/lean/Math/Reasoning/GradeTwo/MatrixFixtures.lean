import Reasoning.GradeTwo.MatrixSteps

namespace Reasoning.GradeTwo.MatrixFixtures

open RationalRepair MatrixSteps
open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.DiscreteSchrodingerRefinement

def input (i j : Nat) : Q :=
  (([[1, 2, 0, 3], [0, 0, 1, 4], [1, 2, 1, 7]] : List (List Q)).getD i []).getD j 0

private theorem four_columns : List.range 4 = [0, 1, 2, 3] := rfl

private theorem first_row (x : Nat → Q) :
    applyMatrix input 4 x 0 = x 0 + (2*x 1 + 3*x 3) := by
  unfold applyMatrix
  rw [four_columns]
  change 1*x 0 + (2*x 1 + (0*x 2 + (3*x 3 + 0))) = _
  simp only [Q.one_mul, Q.zero_mul, Q.zero_add, Q.add_zero]

private theorem second_row (x : Nat → Q) :
    applyMatrix input 4 x 1 = x 2 + 4*x 3 := by
  unfold applyMatrix
  rw [four_columns]
  change 0*x 0 + (0*x 1 + (1*x 2 + (4*x 3 + 0))) = _
  simp only [Q.one_mul, Q.zero_mul, Q.zero_add, Q.add_zero]

theorem last_row_redundant (x : Nat → Q) :
    applyMatrix input 4 x 2 = applyMatrix input 4 x 0 + applyMatrix input 4 x 1 := by
  rw [first_row, second_row]
  unfold applyMatrix
  rw [four_columns]
  change 1*x 0 + (2*x 1 + (1*x 2 + (7*x 3 + 0))) = _
  have seven : (7 : Q) = 3+4 := by decide +kernel
  simp only [seven, Q.one_mul, Q.add_zero, Q.add_mul]
  cring

private theorem add_eq_zero_iff (a b : Q) : a+b = 0 ↔ a = -b := by
  constructor
  · intro h
    have k := congrArg (fun t => t + -b) h
    simpa only [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.zero_add] using k
  · intro h
    rw [h, Q.neg_add_cancel]

theorem kernel_free_coordinates (x : Nat → Q) :
    (∀ i < 3, applyMatrix input 4 x i = 0) ↔
      x 0 = -(2*x 1 + 3*x 3) ∧ x 2 = -(4*x 3) := by
  constructor
  · intro h
    exact ⟨(add_eq_zero_iff _ _).mp (first_row x ▸ h 0 (by decide)),
      (add_eq_zero_iff _ _).mp (second_row x ▸ h 1 (by decide))⟩
  · intro ⟨h₀, h₂⟩ i hi
    have row₀ : applyMatrix input 4 x 0 = 0 := by
      rw [first_row]
      exact (add_eq_zero_iff _ _).mpr h₀
    have row₁ : applyMatrix input 4 x 1 = 0 := by
      rw [second_row]
      exact (add_eq_zero_iff _ _).mpr h₂
    have indices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases indices with rfl | rfl | rfl
    · exact row₀
    · exact row₁
    · rw [last_row_redundant, row₀, row₁, Q.zero_add]

def kernelVector (s t : Q) : Nat → Q
  | 0 => -(2*s + 3*t)
  | 1 => s
  | 2 => -(4*t)
  | 3 => t
  | _ => 0

theorem kernel_member (s t : Q) : ∀ i < 3, applyMatrix input 4 (kernelVector s t) i = 0 :=
  (kernel_free_coordinates _).mpr ⟨rfl, rfl⟩

theorem kernel_reconstruct (x : Nat → Q) (h : ∀ i < 3, applyMatrix input 4 x i = 0) :
    ∀ j < 4, x j = kernelVector (x 1) (x 3) j := by
  intro j hj
  obtain ⟨h₀, h₂⟩ := (kernel_free_coordinates x).mp h
  have indices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases indices with rfl | rfl | rfl | rfl
  · exact h₀
  · rfl
  · exact h₂
  · rfl

theorem kernel_parameters_unique {s t u v : Q}
    (h : ∀ j < 4, kernelVector s t j = kernelVector u v j) : s = u ∧ t = v :=
  ⟨h 1 (by decide), h 3 (by decide)⟩

theorem named_vectors :
    (List.range 4).map (kernelVector 1 0) = [-2, 1, 0, 0] ∧
    (List.range 4).map (kernelVector 0 1) = [-3, 0, -4, 1] := by
  decide +kernel

def sigmaY : MatG 2 := fun i j =>
  if i = j then gzero else if i = 0 then ⟨0, -1⟩ else ⟨0, 1⟩

def sigmaYFactor : MatG 2 := fun i j =>
  if j = 0 then (if i = 0 then gone else ⟨0, 1⟩)
  else if i = 0 then ⟨0, 1/2⟩ else gOfQ (1/2)

def sigmaYInverse : MatG 2 := fun i j =>
  if i = 0 then (if j = 0 then gOfQ (1/2) else ⟨0, -(1/2)⟩)
  else if j = 0 then ⟨0, -1⟩ else gone

def coordinates (a : MatG 2) : GaussianRat × GaussianRat × GaussianRat × GaussianRat :=
  (a 0 0, a 0 1, a 1 0, a 1 1)

theorem imaginary_pivot_replay :
    let star : MatG 2 := fun i j => gconj (sigmaYFactor j i)
    coordinates (matMul (matMul star sigmaY) sigmaYFactor) = (gOfQ 2, gzero, gzero, gOfQ (-(1/2))) := by
  dsimp only
  repeat' apply Prod.ext
  all_goals apply gaussian_ext <;> decide +kernel

theorem imaginary_factor_inverse :
    coordinates (matMul sigmaYFactor sigmaYInverse) = coordinates (matId 2) ∧
    coordinates (matMul sigmaYInverse sigmaYFactor) = coordinates (matId 2) := by
  constructor
  all_goals (repeat' apply Prod.ext) <;> apply gaussian_ext <;> decide +kernel

end Reasoning.GradeTwo.MatrixFixtures
