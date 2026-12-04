import WitnessedDifference.FiniteHermitianization

/-!
# Rational matrix dressing on a triangle

Source: TFQM f80d98a507de34edfb3e77527ffd59ffc73ae73b,
lean4/RaveraDfmFiniteToContinuum.lean (TFQ-1100). This slice uses Omega's
constructive rationals for the 2-by-2 matrix operations and theorems on a fixed
triangle, with tree links 01 and 12, chord 02, and the gauge at 0 fixed.
-/

namespace RaveraDfmTree

open WitnessedDifference.FiniteHermitianization (Q)

@[ext]
structure Mat2Rat where
  a00 : Q
  a01 : Q
  a10 : Q
  a11 : Q

namespace Mat2Rat

abbrev id : Mat2Rat := ⟨1, 0, 0, 1⟩

abbrev mul (A B : Mat2Rat) : Mat2Rat :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

end Mat2Rat

theorem mat2_mul_assoc (A B C : Mat2Rat) :
    Mat2Rat.mul (Mat2Rat.mul A B) C = Mat2Rat.mul A (Mat2Rat.mul B C) := by
  letI : Std.Associative (α := Q) (· + ·) := ⟨Q.add_assoc⟩
  letI : Std.Commutative (α := Q) (· + ·) := ⟨Q.add_comm⟩
  ext <;> simp only [Q.add_mul, Q.mul_add, Q.mul_assoc] <;> ac_rfl

theorem mat2_mul_id (A : Mat2Rat) :
    Mat2Rat.mul A Mat2Rat.id = A ∧ Mat2Rat.mul Mat2Rat.id A = A := by
  constructor <;>
    (ext <;> simp only [Q.mul_one, Q.one_mul, Q.mul_zero, Q.zero_mul, Q.add_zero, Q.zero_add])

theorem spanning_tree_nonabelian_mat2_factorization
    (U01 U01_inv U12 U12_inv U02 G1 G1_inv G2 G2_inv : Mat2Rat)
    (hU01 : Mat2Rat.mul U01 U01_inv = Mat2Rat.id)
    (hU12 : Mat2Rat.mul U12 U12_inv = Mat2Rat.id)
    (hG1_r : Mat2Rat.mul G1 G1_inv = Mat2Rat.id)
    (hG2_r : Mat2Rat.mul G2 G2_inv = Mat2Rat.id) :
    let U01_g := Mat2Rat.mul U01 G1
    let U12_g := Mat2Rat.mul (Mat2Rat.mul G1_inv U12) G2
    let U02_g := Mat2Rat.mul U02 G2
    let A1 := U01_g
    let A1_inv := Mat2Rat.mul G1_inv U01_inv
    let A2_inv := Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv)
    Mat2Rat.mul U01_g A1_inv = Mat2Rat.id ∧
    Mat2Rat.mul (Mat2Rat.mul A1 U12_g) A2_inv = Mat2Rat.id ∧
    Mat2Rat.mul U02_g A2_inv = Mat2Rat.mul U02 (Mat2Rat.mul U12_inv U01_inv) := by
  refine ⟨?_, ?_, ?_⟩
  · calc Mat2Rat.mul (Mat2Rat.mul U01 G1) (Mat2Rat.mul G1_inv U01_inv)
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul G1 G1_inv) U01_inv) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id U01_inv) := by rw [hG1_r]
      _ = Mat2Rat.mul U01 U01_inv := by rw [(mat2_mul_id U01_inv).2]
      _ = Mat2Rat.id := hU01
  · calc Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.mul U01 G1) (Mat2Rat.mul (Mat2Rat.mul G1_inv U12) G2))
                     (Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv))
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul G1 G1_inv)
            (Mat2Rat.mul U12 (Mat2Rat.mul (Mat2Rat.mul G2 G2_inv)
              (Mat2Rat.mul U12_inv U01_inv)))) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id
            (Mat2Rat.mul U12 (Mat2Rat.mul Mat2Rat.id (Mat2Rat.mul U12_inv U01_inv)))) := by
          rw [hG1_r, hG2_r]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul U12 (Mat2Rat.mul U12_inv U01_inv)) := by
          rw [(mat2_mul_id _).2, (mat2_mul_id _).2]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul U12 U12_inv) U01_inv) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id U01_inv) := by rw [hU12]
      _ = Mat2Rat.mul U01 U01_inv := by rw [(mat2_mul_id U01_inv).2]
      _ = Mat2Rat.id := hU01
  · calc Mat2Rat.mul (Mat2Rat.mul U02 G2) (Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv))
      _ = Mat2Rat.mul U02 (Mat2Rat.mul (Mat2Rat.mul G2 G2_inv) (Mat2Rat.mul U12_inv U01_inv)) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U02 (Mat2Rat.mul Mat2Rat.id (Mat2Rat.mul U12_inv U01_inv)) := by rw [hG2_r]
      _ = Mat2Rat.mul U02 (Mat2Rat.mul U12_inv U01_inv) := by rw [(mat2_mul_id _).2]
end RaveraDfmTree
