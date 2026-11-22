import Reasoning.GradeTwo.MatrixFixtures

namespace Reasoning.GradeTwo.HollowTriangle

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.DiscreteSchrodingerRefinement
open MatrixFixtures

local instance : Std.Associative gadd := ⟨gadd_assoc⟩
local instance : Std.Commutative gadd := ⟨gadd_comm⟩

private theorem coboundary_sums_to_zero (a b c : GaussianRat) :
    gadd (gadd (gsub b a) (gsub c b)) (gsub a c) = gzero := by
  simp only [gsub_eq_add_neg]
  calc
    _ = gadd (gadd a (gneg a)) (gadd (gadd b (gneg b)) (gadd c (gneg c))) := by ac_rfl
    _ = _ := by simp only [gadd_neg_cancel, gzero_add]

private theorem sum_after_gauge (x y z a b c : GaussianRat) :
    gadd (gadd (gadd x (gsub b a)) (gadd y (gsub c b))) (gadd z (gsub a c)) =
      gadd (gadd x y) z := by
  calc
    _ = gadd (gadd (gadd x y) z) (gadd (gadd (gsub b a) (gsub c b)) (gsub a c)) := by ac_rfl
    _ = _ := by rw [coboundary_sums_to_zero, gadd_zero]

private theorem mul_add_right {n : Nat} (a b c : MatG n) :
    matMul a (matAdd b c) = matAdd (matMul a b) (matMul a c) := by
  funext i j
  simp only [matMul, matAdd, gmul_add, sumFinG_add]

private theorem mul_add_left {n : Nat} (a b c : MatG n) :
    matMul (matAdd a b) c = matAdd (matMul a c) (matMul b c) := by
  funext i j
  simp only [matMul, matAdd, gadd_mul, sumFinG_add]

private theorem mul_scale_right {n : Nat} (q : GaussianRat) (a b : MatG n) :
    matMul a (matScaleG q b) = matScaleG q (matMul a b) := by
  funext i j
  simp only [matMul, matScaleG]
  rw [← sumFinG_mul_left]
  apply sumFinG_congr
  intro k
  rw [← gmul_assoc, gmul_comm (a i k) q, gmul_assoc]

private theorem mul_scale_left {n : Nat} (q : GaussianRat) (a b : MatG n) :
    matMul (matScaleG q a) b = matScaleG q (matMul a b) := by
  funext i j
  simp only [matMul, matScaleG, gmul_assoc, sumFinG_mul_left]

def sandwich {n : Nat} (u v a : MatG n) : MatG n := matMul (matMul u a) v

theorem sandwich_preserves_addition {n : Nat} (u v a b : MatG n) :
    sandwich u v (matAdd a b) = matAdd (sandwich u v a) (sandwich u v b) := by
  simp only [sandwich, mul_add_right, mul_add_left]

theorem sandwich_preserves_scalar_multiplication {n : Nat} (q : GaussianRat) (u v a : MatG n) :
    sandwich u v (matScaleG q a) = matScaleG q (sandwich u v a) := by
  simp only [sandwich, mul_scale_right, mul_scale_left]

/-- The oriented triangle has one harmonic coordinate, the mean of its three edges. -/
def harmonic {n : Nat} (a b c : MatG n) : MatG n :=
  matScaleG (gOfQ (1/3)) (matAdd (matAdd a b) c)

theorem gauge_fixes_harmonic {n : Nat} (a b c x y z : MatG n) :
    harmonic (matAdd a (matSub y x)) (matAdd b (matSub z y)) (matAdd c (matSub x z)) =
      harmonic a b c := by
  funext i j
  simp only [harmonic, matScaleG, matAdd, matSub, sum_after_gauge]

theorem gauge_and_conjugation_transport {n : Nat} (u a b c x y z : MatG n) :
    let star : MatG n := fun i j => gconj (u j i)
    harmonic (sandwich u star (matAdd a (matSub y x)))
      (sandwich u star (matAdd b (matSub z y))) (sandwich u star (matAdd c (matSub x z))) =
      sandwich u star (harmonic a b c) := by
  dsimp only
  have transport (star a b c : MatG n) :
      harmonic (sandwich u star a) (sandwich u star b) (sandwich u star c) =
        sandwich u star (harmonic a b c) := by
    simp only [harmonic, sandwich_preserves_addition, sandwich_preserves_scalar_multiplication]
  rw [transport, gauge_fixes_harmonic]

def sigmaX : MatG 2 := fun i j => if i = j then gzero else gone

theorem pauli_conjugation_negates_harmonic :
    coordinates (harmonic sigmaY sigmaY sigmaY) = coordinates sigmaY ∧
    coordinates (sandwich sigmaX sigmaX (harmonic sigmaY sigmaY sigmaY)) =
      coordinates (fun i j => gneg (sigmaY i j)) := by
  constructor
  all_goals (repeat' apply Prod.ext) <;> apply gaussian_ext <;> decide +kernel

theorem pauli_harmonic_is_nonzero : coordinates sigmaY ≠ coordinates (fun _ _ => gzero) := by
  intro eq
  have h : (-1 : Q) = 0 := congrArg (fun p => p.2.1.im) eq
  exact (by decide : (-1 : Q) ≠ 0) h

end Reasoning.GradeTwo.HollowTriangle
