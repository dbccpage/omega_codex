import WitnessedDifference.CertifiedPreservers

/-!
# Root-free unitary reachability on the supplied Hermitian carrier

This constructs the rank-one isometry and its inverse over cleared denominators.
The arithmetic two-squares criterion is a separate, explicit premise only in
the final corollary; it is not an axiom or a hypothesis of the geometric
construction. Zero Classical.choice.
-/

namespace WitnessedDifference.RationalUnitaryReachability

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.CertifiedPreservers

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

universe u

def ginverse (z : GaussianRat) : GaussianRat := gconj z
def gdivide (z w : GaussianRat) : GaussianRat := gmul z (ginverse w)

theorem gdivide_self (z : GaussianRat) (hz : gnorm z = 1) : gdivide z z = gone := by
  rcases (unit_norm_phase_classification z).mp hz with rfl | rfl | rfl | rfl <;> rfl

def rankOne {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat) (x : QVec ι) : QVec ι :=
  vadd x (complexSmul C (gneg (gdivide (hermitian F w x) β)) w)

theorem rankOne_add {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat) (x y : QVec ι) :
    rankOne F w β (vadd x y) = vadd (rankOne F w β x) (rankOne F w β y) := by
  unfold rankOne
  rw [hermitian_add_right]
  funext j
  simp only [complexSmul, gneg, gdivide, ginverse, gconj, gmul, gadd, vadd, vsmul]
  int_ring

theorem rankOne_smul {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β z : GaussianRat) (x : QVec ι) :
    rankOne F w β (complexSmul C z x) = complexSmul C z (rankOne F w β x) := by
  unfold rankOne
  rw [hermitian_smul_right, complexSmul_add_vector, ← complexSmul_mul]
  have hc : gneg (gdivide (gmul z (hermitian F w x)) β) =
      gmul z (gneg (gdivide (hermitian F w x) β)) := by
    apply gaussian_ext <;> simp only [gneg, gdivide, ginverse, gconj, gmul] <;> int_ring
  rw [hc]

theorem rankOne_preserves {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : gnorm β = 1) (hw : hermitian F w w = gadd β (gconj β)) (x y : QVec ι) :
    hermitian F (rankOne F w β x) (rankOne F w β y) = hermitian F x y := by
  rcases (unit_norm_phase_classification β).mp hβ with rfl | rfl | rfl | rfl <;>
    (simp only [rankOne, hermitian_add_left, hermitian_add_right,
      hermitian_smul_left, hermitian_smul_right];
     rw [hermitian_conjugate_symmetry F w x, hw];
     apply gaussian_ext <;>
       (dsimp [gadd, gneg, gdivide, ginverse, gconj, gmul, gone, gi]; int_ring))

theorem rankOne_inverse {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : gnorm β = 1) (hw : hermitian F w w = gadd β (gconj β)) (x : QVec ι) :
    rankOne F w (gconj β) (rankOne F w β x) = x := by
  rcases (unit_norm_phase_classification β).mp hβ with rfl | rfl | rfl | rfl <;>
    (simp only [rankOne, hermitian_add_right, hermitian_smul_right, hw];
     funext j;
     dsimp [complexSmul, vadd, vsmul, gadd, gneg, gdivide, ginverse, gconj, gmul, gone, gi];
     simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
       Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
       Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
       Int.add_zero, Int.zero_add,
       Int.mul_assoc, Int.mul_comm, Int.mul_left_comm];
     try rw [Int.mul_left_comm (w j) 2]
     omega)

structure Unitary {ι : Type u} (C : ComplexStructure ι) (F : CompatibleForm C) where
  toFun : QVec ι → QVec ι
  inverse : QVec ι → QVec ι
  additive : ∀ x y, toFun (vadd x y) = vadd (toFun x) (toFun y)
  homogeneous : ∀ z x, toFun (complexSmul C z x) = complexSmul C z (toFun x)
  preserves : ∀ x y, hermitian F (toFun x) (toFun y) = hermitian F x y
  left_inverse : ∀ x, inverse (toFun x) = x
  right_inverse : ∀ x, toFun (inverse x) = x

def rankOneUnitary {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (w : QVec ι) (β : GaussianRat)
    (hβ : gnorm β = 1) (hw : hermitian F w w = gadd β (gconj β)) : Unitary C F where
  toFun := rankOne F w β
  inverse := rankOne F w (gconj β)
  additive := rankOne_add F w β
  homogeneous := rankOne_smul F w β
  preserves := rankOne_preserves F w β hβ hw
  left_inverse := rankOne_inverse F w β hβ hw
  right_inverse := by
    have hbc : gnorm (gconj β) = 1 := by
      rw [gnorm_conj]
      exact hβ
    have hwc : hermitian F w w = gadd (gconj β) (gconj (gconj β)) := by
      rw [hw, gconj_involutive]
      apply gaussian_ext <;> simp only [gadd, gconj] <;> omega
    intro x
    have hi := rankOne_inverse F w (gconj β) hbc hwc x
    simpa only [gconj_involutive] using hi

theorem equal_norm_unitary {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C)
    (f v : QVec ι) (heq : F.form f f = F.form v v)
    (hβ : gnorm (hermitian F (vadd f (vneg v)) f) = 1) :
    ∃ U : Unitary C F, U.toFun f = v := by
  let w := vadd f (vneg v)
  let β := hermitian F w f
  have hww : F.form w w = 2 * β.re := by
    have hsym := F.symmetric f v
    simp only [w, β, hermitian, F.add_left, form_add_right, form_neg_left, form_neg_right]
    omega
  have hw : hermitian F w w = gadd β (gconj β) := by
    rw [hermitian_self]
    apply gaussian_ext <;> simp only [gadd, gconj] <;> omega
  refine ⟨rankOneUnitary F w β hβ hw, ?_⟩
  change rankOne F w β f = v
  unfold rankOne
  change vadd f (complexSmul C (gneg (gdivide β β)) w) = v
  rw [gdivide_self β hβ]
  funext j
  simp only [complexSmul, gone, gneg, vadd, vsmul, w, vneg]
  omega

def RayReachable {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (f g : QVec ι) : Prop :=
  ∃ U : Unitary C F, ∃ a : GaussianRat, a ≠ gzero ∧ U.toFun f = complexSmul C a g

theorem ray_reachable_iff_gaussian_norm {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (f g : QVec ι) (hg1 : F.form g g = 1) :
    RayReachable F f g → ∃ a : GaussianRat, gnorm a = F.form f f := by
  rintro ⟨U, a, _, ha⟩
  have hu := congrArg GaussianRat.re (U.preserves f f)
  simp only [hermitian] at hu
  rw [ha, form_smul_self, hg1, Int.mul_one] at hu
  exact ⟨a, hu⟩

/-- Elementary primality, stated here without a Mathlib dependency. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- The displayed exponent is the exact, even multiplicity of `p` in `n`. -/
def EvenPrimeValuation (p n : Nat) : Prop :=
  ∃ k : Nat, p ^ (2 * k) ∣ n ∧ ¬ p ^ (2 * k + 1) ∣ n

/-- Positive integers have even valuations at every prime congruent to 3 mod 4. -/
def RationalNormParity (r : Int) : Prop :=
  ∀ p : Nat, IsPrime p → p % 4 = 3 →
    EvenPrimeValuation p r.natAbs

theorem gaussian_norm_iff_two_rational_squares (r : Int) :
    (∃ a : GaussianRat, gnorm a = r) ↔
      ∃ x y : Int, x * x + y * y = r := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.re, a.im, ha⟩
  · rintro ⟨x, y, h⟩
    exact ⟨⟨x, y⟩, h⟩

/-- P03 with the imported arithmetic theorem stated at its actual prime scope. -/
theorem gaussian_norm_iff_prime_parity
    (twoSquares : ∀ r : Int, 0 < r →
      ((∃ x y : Int, x * x + y * y = r) ↔ RationalNormParity r))
    (r : Int) (hr : 0 < r) :
    (∃ a : GaussianRat, gnorm a = r) ↔ RationalNormParity r := by
  rw [gaussian_norm_iff_two_rational_squares, twoSquares r hr]

/-- Only the explicitly stated number-theoretic theorem is imported as a premise. -/
theorem reachability_from_two_squares {ι : Type u} {C : ComplexStructure ι}
    (F : CompatibleForm C) (hpos : PositiveDefinite F)
    (twoSquares : ∀ r : Int, 0 < r →
      ((∃ x y : Int, x * x + y * y = r) ↔ RationalNormParity r))
    (f g : QVec ι) (hf : f ≠ vzero) (hg1 : F.form g g = 1) :
    RayReachable F f g → RationalNormParity (F.form f f) := by
  intro hreach
  have hnorm := ray_reachable_iff_gaussian_norm F f g hg1 hreach
  have hfp := form_positive F hpos f hf
  exact (gaussian_norm_iff_prime_parity twoSquares (F.form f f) hfp).mp hnorm

end WitnessedDifference.RationalUnitaryReachability
