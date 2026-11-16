import WitnessedDifference.FiniteHermitianization

/-!
DER-9162. Supplied integer records, rational plane, proper orthogonal transport,
composition and calibrated component readouts. No phase, carrier, calibration,
physical recombination or observation is derived from receipt of `<>`.
The scalar is the existing constructive rational quotient, not Mathlib.
-/
namespace WitnessedDifference.TransportIdentifiability
open FiniteHermitianization

abbrev Scalar := FiniteHermitianization.Q

structure Rotation where
  value : GaussianRat
  unit : gnorm value = 1

theorem rotation_ext {A B : Rotation} (h : A.value = B.value) : A = B := by
  cases A; cases B; cases h; rfl

def identity : Rotation := ⟨gone, by decide⟩
def multiply (A B : Rotation) : Rotation :=
  ⟨gmul A.value B.value, by rw [gnorm_mul, A.unit, B.unit]; decide⟩
def inverse (A : Rotation) : Rotation :=
  ⟨gconj A.value, by
    have h : gnorm (gconj A.value) = gnorm A.value := by
      dsimp [gnorm, gconj]; rat_ring
    rw [h, A.unit]⟩

theorem multiply_assoc (A B C : Rotation) :
    multiply (multiply A B) C = multiply A (multiply B C) :=
  rotation_ext (gmul_assoc _ _ _)
theorem multiply_comm (A B : Rotation) : multiply A B = multiply B A := by
  apply rotation_ext; apply gaussian_ext <;> dsimp [multiply, gmul] <;> rat_ring
theorem identity_multiply (A : Rotation) : multiply identity A = A :=
  rotation_ext (gone_mul _)
theorem multiply_identity (A : Rotation) : multiply A identity = A :=
  rotation_ext (gmul_one _)
theorem inverse_inverse (A : Rotation) : inverse (inverse A) = A :=
  rotation_ext (gconj_involutive _)
theorem inverse_multiply (A B : Rotation) :
    inverse (multiply A B) = multiply (inverse A) (inverse B) :=
  rotation_ext (gconj_mul _ _)
theorem inverse_identity : inverse identity = identity := by
  apply rotation_ext; decide
theorem multiply_inverse (A : Rotation) : multiply A (inverse A) = identity := by
  apply rotation_ext; apply gaussian_ext
  · change A.value.re * A.value.re - A.value.im * -A.value.im = 1
    calc
      _ = gnorm A.value := by dsimp [gnorm]; rat_ring
      _ = 1 := A.unit
  · dsimp [multiply, inverse, gmul, gconj, identity, gone]; rat_ring
theorem inverse_left (A : Rotation) : multiply (inverse A) A = identity := by
  rw [multiply_comm]; exact multiply_inverse A
theorem multiply_right_cancel (A B C : Rotation)
    (h : multiply A C = multiply B C) : A = B := by
  have hh := congrArg (fun x => multiply x (inverse C)) h
  simpa only [multiply_assoc, multiply_inverse, multiply_identity] using hh

def naturalPower (A : Rotation) : Nat → Rotation
  | 0 => identity
  | n+1 => multiply (naturalPower A n) A
def integerPower (A : Rotation) : Int → Rotation
  | .ofNat n => naturalPower A n
  | .negSucc n => inverse (naturalPower A (n+1))

theorem power_zero (A : Rotation) : integerPower A 0 = identity := rfl
theorem power_one (A : Rotation) : integerPower A 1 = A := identity_multiply A
theorem power_step (A : Rotation) (n : Int) :
    integerPower A (n+1) = multiply (integerPower A n) A := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change identity = multiply (inverse (multiply identity A)) A
      rw [identity_multiply, inverse_left]
    | succ n =>
      have hn : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      rw [hn]
      change inverse (naturalPower A (n+1)) =
        multiply (inverse (multiply (naturalPower A (n+1)) A)) A
      rw [inverse_multiply, multiply_assoc, inverse_left, multiply_identity]

/-- Two-sided recurrence uniqueness uses cancellation, not a supplied uniqueness axiom. -/
theorem recurrence_unique (A : Rotation) (f g : Int → Rotation)
    (hz : f 0 = g 0)
    (hf : ∀ n, f (n+1) = multiply (f n) A)
    (hg : ∀ n, g (n+1) = multiply (g n) A) : ∀ n, f n = g n := by
  have forward (n : Int) (h : f n = g n) : f (n+1) = g (n+1) := by
    rw [hf, hg, h]
  have backward (n : Int) (h : f (n+1) = g (n+1)) : f n = g n := by
    rw [hf, hg] at h
    exact multiply_right_cancel _ _ A h
  have pos : ∀ n : Nat, f n = g n := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => exact forward n ih
  have neg : ∀ n : Nat, f (-(n : Int)) = g (-(n : Int)) := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih =>
      apply backward (-((n+1 : Nat) : Int))
      have he : -((n+1 : Nat) : Int)+1 = -(n : Int) := by omega
      simpa only [he] using ih
  intro n
  cases n with
  | ofNat n => exact pos n
  | negSucc n => exact neg (n+1)

theorem power_add (A : Rotation) (m n : Int) :
    integerPower A (m+n) = multiply (integerPower A m) (integerPower A n) := by
  apply recurrence_unique A (fun k => integerPower A (m+k))
    (fun k => multiply (integerPower A m) (integerPower A k)) _ _ _ n
  · simp only [Int.add_zero, power_zero, multiply_identity]
  · intro k; rw [← Int.add_assoc, power_step]
  · intro k; rw [power_step, multiply_assoc]

structure Transport where
  map : Int → Rotation
  zero : map 0 = identity
  add : ∀ m n, map (m+n) = multiply (map m) (map n)

def fromGenerator (A : Rotation) : Transport :=
  ⟨integerPower A, power_zero A, power_add A⟩

/-- Every admitted generator has an actual representation on all integers. -/
theorem generator_freedom (A : Rotation) : (fromGenerator A).map 1 = A := power_one A

theorem generator_determines_transport (F : Transport) (n : Int) :
    F.map n = integerPower (F.map 1) n := by
  apply recurrence_unique (F.map 1) F.map (integerPower (F.map 1))
    F.zero (fun n => F.add n 1) (power_step (F.map 1)) n

theorem same_generator_same_transport (F G : Transport) (h : F.map 1 = G.map 1)
    (n : Int) : F.map n = G.map n := by
  rw [generator_determines_transport F, generator_determines_transport G, h]

theorem transport_reverse (F : Transport) (n : Int) :
    F.map (-n) = inverse (F.map n) := by
  apply multiply_right_cancel _ _ (F.map n)
  rw [← F.add, Int.add_left_neg, F.zero, inverse_left]

theorem relative_transport (F : Transport) (r s : Int) :
    multiply (inverse (F.map r)) (F.map s) = F.map (s-r) := by
  rw [← transport_reverse, ← F.add]
  congr 1; omega
theorem relative_two_three (F : Transport) :
    multiply (inverse (F.map 2)) (F.map 3) = F.map 1 := relative_transport F 2 3

def plus : Rotation := ⟨⟨3/5,4/5⟩, by decide⟩
def minus : Rotation := inverse plus
def other : Rotation := ⟨⟨5/13,12/13⟩, by decide⟩
def first (A : Rotation) : Scalar := A.value.re
def second (A : Rotation) : Scalar := A.value.im

theorem calibrated_branches (A : Rotation) (h : first A = 3/5) :
    A = plus ∨ A = minus := by
  have hu := A.unit
  change A.value.re*A.value.re + A.value.im*A.value.im = 1 at hu
  change A.value.re = 3/5 at h
  rw [h] at hu
  have hz : (A.value.im - 4/5)*(A.value.im + 4/5) = 0 := by
    calc
      _ = ((3/5 : Scalar)*(3/5)+A.value.im*A.value.im) -
        ((3/5 : Scalar)*(3/5)+(4/5)*(4/5)) := by rat_ring
      _ = 0 := by rw [hu]; decide
  rcases Q.mul_eq_zero.mp hz with hp | hm
  · left; apply rotation_ext; apply gaussian_ext
    · exact h
    · exact Q.eq_of_sub_eq_zero hp
  · right; apply rotation_ext; apply gaussian_ext
    · exact h
    · change A.value.im = -(4/5)
      apply Q.eq_of_sub_eq_zero
      simpa only [Q.sub_eq_add_neg, Q.neg_neg] using hm

theorem signed_component_resolves (A : Rotation) (h0 : first A = 3/5)
    (h1 : second A = 4/5) : A = plus :=
  rotation_ext (gaussian_ext h0 h1)

theorem both_components_determine_transport (F G : Transport)
    (h0 : first (F.map 1) = first (G.map 1))
    (h1 : second (F.map 1) = second (G.map 1)) (n : Int) : F.map n = G.map n :=
  same_generator_same_transport F G (rotation_ext (gaussian_ext h0 h1)) n

theorem power_inverse (A : Rotation) (n : Int) :
    integerPower (inverse A) n = inverse (integerPower A n) := by
  apply recurrence_unique (inverse A) (integerPower (inverse A))
    (fun k => inverse (integerPower A k)) _ (power_step _) _ n
  · rw [power_zero, power_zero, inverse_identity]
  · intro k; rw [power_step, inverse_multiply]

theorem all_first_readings_equal (n : Int) :
    first ((fromGenerator plus).map n) = first ((fromGenerator minus).map n) := by
  change first (integerPower plus n) = first (integerPower (inverse plus) n)
  rw [power_inverse]; rfl

theorem second_readings_differ : second plus ≠ second minus := by decide
theorem no_first_history_decoder :
    ¬ ∃ decode : (Int → Scalar) → Scalar,
      ∀ A : Rotation, decode (fun n => first ((fromGenerator A).map n)) = second A := by
  rintro ⟨decode, hd⟩
  have he := congrArg decode (funext all_first_readings_equal)
  rw [hd, hd] at he
  exact second_readings_differ he

theorem fixed_records_different_overlap :
    first (multiply (inverse ((fromGenerator plus).map 2)) ((fromGenerator plus).map 3)) ≠
    first (multiply (inverse ((fromGenerator other).map 2)) ((fromGenerator other).map 3)) := by
  rw [relative_two_three, relative_two_three, generator_freedom, generator_freedom]
  decide

theorem diamond_obstruction : ¬ ∃ s u v t : Int,
    u-s=1 ∧ t-u=1 ∧ v-s=1 ∧ t-v=2 := by
  rintro ⟨s,u,v,t,h1,h2,h3,h4⟩
  omega

/-- Entries a,b,c,d of a rational 2x2 matrix: M^T M=I and det M=1. -/
def IsSO2 (a b c d : Scalar) : Prop :=
  a*a+c*c=1 ∧ b*b+d*d=1 ∧ a*b+c*d=0 ∧ a*d-b*c=1

/-- The pair carrier covers every proper orthogonal rational matrix, not just examples. -/
theorem so2_classification (a b c d : Scalar) :
    IsSO2 a b c d ↔ a*a+c*c=1 ∧ b = -c ∧ d=a := by
  constructor
  · rintro ⟨hu, _, ho, hd⟩
    refine ⟨hu, ?_, ?_⟩
    · calc
        b = (a*a+c*c)*b := by rw [hu, Q.one_mul]
        _ = a*(a*b+c*d)-c*(a*d-b*c) := by rat_ring
        _ = -c := by rw [ho, hd]; rat_ring
    · calc
        d = (a*a+c*c)*d := by rw [hu, Q.one_mul]
        _ = c*(a*b+c*d)+a*(a*d-b*c) := by rat_ring
        _ = a := by rw [ho, hd]; rat_ring
  · rintro ⟨hu,hb,hd⟩
    subst b; subst d
    refine ⟨hu, ?_, ?_, ?_⟩
    · calc
        (-c)*(-c)+a*a = a*a+c*c := by rat_ring
        _ = 1 := hu
    · rat_ring
    · calc
        a*a-(-c)*c = a*a+c*c := by rat_ring
        _ = 1 := hu

/-- Equality of the full first columns is equivalent to the identity generator. -/
theorem equality_comparison_iff_identity (F : Transport) :
    (F.map 2).value = (F.map 3).value ↔ F.map 1 = identity := by
  constructor
  · intro h
    have hR := rotation_ext h
    have hr := relative_two_three F
    rw [← hR, inverse_left] at hr
    exact hr.symm
  · intro h
    have hs := F.add 2 1
    change F.map 3 = multiply (F.map 2) (F.map 1) at hs
    rw [h, multiply_identity] at hs
    exact congrArg Rotation.value hs.symm

def pairing (x y : GaussianRat) : Scalar := x.re*y.re+x.im*y.im
def readout (reference : GaussianRat) (A : Rotation) (input : GaussianRat) : Scalar :=
  pairing reference (gmul A.value input)

theorem calibrated_readouts (A : Rotation) :
    readout gone A gone = first A ∧ readout gi A gone = second A := by
  constructor <;> dsimp [readout, pairing, first, second, gone, gi, gmul] <;> rat_ring

theorem overlap_is_relative_first (F : Transport) (r s : Int) :
    pairing (F.map r).value (F.map s).value = first (F.map (s-r)) := by
  rw [← relative_transport]
  dsimp [pairing, first, multiply, inverse, gmul, gconj]; rat_ring

theorem proper_frame_preserves_generator (A frame : Rotation) :
    multiply (multiply frame A) (inverse frame) = A := by
  rw [multiply_comm frame A, multiply_assoc, multiply_inverse, multiply_identity]

/-- Reflection carries both references along; it does not change a calibrated scalar. -/
theorem passive_reflection_preserves_readout (reference input : GaussianRat) (A : Rotation) :
    readout (gconj reference) (inverse A) (gconj input) = readout reference A input := by
  dsimp [readout, pairing, inverse, gconj, gmul]; rat_ring

theorem calibration_predicts_square_cube :
    ((fromGenerator plus).map 2).value = ⟨-7/25,24/25⟩ ∧
    ((fromGenerator plus).map 3).value = ⟨-117/125,44/125⟩ := by
  constructor <;> apply gaussian_ext <;> decide

#print axioms rotation_ext
#print axioms multiply_assoc
#print axioms multiply_comm
#print axioms identity_multiply
#print axioms multiply_identity
#print axioms inverse_inverse
#print axioms inverse_multiply
#print axioms inverse_identity
#print axioms multiply_inverse
#print axioms inverse_left
#print axioms multiply_right_cancel
#print axioms power_zero
#print axioms power_one
#print axioms power_step
#print axioms recurrence_unique
#print axioms power_add
#print axioms generator_freedom
#print axioms generator_determines_transport
#print axioms same_generator_same_transport
#print axioms transport_reverse
#print axioms relative_transport
#print axioms relative_two_three
#print axioms calibrated_branches
#print axioms signed_component_resolves
#print axioms both_components_determine_transport
#print axioms power_inverse
#print axioms all_first_readings_equal
#print axioms second_readings_differ
#print axioms no_first_history_decoder
#print axioms fixed_records_different_overlap
#print axioms diamond_obstruction
#print axioms so2_classification
#print axioms equality_comparison_iff_identity
#print axioms calibrated_readouts
#print axioms overlap_is_relative_first
#print axioms proper_frame_preserves_generator
#print axioms passive_reflection_preserves_readout
#print axioms calibration_predicts_square_cube

end WitnessedDifference.TransportIdentifiability
