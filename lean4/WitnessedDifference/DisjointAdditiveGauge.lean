/-
Gauges that add up over disjoint supports (DER-11040).

Core only, no imports. Source: the Omega Engine synthesis of 2026-11-16, document 02,
section 3, paragraph "What L1 means here", written against the node TFQ-0357. Nothing is
copied from a legacy repository.

TFQ-0357 says that extensivity across disjoint replicas isolates L1 as the one norm with
disjoint additivity and degree-1 homogeneity. Its Lean file checks that L1 has both
properties and that two other gauges lack one each. It has no uniqueness statement.

This module states what the two properties give, on integer vectors of finite support:

* a gauge that is additive on vectors with disjoint supports and homogeneous on each axis is
  a weighted L1, with the weight of an axis equal to the gauge of its unit vector
  (`disjoint_additive_is_weighted_l1`);
* it is a multiple of the unweighted L1 when, in addition, the unit vectors all have the same
  gauge (`symmetric_is_multiple_of_l1`), and equal to it when that common value is 1;
* without that, it need not be: the gauge `|x 0| + 2 |x 1|` has both properties and is not
  the unweighted L1 (`weighted_has_both_properties`, `weighted_is_not_l1`).

No minimum is claimed. Vectors are functions `Nat → Int`; the statements concern vectors that
vanish from an index `n` on. Positivity and the triangle inequality are not used.
-/

namespace WitnessedDifference.DisjointAdditiveGauge

abbrev Vec := Nat → Int

def zero : Vec := fun _ => 0

def add (x y : Vec) : Vec := fun i => x i + y i

/-- The vector with `c` at index `k` and zero elsewhere. -/
def single (k : Nat) (c : Int) : Vec := fun i => if i = k then c else 0

/-- `x` below index `k`, zero from `k` on. -/
def trunc (k : Nat) (x : Vec) : Vec := fun i => if i < k then x i else 0

/-- At every index one of the two vectors is zero. -/
def Disjoint (x y : Vec) : Prop := ∀ i, x i = 0 ∨ y i = 0

/-- Additive on vectors with disjoint supports. -/
def DisjointAdditive (f : Vec → Int) : Prop :=
  ∀ x y, Disjoint x y → f (add x y) = f x + f y

/-- Homogeneous of degree one on each axis. -/
def AxisHomogeneous (f : Vec → Int) : Prop :=
  ∀ k c, f (single k c) = (c.natAbs : Int) * f (single k 1)

/-- `g 0 + ... + g (n - 1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumTo n g + g n

/-- The unweighted L1 gauge of `x` below index `n`. -/
def l1 (n : Nat) (x : Vec) : Int := sumTo n fun i => ((x i).natAbs : Int)

theorem add_zero_zero : add zero zero = zero := by
  funext i
  show (0 : Int) + 0 = 0
  rfl

/-- A disjoint-additive gauge vanishes at zero. -/
theorem gauge_zero (f : Vec → Int) (hadd : DisjointAdditive f) : f zero = 0 := by
  have h := hadd zero zero (fun _ => Or.inl rfl)
  rw [add_zero_zero] at h
  omega

theorem trunc_zero (x : Vec) : trunc 0 x = zero := by
  funext i
  show (if i < 0 then x i else 0) = 0
  rw [if_neg (Nat.not_lt_zero i)]

theorem trunc_succ (k : Nat) (x : Vec) :
    trunc (k + 1) x = add (trunc k x) (single k (x k)) := by
  funext i
  show (if i < k + 1 then x i else 0) = (if i < k then x i else 0) + (if i = k then x k else 0)
  by_cases h1 : i < k
  · have h2 : i < k + 1 := by omega
    have h3 : ¬ i = k := by omega
    rw [if_pos h1, if_pos h2, if_neg h3]
    omega
  · by_cases h3 : i = k
    · subst h3
      have h2 : i < i + 1 := by omega
      rw [if_neg h1, if_pos h2, if_pos rfl]
      omega
    · have h2 : ¬ i < k + 1 := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      rfl

theorem trunc_disjoint_single (k : Nat) (x : Vec) (c : Int) :
    Disjoint (trunc k x) (single k c) := by
  intro i
  by_cases h : i < k
  · right
    have h3 : ¬ i = k := by omega
    show (if i = k then c else 0) = 0
    rw [if_neg h3]
  · left
    show (if i < k then x i else 0) = 0
    rw [if_neg h]

/-- A gauge that is additive on disjoint supports and homogeneous on each axis is a weighted
L1 on vectors that vanish from `n` on: the weight of axis `i` is the gauge of its unit vector. -/
theorem disjoint_additive_is_weighted_l1 (f : Vec → Int) (hadd : DisjointAdditive f)
    (hhom : AxisHomogeneous f) (x : Vec) :
    ∀ n, f (trunc n x) = sumTo n fun i => ((x i).natAbs : Int) * f (single i 1) := by
  intro n
  induction n with
  | zero =>
      rw [trunc_zero]
      exact gauge_zero f hadd
  | succ n ih =>
      rw [trunc_succ, hadd _ _ (trunc_disjoint_single n x (x n)), ih, hhom n (x n)]
      rfl

theorem sumTo_scale (w : Int) (g : Nat → Int) :
    ∀ n, (sumTo n fun i => g i * w) = w * sumTo n g := by
  intro n
  induction n with
  | zero => exact (Int.mul_zero w).symm
  | succ n ih =>
      show (sumTo n fun i => g i * w) + g n * w = w * (sumTo n g + g n)
      rw [ih, Int.mul_add, Int.mul_comm (g n) w]

theorem sumTo_congr (g h : Nat → Int) :
    ∀ n, (∀ i, i < n → g i = h i) → sumTo n g = sumTo n h := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hg
      show sumTo n g + g n = sumTo n h + h n
      rw [ih (fun i hi => hg i (by omega)), hg n (by omega)]

/-- If, in addition, every unit vector below `n` has the same gauge `w`, the gauge is `w` times
the unweighted L1. -/
theorem symmetric_is_multiple_of_l1 (f : Vec → Int) (hadd : DisjointAdditive f)
    (hhom : AxisHomogeneous f) (n : Nat) (w : Int) (hsym : ∀ i, i < n → f (single i 1) = w)
    (x : Vec) : f (trunc n x) = w * l1 n x := by
  rw [disjoint_additive_is_weighted_l1 f hadd hhom x n]
  have h := sumTo_congr (fun i => ((x i).natAbs : Int) * f (single i 1))
    (fun i => ((x i).natAbs : Int) * w) n (fun i hi => by rw [hsym i hi])
  rw [h]
  exact sumTo_scale w (fun i => ((x i).natAbs : Int)) n

/-- With unit vectors of gauge 1 the gauge is the unweighted L1. -/
theorem normalised_symmetric_is_l1 (f : Vec → Int) (hadd : DisjointAdditive f)
    (hhom : AxisHomogeneous f) (n : Nat) (hsym : ∀ i, i < n → f (single i 1) = 1)
    (x : Vec) : f (trunc n x) = l1 n x := by
  rw [symmetric_is_multiple_of_l1 f hadd hhom n 1 hsym x]
  exact Int.one_mul _

/-! ## A gauge with both properties that is not the unweighted L1 -/

/-- `|x 0| + 2 |x 1|`. -/
def weighted (x : Vec) : Int := ((x 0).natAbs : Int) + 2 * ((x 1).natAbs : Int)

theorem weighted_disjoint_additive : DisjointAdditive weighted := by
  intro x y h
  show (((x 0 + y 0).natAbs : Int)) + 2 * ((x 1 + y 1).natAbs : Int) =
    (((x 0).natAbs : Int) + 2 * ((x 1).natAbs : Int)) + (((y 0).natAbs : Int) + 2 * ((y 1).natAbs : Int))
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rw [h0, h1] <;> omega

theorem single_at_ne (k i : Nat) (c : Int) (h : ¬ i = k) : single k c i = 0 := if_neg h

theorem single_at_self (k : Nat) (c : Int) : single k c k = c := if_pos rfl

theorem weighted_axis_homogeneous : AxisHomogeneous weighted := by
  intro k c
  show (((single k c 0).natAbs : Int)) + 2 * ((single k c 1).natAbs : Int) =
    (c.natAbs : Int) * ((((single k 1 0).natAbs : Int)) + 2 * ((single k 1 1).natAbs : Int))
  by_cases h0 : (0 : Nat) = k
  · subst h0
    rw [single_at_self 0 c, single_at_self 0 1, single_at_ne 0 1 c (by decide), single_at_ne 0 1 1 (by decide)]
    show (c.natAbs : Int) + 2 * 0 = (c.natAbs : Int) * (1 + 2 * 0)
    omega
  · by_cases h1 : (1 : Nat) = k
    · subst h1
      rw [single_at_self 1 c, single_at_self 1 1, single_at_ne 1 0 c (by decide), single_at_ne 1 0 1 (by decide)]
      show (0 : Int) + 2 * (c.natAbs : Int) = (c.natAbs : Int) * (0 + 2 * 1)
      omega
    · rw [single_at_ne k 0 c h0, single_at_ne k 1 c h1, single_at_ne k 0 1 h0, single_at_ne k 1 1 h1]
      show (0 : Int) + 2 * 0 = (c.natAbs : Int) * (0 + 2 * 0)
      omega

/-- The weighted gauge has both properties. -/
theorem weighted_has_both_properties : DisjointAdditive weighted ∧ AxisHomogeneous weighted :=
  ⟨weighted_disjoint_additive, weighted_axis_homogeneous⟩

/-- It is not the unweighted L1: on the unit vector of axis 1 it gives 2, where L1 gives 1. -/
theorem weighted_is_not_l1 : weighted (single 1 1) = 2 ∧ l1 2 (single 1 1) = 1 := by decide

/-- So the two properties do not single out the unweighted L1. -/
theorem two_properties_do_not_force_l1 :
    ∃ f : Vec → Int, DisjointAdditive f ∧ AxisHomogeneous f ∧ f (trunc 2 (single 1 1)) ≠ l1 2 (single 1 1) := by
  refine ⟨weighted, weighted_disjoint_additive, weighted_axis_homogeneous, ?_⟩
  decide

end WitnessedDifference.DisjointAdditiveGauge
