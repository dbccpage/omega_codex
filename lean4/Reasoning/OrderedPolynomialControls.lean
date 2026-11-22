import WitnessedDifference.ConstructiveOrderedField

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Reasoning.OrderedPolynomialControls
open Lean.Grind Std WitnessedDifference.ConstructiveOrderedField
open AddCommMonoid AddCommGroup CommSemiring Semiring
variable {R : Type} [Field R]

/-- Two subtraction-free sides representing their difference in an arbitrary ring. -/
structure Balance (R : Type) where
  positive : R
  negative : R

def val (p : Balance R) := p.positive - p.negative
def atom (x : R) : Balance R := ⟨x,0⟩
def add (a b : Balance R) : Balance R := ⟨a.positive+b.positive,a.negative+b.negative⟩
def sub (a b : Balance R) : Balance R := ⟨a.positive+b.negative,a.negative+b.positive⟩
def mul (a b : Balance R) : Balance R :=
  ⟨a.positive*b.positive+a.negative*b.negative,a.positive*b.negative+a.negative*b.positive⟩

macro "arrange" : tactic =>
  `(tactic| simp only [val, atom, add, sub, mul, sub_eq_add_neg, neg_add, neg_neg,
    Semiring.left_distrib, Semiring.right_distrib, Ring.mul_neg, Ring.neg_mul,
    Semiring.mul_assoc, CommSemiring.mul_comm, CommSemiring.mul_left_comm, AddCommMonoid.add_assoc, AddCommMonoid.add_comm, AddCommMonoid.add_left_comm])

theorem atom_val (x : R) : val (atom x) = x := by simp only [val,atom,sub_eq_add_neg,neg_zero,AddCommMonoid.add_zero]
theorem add_val (a b : Balance R) : val (add a b) = val a + val b := by arrange
theorem sub_val (a b : Balance R) : val (sub a b) = val a - val b := by arrange
theorem mul_val (a b : Balance R) : val (mul a b) = val a * val b := by arrange

theorem balance_eq (a b : Balance R) (h : a.positive+b.negative = b.positive+a.negative) :
    val a = val b := by
  apply (add_left_inj (a.negative+b.negative)).mp
  calc
    _ = a.positive+b.negative := by simp only [val,← AddCommMonoid.add_assoc,sub_add_cancel]
    _ = b.positive+a.negative := h
    _ = _ := by rw [AddCommMonoid.add_comm a.negative b.negative]; simp only [val,← AddCommMonoid.add_assoc,sub_add_cancel]

/-- The number four is written as a double doubling in the certificate. -/
def twice (v : R) := v+v
def four (v : R) := twice (twice v)
def sq (v : R) := v*v

theorem square_nonneg [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] (x : R) :
    0 ≤ sq x  := by
  by_cases hx : 0 ≤ x
  · exact mul_nonneg hx hx
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_le hx) (le_of_not_le hx)

def doubleBalance (x : Balance R) := add x x
def squareBalance (x : Balance R) := mul x x
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul

theorem conjugate_pair (a b : R) :
    sq (a-b)+sq (a+b) = twice (sq (a)+sq (b)) := by
  let lhs := squareBalance (atom a ⊟ atom b) ⊞ squareBalance (atom a ⊞ atom b)
  let rhs := doubleBalance (squareBalance (atom a) ⊞ squareBalance (atom b))
  have certificate : val lhs = val rhs := by
    apply balance_eq
    simp only [lhs,rhs,squareBalance,doubleBalance,add,sub,mul,atom,Semiring.left_distrib,Semiring.right_distrib,
      Semiring.mul_zero,Semiring.zero_mul,Semiring.mul_one,Semiring.one_mul,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,Semiring.mul_assoc,CommSemiring.mul_comm,
      CommSemiring.mul_left_comm,AddCommMonoid.add_assoc,AddCommMonoid.add_comm,AddCommMonoid.add_left_comm]
  simpa only [lhs,rhs,squareBalance,doubleBalance,add_val,sub_val,mul_val,atom_val,sq,four,twice] using certificate

/-- If 2h=1, (u,v)=((a-b)h,(a+b)h) represents ((1+i)/2)(a+ib).
Its conjugate (u,-v) gives the second copy of the same squared norm. -/
theorem paired_sector_mass (a b h : R) (half : h+h = 1) :
    let u := h*(a-b)
    let v := h*(a+b)
    (sq u+sq v)+(sq u+sq (-v)) = sq a+sq b := by
  dsimp only
  have scale (t : R) : sq (h*t) = (h*h)*sq t := by unfold sq; ac_rfl
  have negsq (t : R) : sq (-t) = sq t := by
    simp only [sq,Ring.mul_neg,Ring.neg_mul,AddCommGroup.neg_neg]
  rw [negsq,scale,scale,← Semiring.left_distrib,conjugate_pair]
  let M := sq a + sq b
  change (h*h)*(M+M)+(h*h)*(M+M) = M
  calc
    _ = ((h+h)*(h+h))*M := by
      simp only [Semiring.left_distrib,Semiring.right_distrib]
    _ = M := by rw [half,Semiring.one_mul,Semiring.one_mul]

theorem qubit_determinant (x z y : R) :
    (1+z)*(1-z)-sq (x)-sq (y) = 1-sq (x)-sq (z)-sq (y) := by
  let lhs := (atom 1 ⊞ atom z) ⊠ (atom 1 ⊟ atom z) ⊟ squareBalance (atom x) ⊟ squareBalance (atom y)
  let rhs := atom 1 ⊟ squareBalance (atom x) ⊟ squareBalance (atom z) ⊟ squareBalance (atom y)
  have certificate : val lhs = val rhs := by
    apply balance_eq
    simp only [lhs,rhs,squareBalance,doubleBalance,add,sub,mul,atom,Semiring.left_distrib,Semiring.right_distrib,
      Semiring.mul_zero,Semiring.zero_mul,Semiring.mul_one,Semiring.one_mul,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add,Semiring.mul_assoc,CommSemiring.mul_comm,
      CommSemiring.mul_left_comm,AddCommMonoid.add_assoc,AddCommMonoid.add_comm,AddCommMonoid.add_left_comm]
  simpa only [lhs,rhs,squareBalance,doubleBalance,add_val,sub_val,mul_val,atom_val,sq,four,twice] using certificate

theorem two_readout_bound [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
    (a b : R) : sq (a+b) ≤ twice (sq a+sq b) := by
  rw [← conjugate_pair]
  have h := OrderedAdd.add_le_add (square_nonneg (a-b)) (Std.le_refl (sq (a+b)))
  simpa only [AddCommMonoid.zero_add] using h

theorem four_readout_bound [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
    (a b c d : R) : sq (a+b+c-d) ≤ four (sq a+sq b+sq c+sq d) := by
  have bound := two_readout_bound (a+b) (c+(-d))
  have right := two_readout_bound c (-d)
  rw [show sq (-d) = sq d by simp only [sq,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]] at right
  have h := OrderedAdd.add_le_add (two_readout_bound a b) right
  have hh := OrderedAdd.add_le_add h h
  have total := Std.le_trans bound hh
  simpa only [four,twice,AddCommGroup.sub_eq_add_neg,AddCommMonoid.add_assoc,
    AddCommMonoid.add_comm,AddCommMonoid.add_left_comm] using total

/-- All weights and component totals use the same nonzero normalizer. The
identity holds for any scalar k; for the normalized mixture set k=1/total. -/
theorem mass_mixture (rows : List (R × R × R)) (k : R) :
    rows.foldr (fun r s => r.1*(r.2.1*r.2.2)+s) 0 * k =
    rows.foldr (fun r s => (r.1*r.2.1*k)*r.2.2+s) 0 := by
  induction rows with
  | nil => exact Semiring.zero_mul _
  | cons r rows ih =>
    simp only [List.foldr_cons,Semiring.right_distrib]
    rw [ih]
    simp only [Semiring.mul_assoc,CommSemiring.mul_comm,CommSemiring.mul_left_comm]

section Ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
/-- The argmin pair is attained; every product is bounded by its value. -/
theorem attained_products {A B : Type} (f : A → R) (g : B → R) (a : A) (b : B)
    (ha : 0 ≤ f a) (hb : 0 ≤ g b) (minA : ∀ x, f a ≤ f x) (minB : ∀ y, g b ≤ g y) :
    (∀ x y, f a*g b ≤ f x*g y) ∧ ∃ x y, f x*g y = f a*g b := by
  refine ⟨?_,a,b,rfl⟩
  intro x y
  exact Std.le_trans (mul_le_right (minA x) hb)
    (mul_le_left (minB y) (Std.le_trans ha (minA x)))

theorem signed_product_control :
    ((-1:Int)*(-3),(-1:Int)*1,(2:Int)*(-3),(2:Int)*1) = (3,-1,-6,2) ∧ (-6:Int) < 3 ∧
    ((2:Nat)*5,2*7,3*5,3*7) = (10,14,15,21) := by decide

/-- Four times the determinant of the trace-one Hermitian candidate with
Pauli coordinates x,z and free imaginary coordinate y. -/
def minor4 (x z y : R) := (1+z)*(1-z)-sq x-sq y

theorem report_disk (x z : R) :
    (∃ y, 0 ≤ minor4 x z y) ↔ 0 ≤ 1-sq x-sq z := by
  constructor
  · rintro ⟨y,h⟩
    rw [minor4,qubit_determinant] at h
    exact Std.le_trans (square_nonneg y) (OrderedAdd.sub_nonneg_iff.mp h)
  · intro h
    refine ⟨0,?_⟩
    rw [minor4,qubit_determinant]
    simpa only [sq,Semiring.zero_mul,AddCommGroup.sub_eq_add_neg,
      AddCommGroup.neg_zero,AddCommMonoid.add_zero] using h

theorem disk_coordinates (x z : R) : (∃ y, 0 ≤ minor4 x z y) ↔ sq x + sq z ≤ 1 := by
  rw [report_disk]
  have rearrange : 1 - sq x - sq z = 1 - (sq x + sq z) := by
    simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_add, AddCommMonoid.add_assoc]
  rw [rearrange]
  exact OrderedAdd.sub_nonneg_iff

theorem negative_free_coordinate (oneQuarter t : R) (h : 0 < oneQuarter) :
    -oneQuarter - sq t < 0 := by
  have i := OrderedAdd.add_lt_left h (-oneQuarter)
  rw [AddCommMonoid.zero_add,AddCommGroup.add_neg_cancel] at i
  have j := OrderedAdd.add_le_left (square_nonneg t) (-sq t)
  rw [AddCommMonoid.zero_add,AddCommGroup.add_neg_cancel] at j
  have l := OrderedAdd.add_le_right (-oneQuarter) j
  rw [AddCommMonoid.add_zero] at l
  simpa only [AddCommGroup.sub_eq_add_neg] using Preorder.lt_of_le_of_lt l i

end Ordered
end Reasoning.OrderedPolynomialControls
