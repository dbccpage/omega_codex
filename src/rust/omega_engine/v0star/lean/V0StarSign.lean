/-!
V0StarSign: a triangle gauge preserves the GF(2) cycle sum.
A vanished sign class is not the claim that the cycle rank is zero.
Checked as the file `V0StarSign`. No Mathlib.
-/

def bxor (a b : Bool) : Bool := a != b

def xor3 (a b c : Bool) : Bool := bxor (bxor a b) c

theorem gauge_preserves_triangle
    (s0 s1 s2 g0 g1 g2 : Bool) :
    xor3 (bxor (bxor s0 g0) g1) (bxor (bxor s1 g1) g2) (bxor (bxor s2 g2) g0)
      = xor3 s0 s1 s2 := by
  cases s0 <;> cases s1 <;> cases s2 <;>
    cases g0 <;> cases g1 <;> cases g2 <;> rfl

theorem odd_triangle_not_exact : xor3 true true true = true := by
  rfl

theorem even_triangle_class_vanishes : xor3 false false false = false := by
  rfl

theorem triangle_cycle_rank : (3 - 3 + 1 : Nat) = 1 := by
  rfl

theorem vanished_class_is_not_rank_zero :
    xor3 false false false = false ∧ (3 - 3 + 1 : Nat) = 1 := by
  constructor
  · rfl
  · rfl
