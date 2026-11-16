/-!
# Twenty-third discharge: least shift sum on one triple

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Source read: `lean4_core/Twentythird/Map.lean`.
The shift-sum formula read beside it is `shiftSum` in `lean4_core/Twentythird/Cost.lean`:
`n` plus the minimum of the sum of `|e(x, y) + g x - g y|`.

The concrete triple is `(1, -1, 0)`, placed at `(0, 1)`, `(1, 2)`, and `(2, 0)`.
Gauge `g(0)` stays 0. Each integer pair `(g(1), g(2))` is a shift.
On gauge 0 the shift sum is 2 and the cost at `n = 3` is 5.
The same numerals are the existing twenty-third example.

Task: the least shift sum on this one triple.
Comparison class: each integer pair `(g1, g2)`, with the gauge at 0 fixed at 0.
Cost measure: `n` plus the sum of absolute shifted excesses, here `n = 3`.
Bound: the shift sum is at least 2, and gauge 0 attains 2, so the cost is 5.

The owed carrier translation is not stated in this module. The account names that open clause.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentythird

def claimTriple : Int × Int × Int := (1, -1, 0)

def excessAt (x y : Nat) : Int :=
  if x = 0 then
    if y = 1 then 1 else 0
  else if x = 1 then
    if y = 2 then -1 else 0
  else 0

def gauge (g1 g2 : Int) (i : Nat) : Int :=
  if i = 0 then 0 else if i = 1 then g1 else g2

def term (g1 g2 : Int) (x y : Nat) : Nat :=
  (excessAt x y + gauge g1 g2 x - gauge g1 g2 y).natAbs

def shiftSum (g1 g2 : Int) : Nat :=
  term g1 g2 0 0 + term g1 g2 0 1 + term g1 g2 0 2 +
    term g1 g2 1 0 + term g1 g2 1 1 + term g1 g2 1 2 +
      term g1 g2 2 0 + term g1 g2 2 1 + term g1 g2 2 2

def costOn (g1 g2 : Int) : Nat := 3 + shiftSum g1 g2

theorem triple_edges :
    excessAt 0 1 = claimTriple.1 ∧
      excessAt 1 2 = claimTriple.2.1 ∧
        excessAt 2 0 = claimTriple.2.2 := by
  decide

theorem cancel_shift (a b d : Int) : (a + d) + (b - d) = a + b := by
  rw [Int.sub_eq_add_neg]
  rw [Int.add_assoc]
  rw [Int.add_left_comm d b (-d)]
  rw [Int.add_right_neg]
  rw [Int.add_zero]

theorem pair_abs_ge (a b d : Int) :
    (a + b).natAbs ≤ (a + d).natAbs + (b - d).natAbs := by
  rw [← cancel_shift a b d]
  exact Int.natAbs_add_le (a + d) (b - d)

theorem add_sub_assoc (a b c : Int) : a + (b - c) = a + b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc]

theorem rearrange (e g0 g1 : Int) : e - (g0 - g1) = e + g1 - g0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
    Int.add_comm (-g0) g1, ← Int.add_assoc, ← Int.sub_eq_add_neg]

theorem two_way (e0 e1 g0 g1 : Int) :
    (e0 + e1).natAbs ≤ (e0 + g0 - g1).natAbs + (e1 + g1 - g0).natAbs := by
  have h := pair_abs_ge e0 e1 (g0 - g1)
  rw [add_sub_assoc e0 g0 g1, rearrange e1 g0 g1] at h
  exact h

theorem edge_01 (g1 g2 : Int) : 1 ≤ term g1 g2 0 1 + term g1 g2 1 0 := by
  have h := two_way (excessAt 0 1) (excessAt 1 0) (gauge g1 g2 0) (gauge g1 g2 1)
  have he0 : excessAt 0 1 = 1 := rfl
  have he1 : excessAt 1 0 = 0 := rfl
  have hg0 : gauge g1 g2 0 = 0 := rfl
  have hg1 : gauge g1 g2 1 = g1 := rfl
  rw [he0, he1, hg0, hg1] at h
  have h1 : ((1 : Int) + 0).natAbs = 1 := rfl
  rw [h1] at h
  unfold term
  rw [he0, he1, hg0, hg1]
  exact h

theorem edge_12 (g1 g2 : Int) : 1 ≤ term g1 g2 1 2 + term g1 g2 2 1 := by
  have h := two_way (excessAt 1 2) (excessAt 2 1) (gauge g1 g2 1) (gauge g1 g2 2)
  have he0 : excessAt 1 2 = -1 := rfl
  have he1 : excessAt 2 1 = 0 := rfl
  have hg0 : gauge g1 g2 1 = g1 := rfl
  have hg1 : gauge g1 g2 2 = g2 := rfl
  rw [he0, he1, hg0, hg1] at h
  have h1 : ((-1 : Int) + 0).natAbs = 1 := rfl
  rw [h1] at h
  unfold term
  rw [he0, he1, hg0, hg1]
  exact h

theorem loop_zero (g : Int) : ((0 : Int) + g - g).natAbs = 0 := by
  rw [Int.zero_add, Int.sub_self]
  rfl

theorem term_loop_0 (g1 g2 : Int) : term g1 g2 0 0 = 0 := by
  unfold term
  rw [show excessAt 0 0 = 0 from rfl, show gauge g1 g2 0 = 0 from rfl]
  exact loop_zero 0

theorem term_loop_1 (g1 g2 : Int) : term g1 g2 1 1 = 0 := by
  unfold term
  rw [show excessAt 1 1 = 0 from rfl, show gauge g1 g2 1 = g1 from rfl]
  exact loop_zero g1

theorem term_loop_2 (g1 g2 : Int) : term g1 g2 2 2 = 0 := by
  unfold term
  rw [show excessAt 2 2 = 0 from rfl, show gauge g1 g2 2 = g2 from rfl]
  exact loop_zero g2

theorem le_rest (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : 2 ≤ a + b + c := by
  have h : 1 + 1 ≤ a + b := Nat.add_le_add ha hb
  exact Nat.le_trans h (Nat.le_add_right (a + b) c)

theorem shiftSum_ge_two (g1 g2 : Int) : 2 ≤ shiftSum g1 g2 := by
  unfold shiftSum
  rw [term_loop_0 g1 g2, term_loop_1 g1 g2, term_loop_2 g1 g2]
  simp only [Nat.zero_add, Nat.add_zero]
  have regroup :
      term g1 g2 0 1 + term g1 g2 0 2 + term g1 g2 1 0 + term g1 g2 1 2 +
          term g1 g2 2 0 + term g1 g2 2 1 =
        (term g1 g2 0 1 + term g1 g2 1 0) + (term g1 g2 1 2 + term g1 g2 2 1) +
          (term g1 g2 0 2 + term g1 g2 2 0) := by
    ac_rfl
  rw [regroup]
  exact le_rest _ _ _ (edge_01 g1 g2) (edge_12 g1 g2)

theorem shift_at_zero_is_least (g1 g2 : Int) : shiftSum 0 0 ≤ shiftSum g1 g2 := by
  have hz : shiftSum 0 0 = 2 := by decide
  rw [hz]
  exact shiftSum_ge_two g1 g2

theorem cost_on_example : costOn 0 0 = 5 := by
  have hz : shiftSum 0 0 = 2 := by decide
  unfold costOn
  rw [hz]

theorem shift_sum_differs_from_triple_total :
    shiftSum 0 0 = 2 ∧
      (claimTriple.1 + claimTriple.2.1 + claimTriple.2.2).natAbs = 0 ∧
        shiftSum 0 0 ≠ (claimTriple.1 + claimTriple.2.1 + claimTriple.2.2).natAbs := by
  decide

def owedTranslationStated : Bool := false

theorem cost_not_identified_with_owed_translation :
    costOn 0 0 = 5 ∧ owedTranslationStated = false := by
  decide

end WitnessedDifference.H3DischargeTwentythird
