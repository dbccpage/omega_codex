import Lean
import Regulate

namespace Reasoning.GradeOne.OriginalRegulateMul

def prop4649 : Prop := type_of% @_root_.collapsed_pair_passes
def prop4650 : Prop := type_of% @_root_.deletion_shaped_passes
def prop4659 : Prop := type_of% @_root_.ratio_infinite_rejects
def prop4660 : Prop := type_of% @_root_.ratio_positive_admits
def prop4661 : Prop := type_of% @_root_.ratio_positive_rejects
def prop4662 : Prop := type_of% @_root_.tearing_after_descent

example : prop4649 = (∀ rMax : _root_.Rat, 0 < rMax → ratioAdmits 0 0 rMax = true) := rfl
example : prop4650 = (∀ rMax : _root_.Rat, 0 < rMax → passesGuards 3 0 0 rMax = true) := rfl
example : prop4659 = (∀ curv rMax : _root_.Rat, 0 < curv → 0 < rMax →
    ratioAdmits 0 curv rMax = false) := rfl
example : prop4660 = (∀ geom curv rMax : _root_.Rat, 0 < geom → 0 ≤ curv → 0 < rMax →
    curv ≤ rMax * geom → ratioAdmits geom curv rMax = true) := rfl
example : prop4661 = (∀ geom curv rMax : _root_.Rat, 0 < geom → 0 ≤ curv → 0 < rMax →
    rMax * geom < curv → ratioAdmits geom curv rMax = false) := rfl
example : prop4662 = (∀ curGeom candGeom candCurv rMax : _root_.Rat, candGeom ≤ curGeom →
    ratioAdmits candGeom candCurv rMax = false → passesGuards curGeom candGeom candCurv rMax = false) := rfl

-- The equality boundary accepts at a nonintegral cap. The next sample exceeds it.
example : ratioAdmits (2 / 3) (1 / 2) (3 / 4) = true := by decide +kernel
example : ratioAdmits (2 / 3) (7 / 12) (3 / 4) = false := by decide +kernel
example : ratioAdmits 0 0 0 = false := by decide
example : passesGuards 0 1 0 1 = false := by decide

/-- The two native integer fields of the product for arbitrary reduced rationals. -/
theorem mul_fields (a b : _root_.Rat) :
    let g₁ := a.num.natAbs.gcd b.den
    let g₂ := b.num.natAbs.gcd a.den
    (a * b).num = (a.num / (g₁ : Int)) * (b.num / (g₂ : Int)) ∧
    (a * b).den = (a.den / g₂) * (b.den / g₁) := by
  change (Rat.mul a b).num = _ ∧ (Rat.mul a b).den = _
  unfold Rat.mul
  exact ⟨rfl, rfl⟩

def mulFieldsProp : Prop := type_of% @mul_fields

set_option format.width 240
#print axioms Rat.mul
#print axioms Rat.sub
#print axioms ratioAdmits
#print axioms passesGuards
#print axioms Int.divExact_eq_tdiv
#print axioms mulFieldsProp
#print axioms mul_fields
#print axioms prop4649
#print axioms _root_.collapsed_pair_passes
#print axioms prop4650
#print axioms _root_.deletion_shaped_passes
#print axioms prop4659
#print axioms _root_.ratio_infinite_rejects
#print axioms prop4660
#print axioms _root_.ratio_positive_admits
#print axioms prop4661
#print axioms _root_.ratio_positive_rejects
#print axioms prop4662
#print axioms _root_.tearing_after_descent

end Reasoning.GradeOne.OriginalRegulateMul
