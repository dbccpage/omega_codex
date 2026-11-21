import Owe3095.IndexedIntervals
import Owe3095.CalibratedChain

namespace Owe3095.RationalAudit

instance rationalScale : ClockCore.Scale Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  add_zero := Rat.add_zero
  neg_add_cancel := Rat.neg_add_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  neg_add := fun _ _ => Rat.neg_add
  neg_zero := Rat.neg_zero
  mul_add := Rat.mul_add
  mul_zero := Rat.mul_zero
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  neg_le_neg := Rat.neg_le_neg
  add_le_add := fun h₁ h₂ => Rat.le_trans (Rat.add_le_add_right.mpr h₁) (Rat.add_le_add_left.mpr h₂)

instance rationalPositiveAdd : ClockCore.PositiveAdd Rat where
  add_pos {a b} ha hb := by grind

/-- This is the ordered-pair interval claim on the native rational scale. -/
theorem rational_interval {k : Rat} {n : Nat} (T : ClockCore.Trace k n)
    (s t : Fin (n+1)) (st : s ≤ t) :
    ClockCore.Within (ClockCore.discrepancy k (T.reading s) (T.reading t)
      (ClockCore.sumBetween T.duration s t st)) (ClockCore.sumBetween T.budget s t st) :=
  T.every_interval s t st

end Owe3095.RationalAudit

#print axioms Rat.add
#print axioms Rat.mul
#print axioms Rat.sub
#print axioms Owe3095.RationalAudit.rationalScale
#print axioms Owe3095.RationalAudit.rationalPositiveAdd
#print axioms Owe3095.RationalAudit.rational_interval

namespace CalibratedChain.StatementAudit

def telescope : Prop :=
  ∀ (k a b c d e : Rat),
    discrepancy k a c (d+e) = discrepancy k a b d + discrepancy k b c e

def interval_bound : Prop :=
  ∀ {k a b d budget : Rat} (_p : Chain k a b d budget),
    Within (discrepancy k a b d) budget

def concatenate : Prop :=
  ∀ {k a b c d e u v : Rat} (_left : Chain k a b d u)
    (_right : Chain k b c e v),
    Chain k a c (d+e) (u+v)

def coarsen_block : Prop :=
  ∀ {k a b d u v : Rat} (_p : Chain k a b d u)
    (_positive : 0 < d) (_budget : u ≤ v),
    Chain k a b d v

def block_intervals : Prop :=
  ∀ {k a b d fine coarse : Rat} (_p : Blocks k a b d fine coarse),
    Chain k a b d fine ∧ Chain k a b d coarse ∧ fine ≤ coarse

def common_discrepancy : Prop :=
  ∀ {k a b d fine coarse : Rat} (_p : Blocks k a b d fine coarse),
    Within (discrepancy k a b d) fine ∧ Within (discrepancy k a b d) coarse

end CalibratedChain.StatementAudit

#print axioms CalibratedChain.StatementAudit.telescope
#print axioms CalibratedChain.StatementAudit.interval_bound
#print axioms CalibratedChain.StatementAudit.concatenate
#print axioms CalibratedChain.StatementAudit.coarsen_block
#print axioms CalibratedChain.StatementAudit.block_intervals
#print axioms CalibratedChain.StatementAudit.common_discrepancy
