import Lean
import Tfqm.Imported.OperatorLifts.Lifts

namespace Reasoning.GradeOne.OriginalLiftsSub

-- Capture each public theorem's elaborated type independently of its proof.
def prop4640 : Prop := type_of% @_root_.guardrail_rejects_before_primary
def prop4643 : Prop := type_of% @_root_.primary_decrease_accepts
def prop4644 : Prop := type_of% @_root_.primary_increase_rejects
def prop4645 : Prop := type_of% @_root_.secondary_increase_rejects

example : prop4640 = (∀ (rMax eps : _root_.Rat) (cur cand : Gate),
    cand.phi < cur.phi - eps → (cand.finiteRatio = false ∨ rMax < cand.rcl) →
    admits rMax eps cur cand = false) := rfl

example : prop4643 = (∀ (rMax eps : _root_.Rat) (cur cand : Gate),
    cand.finiteRatio = true → ¬ rMax < cand.rcl → cand.phi < cur.phi - eps →
    admits rMax eps cur cand = true) := rfl

example : prop4644 = (∀ (rMax eps : _root_.Rat) (cur cand : Gate),
    cand.finiteRatio = true → cand.rcl ≤ rMax → 0 ≤ eps → cur.phi < cand.phi →
    admits rMax eps cur cand = false) := rfl

example : prop4645 = (∀ (rMax eps : _root_.Rat) (cur cand : Gate),
    cand.finiteRatio = true → ¬ rMax < cand.rcl → 0 ≤ eps →
    cur.phi - eps ≤ cand.phi → cand.phi ≤ cur.phi → cur.gamma < cand.gamma →
    admits rMax eps cur cand = false) := rfl

/-- Both compiles return these integer fields for every pair of original rationals. -/
theorem sub_fields (a b : _root_.Rat) :
    let n := a.num * b.den - b.num * a.den
    let d := a.den * b.den
    let g := n.natAbs.gcd d
    (a - b).num = n / (g : Int) ∧ (a - b).den = d / g := by
  dsimp only
  rw [Rat.sub_def, Rat.num_normalize, Rat.den_normalize]
  exact ⟨rfl, rfl⟩

def subFieldsProp : Prop := type_of% @sub_fields

set_option format.width 240

#print axioms Rat.normalize.reduced
#print axioms Rat.sub
#print axioms admits
#print axioms not_lt_of_gt
#print axioms Rat.mul
#print axioms subFieldsProp
#print axioms sub_fields

#print axioms prop4640
#print axioms _root_.guardrail_rejects_before_primary
#print axioms prop4643
#print axioms _root_.primary_decrease_accepts
#print axioms prop4644
#print axioms _root_.primary_increase_rejects
#print axioms prop4645
#print axioms _root_.secondary_increase_rejects
end Reasoning.GradeOne.OriginalLiftsSub
