/-! Source slices and target mappings are recorded in the companion proof table. -/
namespace Reasoning.TriggerAndGuard

structure SLevel where
  n : Nat
  symbols : Nat
  operators : Nat
  packetFamilies : Nat
  witnesses : Nat
  liftBudget : Nat
  deriving Repr

def SLevel.declaredMass (s : SLevel) := s.symbols + s.operators + s.packetFamilies + s.witnesses

structure LicensedLift (source target : SLevel) where
  level_step : target.n = source.n + 1
  budget_drops : target.liftBudget < source.liftBudget
  declares_new_structure : source.declaredMass < target.declaredMass

structure LiftTrigger (source : SLevel) where
  missingStructure : Bool
  residualNonzero : Bool
  sourceLevel : Nat := source.n

def zeroBudgetTriggeredSource : SLevel :=
  { n := 3
    symbols := 2
    operators := 1
    packetFamilies := 1
    witnesses := 1
    liftBudget := 0 }

def populatedZeroBudgetTrigger : LiftTrigger zeroBudgetTriggeredSource :=
  { missingStructure := true
    residualNonzero := true }

theorem zero_budget_blocks_every_licensed_lift
    (source : SLevel) (hZero : source.liftBudget = 0) :
    ∀ target : SLevel, ¬ LicensedLift source target := by
  intro target lift
  have hDrop := lift.budget_drops
  rw [hZero] at hDrop
  exact Nat.not_lt_zero target.liftBudget hDrop

theorem concrete_zero_budget_trigger_has_no_licensed_target :
    ¬ ∃ target : SLevel, LicensedLift zeroBudgetTriggeredSource target := by
  intro hTarget
  rcases hTarget with ⟨target, lift⟩
  exact zero_budget_blocks_every_licensed_lift
    zeroBudgetTriggeredSource rfl target lift

theorem exists_populated_zero_budget_trigger_without_license :
    ∃ (source : SLevel) (trigger : LiftTrigger source),
      source.liftBudget = 0 ∧
        trigger.missingStructure = true ∧
        trigger.residualNonzero = true ∧
        ¬ ∃ target : SLevel, LicensedLift source target := by
  exact ⟨zeroBudgetTriggeredSource, populatedZeroBudgetTrigger,
    rfl, rfl, rfl, concrete_zero_budget_trigger_has_no_licensed_target⟩

def ratioAdmits (geom curv rMax : Rat) : Bool :=
  if decide (geom < 0) || decide (curv < 0) || decide (rMax ≤ 0) then
    false
  else if decide (geom = 0) then
    decide (curv = 0)
  else
    decide (curv.num * rMax.den * geom.den ≤ rMax.num * geom.num * curv.den)

def descentOk (current candidate : Rat) : Bool :=
  decide (candidate ≤ current)

def passesGuards (curGeom candGeom candCurv rMax : Rat) : Bool :=
  if descentOk curGeom candGeom = false then
    false
  else
    ratioAdmits candGeom candCurv rMax

theorem not_nonpos_of_pos {x : Rat} (h : 0 < x) : ¬ x ≤ 0 := Rat.not_le.mpr h

theorem deletion_shaped_passes (rMax : Rat) (hr : 0 < rMax) :
    passesGuards 3 0 0 rMax = true := by
  have hceil : decide (rMax ≤ 0) = false := decide_eq_false (Rat.not_le.mpr hr)
  change (if (false || false || decide (rMax ≤ 0)) then false else true) = true
  rw [hceil]
  rfl

end Reasoning.TriggerAndGuard
