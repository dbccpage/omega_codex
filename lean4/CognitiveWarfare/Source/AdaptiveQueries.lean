/-! Bounded binary query feasibility and the four-world separation. -/

namespace AdaptiveQueries

inductive Plan (Q V : Type) where
  | answer (value : V)
  | ask (query : Q) (no yes : Plan Q V)

def Plan.depth {Q V : Type} : Plan Q V → Nat
  | .answer _ => 0
  | .ask _ no yes => 1 + max no.depth yes.depth

def Plan.eval {S Q V : Type} (observe : Q → S → Bool) (s : S) : Plan Q V → V
  | .answer value => value
  | .ask q no yes => if observe q s then yes.eval observe s else no.eval observe s

def Feasible {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop) :
    Nat → (S → Prop) → Prop
  | 0, states => ∃ v, ∀ s, states s → fits s v
  | n + 1, states =>
    (∃ v, ∀ s, states s → fits s v) ∨
      ∃ q, Feasible observe fits n (fun s => states s ∧ observe q s = false) ∧
           Feasible observe fits n (fun s => states s ∧ observe q s = true)

theorem feasible_iff_plan {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (n : Nat) (states : S → Prop) :
    Feasible observe fits n states ↔
      ∃ p : Plan Q V, p.depth ≤ n ∧ ∀ s, states s → fits s (p.eval observe s) := by
  induction n generalizing states with
  | zero =>
    constructor
    · intro ⟨value, valid⟩
      exact ⟨.answer value, Nat.le_refl 0, valid⟩
    · intro ⟨p, depth, valid⟩
      cases p with
      | answer value => exact ⟨value, valid⟩
      | ask q no yes =>
        change 1 + max no.depth yes.depth ≤ 0 at depth
        rw [Nat.add_comm] at depth
        exact absurd depth (Nat.not_succ_le_zero _)
  | succ n ih =>
    constructor
    · intro possible
      rcases possible with ⟨value, valid⟩ | ⟨q, left, right⟩
      · exact ⟨.answer value, Nat.zero_le _, valid⟩
      · obtain ⟨no, noDepth, validNo⟩ := (ih _).mp left
        obtain ⟨yes, yesDepth, validYes⟩ := (ih _).mp right
        refine ⟨.ask q no yes, ?_, ?_⟩
        · change 1 + max no.depth yes.depth ≤ n + 1
          have bound : max no.depth yes.depth ≤ n := Nat.max_le_of_le_of_le noDepth yesDepth
          rw [Nat.add_comm]
          exact Nat.succ_le_succ bound
        · intro s present
          cases h : observe q s
          · simpa [Plan.eval, h] using validNo s ⟨present, h⟩
          · simpa [Plan.eval, h] using validYes s ⟨present, h⟩
    · intro ⟨p, bound, valid⟩
      cases p with
      | answer value => exact Or.inl ⟨value, valid⟩
      | ask q no yes =>
        change 1 + max no.depth yes.depth ≤ n + 1 at bound
        have maxBound : max no.depth yes.depth ≤ n := by
          rw [Nat.add_comm] at bound
          exact Nat.le_of_succ_le_succ bound
        refine Or.inr ⟨q, (ih _).mpr ⟨no, ?_, ?_⟩, (ih _).mpr ⟨yes, ?_, ?_⟩⟩
        · exact Nat.le_trans (Nat.le_max_left _ _) maxBound
        · intro s ⟨present, h⟩
          simpa [Plan.eval, h] using valid s present
        · exact Nat.le_trans (Nat.le_max_right _ _) maxBound
        · intro s ⟨present, h⟩
          simpa [Plan.eval, h] using valid s present

private abbrev World := Bool × Bool

private inductive Query where
  | group | low | high

private def observe : Query → World → Bool
  | .group, s => s.1
  | .low, s => !s.1 && s.2
  | .high, s => s.1 && s.2

private def examplePlan : Plan Query World :=
  .ask .group
    (.ask .low (.answer (false, false)) (.answer (false, true)))
    (.ask .high (.answer (true, false)) (.answer (true, true)))

theorem example_depth_two :
    examplePlan.depth = 2 ∧ ∀ s, examplePlan.eval observe s = s := by
  refine ⟨rfl, ?_⟩
  intro ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem example_no_depth_one (p : Plan Query World) (depth : p.depth ≤ 1) :
    ¬ ∀ s, p.eval observe s = s := by
  intro exactReads
  cases p with
  | answer value =>
    have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
    cases equal
  | ask q no yes =>
    cases no <;> cases yes
    all_goals try (simp [Plan.depth] at depth; omega)
    cases q
    · have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
      cases equal
    · have equal := (exactReads (true, false)).symm.trans (exactReads (true, true))
      cases equal
    · have equal := (exactReads (false, false)).symm.trans (exactReads (false, true))
      cases equal

theorem example_fixed_panel_requires_every_query (selected : Query → Prop)
    [DecidablePred selected]
    (identifies : ∀ s t, (∀ q, selected q → observe q s = observe q t) → s = t) :
    ∀ q, selected q := by
  intro q
  apply Decidable.byContradiction
  intro omitted
  cases q
  · have equal := identifies (false, false) (true, false) (by
      intro q present
      cases q
      · exact False.elim (omitted present)
      · rfl
      · rfl)
    cases equal
  · have equal := identifies (false, false) (false, true) (by
      intro q present
      cases q
      · rfl
      · exact False.elim (omitted present)
      · rfl)
    cases equal
  · have equal := identifies (true, false) (true, true) (by
      intro q present
      cases q
      · rfl
      · rfl
      · exact False.elim (omitted present))
    cases equal

theorem example_full_panel_identifies (s t : World)
    (same : ∀ q, observe q s = observe q t) : s = t := by
  have group := same .group
  change s.1 = t.1 at group
  apply Prod.ext group
  cases h : s.1
  · have ht : t.1 = false := group.symm.trans h
    simpa [observe, h, ht] using same .low
  · have ht : t.1 = true := group.symm.trans h
    simpa [observe, h, ht] using same .high

def Plan.elapsed {Q V : Type} (duration : Q → Nat) : Plan Q V → Nat
  | .answer _ => 0
  | .ask q no yes => duration q + max (no.elapsed duration) (yes.elapsed duration)

def Plan.permitted {Q V : Type} (allowed : Q → Prop) : Plan Q V → Prop
  | .answer _ => True
  | .ask q no yes => allowed q ∧ no.permitted allowed ∧ yes.permitted allowed

def TimedFeasible {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (duration : Q → Nat) (allowed : Q → Prop) (budget : Nat) (states : S → Prop) : Prop :=
  ∃ p : Plan Q V, p.permitted allowed ∧ p.elapsed duration ≤ budget ∧
    ∀ s, states s → fits s (p.eval observe s)

theorem timed_feasible_split {S Q V : Type} (observe : Q → S → Bool) (fits : S → V → Prop)
    (duration : Q → Nat) (allowed : Q → Prop) (budget : Nat) (states : S → Prop) :
    TimedFeasible observe fits duration allowed budget states ↔
      (∃ v, ∀ s, states s → fits s v) ∨
      ∃ q, allowed q ∧ duration q ≤ budget ∧
        TimedFeasible observe fits duration allowed (budget - duration q)
          (fun s => states s ∧ observe q s = false) ∧
        TimedFeasible observe fits duration allowed (budget - duration q)
          (fun s => states s ∧ observe q s = true) := by
  constructor
  · rintro ⟨p, permitted, time, valid⟩
    cases p with
    | answer v => exact Or.inl ⟨v, valid⟩
    | ask q no yes =>
      obtain ⟨ok, noOk, yesOk⟩ := permitted
      change duration q + max (no.elapsed duration) (yes.elapsed duration) ≤ budget at time
      have noTime := Nat.le_max_left (no.elapsed duration) (yes.elapsed duration)
      have yesTime := Nat.le_max_right (no.elapsed duration) (yes.elapsed duration)
      refine Or.inr ⟨q, ok, by omega, ⟨no, noOk, by omega, ?_⟩, ⟨yes, yesOk, by omega, ?_⟩⟩
      · intro s h
        simpa [Plan.eval, h.2] using valid s h.1
      · intro s h
        simpa [Plan.eval, h.2] using valid s h.1
  · rintro (⟨v, valid⟩ | ⟨q, ok, cost, ⟨no, noOk, noTime, noValid⟩, ⟨yes, yesOk, yesTime, yesValid⟩⟩)
    · exact ⟨.answer v, trivial, Nat.zero_le budget, valid⟩
    · refine ⟨.ask q no yes, ⟨ok, noOk, yesOk⟩, ?_, ?_⟩
      · have both := Nat.max_le_of_le_of_le noTime yesTime
        change duration q + max (no.elapsed duration) (yes.elapsed duration) ≤ budget
        omega
      · intro s hs
        cases h : observe q s
        · simpa [Plan.eval, h] using noValid s ⟨hs, h⟩
        · simpa [Plan.eval, h] using yesValid s ⟨hs, h⟩

def Plan.branchElapsed {S Q V : Type} (observe : Q → S → Bool) (duration : Q → Nat)
    (s : S) : Plan Q V → Nat
  | .answer _ => 0
  | .ask q no yes => duration q +
      if observe q s then yes.branchElapsed observe duration s else no.branchElapsed observe duration s

theorem branch_elapsed_le {S Q V : Type} (observe : Q → S → Bool) (duration : Q → Nat)
    (s : S) (p : Plan Q V) : p.branchElapsed observe duration s ≤ p.elapsed duration := by
  induction p with
  | answer _ => exact Nat.le_refl 0
  | ask q no yes noIH yesIH =>
    cases h : observe q s
    · simpa [Plan.elapsed, Plan.branchElapsed, h] using Nat.add_le_add_left
        (Nat.le_trans noIH (Nat.le_max_left (no.elapsed duration) (yes.elapsed duration))) (duration q)
    · simpa [Plan.elapsed, Plan.branchElapsed, h] using Nat.add_le_add_left
        (Nat.le_trans yesIH (Nat.le_max_right (no.elapsed duration) (yes.elapsed duration))) (duration q)

theorem constant_query_can_be_skipped {S Q V : Type} (observe : Q → S → Bool)
    (fits : S → V → Prop) (duration : Q → Nat) (states : S → Prop)
    (q : Q) (no yes : Plan Q V) (answer : Bool) (constant : ∀ s, states s → observe q s = answer)
    (valid : ∀ s, states s → fits s ((Plan.ask q no yes).eval observe s)) :
    let child := if answer then yes else no
    child.elapsed duration ≤ (Plan.ask q no yes).elapsed duration ∧
      ∀ s, states s → fits s (child.eval observe s) := by
  cases answer <;> dsimp
  · refine ⟨?_, fun s hs => ?_⟩
    · have h := Nat.le_max_left (no.elapsed duration) (yes.elapsed duration)
      simp only [Plan.elapsed]
      omega
    · simpa [Plan.eval, constant s hs] using valid s hs
  · refine ⟨?_, fun s hs => ?_⟩
    · have h := Nat.le_max_right (no.elapsed duration) (yes.elapsed duration)
      simp only [Plan.elapsed]
      omega
    · simpa [Plan.eval, constant s hs] using valid s hs

/-- The open margin is equivalent to a closed integral deadline. -/
theorem strict_margin_deadline (initial growth margin tick : Nat)
    (room : initial < margin) (positive : 0 < growth) :
    initial + growth * tick < margin ↔ tick ≤ (margin - initial - 1) / growth := by
  rw [Nat.le_div_iff_mul_le positive, Nat.mul_comm]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem correction_margin_at_earlier_tick (initial growth margin tick deadline : Nat)
    (safe : initial + growth * deadline < margin) (early : tick ≤ deadline) :
    initial + growth * tick < margin := by
  have cost := Nat.mul_le_mul_left growth early
  omega

theorem certified_plan_preserves_margin {S Q V : Type} (observe : Q → S → Bool)
    (duration : Q → Nat) (s : S) (p : Plan Q V) (initial growth margin deadline : Nat)
    (safe : initial + growth * deadline < margin) (timely : p.elapsed duration ≤ deadline) :
    initial + growth * p.branchElapsed observe duration s < margin :=
  correction_margin_at_earlier_tick initial growth margin _ deadline safe
    (Nat.le_trans (branch_elapsed_le observe duration s p) timely)

#print axioms feasible_iff_plan
#print axioms example_depth_two
#print axioms example_no_depth_one
#print axioms example_fixed_panel_requires_every_query
#print axioms example_full_panel_identifies
#print axioms timed_feasible_split
#print axioms branch_elapsed_le
#print axioms constant_query_can_be_skipped
#print axioms strict_margin_deadline
#print axioms correction_margin_at_earlier_tick
#print axioms certified_plan_preserves_margin

theorem permitted_plan_equal_on_indistinguishable {S Q V : Type}
    (observe : Q → S → Bool) (allowed : Q → Prop) (x y : S) (p : Plan Q V)
    (permitted : p.permitted allowed)
    (same : ∀ q, allowed q → observe q x = observe q y) :
    p.eval observe x = p.eval observe y := by
  induction p with
  | answer _ => rfl
  | ask q no yes noIH yesIH =>
    obtain ⟨ok, noOk, yesOk⟩ := permitted
    have agree := same q ok
    cases h : observe q y
    · simpa [Plan.eval, agree, h] using noIH noOk
    · simpa [Plan.eval, agree, h] using yesIH yesOk

theorem query_pair_obstructs_all_budgets {S Q : Type}
    (observe : Q → S → Bool) (allowed : Q → Prop) (duration : Q → Nat)
    (value : S → Int) (tolerance : Int) (states : S → Prop) (x y : S)
    (hasX : states x) (hasY : states y)
    (same : ∀ q, allowed q → observe q x = observe q y)
    (gap : tolerance < value y - value x) (budget : Nat) :
    ¬ TimedFeasible observe
      (fun s (v : Int) => -tolerance ≤ 2 * value s - v ∧ 2 * value s - v ≤ tolerance)
      duration allowed budget states := by
  rintro ⟨p, permitted, _, valid⟩
  have eq := permitted_plan_equal_on_indistinguishable observe allowed x y p permitted same
  have a := (valid x hasX).1
  have b := (valid y hasY).2
  omega

theorem query_fiber_midpoint (low high value tolerance : Int)
    (lower : low ≤ value) (upper : value ≤ high) (width : high - low ≤ tolerance) :
    -tolerance ≤ 2 * value - (low + high) ∧ 2 * value - (low + high) ≤ tolerance :=
  ⟨by omega, by omega⟩

def panelPlan {Q V : Type} : List Q → (List Bool → V) → Plan Q V
  | [], leaf => .answer (leaf [])
  | q :: tail, leaf => .ask q (panelPlan tail (fun bits => leaf (false :: bits)))
                              (panelPlan tail (fun bits => leaf (true :: bits)))

theorem panel_plan_replays {S Q V : Type} (observe : Q → S → Bool)
    (allowed : Q → Prop) (queries : List Q) (leaf : List Bool → V) (s : S)
    (permit : ∀ q ∈ queries, allowed q) :
    (panelPlan queries leaf).permitted allowed ∧
      (panelPlan queries leaf).eval observe s = leaf (queries.map (fun q => observe q s)) := by
  induction queries generalizing leaf with
  | nil => exact ⟨trivial, rfl⟩
  | cons q tail ih =>
    have tailPermit : ∀ j ∈ tail, allowed j := fun j hj => permit j (List.mem_cons_of_mem q hj)
    obtain ⟨noOk, noEval⟩ := ih (fun bits => leaf (false :: bits)) tailPermit
    obtain ⟨yesOk, yesEval⟩ := ih (fun bits => leaf (true :: bits)) tailPermit
    refine ⟨⟨permit q (by simp), noOk, yesOk⟩, ?_⟩
    cases h : observe q s
    · simpa [panelPlan, Plan.eval, h] using noEval
    · simpa [panelPlan, Plan.eval, h] using yesEval

theorem panel_fiber_bounds_give_plan {S Q : Type} (observe : Q → S → Bool)
    (allowed : Q → Prop) (queries : List Q) (duration : Q → Nat)
    (value : S → Int) (states : S → Prop) (tolerance : Int)
    (low high : List Bool → Int)
    (permit : ∀ q ∈ queries, allowed q)
    (bounds : ∀ s, states s → let bits := queries.map (fun q => observe q s)
      low bits ≤ value s ∧ value s ≤ high bits ∧ high bits - low bits ≤ tolerance) :
    TimedFeasible observe
      (fun s (v : Int) => -tolerance ≤ 2 * value s - v ∧ 2 * value s - v ≤ tolerance)
      duration allowed ((queries.map duration).sum) states := by
  let leaf := fun bits => low bits + high bits
  have time (qs : List Q) (f : List Bool → Int) :
      (panelPlan qs f).elapsed duration = (qs.map duration).sum := by
    induction qs generalizing f with
    | nil => rfl
    | cons q tail ih => simp [panelPlan, Plan.elapsed, ih]
  have permitted (qs : List Q) (f : List Bool → Int) (ok : ∀ q ∈ qs, allowed q) :
      (panelPlan qs f).permitted allowed := by
    induction qs generalizing f with
    | nil => trivial
    | cons q tail ih =>
      have tailOk : ∀ j ∈ tail, allowed j := fun j hj => ok j (List.mem_cons_of_mem q hj)
      exact ⟨ok q (by simp), ih _ tailOk, ih _ tailOk⟩
  refine ⟨panelPlan queries leaf, permitted queries leaf permit, by simp only [time, Nat.le_refl], ?_⟩
  intro s present
  obtain ⟨lo, hi, width⟩ := bounds s present
  rw [(panel_plan_replays observe allowed queries leaf s permit).2]
  exact query_fiber_midpoint _ _ _ _ lo hi width

#print axioms permitted_plan_equal_on_indistinguishable
#print axioms query_pair_obstructs_all_budgets
#print axioms query_fiber_midpoint
#print axioms panel_plan_replays
#print axioms panel_fiber_bounds_give_plan

end AdaptiveQueries
