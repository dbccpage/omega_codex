/-! Bounded feasibility under state-changing interventions with finite support. -/
-- Lean 4.33 port shim (omega_codex, 2026-11-17): 4.35 names for if_pos/if_neg/dif_pos.
private theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
private theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
private theorem dite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    (h : c) : dite c a b = a h := dif_pos h


namespace InterventionPlanning

abbrev Dynamics (S A : Type) := A → S → List (S × Bool)

def Permitted {S A : Type} (step : Dynamics S A) (belief : S → Prop) (a : A) : Prop :=
  ∀ s, belief s → ∃ result, result ∈ step a s

def Child {S A : Type} (step : Dynamics S A) (belief : S → Prop) (a : A)
    (answer : Bool) (next : S) : Prop :=
  ∃ s, belief s ∧ (next, answer) ∈ step a s

inductive Plan (A V : Type) where
  | answer (value : V)
  | act (action : A) (branch : Bool → Option (Plan A V))

def Valid {S A V : Type} (step : Dynamics S A) (cost : A → Nat) (fits : S → V → Prop) :
    Nat → Nat → (S → Prop) → Plan A V → Prop
  | _, _, belief, .answer value => ∀ s, belief s → fits s value
  | 0, _, _, .act _ _ => False
  | fuel + 1, budget, belief, .act action branch =>
    Permitted step belief action ∧ cost action ≤ budget ∧
    (∀ b, (¬ ∃ s, Child step belief action b s) → branch b = none) ∧
    ∀ b, (∃ s, Child step belief action b s) →
      ∃ p, branch b = some p ∧
        Valid step cost fits fuel (budget - cost action) (Child step belief action b) p

def Feasible {S A V : Type} (step : Dynamics S A) (cost : A → Nat) (fits : S → V → Prop) :
    Nat → Nat → (S → Prop) → Prop
  | 0, _, belief => ∃ v, ∀ s, belief s → fits s v
  | n + 1, budget, belief =>
    (∃ v, ∀ s, belief s → fits s v) ∨
    ∃ a, Permitted step belief a ∧ cost a ≤ budget ∧
      ∀ b, (∃ s, Child step belief a b s) →
        Feasible step cost fits n (budget - cost a) (Child step belief a b)

-- Assemble a two-way branch table from a plan for each reachable answer.
private theorem branch_table {P : Type} (reach : Bool → Prop) [DecidablePred reach]
    (good : Bool → P → Prop) (plans : ∀ b, reach b → ∃ p, good b p) :
    ∃ branch : Bool → Option P, (∀ b, ¬ reach b → branch b = none) ∧
      ∀ b, reach b → ∃ p, branch b = some p ∧ good b p := by
  have one (b : Bool) : ∃ o : Option P, (¬ reach b → o = none) ∧
      (reach b → ∃ p, o = some p ∧ good b p) := by
    by_cases h : reach b
    · obtain ⟨p, hp⟩ := plans b h
      exact ⟨some p, fun n => absurd h n, fun _ => ⟨p, rfl, hp⟩⟩
    · exact ⟨none, fun _ => rfl, fun r => absurd r h⟩
  obtain ⟨no, noAbsent, noPresent⟩ := one false
  obtain ⟨yes, yesAbsent, yesPresent⟩ := one true
  refine ⟨fun b => if b then yes else no, ?_, ?_⟩
  · intro b
    cases b
    · exact noAbsent
    · exact yesAbsent
  · intro b
    cases b
    · exact noPresent
    · exact yesPresent

theorem feasible_iff_plan {S A V : Type} (step : Dynamics S A) (cost : A → Nat)
    (fits : S → V → Prop) [∀ (belief : S → Prop) (a : A) (b : Bool), Decidable (∃ s, Child step belief a b s)]
    (fuel budget : Nat) (belief : S → Prop) :
    Feasible step cost fits fuel budget belief ↔
      ∃ p : Plan A V, Valid step cost fits fuel budget belief p := by
  induction fuel generalizing budget belief with
  | zero =>
    constructor
    · rintro ⟨v, ok⟩
      exact ⟨.answer v, ok⟩
    · rintro ⟨p, valid⟩
      cases p with
      | answer v => exact ⟨v, valid⟩
      | act a branch => exact False.elim valid
  | succ n ih =>
    constructor
    · rintro (⟨v, ok⟩ | ⟨a, permitted, affordable, continuation⟩)
      · exact ⟨.answer v, ok⟩
      · have plans (b : Bool) (reachable : ∃ s, Child step belief a b s) :
            ∃ p, Valid step cost fits n (budget - cost a) (Child step belief a b) p :=
          (ih _ _).mp (continuation b reachable)
        obtain ⟨branch, absent, present⟩ :=
          branch_table (fun b => ∃ s, Child step belief a b s) _ plans
        exact ⟨.act a branch, permitted, affordable, absent, present⟩
    · rintro ⟨p, valid⟩
      cases p with
      | answer v => exact Or.inl ⟨v, valid⟩
      | act a branch =>
        obtain ⟨allowed, affordable, _, continues⟩ := valid
        refine Or.inr ⟨a, allowed, affordable, ?_⟩
        intro b reachable
        obtain ⟨p, _, child⟩ := continues b reachable
        exact (ih _ _).mpr ⟨p, child⟩

/-- A recorded transition of a possible world reaches the updated belief. -/
theorem successor_in_child {S A : Type} (step : Dynamics S A) (belief : S → Prop)
    (a : A) (s next : S) (b : Bool) (present : belief s) (result : (next, b) ∈ step a s) :
    Child step belief a b next :=
  ⟨s, present, result⟩

/-- Encountering a forbidden transition anywhere in the current belief
    invalidates that action before its answer is known. -/
theorem forbidden_in_belief {S A : Type} (step : Dynamics S A) (belief : S → Prop)
    (a : A) (s : S) (present : belief s) (forbidden : step a s = []) :
    ¬ Permitted step belief a := by
  intro allowed
  obtain ⟨res, available⟩ := allowed s present
  rw [forbidden] at available
  exact List.not_mem_nil available

theorem max_child_cost_fits (cost no yes budget : Nat) :
    cost + max no yes ≤ budget ↔ cost ≤ budget ∧ no ≤ budget - cost ∧ yes ≤ budget - cost := by
  constructor
  · intro h
    have a := Nat.le_max_left no yes
    have b := Nat.le_max_right no yes
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨root, a, b⟩
    have both := Nat.max_le_of_le_of_le a b
    omega

#print axioms feasible_iff_plan
#print axioms successor_in_child
#print axioms forbidden_in_belief
#print axioms max_child_cost_fits

def RefusalClosed {S A V : Type} (step : Dynamics S A) (fits : S → V → Prop)
    (losing : (S → Prop) → Prop) : Prop :=
  ∀ belief, losing belief →
    (¬ ∃ v, ∀ s, belief s → fits s v) ∧
    ∀ a, Permitted step belief a →
      ∃ b, (∃ s, Child step belief a b s) ∧ losing (Child step belief a b)

theorem closed_refusal_all_budgets {S A V : Type} (step : Dynamics S A) (cost : A → Nat)
    (fits : S → V → Prop) (losing : (S → Prop) → Prop)
    (closed : RefusalClosed step fits losing) (fuel budget : Nat)
    (belief : S → Prop) (member : losing belief) :
    ¬ Feasible step cost fits fuel budget belief := by
  induction fuel generalizing belief budget with
  | zero => exact (closed belief member).1
  | succ n ih =>
    rintro (leaf | ⟨a, allowed, _, next⟩)
    · exact (closed belief member).1 leaf
    · obtain ⟨b, reachable, stays⟩ := (closed belief member).2 a allowed
      exact ih _ _ stays (next b reachable)

/-- A stable winning set contains every leaf and every permitted predecessor
    whose reachable children are all winning. Its complement is a refusal. -/
theorem stable_winning_complement_closed {S A V : Type} (step : Dynamics S A)
    (fits : S → V → Prop) (winning : (S → Prop) → Prop)
    (leaves : ∀ belief, (∃ v, ∀ s, belief s → fits s v) → winning belief)
    (predecessors : ∀ belief a, Permitted step belief a →
      (∀ b, (∃ s, Child step belief a b s) → winning (Child step belief a b)) →
      winning belief)
    [DecidablePred winning] [∀ (belief : S → Prop) (a : A) (b : Bool), Decidable (∃ s, Child step belief a b s)] :
    RefusalClosed step fits (fun belief => ¬ winning belief) := by
  intro belief loses
  refine ⟨fun leaf => loses (leaves belief leaf), ?_⟩
  intro a allowed
  by_cases no : (∃ s, Child step belief a false s) ∧ ¬ winning (Child step belief a false)
  · exact ⟨false, no⟩
  by_cases yes : (∃ s, Child step belief a true s) ∧ ¬ winning (Child step belief a true)
  · exact ⟨true, yes⟩
  apply absurd _ loses
  apply predecessors belief a allowed
  intro b reachable
  cases b
  · exact Decidable.byContradiction (fun notWinning => no ⟨reachable, notWinning⟩)
  · exact Decidable.byContradiction (fun notWinning => yes ⟨reachable, notWinning⟩)

/-- Along an admitted winning construction, each reachable child uses
    a strictly lower rank and fits the remaining cost budget. -/
theorem ranked_belief_feasible {S A V : Type} (step : Dynamics S A) (cost : A → Nat)
    (fits : S → V → Prop) (winning : (S → Prop) → Prop)
    (rank allowance : (S → Prop) → Nat)
    (rules : ∀ belief, winning belief →
      (∃ v, ∀ s, belief s → fits s v) ∨
      ∃ a, (∃ s, belief s) ∧ Permitted step belief a ∧ cost a ≤ allowance belief ∧
        ∀ b, (∃ s, Child step belief a b s) →
          winning (Child step belief a b) ∧
          rank (Child step belief a b) < rank belief ∧
          allowance (Child step belief a b) ≤ allowance belief - cost a)
    (fuel budget : Nat) (belief : S → Prop) (member : winning belief)
    (depth : rank belief ≤ fuel) (affordable : allowance belief ≤ budget) :
    Feasible step cost fits fuel budget belief := by
  induction fuel generalizing belief budget with
  | zero =>
    rcases rules belief member with leaf | ⟨a, ⟨s, present⟩, allowed, _, children⟩
    · exact leaf
    · obtain ⟨⟨next, b⟩, transition⟩ := allowed s present
      have h := (children b ⟨next, s, present, transition⟩).2.1
      exact absurd (Nat.lt_of_lt_of_le h depth) (Nat.not_lt_zero _)
  | succ n ih =>
    rcases rules belief member with leaf | ⟨a, _, allowed, root, children⟩
    · exact Or.inl leaf
    · refine Or.inr ⟨a, allowed, Nat.le_trans root affordable, ?_⟩
      intro b reachable
      obtain ⟨next, lowerRank, childCost⟩ := children b reachable
      exact ih _ _ next (by omega) (by omega)

#print axioms closed_refusal_all_budgets
#print axioms stable_winning_complement_closed
#print axioms ranked_belief_feasible

/-- Local lower-bound checks apply to every finite plan. Missing labels
    exclude feasibility rather than denoting zero cost. -/
theorem cost_label_bounds_feasible {S A V : Type} (step : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop) (label : (S → Prop) → Option Nat)
    (leaves : ∀ belief, (∃ v, ∀ s, belief s → fits s v) → label belief = some 0)
    (lower : ∀ belief a childBudget, Permitted step belief a →
      (∀ b, (∃ s, Child step belief a b s) →
        ∃ c, label (Child step belief a b) = some c ∧ c ≤ childBudget) →
      ∃ c, label belief = some c ∧ c ≤ cost a + childBudget)
    (fuel budget : Nat) (belief : S → Prop)
    (valid : Feasible step cost fits fuel budget belief) :
    ∃ c, label belief = some c ∧ c ≤ budget := by
  induction fuel generalizing belief budget with
  | zero => exact ⟨0, leaves belief valid, Nat.zero_le _⟩
  | succ n ih =>
    rcases valid with leaf | ⟨a, allowed, affordable, children⟩
    · exact ⟨0, leaves belief leaf, Nat.zero_le _⟩
    · obtain ⟨c, recorded, bound⟩ := lower belief a (budget - cost a) allowed
        (fun b reachable => ih _ _ (children b reachable))
      exact ⟨c, recorded, by omega⟩

/-- With a ranked attaining construction, a replayed lower label is exact. -/
theorem ranked_cost_label_exact {S A V : Type} (step : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop) (label : (S → Prop) → Option Nat)
    (rank : (S → Prop) → Nat)
    (leaves : ∀ belief, (∃ v, ∀ s, belief s → fits s v) → label belief = some 0)
    (lower : ∀ belief a childBudget, Permitted step belief a →
      (∀ b, (∃ s, Child step belief a b s) →
        ∃ c, label (Child step belief a b) = some c ∧ c ≤ childBudget) →
      ∃ c, label belief = some c ∧ c ≤ cost a + childBudget)
    (attaining : ∀ belief c, label belief = some c →
      (∃ v, ∀ s, belief s → fits s v) ∨
      ∃ a, (∃ s, belief s) ∧ Permitted step belief a ∧ cost a ≤ c ∧
        ∀ b, (∃ s, Child step belief a b s) →
          ∃ childCost, label (Child step belief a b) = some childCost ∧
            rank (Child step belief a b) < rank belief ∧ childCost ≤ c - cost a)
    (belief : S → Prop) (c : Nat) (recorded : label belief = some c) :
    Feasible step cost fits (rank belief) c belief ∧
      ∀ fuel budget, Feasible step cost fits fuel budget belief → c ≤ budget := by
  let winning := fun belief => ∃ c, label belief = some c
  let allowance := fun belief => (label belief).getD 0
  constructor
  · refine ranked_belief_feasible step cost fits winning rank allowance ?_
      (rank belief) c belief ⟨c, recorded⟩ (Nat.le_refl _) ?_
    · rintro current ⟨price, saved⟩
      rcases attaining current price saved with leaf | ⟨a, nonempty, allowed, affordable, children⟩
      · exact Or.inl leaf
      · refine Or.inr ⟨a, nonempty, allowed, by simpa [allowance, saved] using affordable, ?_⟩
        intro b reachable
        obtain ⟨childPrice, childSaved, smaller, room⟩ := children b reachable
        exact ⟨⟨childPrice, childSaved⟩, smaller, by simpa [allowance, saved, childSaved] using room⟩
    · simp [allowance, recorded]
  · intro fuel budget valid
    obtain ⟨other, equal, bound⟩ := cost_label_bounds_feasible step cost fits label leaves lower
      fuel budget belief valid
    rw [recorded] at equal
    cases equal
    exact bound

#print axioms cost_label_bounds_feasible
#print axioms ranked_cost_label_exact

def deterministicSupport {S A : Type} (step : A → S → Option (S × Bool)) : Dynamics S A :=
  fun a s => (step a s).toList

theorem deterministic_support_membership {S A : Type} (step : A → S → Option (S × Bool))
    (a : A) (s : S) (result : S × Bool) :
    result ∈ deterministicSupport step a s ↔ step a s = some result := by
  cases h : step a s <;> simp [deterministicSupport, h, eq_comm]

/-- Shrinking the initial belief and the supports preserves feasibility if
    a previously enabled action remains enabled at every retained state. -/
theorem feasible_under_support_restriction {S A V : Type} (small large : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop)
    (subset : ∀ a s result, result ∈ small a s → result ∈ large a s)
    (enabled : ∀ a s, (∃ result, result ∈ large a s) → ∃ result, result ∈ small a s)
    (fuel budget : Nat) (inner outer : S → Prop) (included : ∀ s, inner s → outer s)
    (valid : Feasible large cost fits fuel budget outer) :
    Feasible small cost fits fuel budget inner := by
  induction fuel generalizing budget inner outer with
  | zero =>
    obtain ⟨value, ok⟩ := valid
    exact ⟨value, fun s present => ok s (included s present)⟩
  | succ n ih =>
    rcases valid with ⟨value, ok⟩ | ⟨a, allowed, affordable, children⟩
    · exact Or.inl ⟨value, fun s present => ok s (included s present)⟩
    · refine Or.inr ⟨a, fun s present => enabled a s (allowed s (included s present)), affordable, ?_⟩
      intro b reachable
      have childIncluded (s : S) (present : Child small inner a b s) : Child large outer a b s := by
        obtain ⟨old, oldPresent, transition⟩ := present
        exact ⟨old, included old oldPresent, subset a old (s, b) transition⟩
      obtain ⟨s, present⟩ := reachable
      exact ih _ _ _ childIncluded (children b ⟨s, childIncluded s present⟩)

#print axioms deterministic_support_membership
#print axioms feasible_under_support_restriction

theorem closed_refusal_under_support_expansion {S A V : Type} (small large : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop) (losing : (S → Prop) → Prop)
    (closed : RefusalClosed small fits losing)
    (subset : ∀ a s result, result ∈ small a s → result ∈ large a s)
    (enabled : ∀ a s, (∃ result, result ∈ large a s) → ∃ result, result ∈ small a s)
    (fuel budget : Nat) (belief : S → Prop) (member : losing belief) :
    ¬ Feasible large cost fits fuel budget belief := by
  intro valid
  exact closed_refusal_all_budgets small cost fits losing closed fuel budget belief member
    (feasible_under_support_restriction small large cost fits subset enabled
      fuel budget belief belief (fun _ present => present) valid)

#print axioms closed_refusal_under_support_expansion

theorem abstract_child_covers_successor {S T A : Type}
    (concrete : Dynamics S A) (abstract : Dynamics T A) (project : S → T)
    (sims : ∀ a s next b, Permitted abstract (fun t => t = project s) a →
      (next, b) ∈ concrete a s → (project next, b) ∈ abstract a (project s))
    (inner : S → Prop) (outer : T → Prop) (covered : ∀ s, inner s → outer (project s))
    (a : A) (b : Bool) (allowed : Permitted abstract outer a)
    (next : S) (present : Child concrete inner a b next) :
    Child abstract outer a b (project next) := by
  obtain ⟨s, here, step⟩ := present
  have absHere := covered s here
  refine ⟨project s, absHere, sims a s next b ?_ step⟩
  rintro _ rfl
  exact allowed (project s) absHere

theorem abstraction_transfers_feasibility {S T A V : Type}
    (concrete : Dynamics S A) (abstract : Dynamics T A) (project : S → T)
    (concreteCost abstractCost : A → Nat) (concreteFits : S → V → Prop) (abstractFits : T → V → Prop)
    (enabled : ∀ a s, Permitted abstract (fun t => t = project s) a →
      ∃ result, result ∈ concrete a s)
    (sims : ∀ a s next b, Permitted abstract (fun t => t = project s) a →
      (next, b) ∈ concrete a s → (project next, b) ∈ abstract a (project s))
    (cost : ∀ a, concreteCost a ≤ abstractCost a)
    (fits : ∀ s v, abstractFits (project s) v → concreteFits s v)
    (fuel concreteBudget abstractBudget : Nat) (inner : S → Prop) (outer : T → Prop)
    (covered : ∀ s, inner s → outer (project s)) (budget : abstractBudget ≤ concreteBudget)
    (valid : Feasible abstract abstractCost abstractFits fuel abstractBudget outer) :
    Feasible concrete concreteCost concreteFits fuel concreteBudget inner := by
  induction fuel generalizing inner outer concreteBudget abstractBudget with
  | zero =>
    obtain ⟨v, good⟩ := valid
    exact ⟨v, fun s present => fits s v (good (project s) (covered s present))⟩
  | succ n ih =>
    rcases valid with ⟨v, good⟩ | ⟨a, allowed, affordable, children⟩
    · exact Or.inl ⟨v, fun s present => fits s v (good (project s) (covered s present))⟩
    · have rootCost := cost a
      refine Or.inr ⟨a, ?_, by omega, ?_⟩
      · intro s present
        apply enabled a s
        rintro _ rfl
        exact allowed (project s) (covered s present)
      · intro b ⟨s, present⟩
        have childCovered := abstract_child_covers_successor concrete abstract project
          sims inner outer covered a b allowed
        exact ih _ _ _ _ childCovered (by omega) (children b ⟨project s, childCovered s present⟩)

theorem abstraction_value_allowance
    (abstractValue concreteValue output abstractTol concreteTol change : Int)
    (dist : -(2 * change) ≤ 2 * concreteValue - 2 * abstractValue ∧
             2 * concreteValue - 2 * abstractValue ≤ 2 * change)
    (fits : -abstractTol ≤ 2 * abstractValue - output ∧ 2 * abstractValue - output ≤ abstractTol)
    (room : abstractTol + 2 * change ≤ concreteTol) :
    -concreteTol ≤ 2 * concreteValue - output ∧ 2 * concreteValue - output ≤ concreteTol :=
  ⟨by omega, by omega⟩

#print axioms abstract_child_covers_successor
#print axioms abstraction_transfers_feasibility
#print axioms abstraction_value_allowance

def BeliefImage {S T : Type} (project : S → T) (belief : S → Prop) (t : T) : Prop :=
  ∃ s, belief s ∧ project s = t

def ExactOutcomes {S T A : Type} (concrete : Dynamics S A) (abstract : Dynamics T A)
    (project : S → T) : Prop :=
  ∀ a s t b, (t, b) ∈ abstract a (project s) ↔
    ∃ next, (next, b) ∈ concrete a s ∧ project next = t

theorem exact_quotient_child {S T A : Type} (concrete : Dynamics S A)
    (abstract : Dynamics T A) (project : S → T) (exactOutcomes : ExactOutcomes concrete abstract project)
    (belief : S → Prop) (a : A) (b : Bool) :
    Child abstract (BeliefImage project belief) a b =
      BeliefImage project (Child concrete belief a b) := by
  funext t
  apply propext
  constructor
  · rintro ⟨_, ⟨s, present, rfl⟩, step⟩
    obtain ⟨next, outcome, image⟩ := (exactOutcomes a s t b).mp step
    exact ⟨next, ⟨s, present, outcome⟩, image⟩
  · rintro ⟨next, ⟨s, present, outcome⟩, image⟩
    exact ⟨project s, ⟨s, present, rfl⟩, (exactOutcomes a s t b).mpr ⟨next, outcome, image⟩⟩

theorem exact_quotient_permission {S T A : Type} (concrete : Dynamics S A)
    (abstract : Dynamics T A) (project : S → T) (exactOutcomes : ExactOutcomes concrete abstract project)
    (belief : S → Prop) (a : A) :
    Permitted abstract (BeliefImage project belief) a ↔ Permitted concrete belief a := by
  constructor
  · intro allowed s present
    obtain ⟨⟨next, b⟩, outcome⟩ := allowed (project s) ⟨s, present, rfl⟩
    obtain ⟨s', step, _⟩ := (exactOutcomes a s next b).mp outcome
    exact ⟨(s', b), step⟩
  · rintro allowed _ ⟨s, present, rfl⟩
    obtain ⟨⟨next, b⟩, outcome⟩ := allowed s present
    exact ⟨(project next, b), (exactOutcomes a s (project next) b).mpr ⟨next, outcome, rfl⟩⟩

theorem exact_quotient_feasibility {S T A V : Type} (concrete : Dynamics S A)
    (abstract : Dynamics T A) (project : S → T) (exactOutcomes : ExactOutcomes concrete abstract project)
    (cost : A → Nat) (concreteFits : S → V → Prop) (abstractFits : T → V → Prop)
    (fit : ∀ s v, abstractFits (project s) v ↔ concreteFits s v)
    (fuel budget : Nat) (belief : S → Prop) :
    Feasible abstract cost abstractFits fuel budget (BeliefImage project belief) ↔
      Feasible concrete cost concreteFits fuel budget belief := by
  have leaf (current : S → Prop) :
      (∃ v, ∀ t, BeliefImage project current t → abstractFits t v) ↔
        ∃ v, ∀ s, current s → concreteFits s v := by
    constructor
    · rintro ⟨v, good⟩
      exact ⟨v, fun s present => (fit s v).mp (good (project s) ⟨s, present, rfl⟩)⟩
    · rintro ⟨v, good⟩
      refine ⟨v, ?_⟩
      rintro t ⟨s, present, image⟩
      rw [← image]
      exact (fit s v).mpr (good s present)
  induction fuel generalizing budget belief with
  | zero => exact leaf belief
  | succ n ih =>
    have child (a : A) (b : Bool) :=
      exact_quotient_child concrete abstract project exactOutcomes belief a b
    have permission (a : A) :=
      exact_quotient_permission concrete abstract project exactOutcomes belief a
    constructor
    · rintro (stop | ⟨a, allowed, room, plans⟩)
      · exact Or.inl ((leaf belief).mp stop)
      · refine Or.inr ⟨a, (permission a).mp allowed, room, ?_⟩
        intro b ⟨s, present⟩
        have reaches : ∃ t, Child abstract (BeliefImage project belief) a b t := by
          rw [child a b]
          exact Exists.intro (project s)
            (show BeliefImage project (Child concrete belief a b) (project s) from ⟨s, present, rfl⟩)
        apply (ih _ _).mp
        rw [← child a b]
        exact plans b reaches
    · rintro (stop | ⟨a, allowed, room, plans⟩)
      · exact Or.inl ((leaf belief).mpr stop)
      · refine Or.inr ⟨a, (permission a).mpr allowed, room, ?_⟩
        intro b reachable
        rw [child a b] at reachable ⊢
        obtain ⟨_, s, present, _⟩ := reachable
        exact (ih _ _).mpr (plans b ⟨s, present⟩)

#print axioms exact_quotient_child
#print axioms exact_quotient_permission
#print axioms exact_quotient_feasibility

def ProjectedOutcome {S T A : Type} (step : Dynamics S A) (partition : S → T)
    (a : A) (s : S) (b : Bool) (t : T) : Prop :=
  ∃ next, (next, b) ∈ step a s ∧ partition next = t

def RefinedTogether {S T A : Type} (step : Dynamics S A) (partition : S → T) (s t : S) : Prop :=
  partition s = partition t ∧
    ∀ a b target, ProjectedOutcome step partition a s b target ↔
      ProjectedOutcome step partition a t b target

theorem exact_quotient_refines_split {S T U A : Type} (step : Dynamics S A)
    (quotient : Dynamics U A) (q : S → U) (partition : S → T)
    (exactOutcomes : ExactOutcomes step quotient q)
    (finer : ∀ s t, q s = q t → partition s = partition t)
    (s t : S) (same : q s = q t) :
    RefinedTogether step partition s t := by
  refine ⟨finer s t same, ?_⟩
  intro a b target
  have carry (x y : S) (eq : q x = q y)
      (outcome : ProjectedOutcome step partition a x b target) :
      ProjectedOutcome step partition a y b target := by
    obtain ⟨next, supported, block⟩ := outcome
    have mapped := (exactOutcomes a x (q next) b).mpr ⟨next, supported, rfl⟩
    rw [eq] at mapped
    obtain ⟨other, present, image⟩ := (exactOutcomes a y (q next) b).mp mapped
    exact ⟨other, present, (finer other next image).trans block⟩
  exact ⟨carry s t same, carry t s same.symm⟩

theorem stable_partition_realizes_quotient {S T A : Type} (step : Dynamics S A)
    (partition : S → T) (representative : T → S)
    (rep : ∀ s, partition (representative (partition s)) = partition s)
    (stable : ∀ s t, partition s = partition t → RefinedTogether step partition s t) :
    ExactOutcomes step
      (fun a block => (step a (representative block)).map (fun outcome => (partition outcome.1, outcome.2)))
      partition := by
  intro a s target b
  have same := (stable (representative (partition s)) s (rep s)).2 a b target
  apply Iff.trans _ same
  change (target, b) ∈ (step a (representative (partition s))).map
    (fun outcome => (partition outcome.1, outcome.2)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨next, answer⟩, present, mapped⟩
    cases mapped
    exact ⟨next, present, rfl⟩
  · rintro ⟨next, present, image⟩
    exact ⟨(next, b), present, by simp [image]⟩

/-- Each strict finite refinement consumes at least one remaining possible block. -/
theorem intervention_refinement_round_limit (initial final states rounds : Nat)
    (growth : initial + rounds ≤ final) (bounded : final ≤ states) :
    rounds ≤ states - initial := by omega

theorem exact_quotient_refines_every_round {S T U A V : Type} (step : Dynamics S A)
    (value : S → V) (quotient : Dynamics U A) (q : S → U)
    (exactOutcomes : ExactOutcomes step quotient q)
    (respectsValue : ∀ s t, q s = q t → value s = value t)
    (round : Nat → S → T)
    (initial : ∀ s t, value s = value t → round 0 s = round 0 t)
    (split : ∀ n s t, RefinedTogether step (round n) s t → round (n + 1) s = round (n + 1) t)
    (n : Nat) : ∀ s t, q s = q t → round n s = round n t := by
  induction n with
  | zero => exact fun s t same => initial s t (respectsValue s t same)
  | succ n ih =>
    exact fun s t same =>
      split n s t (exact_quotient_refines_split step quotient q (round n) exactOutcomes ih s t same)

#print axioms exact_quotient_refines_split
#print axioms stable_partition_realizes_quotient
#print axioms intervention_refinement_round_limit
#print axioms exact_quotient_refines_every_round

theorem value_difference_excludes_exact_merge {S T V : Type} (value : S → V) (q : S → T)
    (respectsValue : ∀ s t, q s = q t → value s = value t)
    (s t : S) (different : value s ≠ value t) : q s ≠ q t :=
  fun same => different (respectsValue s t same)

theorem outcome_difference_excludes_exact_merge {S T U A : Type} (step : Dynamics S A)
    (quotient : Dynamics U A) (q : S → U) (partition : S → T)
    (exactOutcomes : ExactOutcomes step quotient q)
    (finer : ∀ s t, q s = q t → partition s = partition t)
    (s t : S) (a : A) (b : Bool) (target : T)
    (present : ProjectedOutcome step partition a s b target)
    (missing : ¬ ProjectedOutcome step partition a t b target) : q s ≠ q t := by
  intro same
  exact missing ((exact_quotient_refines_split step quotient q partition exactOutcomes
    finer s t same).2 a b target |>.mp present)

theorem first_split_has_outcome {S T A : Type} (step : Dynamics S A)
    (before after : S → T)
    (split : ∀ s t, RefinedTogether step before s t → after s = after t)
    (s t : S) (same : before s = before t) (different : after s ≠ after t)
    [∀ a x b target, Decidable (ProjectedOutcome step before a x b target)]
    [Decidable (∃ a b target,
      (ProjectedOutcome step before a s b target ∧ ¬ ProjectedOutcome step before a t b target) ∨
      (ProjectedOutcome step before a t b target ∧ ¬ ProjectedOutcome step before a s b target))] :
    ∃ a b target,
      (ProjectedOutcome step before a s b target ∧ ¬ ProjectedOutcome step before a t b target) ∨
      (ProjectedOutcome step before a t b target ∧ ¬ ProjectedOutcome step before a s b target) := by
  apply Decidable.byContradiction
  intro noWitness
  apply different
  apply split
  refine ⟨same, ?_⟩
  intro a b target
  constructor
  · intro present
    exact Decidable.byContradiction (fun missing => noWitness ⟨a, b, target, Or.inl ⟨present, missing⟩⟩)
  · intro present
    exact Decidable.byContradiction (fun missing => noWitness ⟨a, b, target, Or.inr ⟨present, missing⟩⟩)

theorem round_outcome_excludes_exact_merge {S T U A V : Type} (step : Dynamics S A)
    (value : S → V) (quotient : Dynamics U A) (q : S → U)
    (exactOutcomes : ExactOutcomes step quotient q)
    (respectsValue : ∀ s t, q s = q t → value s = value t)
    (round : Nat → S → T)
    (initial : ∀ s t, value s = value t → round 0 s = round 0 t)
    (split : ∀ n s t, RefinedTogether step (round n) s t → round (n + 1) s = round (n + 1) t)
    (n : Nat) (s t : S) (a : A) (b : Bool) (target : T)
    (present : ProjectedOutcome step (round n) a s b target)
    (missing : ¬ ProjectedOutcome step (round n) a t b target) : q s ≠ q t :=
  outcome_difference_excludes_exact_merge step quotient q (round n) exactOutcomes
    (exact_quotient_refines_every_round step value quotient q exactOutcomes respectsValue
      round initial split n) s t a b target present missing

#print axioms value_difference_excludes_exact_merge
#print axioms outcome_difference_excludes_exact_merge
#print axioms first_split_has_outcome
#print axioms round_outcome_excludes_exact_merge

def InWindow (initial growth margin horizon tick : Nat) : Prop :=
  tick ≤ horizon ∧ initial + growth * tick < margin

theorem intervention_window_iff_deadline (initial growth margin horizon tick : Nat)
    (room : initial < margin) :
    InWindow initial growth margin horizon tick ↔
      tick ≤ (if growth = 0 then horizon else min horizon ((margin - initial - 1) / growth)) := by
  by_cases zero : growth = 0
  · simp [InWindow, zero, room]
  · have positive : 0 < growth := Nat.pos_of_ne_zero zero
    simp only [InWindow, ite_eq_right zero, Nat.le_min, Nat.le_div_iff_mul_le positive]
    rw [Nat.mul_comm tick growth]
    exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩

inductive PrefixCost {S A V : Type} (step : Dynamics S A) (cost : A → Nat) :
    (S → Prop) → Plan A V → Nat → Prop where
  | start {belief plan} : PrefixCost step cost belief plan 0
  | next {belief a branch b p spent}
      (reachable : ∃ s, Child step belief a b s)
      (takes : branch b = some p)
      (rest : PrefixCost step cost (Child step belief a b) p spent) :
      PrefixCost step cost belief (.act a branch) (cost a + spent)

theorem intervention_prefix_cost_le_budget {S A V : Type} (step : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop)
    (fuel budget : Nat) (belief : S → Prop) (plan : Plan A V) (tick : Nat)
    (valid : Valid step cost fits fuel budget belief plan)
    (path : PrefixCost step cost belief plan tick) : tick ≤ budget := by
  induction path generalizing fuel budget with
  | start => exact Nat.zero_le _
  | next reachable takes rest ih =>
    cases fuel with
    | zero => exact False.elim valid
    | succ n =>
      obtain ⟨_, affordable, _, childPlan⟩ := valid
      obtain ⟨p, hp, childValid⟩ := childPlan _ reachable
      rw [takes] at hp
      cases hp
      have h := ih _ _ childValid
      omega

theorem intervention_prefix_preserves_margin {S A V : Type} (step : Dynamics S A)
    (cost : A → Nat) (fits : S → V → Prop)
    (fuel deadline : Nat) (belief : S → Prop) (plan : Plan A V) (tick : Nat)
    (valid : Valid step cost fits fuel deadline belief plan)
    (path : PrefixCost step cost belief plan tick)
    (initial growth margin horizon : Nat)
    (safe : InWindow initial growth margin horizon deadline) :
    InWindow initial growth margin horizon tick := by
  have early := intervention_prefix_cost_le_budget step cost fits fuel deadline belief plan tick valid path
  exact ⟨Nat.le_trans early safe.1,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left growth early) initial) safe.2⟩

#print axioms intervention_window_iff_deadline
#print axioms intervention_prefix_cost_le_budget
#print axioms intervention_prefix_preserves_margin

def UpdatedError (error growth duration : Nat) (reset : Option Nat) : Nat :=
  reset.getD (error + growth * duration)

theorem action_enclosure_safe_before_reset (error growth duration tick margin : Nat)
    (within : tick ≤ duration) (safe : error + growth * duration < margin) :
    error + growth * tick < margin :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left growth within) error) safe

theorem updated_error_monotone (low high growth duration : Nat) (reset : Option Nat)
    (h : low ≤ high) :
    UpdatedError low growth duration reset ≤ UpdatedError high growth duration reset := by
  cases reset with
  | none => exact Nat.add_le_add_right h _
  | some value => exact Nat.le_refl value

/-- A timing judgment for a tree whose error allowance is updated at completion. -/
def Enclosed {S A V : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (fits : S → V → Prop) (margin : Nat) :
    Nat → Nat → Nat → (S → Prop) → Plan A V → Prop
  | fuel, time, err, belief, plan => err < margin ∧ match fuel, plan with
    | _, .answer v => ∀ s, belief s → fits s v
    | 0, .act _ _ => False
    | n + 1, .act a branch =>
      Permitted step belief a ∧ duration a ≤ time ∧ err + growth a * duration a < margin ∧
      (∀ b, (¬ ∃ s, Child step belief a b s) → branch b = none) ∧
      ∀ b, (∃ s, Child step belief a b s) →
        ∃ p, branch b = some p ∧
          Enclosed step duration growth reset fits margin n (time - duration a)
            (UpdatedError err (growth a) (duration a) (reset a b)) (Child step belief a b) p

theorem enclosed_plan_monotone {S A V : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (fits : S → V → Prop) (margin fuel : Nat)
    (low high short long : Nat) (belief : S → Prop) (plan : Plan A V)
    (error : low ≤ high) (time : short ≤ long)
    (valid : Enclosed step duration growth reset fits margin fuel short high belief plan) :
    Enclosed step duration growth reset fits margin fuel long low belief plan := by
  induction fuel generalizing low high short long belief plan with
  | zero =>
    cases plan with
    | answer v => exact ⟨Nat.lt_of_le_of_lt error valid.1, valid.2⟩
    | act a branch => exact False.elim valid.2
  | succ n ih =>
    cases plan with
    | answer v => exact ⟨Nat.lt_of_le_of_lt error valid.1, valid.2⟩
    | act a branch =>
      obtain ⟨safe, permitted, room, peak, blank, children⟩ := valid
      refine ⟨Nat.lt_of_le_of_lt error safe, permitted, Nat.le_trans room time,
        Nat.lt_of_le_of_lt (Nat.add_le_add_right error _) peak, blank, ?_⟩
      intro b reachable
      obtain ⟨p, saved, validChild⟩ := children b reachable
      exact ⟨p, saved, ih _ _ _ _ _ _
        (updated_error_monotone low high (growth a) (duration a) (reset a b) error)
        (by omega) validChild⟩

#print axioms action_enclosure_safe_before_reset
#print axioms updated_error_monotone
#print axioms enclosed_plan_monotone

def EnclosureFeasible {S A V : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (fits : S → V → Prop) (margin : Nat) :
    Nat → Nat → Nat → (S → Prop) → Prop
  | 0, _, err, belief => err < margin ∧ ∃ v, ∀ s, belief s → fits s v
  | n + 1, time, err, belief => err < margin ∧
    ((∃ v, ∀ s, belief s → fits s v) ∨
      ∃ a, Permitted step belief a ∧ duration a ≤ time ∧ err + growth a * duration a < margin ∧
        ∀ b, (∃ s, Child step belief a b s) →
          EnclosureFeasible step duration growth reset fits margin n (time - duration a)
            (UpdatedError err (growth a) (duration a) (reset a b)) (Child step belief a b))

theorem enclosure_feasible_iff_plan {S A V : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (fits : S → V → Prop) [∀ (belief : S → Prop) (a : A) (b : Bool), Decidable (∃ s, Child step belief a b s)]
    (margin fuel time err : Nat) (belief : S → Prop) :
    EnclosureFeasible step duration growth reset fits margin fuel time err belief ↔
      ∃ p : Plan A V, Enclosed step duration growth reset fits margin fuel time err belief p := by
  induction fuel generalizing time err belief with
  | zero =>
    constructor
    · rintro ⟨safe, v, good⟩
      exact ⟨.answer v, safe, good⟩
    · rintro ⟨p, valid⟩
      cases p with
      | answer v => exact ⟨valid.1, v, valid.2⟩
      | act a branch => exact False.elim valid.2
  | succ n ih =>
    constructor
    · rintro ⟨safe, ⟨v, good⟩ | ⟨a, enabled, room, peak, children⟩⟩
      · exact ⟨.answer v, safe, good⟩
      · have plans (b : Bool) (reaches : ∃ s, Child step belief a b s) :=
          (ih _ _ _).mp (children b reaches)
        obtain ⟨branch, absent, present⟩ :=
          branch_table (fun b => ∃ s, Child step belief a b s) _ plans
        exact ⟨.act a branch, safe, enabled, room, peak, absent, present⟩
    · rintro ⟨p, valid⟩
      cases p with
      | answer v => exact ⟨valid.1, Or.inl ⟨v, valid.2⟩⟩
      | act a branch =>
        obtain ⟨enabled, room, peak, _, children⟩ := valid.2
        refine ⟨valid.1, Or.inr ⟨a, enabled, room, peak, ?_⟩⟩
        intro b reachable
        obtain ⟨p, _, childValid⟩ := children b reachable
        exact (ih _ _ _).mpr ⟨p, childValid⟩

#print axioms enclosure_feasible_iff_plan

def TrimErrorLimit (live : Bool) (increment child cap : Nat) (reset : Option Nat) : Nat :=
  if live then
    match reset with
    | none => min cap (child - increment)
    | some value => if value < child then cap else 0
  else cap

theorem lt_trim_error_limit (live : Bool) (increment child cap err : Nat) (reset : Option Nat) :
    err < TrimErrorLimit live increment child cap reset ↔
      err < cap ∧ (live = true → reset.getD (err + increment) < child) := by
  cases live with
  | false => simp [TrimErrorLimit]
  | true =>
    cases reset with
    | none =>
      simp only [TrimErrorLimit, ite_true, Nat.lt_min, Option.getD_none, forall_const]
      exact ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    | some value =>
      by_cases h : value < child <;> simp [TrimErrorLimit, h]

def ActionErrorLimit {A : Type} (live : A → Bool → Bool) (allowed : A → Bool)
    (duration growth : A → Nat) (reset : A → Bool → Option Nat)
    (time margin : Nat) (childLimit : A → Bool → Nat) (a : A) : Nat :=
  if allowed a && decide (duration a ≤ time) then
    let increment := growth a * duration a
    let afterNo := TrimErrorLimit (live a false) increment (childLimit a false)
      (margin - increment) (reset a false)
    TrimErrorLimit (live a true) increment (childLimit a true) afterNo (reset a true)
  else 0

theorem lt_action_error_limit {A : Type} (live : A → Bool → Bool) (allowed : A → Bool)
    (duration growth : A → Nat) (reset : A → Bool → Option Nat)
    (time margin : Nat) (childLimit : A → Bool → Nat) (a : A) (err : Nat) :
    err < ActionErrorLimit live allowed duration growth reset time margin childLimit a ↔
      allowed a = true ∧ duration a ≤ time ∧ err + growth a * duration a < margin ∧
        ∀ b, live a b = true →
          UpdatedError err (growth a) (duration a) (reset a b) < childLimit a b := by
  by_cases h : allowed a = true <;> by_cases room : duration a ≤ time
  · simp only [ActionErrorLimit, h, room, decide_true, Bool.and_self, ite_true, true_and,
      lt_trim_error_limit]
    constructor
    · rintro ⟨⟨peak, no⟩, yes⟩
      refine ⟨by omega, ?_⟩
      intro b
      cases b
      · exact no
      · exact yes
    · rintro ⟨peak, children⟩
      exact ⟨⟨by omega, children false⟩, children true⟩
  · simp [ActionErrorLimit, h, room]
  · simp [ActionErrorLimit, h]
  · simp [ActionErrorLimit, h]

def MaxErrorLimit {A : Type} (offer : A → Nat) : List A → Nat
  | [] => 0
  | a :: rest => max (offer a) (MaxErrorLimit offer rest)

theorem lt_max_error_limit {A : Type} (offer : A → Nat) (actions : List A) (err : Nat) :
    err < MaxErrorLimit offer actions ↔ ∃ a ∈ actions, err < offer a := by
  induction actions with
  | nil => simp [MaxErrorLimit]
  | cons a rest ih =>
    have split : err < max (offer a) (MaxErrorLimit offer rest) ↔
        err < offer a ∨ err < MaxErrorLimit offer rest := by
      constructor
      · intro h
        rcases Nat.lt_or_ge err (offer a) with l | g
        · exact Or.inl l
        · exact Or.inr (by omega)
      · rintro (l | l)
        · exact Nat.lt_of_lt_of_le l (Nat.le_max_left _ _)
        · exact Nat.lt_of_lt_of_le l (Nat.le_max_right _ _)
    rw [MaxErrorLimit, split, ih]
    constructor
    · rintro (atHead | ⟨b, inRest, good⟩)
      · exact ⟨a, List.mem_cons_self, atHead⟩
      · exact ⟨b, List.mem_cons_of_mem a inRest, good⟩
    · rintro ⟨b, member, good⟩
      rcases List.mem_cons.mp member with rfl | inRest
      · exact Or.inl good
      · exact Or.inr ⟨b, inRest, good⟩

def ErrorLimit {S A : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (margin : Nat) (actions : List A)
    (leaf : (S → Prop) → Bool) (allowed : (S → Prop) → A → Bool)
    (live : (S → Prop) → A → Bool → Bool) : Nat → Nat → (S → Prop) → Nat
  | 0, _, belief => if leaf belief then margin else 0
  | n + 1, time, belief =>
    if leaf belief then margin
    else MaxErrorLimit
      (ActionErrorLimit (live belief) (allowed belief) duration growth reset time margin
        (fun a b => ErrorLimit step duration growth reset margin actions leaf allowed live n
          (time - duration a) (Child step belief a b))) actions

theorem lt_error_limit_iff_feasible {S A V : Type} (step : Dynamics S A) (duration growth : A → Nat)
    (reset : A → Bool → Option Nat) (fits : S → V → Prop) (margin : Nat) (actions : List A)
    (leaf : (S → Prop) → Bool) (allowed : (S → Prop) → A → Bool)
    (live : (S → Prop) → A → Bool → Bool)
    (complete : ∀ a, a ∈ actions)
    (leafSpec : ∀ belief, leaf belief = true ↔ ∃ v, ∀ s, belief s → fits s v)
    (allowedSpec : ∀ belief a, allowed belief a = true ↔ Permitted step belief a)
    (liveSpec : ∀ belief a b, live belief a b = true ↔ ∃ s, Child step belief a b s)
    (fuel time err : Nat) (belief : S → Prop) :
    err < ErrorLimit step duration growth reset margin actions leaf allowed live fuel time belief ↔
      EnclosureFeasible step duration growth reset fits margin fuel time err belief := by
  induction fuel generalizing time err belief with
  | zero =>
    by_cases h : leaf belief = true
    · simp [ErrorLimit, EnclosureFeasible, h, (leafSpec belief).mp h]
    · have absent := mt (leafSpec belief).mpr h
      simp [ErrorLimit, EnclosureFeasible, h, absent]
  | succ n ih =>
    by_cases h : leaf belief = true
    · simp [ErrorLimit, EnclosureFeasible, h, (leafSpec belief).mp h]
    · have absent := mt (leafSpec belief).mpr h
      simp only [ErrorLimit, ite_eq_right h, lt_max_error_limit, lt_action_error_limit,
        allowedSpec, liveSpec, ih, EnclosureFeasible, absent, false_or]
      constructor
      · rintro ⟨a, _, enabled, room, peak, children⟩
        exact ⟨by omega, a, enabled, room, peak, children⟩
      · rintro ⟨_, a, enabled, room, peak, children⟩
        exact ⟨a, complete a, enabled, room, peak, children⟩

theorem maximum_integral_error (err limit : Nat) (positive : 0 < limit) :
    err < limit ↔ err ≤ limit - 1 :=
  ⟨fun h => by omega, fun h => by omega⟩

#print axioms lt_trim_error_limit
#print axioms lt_action_error_limit
#print axioms lt_max_error_limit
#print axioms lt_error_limit_iff_feasible
#print axioms maximum_integral_error

theorem enclosure_feasible_mono_time {S A V : Type} (step : Dynamics S A)
    (duration growth : A → Nat) (reset : A → Bool → Option Nat) (fits : S → V → Prop)
    (margin fuel err : Nat) (belief : S → Prop) {short long : Nat}
    (time : short ≤ long)
    (feasible : EnclosureFeasible step duration growth reset fits margin fuel short err belief) :
    EnclosureFeasible step duration growth reset fits margin fuel long err belief := by
  induction fuel generalizing short long err belief with
  | zero => exact feasible
  | succ n ih =>
    rcases feasible with ⟨safe, leaf | ⟨a, enabled, room, peak, children⟩⟩
    · exact ⟨safe, Or.inl leaf⟩
    · refine ⟨safe, Or.inr ⟨a, enabled, Nat.le_trans room time, peak, ?_⟩⟩
      intro b reachable
      exact ih (time := Nat.sub_le_sub_right time _) (feasible := children b reachable)

def FirstDeadline (feasible : Nat → Prop) (deadline : Nat) : Prop :=
  feasible deadline ∧ ∀ earlier < deadline, ¬ feasible earlier

theorem first_deadline_iff_adjacent (feasible : Nat → Prop)
    (mono : ∀ {short long}, short ≤ long → feasible short → feasible long) (deadline : Nat) :
    FirstDeadline feasible deadline ↔
      feasible deadline ∧ (0 < deadline → ¬ feasible (deadline - 1)) := by
  constructor
  · rintro ⟨found, before⟩
    exact ⟨found, fun positive => before _ (by omega)⟩
  · rintro ⟨found, adjacent⟩
    refine ⟨found, ?_⟩
    intro earlier early h
    exact adjacent (by omega) (mono (by omega) h)

theorem deadline_ceiling_refuses (feasible : Nat → Prop)
    (mono : ∀ {short long}, short ≤ long → feasible short → feasible long)
    (ceiling : Nat) (refused : ¬ feasible ceiling) :
    ∀ time ≤ ceiling, ¬ feasible time := by
  intro time within found
  exact refused (mono within found)

def BisectDeadline (accept : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi - lo) / 2
    if accept mid then BisectDeadline accept lo mid
    else BisectDeadline accept (mid + 1) hi
  else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem bisect_deadline_correct (accept : Nat → Bool)
    (mono : ∀ {short long}, short ≤ long → accept short = true → accept long = true)
    (lo hi : Nat) (within : lo ≤ hi) (found : accept hi = true)
    (before : ∀ earlier < lo, accept earlier ≠ true) :
    BisectDeadline accept lo hi ≤ hi ∧
      FirstDeadline (fun time => accept time = true) (BisectDeadline accept lo hi) := by
  rw [BisectDeadline]
  by_cases range : lo < hi
  · rw [ite_eq_left range]
    let mid := lo + (hi - lo) / 2
    change _ ≤ hi ∧ FirstDeadline (fun time => accept time = true)
      (if accept mid then BisectDeadline accept lo mid else BisectDeadline accept (mid + 1) hi)
    by_cases haveMid : accept mid = true
    · rw [ite_eq_left haveMid]
      obtain ⟨bound, first⟩ := bisect_deadline_correct accept mono lo mid
        (by dsimp [mid]; omega) haveMid before
      exact ⟨Nat.le_trans bound (by dsimp [mid]; omega), first⟩
    · rw [ite_eq_right haveMid]
      apply bisect_deadline_correct accept mono (mid + 1) hi (by dsimp [mid]; omega) found
      intro earlier early h
      exact haveMid (mono (by omega) h)
  · rw [ite_eq_right range]
    have same : lo = hi := by omega
    exact ⟨within, same ▸ found, before⟩
termination_by hi - lo
decreasing_by all_goals dsimp [mid] at * <;> omega

theorem earliest_enclosed_plan {S A V : Type} (step : Dynamics S A)
    (duration growth : A → Nat) (reset : A → Bool → Option Nat) (fits : S → V → Prop)
    [∀ (belief : S → Prop) (a : A) (b : Bool), Decidable (∃ s, Child step belief a b s)]
    (margin fuel err ceiling : Nat) (belief : S → Prop) (accept : Nat → Bool)
    (spec : ∀ t, accept t = true ↔
      EnclosureFeasible step duration growth reset fits margin fuel t err belief)
    (found : accept ceiling = true) :
    let deadline := BisectDeadline accept 0 ceiling
    deadline ≤ ceiling ∧
      FirstDeadline (fun t => ∃ p : Plan A V,
        Enclosed step duration growth reset fits margin fuel t err belief p) deadline := by
  have mono {short long} (within : short ≤ long) (good : accept short = true) :=
    (spec long).mpr (enclosure_feasible_mono_time step duration growth reset fits
      margin fuel err belief within ((spec short).mp good))
  have planSpec t := (spec t).trans
    (enclosure_feasible_iff_plan step duration growth reset fits margin fuel t err belief)
  obtain ⟨under, feasible, before⟩ := bisect_deadline_correct accept mono 0 ceiling
    (Nat.zero_le _) found (by intro earlier impossible; omega)
  exact ⟨under, (planSpec _).mp feasible, fun t early => mt (planSpec t).mpr (before t early)⟩

#print axioms enclosure_feasible_mono_time
#print axioms first_deadline_iff_adjacent
#print axioms deadline_ceiling_refuses
#print axioms bisect_deadline_correct
#print axioms earliest_enclosed_plan

end InterventionPlanning
