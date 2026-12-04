/-!
# Adaptive query budget: exact depth of a budgeted query procedure, and depth 2 versus 3

Source: CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`:
* `papers/001_contextual_prediction_and_self_certification/lean4/QueryBudget.lean`
  (`possible_iff_bounded_plan`, `rejected_budget_excludes_plan`, `actual_world_retained`,
  `valid_reaches_checked_leaf`, `checked_leaf_error`, `fixture_two_queries_suffice`,
  `fixture_one_query_insufficient`, `fixture_every_fixed_pair_collides`,
  `fixture_fixed_three_identify`, `fixture_no_allowed_query_refuses`);
* `papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_finite_limits.py`
  (`test_adaptive_two_queries_versus_fixed_three`) and `code/finite_limits.py`
  (`optimal_queries`, `verify_query_tree`: read for the claim only).
This module is a Lean 4.33 core-only reconstruction, not a copy: beliefs are lists, not
`Finset`, and no decidable equality on worlds is needed.

Layer: operational specification (a budgeted query procedure and its exact depth), with a
decided fixture. It is not a structural obstruction for arbitrary query families, not a
performed witnessing, and not a statement about any agent, institution or system.

Content. A belief is a `List W`; a query `q : Q` answers a world by `observe q w : Bool`;
`branch` keeps the worlds of a belief that give a stated answer. A `Plan` is a binary
tree (`leaf`, or `ask q no yes`) with `depth`; `valid` says a plan only asks allowed
queries and every leaf belief satisfies the supplied predicate `done`. `possible n s` is
defined by recursion on the budget `n`: done now, or some allowed query splits `s` into
two branches both possible with `n - 1`.
* `possible_iff_bounded_plan`: for arbitrary `observe`, allowed list, `done`, budget and
  belief, `possible n s = true` iff some valid plan on `s` has depth at most `n`.
* `rejected_budget_excludes_plan`: if `possible n s = false`, no valid plan of depth at
  most `n` exists.
* `actual_world_retained`, `valid_reaches_leaf`, `leaf_sound`: following a valid plan on
  the answers of a world `w` in `s`, the leaf belief contains `w` and satisfies `done`.
* `leaf_identifies` (with helper `single_member_unique`): with `done` = "at most one world"
  (`atMostOne`), every world in that leaf equals `w`.
* Fixture (worlds 0..3, queries 0,1,2 with answer rows (0,0,1,1), (0,1,0,0), (0,0,0,1);
  this is the table of the Python test, and it is the same table as the Lean fixture
  `fixtureObserve` of the legacy file): `fixture_two_queries_suffice`,
  `fixture_one_query_insufficient`, `adaptive_minimum_two`, `fixture_every_fixed_pair_collides`,
  `fixture_fixed_three_identify`, `fixed_panel_minimum_three` and `panel_three_identifies` (with helper
  `panel_within_pair_fails`; a fixed panel is a list of queries asked in advance), `fixture_empty_allowed_refuses`,
  `fixture_restricted_allowed_refuses`.

Minima, with task, comparison class and cost measure.
* TASK: identify the world exactly (`done s` = `s.length <= 1`). COST MEASURE: worst-case
  number of queries asked (depth of the plan for the adaptive class, panel length for the
  fixed class). COMPARISON CLASS A: adaptive plans over the three declared queries
  `0,1,2` on the belief `[0,1,2,3]`; the minimum is 2 (`adaptive_minimum_two`).
  COMPARISON CLASS B: fixed panels: lists of declared queries asked without
  looking at answers; no list of length at most 2 identifies and `[0,1,2]` does, so the minimum is 3 (`fixed_panel_minimum_three`, and panel `[0,1,2]`
  identifies). Both statements are about this fixture only.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: worlds and queries are `Nat` in the fixture (worlds 0..3, queries 0..2),
  arbitrary types in the general theorems.
* `fixtureObserve` is a default-else definition: every query number at least 2 gives the
  row of query 2. The bounds `a < 3` on queries in the fixed-panel and pair theorems
  therefore only scope them to the declared queries; they are not needed logically.
* Boolean queries, deterministic and non-destructive (`observe q w` does not depend on
  earlier answers).
* `done` is a supplied predicate on beliefs (general part); `length <= 1` in the fixture.
* Beliefs as lists (no duplicate-freeness assumed or needed).

Restated. The legacy file works over `Finset W` with `DecidableEq W` and `DecidableEq A`
(Mathlib); here beliefs are lists and neither equality is used. The legacy
`fixture_no_allowed_query_refuses` is named "no allowed query"; it states the EMPTY allowed
list refuses at budget 4, and that is what `fixture_empty_allowed_refuses` states. The
legacy `checked_leaf_error` is real-valued (an estimate and an `epsilon`); it is not carried
(no reals in core): `leaf_sound` carries its content for an arbitrary supplied
leaf property. The legacy `informative_branch_card_lt` is not carried. The Python test
states the minima through `optimal_queries`; here the minima come from the decided
fixture, and the fixed-panel minimum is quantified over every list of at most two
declared queries (the legacy quantifies over ordered pairs).

Left out: tolerance and the Python optimizer (`optimal_queries`); the unavailable-query
refusal check; the real-valued error bound; any claim for other query tables, other
carriers or non-Boolean queries.

Negative fixtures. `fixture_one_query_insufficient`: depth 1 does not suffice, so the
budget in `fixture_two_queries_suffice` is needed. `fixture_every_fixed_pair_collides`:
fixed panels of two do not identify, so adaptivity is what lowers the cost.
`fixture_empty_allowed_refuses`: the allowed list is needed (even budget 4 is refused with
no allowed query). `fixture_restricted_allowed_refuses`: dropping query 0 from the allowed
list refuses at every budget k <= 4 (stated for all such k).
-/

namespace WitnessedDifference.AdaptiveQueryBudget

inductive Plan (Q : Type) where
  | leaf : Plan Q
  | ask : Q → Plan Q → Plan Q → Plan Q

def depth {Q : Type} : Plan Q → Nat
  | .leaf => 0
  | .ask _ no yes => 1 + max (depth no) (depth yes)

def branch {W Q : Type} (observe : Q → W → Bool) (s : List W) (q : Q) (ans : Bool) :
    List W :=
  s.filter (fun w => observe q w == ans)

def valid {W Q : Type} (observe : Q → W → Bool) (allowed : List Q)
    (done : List W → Bool) : Plan Q → List W → Prop
  | .leaf, s => done s = true
  | .ask q no yes, s => q ∈ allowed ∧
      valid observe allowed done no (branch observe s q false) ∧
      valid observe allowed done yes (branch observe s q true)

def possible {W Q : Type} (observe : Q → W → Bool) (allowed : List Q)
    (done : List W → Bool) : Nat → List W → Bool
  | 0, s => done s
  | n + 1, s => done s || allowed.any (fun q =>
      possible observe allowed done n (branch observe s q false) &&
      possible observe allowed done n (branch observe s q true))

theorem possible_iff_bounded_plan {W Q : Type} (observe : Q → W → Bool)
    (allowed : List Q) (done : List W → Bool) (n : Nat) (s : List W) :
    possible observe allowed done n s = true ↔
      ∃ p, valid observe allowed done p s ∧ depth p ≤ n := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h
      exact ⟨.leaf, h, Nat.le_refl _⟩
    · intro ⟨p, hp, hd⟩
      cases p with
      | leaf => exact hp
      | ask q no yes =>
        have : 1 + max (depth no) (depth yes) ≤ 0 := hd
        omega
  | succ n ih =>
    constructor
    · intro h
      unfold possible at h
      cases hd : done s with
      | true => exact ⟨.leaf, hd, Nat.zero_le _⟩
      | false =>
        rw [hd, Bool.false_or, List.any_eq_true] at h
        obtain ⟨q, hq, hboth⟩ := h
        rw [Bool.and_eq_true] at hboth
        obtain ⟨no, hno, dno⟩ := (ih _).mp hboth.1
        obtain ⟨yes, hyes, dyes⟩ := (ih _).mp hboth.2
        refine ⟨.ask q no yes, ⟨hq, hno, hyes⟩, ?_⟩
        show 1 + max (depth no) (depth yes) ≤ n + 1
        omega
    · intro ⟨p, hp, hd⟩
      cases p with
      | leaf =>
        unfold possible
        have : done s = true := hp
        rw [this]
        rfl
      | ask q no yes =>
        obtain ⟨hq, hn, hy⟩ := hp
        have hd' : 1 + max (depth no) (depth yes) ≤ n + 1 := hd
        have dn : depth no ≤ n := by omega
        have dy : depth yes ≤ n := by omega
        unfold possible
        rw [Bool.or_eq_true, List.any_eq_true]
        refine Or.inr ⟨q, hq, ?_⟩
        rw [Bool.and_eq_true]
        exact ⟨(ih _).mpr ⟨no, hn, dn⟩, (ih _).mpr ⟨yes, hy, dy⟩⟩

theorem rejected_budget_excludes_plan {W Q : Type} (observe : Q → W → Bool)
    (allowed : List Q) (done : List W → Bool) (n : Nat) (s : List W)
    (h : possible observe allowed done n s = false) :
    ¬ ∃ p, valid observe allowed done p s ∧ depth p ≤ n := by
  intro hex
  have := (possible_iff_bounded_plan observe allowed done n s).mpr hex
  rw [h] at this
  exact Bool.false_ne_true this

/-- The belief reached by following a plan on the answers of the world `w`. -/
def leafBelief {W Q : Type} (observe : Q → W → Bool) (w : W) : Plan Q → List W → List W
  | .leaf, s => s
  | .ask q no yes, s =>
      match observe q w with
      | true => leafBelief observe w yes (branch observe s q true)
      | false => leafBelief observe w no (branch observe s q false)

theorem actual_world_retained {W Q : Type} (observe : Q → W → Bool) (w : W)
    (p : Plan Q) (s : List W) (hw : w ∈ s) : w ∈ leafBelief observe w p s := by
  induction p generalizing s with
  | leaf => exact hw
  | ask q no yes hn hy =>
    unfold leafBelief
    cases hq : observe q w with
    | true =>
      apply hy
      unfold branch
      rw [List.mem_filter]
      exact ⟨hw, by rw [hq]; rfl⟩
    | false =>
      apply hn
      unfold branch
      rw [List.mem_filter]
      exact ⟨hw, by rw [hq]; rfl⟩

theorem valid_reaches_leaf {W Q : Type} (observe : Q → W → Bool) (allowed : List Q)
    (done : List W → Bool) (w : W) (p : Plan Q) (s : List W)
    (h : valid observe allowed done p s) :
    done (leafBelief observe w p s) = true := by
  induction p generalizing s with
  | leaf => exact h
  | ask q no yes hn hy =>
    unfold leafBelief
    cases hq : observe q w with
    | true => exact hy _ h.2.2
    | false => exact hn _ h.2.1

theorem leaf_sound {W Q : Type} (observe : Q → W → Bool) (allowed : List Q)
    (done : List W → Bool) (w : W) (p : Plan Q) (s : List W) (hw : w ∈ s)
    (h : valid observe allowed done p s) :
    w ∈ leafBelief observe w p s ∧ done (leafBelief observe w p s) = true :=
  ⟨actual_world_retained observe w p s hw, valid_reaches_leaf observe allowed done w p s h⟩

/-- The identification task: at most one world remains. -/
def atMostOne {W : Type} (s : List W) : Bool := decide (s.length ≤ 1)

theorem single_member_unique {W : Type} (l : List W) (w w' : W) (hw : w ∈ l)
    (hw' : w' ∈ l) (hlen : l.length ≤ 1) : w' = w := by
  match l, hw, hw', hlen with
  | [a], hw, hw', _ =>
    cases hw with
    | head => cases hw' with
      | head => rfl
      | tail _ h => cases h
    | tail _ h => cases h
  | a :: b :: t, _, _, hlen =>
    have h2 : t.length + 1 + 1 ≤ 1 := hlen
    exact absurd h2 (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_pos _)))

theorem leaf_identifies {W Q : Type} (observe : Q → W → Bool) (allowed : List Q)
    (w w' : W) (p : Plan Q) (s : List W) (hw : w ∈ s)
    (h : valid observe allowed atMostOne p s) (hw' : w' ∈ leafBelief observe w p s) :
    w' = w := by
  have hs := leaf_sound observe allowed atMostOne w p s hw h
  have hlen : (leafBelief observe w p s).length ≤ 1 :=
    of_decide_eq_true hs.2
  exact single_member_unique _ w w' hs.1 hw' hlen

/-! Fixture: worlds 0..3, queries 0,1,2. -/

def fixtureObserve (q w : Nat) : Bool :=
  if q = 0 then decide (2 ≤ w)
  else if q = 1 then decide (w = 1)
  else decide (w = 3)

def fixtureWorlds : List Nat := [0, 1, 2, 3]

theorem fixture_two_queries_suffice :
    possible fixtureObserve [0, 1, 2] atMostOne 2 fixtureWorlds = true := by decide

theorem fixture_one_query_insufficient :
    possible fixtureObserve [0, 1, 2] atMostOne 1 fixtureWorlds = false := by decide

theorem adaptive_minimum_two :
    (∃ p, valid fixtureObserve [0, 1, 2] atMostOne p fixtureWorlds ∧ depth p ≤ 2) ∧
    ¬ ∃ p, valid fixtureObserve [0, 1, 2] atMostOne p fixtureWorlds ∧ depth p ≤ 1 :=
  ⟨(possible_iff_bounded_plan fixtureObserve [0, 1, 2] atMostOne 2 fixtureWorlds).mp
      fixture_two_queries_suffice,
   rejected_budget_excludes_plan fixtureObserve [0, 1, 2] atMostOne 1 fixtureWorlds
      fixture_one_query_insufficient⟩

theorem fixture_every_fixed_pair_collides :
    ∀ a, a < 3 → ∀ b, b < 3 → ∃ x, x < 4 ∧ ∃ y, y < 4 ∧ x ≠ y ∧
      fixtureObserve a x = fixtureObserve a y ∧ fixtureObserve b x = fixtureObserve b y := by
  decide

theorem fixture_fixed_three_identify :
    ∀ x, x < 4 → ∀ y, y < 4 →
      (∀ a, a < 3 → fixtureObserve a x = fixtureObserve a y) → x = y := by
  decide

/-- A fixed panel identifies when equal answers on every panel query force equal worlds. -/
def panelIdentifies (panel : List Nat) : Prop :=
  ∀ x, x < 4 → ∀ y, y < 4 → (∀ a, a ∈ panel → fixtureObserve a x = fixtureObserve a y) →
    x = y

theorem panel_within_pair_fails (panel : List Nat) (a b : Nat) (ha : a < 3) (hb : b < 3)
    (hsub : ∀ c, c ∈ panel → c = a ∨ c = b) : ¬ panelIdentifies panel := by
  intro hid
  obtain ⟨x, hx, y, hy, hne, hxa, hxb⟩ := fixture_every_fixed_pair_collides a ha b hb
  apply hne
  apply hid x hx y hy
  intro c hc
  cases hsub c hc with
  | inl h => rw [h]; exact hxa
  | inr h => rw [h]; exact hxb

theorem panel_three_identifies : panelIdentifies [0, 1, 2] := by
  intro x hx y hy h
  apply fixture_fixed_three_identify x hx y hy
  intro a ha
  apply h
  have h3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;> subst h3 <;> decide

/-- No fixed panel of at most two declared queries identifies. -/
theorem fixed_panel_minimum_three (panel : List Nat) (hq : ∀ a, a ∈ panel → a < 3)
    (hlen : panel.length ≤ 2) : ¬ panelIdentifies panel := by
  match panel, hq, hlen with
  | [], _, _ =>
    exact panel_within_pair_fails [] 0 0 (by decide) (by decide)
      (fun c hc => absurd hc List.not_mem_nil)
  | [a], hq, _ =>
    exact panel_within_pair_fails [a] a a (hq a (List.mem_cons_self)) (hq a (List.mem_cons_self))
      (fun c hc => Or.inl (List.mem_singleton.mp hc))
  | [a, b], hq, _ =>
    exact panel_within_pair_fails [a, b] a b (hq a (List.mem_cons_self))
      (hq b (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun c hc => by
        cases List.mem_cons.mp hc with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_singleton.mp h))
  | _ :: _ :: c :: t, _, hlen =>
    have h3 : t.length + 1 + 1 + 1 ≤ 2 := hlen
    exact absurd h3 (Nat.not_le.mpr (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))))

theorem fixture_empty_allowed_refuses :
    possible fixtureObserve [] atMostOne 4 fixtureWorlds = false := by decide

theorem fixture_restricted_allowed_refuses :
    ∀ k, k ≤ 4 → possible fixtureObserve [1, 2] atMostOne k fixtureWorlds = false := by decide

end WitnessedDifference.AdaptiveQueryBudget
