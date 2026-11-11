import WitnessedDifference.BehavioralQuotient
import WitnessedDifference.FiniteDistinction
import WitnessedDifference.GuardedHistoryCoherence

/-!
# Sink-totalised partial dynamics, state-relative swaps, trace components, bounded counter

Sources (read-only). TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
`code/rust/src/category_theory/finite_continuation.rs` (sink totalisation `PartialDynamics::new`,
`quotient_operations`, `distinguish`, `verify_distinction`),
`code/rust/src/category_theory/finite_independence.rs` (`SwapOutcome`, `certify_swap`,
`verify_swap`), `code/rust/src/category_theory/finite_trace.rs` (`ReplayMode`,
`trace_component`, `verify_trace`), `code/rust/src/category_theory/bounded_counter.rs`
(`CounterReport::advance`, `observe`, `separating_removals` and its tests),
`code/rust/src/category_theory/finite_simulation.rs` (`check_simulation`),
`code/rust/quality/category_homology/proofs/FiniteIndependence.lean` (`FutureEq`,
`final_orders_enable_singles`, `classify`) and
`code/rust/quality/category_homology/proofs/FiniteSimulation.lean` (`exact_macro_words`,
`extension_does_not_drop`). PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`: the
twin copies under `code/rust/core_category_theory/src/` (`finite_continuation.rs`,
`finite_independence.rs`, `finite_trace.rs`, `bounded_counter.rs`, `finite_simulation.rs`),
the same logic with an older path-storing search in `distinguish`. This module is a Lean 4.33
core-only reconstruction from the statements, not a copy; the Rust side states no theorem,
only checked procedures, and the TFQM Lean files use Mathlib.

Layer: formal distinction (partial equivalence as totalised behavioural equality, the
swap and trace relations) and operational specification (the clipped counter report and
its native model). It is not a performed witnessing, not a BFS or search procedure, and
carries no causal, spacelike or physical reading of independence.

Content.
(i) Totalisation. A partial machine `step : S → A → Option S` with reports `report : S → L`
is totalised on `Option S` (`tstep`, `tobs`): `none` is the added sink, every letter keeps
it, its report is `none`, a real state reports `some (report s)`. `trun_some` states that the
totalised run from `some s` is the partial run `prun` (that is
`GuardedHistoryCoherence.run`). `partial_equiv_iff_behavioral` and
`partial_equiv_iff_class_eq` state that partial equivalence (`PartialEquiv`: every word is
unavailable from both states or available from both with equal end report) is behavioural
equality of `BehavioralQuotient` on the totalised machine, so its quotient results carry
over unchanged.
(ii) `sink_alone`: no real state is behaviourally equal to the sink; `class_eq_sink_iff`:
a class is the sink class exactly when its readout is `none`; `sink_class_absorbing`.
(iii) Live classes (`LiveClass`, the classes other than the sink class) carry a partial
operation `liveStep` and a report `liveReport`; `liveStep_liveOf` states that the
operation is `none` exactly when the step is unavailable and otherwise lands in the class
of the target; `partial_equiv_step` states that partial-equivalent states agree in
availability for each letter and step to partial-equivalent targets.
(iv) `shortest_distinguishing_word`: for a Nat-coded machine (states, letters and reports
`Nat`, coded by `code`, `codeUpdate`, `codeObserve`), if some word over a declared alphabet
separates the partial answers of two states, a separating word over the alphabet exists
that is no longer and below whose length every word over the alphabet agrees. The witness
comes from `Wd2.shortest_separating_word` of `FiniteDistinction` on the coded totalised
machine; no new search is defined. `availability_distinguishes` and `avail_fixture`: an
availability difference is a distinction.
Swap. `Independent step report s a b`: both orders `[a, b]`, `[b, a]` are available at `s`
and their end states are partial-equivalent (`independent_iff_class`: equal classes).
`SwapOutcome` and `ValidOutcome` give the three certificate outcomes;
`unavailable_not_independent`, `distinguished_not_independent`,
`unavailable_or_available`, `orders_enable_singles` (both two-step orders defined make all
four steps defined), `independent_enables_singles`. Swap lemma
`independent_swap_answer`: independence at `s` makes `a :: b :: u` and `b :: a :: u` agree in
availability and report for every `u`. `raw_commute_independent`: the global raw
commutation hypothesis of `GuardedHistoryCoherence.commuting_swap_preserves_run` implies
state-relative independence wherever an order is available, so the hypothesis here is
weaker.
Trace. `TraceStep mode` is one certified adjacent interchange `u a b v → u b a v` (`a ≠ b`,
independent at the state reached by `u` from `s0`, and in `exactState` mode also equal raw
end states); `TraceRel` is its reflexive-transitive closure; it is symmetric
(`traceRel_symm`), so `traceSetoid` makes trace components equivalence classes.
`trace_class_invariant`, `trace_enabled`, `trace_end_partial_equiv`: every member of the
component of an enabled word is enabled and ends in the same behavioural class (protected
futures); `trace_exact_invariant`: in `exactState` mode every member ends in the same raw
state. Diamond fixtures: `diamond_independent`, `diamond_protected_step`,
`diamond_not_exact`, `diamond_context_sensitive` (the letters are unavailable at another
state), `diamond_distinguished`, with `same_row_partial_equiv`. Context fixture on the
three-state machine of the PFP trace test (`ctx`): `ctx_exact_step` is a positive
exact-state trace step at the start, and `ctx_swap_not_reused` shows that the enabled word
`[2, 1, 0]` is not trace-related to `[2, 0, 1]` in either mode, so the swap valid at the start
is not reusable after the prefix `[2]`.
Bounded counter (events `Bool`: `true` adds, `false` removes and needs a positive count,
the `GuardedHistoryCoherence.countStep` guard). `clip_values`: the report `min c r` takes
exactly the `r + 1` values `0, ..., r`. `legal_classes_iff_clip`: two counts accept the same
words of length at most `r` iff their clips at `r` agree. `separating_removals`,
`separator_minimal`, `separator_within_depth`: for `a < b` the `a + 1 = min a b + 1`
removals are refused from `a` and accepted from `b`, every word of length at most `min a b`
is accepted from both, and distinct clips give `min a b + 1 ≤ r`. Clipped report machine
(`CounterReport`, `advance`, `observeR`) against the native count model (`native`):
`observe_native` states agreement on every word, the first boundary included;
`depth_zero_exhausted`; `report_separator`, `report_separator_minimal` carry the separator
and its minimality on the clipped reports.
Simulation. `exact_macro_words`, `exact_macro_answers`: if each source step commutes with a
state map and a letter encoding into target words, every source word does, unavailable steps
included; `extension_keeps_defined`: an extension keeps every defined run;
`extension_adds_availability`: an extension may add availability.

Minima. (a) `shortest_distinguishing_word`: task, separate the partial answers of two
states; comparison class, words over the declared alphabet; cost measure, word length;
relative to a given separating word (no a priori length bound is claimed). (b) Counter:
task, separate the legality of continuation from two counts with distinct clips at depth
`r`; comparison class, all words over `{add, remove}`; cost measure, word length; minimum
`min a b + 1`, attained by removals.

Admissions: `S0_lean_core_host`; the chosen carriers (arbitrary types `S`, `A`, `L` for
totalisation, swap and trace; `Option S` as the totalised carrier with `none` the sink;
`Nat` states, letters and reports for (iv); `Bool` events and `Nat` counts for the
counter); the declared finite alphabet as a `List Nat` in (iv); `DecidableEq` on `Nat`.

Restated. (1) The source states states as `usize` indices below a carrier size and words
over `0..inputs`; here (i)-(iii), swap and trace hold over arbitrary types, and (iv) over
`Nat`. (2) The source computes a shortest word by BFS over pairs; here only its existence
below a given separating word is carried, through `Wd2`, and no BFS is modelled.
(3) `quotient_operations` numbers blocks; here the live classes are a subtype of the
quotient. (4) The certificate replay, the work limits and the resource refusal of the search
(`WorkLimit`, `classify` with an `Except`) are not carried; the three outcomes are carried as
predicates and their exclusivity, not as a total classifier: deciding between independent
and distinguished needs a finite search not modelled here. (5) In `exactState` mode the
source also asks independence, which is kept. (6) The trace invariant is not stated by the
source; it follows from the swap lemma by induction on the chain. (7) The counter is
carried for every depth `r : Nat`, not only for `usize`, so no overflow guard is needed.
(8) Resource-extension simulation in the source requires an injective state map; the lemma
`extension_keeps_defined` needs no injectivity.

Left out: the BFS procedure, its parent pointers and its completeness claim (a finished empty
search implies equivalence); certificate replay functions; work limits; the canonical
representative and discovery tree of `trace_component`; the cell budget of
`check_simulation`; label interning of `Option` labels. The PFP test file
`tests/core_category_theory/finite_continuation.rs` is outside the sources and uses an
undefined type; nothing is taken from it.

Not claimed: a trace monoid independent of context, a causal or spacelike reading, a time or
space bound for any search, any real-valued statement.
-/

namespace WitnessedDifference.SinkTotalisedDynamics

open WitnessedDifference.BehavioralQuotient
  (BehavioralEq behavioralSetoid BehavioralState quotientAction quotientObserve
   behavioral_eq_action behavioral_eq_observation quotient_eq_iff_behavioral_eq quotient_run)

/-- The partial run of a word (head first); `none` is an unavailable step. This is
`GuardedHistoryCoherence.run`. -/
abbrev prun {S A : Type} (step : S → A → Option S) (s : S) (w : List A) : Option S :=
  GuardedHistoryCoherence.run step s w

section Totalisation

variable {S A L : Type}

/-! ## Sink totalisation -/

/-- The totalised step on `Option S`; `none` is the added sink `dead`, which every letter
keeps. An unavailable step of the partial machine goes to the sink. -/
def tstep (step : S → A → Option S) (a : A) : Option S → Option S
  | none => none
  | some s => step s a

/-- The totalised report: `some (report s)` on a real state, `none` on the sink. -/
def tobs (report : S → L) : Option S → Option L
  | none => none
  | some s => some (report s)

/-- Report of a partial run: `none` when some step is unavailable, else the report of the
end state. -/
def answer (step : S → A → Option S) (report : S → L) (s : S) (w : List A) : Option L :=
  (prun step s w).map report

/-- Partial equivalence: every word is unavailable from both states, or available from
both with equal end reports. -/
def PartialEquiv (step : S → A → Option S) (report : S → L) (s t : S) : Prop :=
  ∀ w : List A, answer step report s w = answer step report t w

theorem prun_cons (step : S → A → Option S) (s : S) (a : A) (w : List A) :
    prun step s (a :: w) = (step s a).bind (fun t => prun step t w) := by
  cases h : step s a <;> simp [prun, GuardedHistoryCoherence.run, h]

theorem prun_append (step : S → A → Option S) (s : S) (u v : List A) :
    prun step s (u ++ v) = (prun step s u).bind (fun t => prun step t v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, prun_cons, prun_cons]
    cases step s a with
    | none => rfl
    | some t => exact ih t

/-- The sink is absorbing for every word. -/
theorem sink_absorbing (step : S → A → Option S) (w : List A) :
    BehavioralQuotient.run (tstep step) w none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- From a real state, the totalised run is the partial run, the sink standing for
unavailability. -/
theorem trun_some (step : S → A → Option S) (w : List A) (s : S) :
    BehavioralQuotient.run (tstep step) w (some s) = prun step s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    show BehavioralQuotient.run (tstep step) w (step s a) = prun step s (a :: w)
    rw [prun_cons]
    cases h : step s a with
    | none => exact sink_absorbing step w
    | some t => exact ih t

/-- The totalised run of an optional state is the bind of the partial run. -/
theorem trun_eq_bind (step : S → A → Option S) (w : List A) (x : Option S) :
    BehavioralQuotient.run (tstep step) w x = x.bind (fun s => prun step s w) := by
  cases x with
  | none => exact sink_absorbing step w
  | some s => exact trun_some step w s

/-- The totalised readout after a word is the partial answer, availability included. -/
theorem tobs_trun (step : S → A → Option S) (report : S → L) (s : S) (w : List A) :
    tobs report (BehavioralQuotient.run (tstep step) w (some s)) = answer step report s w := by
  rw [trun_some]
  unfold answer
  cases prun step s w <;> rfl

/-- (i) Partial equivalence is behavioural equality in the totalised machine. -/
theorem partial_equiv_iff_behavioral (step : S → A → Option S) (report : S → L) (s t : S) :
    PartialEquiv step report s t ↔
      BehavioralEq (tstep step) (tobs report) (some s) (some t) := by
  constructor
  · intro h w
    rw [tobs_trun, tobs_trun]
    exact h w
  · intro h w
    rw [← tobs_trun, ← tobs_trun]
    exact h w

/-- (i) Partial equivalence is equality of behavioural classes of the totalised machine. -/
theorem partial_equiv_iff_class_eq (step : S → A → Option S) (report : S → L) (s t : S) :
    PartialEquiv step report s t ↔
      Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (some s) =
        Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (some t) := by
  rw [quotient_eq_iff_behavioral_eq]
  exact partial_equiv_iff_behavioral step report s t

/-- An unavailable word counts: it is the totalised readout `none`. -/
theorem answer_none_iff (step : S → A → Option S) (report : S → L) (s : S) (w : List A) :
    answer step report s w = none ↔ prun step s w = none := by
  unfold answer
  cases prun step s w <;> simp

/-- (ii) The sink is alone in its behavioural class: a real state is never behaviourally
equal to it, already by the empty word. -/
theorem sink_alone (step : S → A → Option S) (report : S → L) (x : Option S) :
    BehavioralEq (tstep step) (tobs report) x none ↔ x = none := by
  constructor
  · intro h
    cases x with
    | none => rfl
    | some s =>
      have h0 := behavioral_eq_observation h
      cases h0
  · intro h
    rw [h]
    intro _
    rfl

/-- The class of the sink. -/
def sinkClass (step : S → A → Option S) (report : S → L) :
    BehavioralState (tstep step) (tobs report) :=
  Quotient.mk _ none

/-- (ii) A class is the sink class exactly when its readout is `none`. -/
theorem class_eq_sink_iff (step : S → A → Option S) (report : S → L)
    (q : BehavioralState (tstep step) (tobs report)) :
    q = sinkClass step report ↔ quotientObserve (tstep step) (tobs report) q = none := by
  induction q using Quotient.inductionOn with
  | h x =>
    unfold sinkClass
    rw [quotient_eq_iff_behavioral_eq, sink_alone]
    cases x with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some s => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- (ii) The sink class is absorbing: every word keeps it. -/
theorem sink_class_absorbing (step : S → A → Option S) (report : S → L) (w : List A) :
    BehavioralQuotient.run (quotientAction (tstep step) (tobs report)) w
      (sinkClass step report) = sinkClass step report := by
  unfold sinkClass
  rw [quotient_run, sink_absorbing]

/-- (iii) Live classes: the behavioural classes other than the sink class. -/
def LiveClass (step : S → A → Option S) (report : S → L) :=
  { q : BehavioralState (tstep step) (tobs report) // q ≠ sinkClass step report }

theorem some_class_ne_sink (step : S → A → Option S) (report : S → L) (s : S) :
    Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (some s) ≠
      sinkClass step report := by
  intro h
  have := (class_eq_sink_iff step report _).mp h
  cases this

/-- The live class of a real state. -/
def liveOf (step : S → A → Option S) (report : S → L) (s : S) : LiveClass step report :=
  ⟨Quotient.mk _ (some s), some_class_ne_sink step report s⟩

/-- (iii) The partial operation on live classes: the class action, with the sink class
removed and sent to `none`. -/
def liveStep (step : S → A → Option S) (report : S → L) (a : A) (q : LiveClass step report) :
    Option (LiveClass step report) :=
  match h : quotientObserve (tstep step) (tobs report)
      (quotientAction (tstep step) (tobs report) a q.1) with
  | none => none
  | some _ => some ⟨quotientAction (tstep step) (tobs report) a q.1, fun e => by
      rw [(class_eq_sink_iff step report _).mp e] at h
      cases h⟩

/-- (iii) The report on live classes. -/
def liveReport (step : S → A → Option S) (report : S → L) (q : LiveClass step report) : L :=
  match h : quotientObserve (tstep step) (tobs report) q.1 with
  | some l => l
  | none => absurd ((class_eq_sink_iff step report q.1).mpr h) q.2

/-- (iii) The live report of a real state is its report. -/
theorem liveReport_liveOf (step : S → A → Option S) (report : S → L) (s : S) :
    liveReport step report (liveOf step report s) = report s := by
  unfold liveReport
  split
  · next l h => cases h; rfl
  · next h => cases h

/-- (iii) The partial operation is well defined and commutes with the partial step:
it is `none` exactly when the step is unavailable, else the live class of the target. -/
theorem liveStep_liveOf (step : S → A → Option S) (report : S → L) (a : A) (s : S) :
    (liveStep step report a (liveOf step report s)).map Subtype.val =
      (step s a).map (fun t => Quotient.mk (behavioralSetoid (tstep step) (tobs report))
        (some t)) := by
  unfold liveStep
  split
  · next h =>
    cases hs : step s a with
    | none => rfl
    | some t =>
      have : quotientObserve (tstep step) (tobs report)
          (quotientAction (tstep step) (tobs report) a (liveOf step report s).1) =
          some (report t) := by
        show tobs report (tstep step a (some s)) = some (report t)
        show tobs report (step s a) = some (report t)
        rw [hs]; rfl
      rw [this] at h
      cases h
  · next l h =>
    show some (Quotient.mk _ (tstep step a (some s))) = _
    show some (Quotient.mk _ (step s a)) = _
    cases hs : step s a with
    | none =>
      have : quotientObserve (tstep step) (tobs report)
          (quotientAction (tstep step) (tobs report) a (liveOf step report s).1) = none := by
        show tobs report (step s a) = none
        rw [hs]; rfl
      rw [this] at h
      cases h
    | some t => rfl

/-- (iii) Partial-equivalent states have the same availability for each letter and
partial-equivalent targets. -/
theorem partial_equiv_step (step : S → A → Option S) (report : S → L) (s t : S)
    (h : PartialEquiv step report s t) (a : A) :
    (step s a = none ∧ step t a = none) ∨
      ∃ s' t', step s a = some s' ∧ step t a = some t' ∧ PartialEquiv step report s' t' := by
  have hb := behavioral_eq_action ((partial_equiv_iff_behavioral step report s t).mp h) a
  change BehavioralEq (tstep step) (tobs report) (step s a) (step t a) at hb
  cases hs : step s a with
  | none =>
    rw [hs] at hb
    exact Or.inl ⟨rfl, ((sink_alone step report _).mp
      (fun w => (hb w).symm))⟩
  | some s' =>
    cases ht : step t a with
    | none =>
      rw [hs, ht] at hb
      have := (sink_alone step report _).mp hb
      cases this
    | some t' =>
      rw [hs, ht] at hb
      exact Or.inr ⟨s', t', rfl, rfl, (partial_equiv_iff_behavioral step report s' t').mpr hb⟩

/-- Behavioural equality of the totalised machine is kept along every word. -/
theorem behavioral_eq_run {X C R : Type} (action : C → X → X) (observe : X → R)
    (x y : X) (h : BehavioralEq action observe x y) (w : List C) :
    BehavioralEq action observe (BehavioralQuotient.run action w x)
      (BehavioralQuotient.run action w y) := by
  induction w generalizing x y with
  | nil => exact h
  | cons c w ih => exact ih _ _ (behavioral_eq_action h c)

end Totalisation

/-! ## (iv) Shortest distinguishing word on a Nat-coded machine (reuse of `Wd2`) -/

section Coded

/-- Nat code of a totalised state: `0` is the sink, `s + 1` the real state `s`. -/
def code : Option Nat → Nat
  | none => 0
  | some s => s + 1

theorem code_injective (x y : Option Nat) (h : code x = code y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some t => exact Nat.noConfusion h
  | some s =>
    cases y with
    | none => exact Nat.noConfusion h
    | some t => exact congrArg some (Nat.succ.inj h)

/-- The totalised machine as a `Wd2` update on `Nat`. -/
def codeUpdate (step : Nat → Nat → Option Nat) (s a : Nat) : Nat :=
  match s with
  | 0 => 0
  | s + 1 => code (step s a)

/-- The totalised readout as a `Wd2` observation on `Nat`. -/
def codeObserve (report : Nat → Nat) (s : Nat) : Nat :=
  match s with
  | 0 => 0
  | s + 1 => report s + 1

theorem runWord_code (step : Nat → Nat → Option Nat) (w : List Nat) (x : Option Nat) :
    Wd2.runWord (codeUpdate step) (code x) w =
      code (BehavioralQuotient.run (tstep step) w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have hc : codeUpdate step (code x) a = code (tstep step a x) := by cases x <;> rfl
    show Wd2.runWord (codeUpdate step) (codeUpdate step (code x) a) w = _
    rw [hc]
    exact ih _

/-- The coded readout after a word is the code of the partial answer. -/
theorem coded_answer (step : Nat → Nat → Option Nat) (report : Nat → Nat) (s : Nat)
    (w : List Nat) :
    codeObserve report (Wd2.runWord (codeUpdate step) (s + 1) w) =
      code (answer step report s w) := by
  have h := runWord_code step w (some s)
  change Wd2.runWord (codeUpdate step) (s + 1) w = _ at h
  rw [h, ← tobs_trun]
  cases BehavioralQuotient.run (tstep step) w (some s) <;> rfl

theorem coded_answer_eq_iff (step : Nat → Nat → Option Nat) (report : Nat → Nat) (s t : Nat)
    (w : List Nat) :
    codeObserve report (Wd2.runWord (codeUpdate step) (s + 1) w) =
      codeObserve report (Wd2.runWord (codeUpdate step) (t + 1) w) ↔
      answer step report s w = answer step report t w := by
  rw [coded_answer, coded_answer]
  exact ⟨code_injective _ _, fun h => by rw [h]⟩

/-- Below any false value of a Bool sequence there is a least false value. -/
theorem least_false (p : Nat → Bool) (n : Nat) (h : p n = false) :
    ∃ k, k ≤ n ∧ p k = false ∧ ∀ j, j < k → p j = true := by
  have key : ∀ m, (∀ j, j ≤ m → p j = true) ∨
      (∃ k, k ≤ m ∧ p k = false ∧ ∀ j, j < k → p j = true) := by
    intro m
    induction m with
    | zero =>
      cases h0 : p 0 with
      | true =>
        exact Or.inl (fun j hj => by
          rw [Nat.le_zero.mp hj]; exact h0)
      | false =>
        exact Or.inr ⟨0, Nat.le_refl 0, h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      cases ih with
      | inr hr =>
        rcases hr with ⟨k, hk, hpk, hmin⟩
        exact Or.inr ⟨k, Nat.le_succ_of_le hk, hpk, hmin⟩
      | inl hl =>
        cases hm : p (m + 1) with
        | true =>
          refine Or.inl (fun j hj => ?_)
          cases Nat.lt_or_ge j (m + 1) with
          | inl hlt => exact hl j (Nat.le_of_lt_succ hlt)
          | inr hge => rw [Nat.le_antisymm hj hge]; exact hm
        | false =>
          exact Or.inr ⟨m + 1, Nat.le_refl _, hm, fun j hj => hl j (Nat.le_of_lt_succ hj)⟩
  cases key n with
  | inl hl =>
    have := hl n (Nat.le_refl n)
    rw [h] at this
    cases this
  | inr hr => exact hr

/-- (iv) Shortest distinguishing word. If some word over the alphabet separates the
partial answers of `s` and `t` (an availability difference included), then a separating
word over the alphabet exists that is no longer, and every strictly shorter word over the
alphabet gives equal answers. The witness comes from `Wd2.shortest_separating_word` on the
coded totalised machine. -/
theorem shortest_distinguishing_word (step : Nat → Nat → Option Nat) (report : Nat → Nat)
    (alphabet : List Nat) (s t : Nat) (w : List Nat) (hw : Wd2.WordInAlphabet alphabet w)
    (hsep : answer step report s w ≠ answer step report t w) :
    ∃ v : List Nat, Wd2.WordInAlphabet alphabet v ∧ v.length ≤ w.length ∧
      answer step report s v ≠ answer step report t v ∧
      ∀ u : List Nat, Wd2.WordInAlphabet alphabet u → u.length < v.length →
        answer step report s u = answer step report t u := by
  let rel := fun k => Wd2.related (codeObserve report) (codeUpdate step) alphabet k (s + 1) (t + 1)
  have hfalse : rel w.length = false := by
    cases hr : rel w.length with
    | false => rfl
    | true =>
      have hall := (Wd2.word_kernel_agreement _ _ alphabet w.length _ _).mp hr w hw
        (Nat.le_refl _)
      exact absurd ((coded_answer_eq_iff step report s t w).mp hall) hsep
  rcases least_false rel w.length hfalse with ⟨k, hk, hkf, hmin⟩
  cases k with
  | zero =>
    refine ⟨[], Wd2.wordInAlphabet_nil alphabet, Nat.zero_le _, ?_, ?_⟩
    · intro heq
      have : rel 0 = true := by
        show (codeObserve report (s + 1) == codeObserve report (t + 1)) = true
        have h0 := (coded_answer_eq_iff step report s t []).mpr heq
        exact beq_iff_eq.mpr h0
      rw [hkf] at this
      cases this
    · intro u _ hu
      exact absurd hu (Nat.not_lt_zero _)
  | succ j =>
    have hin : rel j = true := hmin j (Nat.lt_succ_self j)
    rcases Wd2.shortest_separating_word (codeObserve report) (codeUpdate step) alphabet j
      (s + 1) (t + 1) hin hkf with ⟨hshort, v, hv, hvlen, hvsep⟩
    refine ⟨v, hv, by rw [hvlen]; exact hk, ?_, ?_⟩
    · intro heq
      exact hvsep ((coded_answer_eq_iff step report s t v).mpr heq)
    · intro u hu hulen
      rw [hvlen] at hulen
      exact (coded_answer_eq_iff step report s t u).mp
        (hshort u hu (Nat.le_of_lt_succ hulen))

/-- An availability difference is a distinction: an unavailable word against an available
one separates the answers. -/
theorem availability_distinguishes (step : Nat → Nat → Option Nat) (report : Nat → Nat)
    (s t : Nat) (w : List Nat) (u : Nat) (hs : prun step s w = none)
    (ht : prun step t w = some u) :
    answer step report s w ≠ answer step report t w := by
  unfold answer
  rw [hs, ht]
  intro h
  cases h

/-- Fixture: two states with equal reports; letter `0` is available at state `1` only. -/
def availStep : Nat → Nat → Option Nat
  | 1, 0 => some 1
  | _, _ => none

/-- Fixture: the shortest word separating states `0` and `1` is `[0]`, an availability
difference; the empty word does not separate them. -/
theorem avail_fixture :
    answer availStep (fun _ => 0) 0 [] = answer availStep (fun _ => 0) 1 [] ∧
      answer availStep (fun _ => 0) 0 [0] ≠ answer availStep (fun _ => 0) 1 [0] := by
  refine ⟨rfl, ?_⟩
  exact availability_distinguishes availStep (fun _ => 0) 0 1 [0] 1 rfl rfl

end Coded

/-! ## State-relative swap -/

section Swap

variable {S A L : Type}

/-- Letters `a`, `b` are independent at `s`: both orders are available and their end
states are partial-equivalent (the same live class of the totalised machine). -/
def Independent (step : S → A → Option S) (report : S → L) (s : S) (a b : A) : Prop :=
  ∃ x y, prun step s [a, b] = some x ∧ prun step s [b, a] = some y ∧
    PartialEquiv step report x y

/-- Outcome of a swap certificate. -/
inductive SwapOutcome (A : Type) where
  | unavailable
  | independent
  | distinguished (witness : List A)

/-- What each outcome asserts at `s`. -/
def ValidOutcome (step : S → A → Option S) (report : S → L) (s : S) (a b : A) :
    SwapOutcome A → Prop
  | .unavailable => prun step s [a, b] = none ∨ prun step s [b, a] = none
  | .independent => Independent step report s a b
  | .distinguished w => ∃ x y, prun step s [a, b] = some x ∧ prun step s [b, a] = some y ∧
      answer step report x w ≠ answer step report y w

/-- Independence is the quotient form: both orders available, equal classes. -/
theorem independent_iff_class (step : S → A → Option S) (report : S → L) (s : S) (a b : A) :
    Independent step report s a b ↔ ∃ x y, prun step s [a, b] = some x ∧
      prun step s [b, a] = some y ∧
      Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (some x) =
        Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (some y) := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, (partial_equiv_iff_class_eq step report x y).mp h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, (partial_equiv_iff_class_eq step report x y).mpr h⟩

/-- Both two-step orders defined make all four steps defined. -/
theorem orders_enable_singles (step : S → A → Option S) (s : S) (a b : A) (x y : S)
    (hx : prun step s [a, b] = some x) (hy : prun step s [b, a] = some y) :
    (∃ x, step s a = some x ∧ step x b ≠ none) ∧ (∃ y, step s b = some y ∧ step y a ≠ none) := by
  rw [prun_cons] at hx hy
  constructor
  · cases ha : step s a with
    | none => rw [ha] at hx; cases hx
    | some u =>
      refine ⟨u, rfl, fun hb => ?_⟩
      rw [ha] at hx
      change prun step u [b] = some x at hx
      rw [prun_cons, hb] at hx
      cases hx
  · cases hb : step s b with
    | none => rw [hb] at hy; cases hy
    | some u =>
      refine ⟨u, rfl, fun ha => ?_⟩
      rw [hb] at hy
      change prun step u [a] = some y at hy
      rw [prun_cons, ha] at hy
      cases hy

/-- Independence makes all four steps defined. -/
theorem independent_enables_singles (step : S → A → Option S) (report : S → L) (s : S)
    (a b : A) (h : Independent step report s a b) :
    (∃ x, step s a = some x ∧ step x b ≠ none) ∧ (∃ y, step s b = some y ∧ step y a ≠ none) := by
  rcases h with ⟨x, y, hx, hy, _⟩
  exact orders_enable_singles step s a b x y hx hy

/-- An unavailable order is never independent. -/
theorem unavailable_not_independent (step : S → A → Option S) (report : S → L) (s : S)
    (a b : A) (h : ValidOutcome step report s a b .unavailable) :
    ¬ Independent step report s a b := by
  rintro ⟨x, y, hx, hy, _⟩
  cases h with
  | inl h => rw [h] at hx; cases hx
  | inr h => rw [h] at hy; cases hy

/-- A replayed distinguishing word refutes independence. -/
theorem distinguished_not_independent (step : S → A → Option S) (report : S → L) (s : S)
    (a b : A) (w : List A) (h : ValidOutcome step report s a b (.distinguished w)) :
    ¬ Independent step report s a b := by
  rintro ⟨x, y, hx, hy, he⟩
  rcases h with ⟨x', y', hx', hy', hne⟩
  rw [hx] at hx'
  rw [hy] at hy'
  cases hx'
  cases hy'
  exact hne (he w)

/-- Unavailability is decided by the two runs: either one order is unavailable, or both
end states exist. -/
theorem unavailable_or_available (step : S → A → Option S) (report : S → L) (s : S) (a b : A) :
    ValidOutcome step report s a b .unavailable ∨
      ∃ x y, prun step s [a, b] = some x ∧ prun step s [b, a] = some y := by
  cases hx : prun step s [a, b] with
  | none => exact Or.inl (Or.inl hx)
  | some x =>
    cases hy : prun step s [b, a] with
    | none => exact Or.inl (Or.inr hy)
    | some y => exact Or.inr ⟨x, y, rfl, rfl⟩

/-- Swap lemma: independence at `s` makes the two orders agree in availability and
report on every continuation. -/
theorem independent_swap_answer (step : S → A → Option S) (report : S → L) (s : S) (a b : A)
    (h : Independent step report s a b) (u : List A) :
    answer step report s (a :: b :: u) = answer step report s (b :: a :: u) := by
  rcases h with ⟨x, y, hx, hy, he⟩
  have e1 : prun step s (a :: b :: u) = prun step x u := by
    have := prun_append step s [a, b] u
    rw [hx] at this
    exact this
  have e2 : prun step s (b :: a :: u) = prun step y u := by
    have := prun_append step s [b, a] u
    rw [hy] at this
    exact this
  unfold answer
  rw [e1, e2]
  exact he u

/-- The swap is symmetric in the two letters. -/
theorem independent_symm (step : S → A → Option S) (report : S → L) (s : S) (a b : A)
    (h : Independent step report s a b) : Independent step report s b a := by
  rcases h with ⟨x, y, hx, hy, he⟩
  exact ⟨y, x, hy, hx, fun w => (he w).symm⟩

/-- The global raw commutation of `GuardedHistoryCoherence.commuting_swap_preserves_run`
gives state-relative independence wherever one order is available. -/
theorem raw_commute_independent (step : S → A → Option S) (report : S → L) (a b : A)
    (commute : ∀ s, prun step s [a, b] = prun step s [b, a]) (s x : S)
    (hx : prun step s [a, b] = some x) : Independent step report s a b :=
  ⟨x, x, hx, by rw [← commute s]; exact hx, fun _ => rfl⟩

end Swap

/-! ## Trace components at a fixed start -/

section Trace

variable {S A L : Type}

/-- The two certificate modes. `exactState` also asks for equal raw end states. -/
inductive Mode where
  | exactState
  | protectedFutures

/-- A certified adjacent interchange at prefix `u`: distinct letters, independent at the
state reached by `u` from `s0`, and in `exactState` mode with equal raw end states. -/
def SwapAt (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S) (u : List A)
    (a b : A) : Prop :=
  a ≠ b ∧ ∃ s, prun step s0 u = some s ∧ Independent step report s a b ∧
    (mode = .exactState → prun step s [a, b] = prun step s [b, a])

/-- One certified adjacent interchange `u a b v → u b a v`. -/
inductive TraceStep (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S) :
    List A → List A → Prop
  | swap (u v : List A) (a b : A) (h : SwapAt mode step report s0 u a b) :
      TraceStep mode step report s0 (u ++ a :: b :: v) (u ++ b :: a :: v)

/-- The trace relation: finite chains of certified interchanges. -/
inductive TraceRel (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S) :
    List A → List A → Prop
  | refl (w : List A) : TraceRel mode step report s0 w w
  | tail {w v x : List A} : TraceRel mode step report s0 w v →
      TraceStep mode step report s0 v x → TraceRel mode step report s0 w x

theorem swapAt_symm (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    (u : List A) (a b : A) (h : SwapAt mode step report s0 u a b) :
    SwapAt mode step report s0 u b a := by
  rcases h with ⟨hne, s, hs, hi, hex⟩
  exact ⟨fun e => hne e.symm, s, hs, independent_symm step report s a b hi,
    fun hm => (hex hm).symm⟩

theorem traceStep_symm (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v : List A} (h : TraceStep mode step report s0 w v) :
    TraceStep mode step report s0 v w := by
  cases h with
  | swap u v' a b hs => exact TraceStep.swap u v' b a (swapAt_symm mode step report s0 u a b hs)

theorem traceRel_trans (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v x : List A} (h1 : TraceRel mode step report s0 w v)
    (h2 : TraceRel mode step report s0 v x) : TraceRel mode step report s0 w x := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact TraceRel.tail ih hs

theorem traceRel_head (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v x : List A} (hs : TraceStep mode step report s0 w v)
    (h : TraceRel mode step report s0 v x) : TraceRel mode step report s0 w x :=
  traceRel_trans mode step report s0 (TraceRel.tail (TraceRel.refl w) hs) h

theorem traceRel_symm (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v : List A} (h : TraceRel mode step report s0 w v) : TraceRel mode step report s0 v w := by
  induction h with
  | refl => exact TraceRel.refl _
  | tail _ hs ih =>
    exact traceRel_head mode step report s0 (traceStep_symm mode step report s0 hs) ih

/-- Trace components are the classes of an equivalence relation on words. -/
def traceSetoid (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S) :
    Setoid (List A) where
  r := TraceRel mode step report s0
  iseqv := {
    refl := TraceRel.refl
    symm := traceRel_symm mode step report s0
    trans := traceRel_trans mode step report s0
  }

/-- One certified interchange keeps the behavioural class of the totalised end state. -/
theorem traceStep_class (mode : Mode) (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v : List A} (h : TraceStep mode step report s0 w v) :
    BehavioralEq (tstep step) (tobs report) (prun step s0 w) (prun step s0 v) := by
  cases h with
  | swap u v' a b hs =>
    rcases hs with ⟨_, s, hs, ⟨x, y, hx, hy, he⟩, _⟩
    have e1 : prun step s0 (u ++ a :: b :: v') = prun step x v' := by
      rw [prun_append, hs]
      show prun step s ([a, b] ++ v') = _
      rw [prun_append, hx]; rfl
    have e2 : prun step s0 (u ++ b :: a :: v') = prun step y v' := by
      rw [prun_append, hs]
      show prun step s ([b, a] ++ v') = _
      rw [prun_append, hy]; rfl
    rw [e1, e2, ← trun_some, ← trun_some]
    exact behavioral_eq_run (tstep step) (tobs report) _ _
      ((partial_equiv_iff_behavioral step report x y).mp he) v'

/-- In `exactState` mode one certified interchange keeps the raw end state. -/
theorem traceStep_exact (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v : List A} (h : TraceStep .exactState step report s0 w v) :
    prun step s0 w = prun step s0 v := by
  cases h with
  | swap u v' a b hs =>
    rcases hs with ⟨_, s, hs, _, hex⟩
    rw [prun_append, prun_append, hs]
    show prun step s ([a, b] ++ v') = prun step s ([b, a] ++ v')
    rw [prun_append, prun_append, hex rfl]

/-- Trace component invariant (protected futures): every member of the trace class of
`w` has the same behavioural class of the totalised end state as `w`. -/
theorem trace_class_invariant (mode : Mode) (step : S → A → Option S) (report : S → L)
    (s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) :
    Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (prun step s0 w) =
      Quotient.mk (behavioralSetoid (tstep step) (tobs report)) (prun step s0 v) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]
    exact Quotient.sound (traceStep_class mode step report s0 hs)

/-- Every member of the trace class of an enabled word is enabled. -/
theorem trace_enabled (mode : Mode) (step : S → A → Option S) (report : S → L)
    (s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) (r : S)
    (hw : prun step s0 w = some r) : ∃ r', prun step s0 v = some r' := by
  have hc := Quotient.exact (trace_class_invariant mode step report s0 h)
  rw [hw] at hc
  cases hv : prun step s0 v with
  | none =>
    rw [hv] at hc
    have := (sink_alone step report (some r)).mp hc
    cases this
  | some r' => exact ⟨r', rfl⟩

/-- Every member of the trace class of an enabled word is partial-equivalent at its end
to the end state of that word. -/
theorem trace_end_partial_equiv (mode : Mode) (step : S → A → Option S) (report : S → L)
    (s0 : S) {w v : List A} (h : TraceRel mode step report s0 w v) (r r' : S)
    (hw : prun step s0 w = some r) (hv : prun step s0 v = some r') :
    PartialEquiv step report r r' := by
  have hc := trace_class_invariant mode step report s0 h
  rw [hw, hv] at hc
  exact (partial_equiv_iff_class_eq step report r r').mpr hc

/-- Trace component invariant (exact state): in `exactState` mode every member ends in
the same raw state. -/
theorem trace_exact_invariant (step : S → A → Option S) (report : S → L) (s0 : S)
    {w v : List A} (h : TraceRel .exactState step report s0 w v) :
    prun step s0 w = prun step s0 v := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [ih]; exact traceStep_exact step report s0 hs

end Trace

/-! ## Diamond fixture -/

/-- A diamond: from `0`, letter `0` then `1` ends in `3`, letter `1` then `0` ends in `4`.
States `3` and `4` have no available letter and equal reports. -/
def diamond : Nat → Nat → Option Nat
  | 0, 0 => some 1
  | 0, 1 => some 2
  | 1, 1 => some 3
  | 2, 0 => some 4
  | _, _ => none

/-- Two states with equal report and the same row are partial-equivalent. -/
theorem same_row_partial_equiv {S A L : Type} (step : S → A → Option S) (report : S → L)
    (x y : S) (hr : report x = report y) (hrow : ∀ a, step x a = step y a) :
    PartialEquiv step report x y := by
  intro w
  cases w with
  | nil => show some (report x) = some (report y); rw [hr]
  | cons a w =>
    unfold answer
    rw [prun_cons, prun_cons, hrow a]

/-- In the diamond the letters are independent at `0` with different raw end states:
protected-futures independence without exact-state agreement. -/
theorem diamond_independent :
    Independent diamond (fun _ => (0 : Nat)) 0 0 1 ∧
      prun diamond 0 [0, 1] ≠ prun diamond 0 [1, 0] := by
  refine ⟨⟨3, 4, rfl, rfl, same_row_partial_equiv diamond _ 3 4 rfl (fun _ => rfl)⟩, ?_⟩
  intro h
  cases h

/-- The diamond swap is a certified protected-futures interchange. -/
theorem diamond_protected_step :
    TraceRel .protectedFutures diamond (fun _ => (0 : Nat)) 0 [0, 1] [1, 0] :=
  TraceRel.tail (TraceRel.refl _)
    (TraceStep.swap [] [] 0 1 ⟨by decide, 0, rfl, diamond_independent.1,
      fun h => by cases h⟩)

/-- The same swap is in no exact-state trace class. -/
theorem diamond_not_exact :
    ¬ TraceRel .exactState diamond (fun _ => (0 : Nat)) 0 [0, 1] [1, 0] := by
  intro h
  exact diamond_independent.2 (trace_exact_invariant diamond _ 0 h)

/-- The same letters are not independent at state `1`, where letter `0` is unavailable. This
only shows unavailability at another state; the context fixture is `ctx_swap_not_reused`. -/
theorem diamond_context_sensitive : ¬ Independent diamond (fun _ => (0 : Nat)) 1 0 1 :=
  unavailable_not_independent diamond _ 1 0 1 (Or.inl rfl)

/-- With a report separating `3` from `4`, the empty word distinguishes the swap. -/
theorem diamond_distinguished :
    ValidOutcome diamond (fun s => if s = 3 then (1 : Nat) else 0) 0 0 1 (.distinguished []) :=
  ⟨3, 4, rfl, rfl, by decide⟩

/-! ## Context fixture (three-state machine of the PFP trace test) -/

/-- At `0`, letters `0` and `1` loop; letter `2` goes to `1`. At `1`, letter `0` goes to `2`,
letters `1`, `2` loop. State `2` has no available letter. -/
def ctx : Nat → Nat → Option Nat
  | 0, 0 => some 0
  | 0, 1 => some 0
  | 0, 2 => some 1
  | 1, 0 => some 2
  | 1, 1 => some 1
  | 1, 2 => some 1
  | _, _ => none

/-- At the start the swap of `0` and `1` is an exact-state trace step. -/
theorem ctx_exact_step : TraceRel .exactState ctx (fun _ => (0 : Nat)) 0 [0, 1] [1, 0] :=
  TraceRel.tail (TraceRel.refl _)
    (TraceStep.swap [] [] 0 1 ⟨by decide, 0, rfl, ⟨0, 0, rfl, rfl, fun _ => rfl⟩, fun _ => rfl⟩)

/-- After the prefix `[2]` the same swap is not reusable: the enabled word `[2, 1, 0]` is not
trace-related to `[2, 0, 1]`, in either mode. -/
theorem ctx_swap_not_reused (mode : Mode) :
    prun ctx 0 [2, 1, 0] = some 2 ∧
      ¬ TraceRel mode ctx (fun _ => (0 : Nat)) 0 [2, 1, 0] [2, 0, 1] := by
  refine ⟨rfl, fun h => ?_⟩
  rcases trace_enabled mode ctx _ 0 h 2 rfl with ⟨r', hr'⟩
  cases hr'

/-! ## Bounded counter at depth `r` -/

section Counter

open GuardedHistoryCoherence (countStep)

/-- The report `min c r` has exactly the `r + 1` values `0, ..., r`. -/
theorem clip_values (r k : Nat) : (∃ c, min c r = k) ↔ k ≤ r := by
  constructor
  · rintro ⟨c, rfl⟩
    exact Nat.min_le_right c r
  · intro h
    exact ⟨k, Nat.min_eq_left h⟩

/-- A word no longer than the count is legal (`true` adds, `false` removes). -/
theorem short_words_legal (c : Nat) (w : List Bool) (h : w.length ≤ c) :
    ∃ d, prun countStep c w = some d := by
  induction w generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons e w ih =>
    cases e with
    | true =>
      rw [prun_cons]
      exact ih (c + 1) (by simp at h; omega)
    | false =>
      cases c with
      | zero => simp at h
      | succ c =>
        rw [prun_cons]
        exact ih c (by simp at h; omega)

/-- `c + 1` removals are refused from count `c`. -/
theorem removals_refused (c : Nat) : prun countStep c (List.replicate (c + 1) false) = none := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.replicate_succ, prun_cons]
    exact ih

/-- The separating removal word: for `a < b`, the word of `a + 1` removals is refused from
`a` and legal from `b`. -/
theorem separating_removals (a b : Nat) (hab : a < b) :
    prun countStep a (List.replicate (a + 1) false) = none ∧
      ∃ d, prun countStep b (List.replicate (a + 1) false) = some d :=
  ⟨removals_refused a, short_words_legal b _ (by simp; omega)⟩

/-- Minimality: no word of length at most `min a b` separates the legality of `a` and `b`;
both counts accept it. -/
theorem separator_minimal (a b : Nat) (w : List Bool) (hw : w.length ≤ min a b) :
    (∃ d, prun countStep a w = some d) ∧ (∃ d, prun countStep b w = some d) :=
  ⟨short_words_legal a w (Nat.le_trans hw (Nat.min_le_left a b)),
   short_words_legal b w (Nat.le_trans hw (Nat.min_le_right a b))⟩

theorem isSome_of_eq_some {X : Type} {o : Option X} {d : X} (h : o = some d) :
    o.isSome = true := by rw [h]; rfl

/-- At depth `r` the `r + 1` clip classes are exactly the classes of legality of the
words of length at most `r`. -/
theorem legal_classes_iff_clip (r a b : Nat) :
    (∀ w : List Bool, w.length ≤ r →
      (prun countStep a w).isSome = (prun countStep b w).isSome) ↔ min a r = min b r := by
  constructor
  · intro h
    cases Nat.decEq (min a r) (min b r) with
    | isTrue e => exact e
    | isFalse ne =>
      cases Nat.lt_or_ge a b with
      | inl hab =>
        have har : a + 1 ≤ r := by
          cases Nat.lt_or_ge a r with
          | inl hlt => exact hlt
          | inr hge => exact absurd (by omega : min a r = min b r) ne
        have hsep := separating_removals a b hab
        have := h (List.replicate (a + 1) false) (by simp; exact har)
        rw [hsep.1] at this
        rcases hsep.2 with ⟨d, hd⟩
        rw [hd] at this
        cases this
      | inr hba =>
        have hab : b < a := by
          cases Nat.lt_or_ge b a with
          | inl hlt => exact hlt
          | inr hge => exact absurd (by rw [Nat.le_antisymm hba hge]) ne
        have hbr : b + 1 ≤ r := by
          cases Nat.lt_or_ge b r with
          | inl hlt => exact hlt
          | inr hge => exact absurd (by omega : min a r = min b r) ne
        have hsep := separating_removals b a hab
        have := h (List.replicate (b + 1) false) (by simp; exact hbr)
        rw [hsep.1] at this
        rcases hsep.2 with ⟨d, hd⟩
        rw [hd] at this
        cases this
  · intro e w hw
    cases Nat.lt_or_ge a r with
    | inl har =>
      have hab : b = a := by omega
      rw [hab]
    | inr hra =>
      have hrb : r ≤ b := by omega
      rcases short_words_legal a w (Nat.le_trans hw hra) with ⟨d, hd⟩
      rcases short_words_legal b w (Nat.le_trans hw hrb) with ⟨d', hd'⟩
      rw [isSome_of_eq_some hd, isSome_of_eq_some hd']

/-- Distinct clip classes are separated within the depth: `min a b + 1 ≤ r`. -/
theorem separator_within_depth (r a b : Nat) (ne : min a r ≠ min b r) : min a b + 1 ≤ r := by
  cases Nat.lt_or_ge (min a b) r with
  | inl h => exact h
  | inr h => exact absurd (by omega : min a r = min b r) ne

/-- Boundaries of the clipped report machine. -/
inductive Boundary where
  | guardRefusal
  | contextExhausted

/-- A clipped report at a remaining depth. -/
structure CounterReport where
  remaining : Nat
  clipped : Nat

/-- One event on the clipped report: depth `0` exhausts the context; a removal at clip
`0` is a guard refusal. -/
def advance (R : CounterReport) (e : Bool) : Except Boundary CounterReport :=
  match R.remaining, e with
  | 0, _ => .error .contextExhausted
  | n + 1, true => .ok ⟨n, if n ≤ R.clipped then n else R.clipped + 1⟩
  | n + 1, false =>
    match R.clipped with
    | 0 => .error .guardRefusal
    | k + 1 => .ok ⟨n, min k n⟩

/-- A word on the clipped report; the first boundary is returned. -/
def observeR : CounterReport → List Bool → Except Boundary CounterReport
  | R, [] => .ok R
  | R, e :: w =>
    match advance R e with
    | .error b => .error b
    | .ok R' => observeR R' w

/-- Independent native model on the raw count, as in the source test. -/
def native : Nat → Nat → List Bool → Except Boundary (Nat × Nat)
  | d, c, [] => .ok (d, min c d)
  | d, c, e :: w =>
    match d with
    | 0 => .error .contextExhausted
    | d + 1 =>
      match countStep c e with
      | none => .error .guardRefusal
      | some c' => native d c' w
termination_by structural _ _ w => w

def pairOf (R : CounterReport) : Nat × Nat := (R.remaining, R.clipped)

/-- The clipped report machine agrees with the native count model on every word,
boundaries included. -/
theorem observe_native (r c : Nat) (w : List Bool) :
    (observeR ⟨r, min c r⟩ w).map pairOf = native r c w := by
  induction w generalizing r c with
  | nil => rfl
  | cons e w ih =>
    cases r with
    | zero => rfl
    | succ n =>
      cases e with
      | true =>
        have hc : (if n ≤ min c (n + 1) then n else min c (n + 1) + 1) = min (c + 1) n := by
          split <;> omega
        show (observeR ⟨n, if n ≤ min c (n + 1) then n else min c (n + 1) + 1⟩ w).map pairOf =
          native n (c + 1) w
        rw [hc]
        exact ih n (c + 1)
      | false =>
        cases c with
        | zero => rfl
        | succ c =>
          have hc : min (c + 1) (n + 1) = min c n + 1 := by omega
          show (observeR ⟨n + 1, min (c + 1) (n + 1)⟩ (false :: w)).map pairOf = native n c w
          rw [hc]
          show (observeR ⟨n, min (min c n) n⟩ w).map pairOf = native n c w
          rw [Nat.min_eq_left (Nat.min_le_right c n)]
          exact ih n c

/-- At depth `0` every event is a context exhaustion. -/
theorem depth_zero_exhausted (k : Nat) (e : Bool) (w : List Bool) :
    observeR ⟨0, k⟩ (e :: w) = .error .contextExhausted := by
  cases e <;> rfl

theorem native_guard (r c : Nat) (h : c + 1 ≤ r) :
    native r c (List.replicate (c + 1) false) = .error .guardRefusal := by
  induction c generalizing r with
  | zero =>
    cases r with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ n => rfl
  | succ c ih =>
    cases r with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n =>
      rw [List.replicate_succ]
      exact ih n (Nat.le_of_succ_le_succ h)

theorem native_ok_short (r c : Nat) (w : List Bool) (h1 : w.length ≤ r) (h2 : w.length ≤ c) :
    ∃ p, native r c w = .ok p := by
  induction w generalizing r c with
  | nil => exact ⟨_, rfl⟩
  | cons e w ih =>
    cases r with
    | zero => simp at h1
    | succ n =>
      cases e with
      | true => exact ih n (c + 1) (by simp at h1; omega) (by simp at h2; omega)
      | false =>
        cases c with
        | zero => simp at h2
        | succ c => exact ih n c (by simp at h1; omega) (by simp at h2; omega)

/-- On the clipped reports `a < b ≤ r` the removal word of length `min a b + 1 = a + 1` is
refused from `a` and accepted from `b`. The bound `b ≤ r` is the report admission of the
source (`try_from_clip` refuses a clip above the depth); for `b > r` the conclusion still
holds when `a < r`, which is not carried here. -/
theorem report_separator (r a b : Nat) (hab : a < b) (hb : b ≤ r) :
    observeR ⟨r, a⟩ (List.replicate (a + 1) false) = .error .guardRefusal ∧
      ∃ R, observeR ⟨r, b⟩ (List.replicate (a + 1) false) = .ok R := by
  have ha' : min a r = a := Nat.min_eq_left (by omega)
  have hb' : min b r = b := Nat.min_eq_left hb
  have e1 := observe_native r a (List.replicate (a + 1) false)
  have e2 := observe_native r b (List.replicate (a + 1) false)
  rw [ha', native_guard r a (by omega)] at e1
  rw [hb'] at e2
  rcases native_ok_short r b (List.replicate (a + 1) false) (by simp; omega) (by simp; omega)
    with ⟨p, hp⟩
  rw [hp] at e2
  constructor
  · cases h : observeR ⟨r, a⟩ (List.replicate (a + 1) false) with
    | error b' => rw [h] at e1; cases e1; rfl
    | ok R => rw [h] at e1; cases e1
  · cases h : observeR ⟨r, b⟩ (List.replicate (a + 1) false) with
    | error b' => rw [h] at e2; cases e2
    | ok R => exact ⟨R, rfl⟩

/-- Minimality on the clipped reports of counts `a`, `b`: every word no longer than both
clips is accepted from both reports. -/
theorem report_separator_minimal (r a b : Nat) (w : List Bool)
    (hw : w.length ≤ min (min a r) (min b r)) :
    (∃ R, observeR ⟨r, min a r⟩ w = .ok R) ∧ (∃ R, observeR ⟨r, min b r⟩ w = .ok R) := by
  have ok : ∀ c, w.length ≤ min c r → ∃ R, observeR ⟨r, min c r⟩ w = .ok R := by
    intro c hwc
    have e := observe_native r c w
    rcases native_ok_short r c w (Nat.le_trans hwc (Nat.min_le_right c r))
      (Nat.le_trans hwc (Nat.min_le_left c r)) with ⟨p, hp⟩
    rw [hp] at e
    cases h : observeR ⟨r, min c r⟩ w with
    | error b' => rw [h] at e; cases e
    | ok R => exact ⟨R, rfl⟩
  exact ⟨ok a (Nat.le_trans hw (Nat.min_le_left _ _)),
    ok b (Nat.le_trans hw (Nat.min_le_right _ _))⟩

end Counter

/-! ## Macro-word simulation -/

section Simulation

variable {S T I J L : Type}

/-- Exact macro-word simulation: if each source step commutes with the state map and the
letter encoding, every source word does, unavailable steps included. -/
theorem exact_macro_words (source : S → I → Option S) (target : T → J → Option T)
    (f : S → T) (encode : I → List J)
    (steps : ∀ s a, (source s a).map f = prun target (f s) (encode a)) (s : S) (w : List I) :
    (prun source s w).map f = prun target (f s) (w.flatMap encode) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, prun_append, prun_cons, ← steps s a]
    cases source s a with
    | none => rfl
    | some t => exact ih t

/-- With equal reports along the map, exact simulation keeps every partial answer. -/
theorem exact_macro_answers (source : S → I → Option S) (target : T → J → Option T)
    (f : S → T) (encode : I → List J) (rs : S → L) (rt : T → L)
    (hr : ∀ s, rt (f s) = rs s)
    (steps : ∀ s a, (source s a).map f = prun target (f s) (encode a)) (s : S) (w : List I) :
    answer target rt (f s) (w.flatMap encode) = answer source rs s w := by
  unfold answer
  rw [← exact_macro_words source target f encode steps s w]
  cases prun source s w with
  | none => rfl
  | some t => exact congrArg some (hr t)

/-- Extension: if every defined source step is kept by the target, every defined source
run is kept. -/
theorem extension_keeps_defined (source : S → I → Option S) (target : T → J → Option T)
    (f : S → T) (encode : I → List J)
    (steps : ∀ s a t, source s a = some t → prun target (f s) (encode a) = some (f t))
    (s : S) (w : List I) (t : S) (h : prun source s w = some t) :
    prun target (f s) (w.flatMap encode) = some (f t) := by
  induction w generalizing s with
  | nil => cases h; rfl
  | cons a w ih =>
    rw [prun_cons] at h
    rw [List.flatMap_cons, prun_append]
    cases hs : source s a with
    | none => rw [hs] at h; cases h
    | some u =>
      rw [hs] at h
      rw [steps s a u hs]
      exact ih u h

/-- Fixture: an extension may add availability, so it is not an exact simulation. -/
theorem extension_adds_availability :
    (∀ (s a t : Unit), (fun _ _ => none : Unit → Unit → Option Unit) s a = some t →
      prun (fun _ _ => some ()) s [a] = some t) ∧
      prun (fun _ _ => none : Unit → Unit → Option Unit) () [()] = none ∧
      prun (fun _ _ => some () : Unit → Unit → Option Unit) () [()] = some () :=
  ⟨fun _ _ _ h => (by cases h), rfl, rfl⟩

end Simulation

end WitnessedDifference.SinkTotalisedDynamics
