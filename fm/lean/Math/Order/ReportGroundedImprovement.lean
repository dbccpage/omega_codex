import Aleph.«1.2.0.0.53.ProfilePreorderBridge»

/-!
# Report-grounded strict improvement: collision lemma, finite-carrier bound, charged horizon

Source: CW (github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence)
at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, files
`papers/000_relational_reasoning_and_rsi_impossibility/lean4/RelationalRsiNoGo.lean`
(`lemma1c_goodhart_metric_collapse_on_collision`, `RsiTrajectory.dom_of_lt`,
`rsi_impossible`, `rsi_trilemma_obstruction`, `admissible_rsi_pairwise_report_ne`),
`papers/000_relational_reasoning_and_rsi_impossibility/lean4/ReviewCountermodels.lean`
(`succ_is_structurally_aligned`, `growing_trajectory_is_not_report_grounded`),
`papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_finite_limits.py`
(`test_finite_alphabet_is_not_a_finite_unbounded_history`) and
`papers/research/source_repo_support/quantum_relational_rsi/OmegaQuantumRelationalRsi/Core.lean`
(`report_collision_horizon`, `quantum_rsi_bounded_horizon`). The last file is Mathlib text
that was never elaborated; the statements here are written fresh and compiled, not ported. This module is a Lean 4.33
core-only reconstruction; the proofs are new and the finite-carrier step uses
`OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le` instead of the legacy
duplicate-free-list machinery.

Layer: structural obstruction (a strict improvement relation that reads only a report
with finitely many values cannot be strict for long along a trajectory). It is not an
operational specification or a performed witnessing, it is not a statement about any
agent, institution or physical system, and it says nothing about histories that the
report does not record.

Content. `chain_dominates` states that for a transitive relation `gt` a chain improving
at every step below `m` is improving between any two of its first `m + 1` states.
`report_collision` states that if `gt` is also irreflexive and grounded (invariant when
either argument is replaced by a state with the same report) then the reports along such
a chain are pairwise different. `finite_carrier_bound` states that if every report is
below `n` and `gt` is grounded, irreflexive and transitive, then no trajectory improves
at every step `k < n`: `¬ ∀ k, k < n → gt (f (k+1)) (f k)`; so a chain of `L + 1`
improving states needs `L + 1 ≤ n`. `finite_carrier_bound_exists` is the existence form
`∃ k, k < n ∧ ¬ gt (f (k+1)) (f k)` under `DecidableRel gt`. `finite_carrier_bound_sharp`
states that for every `n ≥ 1` a grounded, irreflexive, transitive relation with reports
below `n` improves at every step `k + 1 < n`, so `n` cannot be replaced by `n - 1`; that this
relation is grounded, irreflexive and transitive is `capDom_grounded`, `capDom_irrefl`
and `capDom_trans`. `budget_horizon` states that if every improvement strictly lowers a `Nat` budget `B`,
some step `k < B 0 + 1` fails; `charged_horizon` combines both: some step
`k < min n (B 0 + 1)` fails. `charged_horizon_sharp` states that both parts of the
minimum are attained (the carrier binding and the budget binding, `carrier_binding_instance`
and `budget_binding_instance`). `grounding_necessary` states that with one report value,
`gt y x := x < y` on `Nat` and `f = id`, the relation is irreflexive and transitive,
every step improves, and it is not grounded.

Bound statements (task, comparison class, cost measure).
* `finite_carrier_bound`, `finite_carrier_bound_exists`: task = keep improving strictly;
  comparison class = all trajectories `Nat → S` under grounded, irreflexive, transitive
  `gt` with reports below `n`; cost measure = number of consecutive improving steps from
  step 0. The bound `n` is attained in the sense of `finite_carrier_bound_sharp`: `n - 1`
  consecutive improving steps occur.
* `charged_horizon`: same task and cost measure; comparison class = trajectories whose
  improvements each strictly lower a `Nat` budget, with grounded `gt` and reports below
  `n`; the bound is `min n (B 0 + 1)`, attained in both branches by
  `charged_horizon_sharp`.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* State type `S`, strict dominance `gt` and report map `report : S → Nat` are supplied;
  nothing says they model anything.
* Report-grounding of `gt` is a hypothesis (`Grounded`), as is the charging hypothesis.
* The finite report carrier is `{0, ..., n - 1}` in `Nat`, a chosen readout; no `Fintype`.
* No decidability assumption is used except in `finite_carrier_bound_exists`.

Restated. The legacy `rsi_impossible` form speaks of an infinite trajectory and a carrier
list with `DecidableEq`; here the finite-prefix form is the statement and the infinite
form follows by taking `f` and any `n`. The legacy bound `k <= card` of
`report_collision_horizon` holds but is not sharp: the sharp form is `k < n`
(`finite_carrier_bound`). The legacy `quantum_rsi_bounded_horizon` has the bound
`k <= min (card C) (B 0)` under a purification-step hypothesis; the version here charges
every improvement directly (no purification predicate) and the sharp budget part is
`k < B 0 + 1`, that is `k <= B 0`. No assumption that `B` never increases is used; the
legacy monotonicity hypothesis belongs to the omitted `lift_budget_*` lemmas.
The legacy `RsiTrajectory.dom_of_lt` is `chain_dominates`.

Left out: `succ_is_structurally_aligned` (an alignment countermodel for the legacy
`RelationallyAligned` notion, which differs from `Grounded`; it is not carried.
`grounding_necessary` corresponds to `growing_trajectory_is_not_report_grounded`); the purification-event count (`lift_budget_invariant`,
`lift_budget_exhaustion`, a reference result, with the Omega counterpart
`strict_refinement_count_lower_bound`); the legacy `NodupL` lemma (a duplicate of
`pigeonhole_inj_le`); the infinite-trajectory wrappers. Finite alphabet is not finite
history (`test_finite_alphabet_is_not_a_finite_unbounded_history`): a binary alphabet has
127 words of length at most 6 and unboundedly many finite words, so a finite report
alphabet bounds histories only if the report records the whole stored configuration.
This is prose here, not a theorem.

Negative fixtures. Grounding is needed in `finite_carrier_bound`: `grounding_necessary`
gives a relation that is irreflexive and transitive with one report value and improves at
every step. Sharpness of the bound: `finite_carrier_bound_sharp`, `carrier_binding_instance`,
`budget_binding_instance`.
-/

namespace OmegaCodex.ReportGroundedImprovement

/-- `gt` is grounded in `report`: replacing either argument by a state with the same
    report preserves `gt`. -/
def Grounded {S : Type} (report : S → Nat) (gt : S → S → Prop) : Prop :=
  ∀ a a' b b', report a = report a' → report b = report b' → gt a b → gt a' b'

/-- A chain improving at every step below `m` is improving between any two of its first
    `m + 1` states. -/
theorem chain_dominates {S : Type} (gt : S → S → Prop)
    (htrans : ∀ a b c, gt a b → gt b c → gt a c)
    (f : Nat → S) (m : Nat) (hstep : ∀ k, k < m → gt (f (k + 1)) (f k)) :
    ∀ j, j ≤ m → ∀ i, i < j → gt (f j) (f i) := by
  intro j
  induction j with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i j with hij | hij
    · exact htrans _ _ _ (hstep j (by omega)) (ih (by omega) i hij)
    · have : i = j := by omega
      subst this
      exact hstep i (by omega)

/-- Collision lemma: along a chain improving below `m`, a grounded irreflexive transitive
    `gt` forces pairwise different reports among the first `m + 1` states. -/
theorem report_collision {S : Type} (report : S → Nat) (gt : S → S → Prop)
    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → gt a c)
    (hg : Grounded report gt)
    (f : Nat → S) (m : Nat) (hstep : ∀ k, k < m → gt (f (k + 1)) (f k)) :
    ∀ i j, i < j → j ≤ m → report (f i) ≠ report (f j) := by
  intro i j hij hjm heq
  have h1 : gt (f j) (f i) := chain_dominates gt htrans f m hstep j hjm i hij
  exact hirr _ (hg (f j) (f i) (f i) (f i) heq.symm rfl h1)

/-- Finite carrier bound: with all reports below `n` and `gt` grounded, irreflexive and
    transitive, no trajectory improves at every step `k < n`. -/
theorem finite_carrier_bound {S : Type} (report : S → Nat) (gt : S → S → Prop)
    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → gt a c)
    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n)
    (f : Nat → S) :
    ¬ ∀ k, k < n → gt (f (k + 1)) (f k) := by
  intro hall
  have hle : n + 1 ≤ n :=
    OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le (n + 1) n
      (fun i => report (f i)) (fun x _ => hrep (f x)) (by
        intro x hx y hy hxy
        rcases Nat.lt_or_ge x y with h | h
        · exact absurd hxy (report_collision report gt hirr htrans hg f n hall x y h (by omega))
        · rcases Nat.lt_or_ge y x with h' | h'
          · exact absurd hxy.symm
              (report_collision report gt hirr htrans hg f n hall y x h' (by omega))
          · omega)
  omega

/-- Existence form of the bound: some step `k < n` fails to improve (bounded search,
    needs a decidable `gt`). -/
theorem finite_carrier_bound_exists {S : Type} (report : S → Nat) (gt : S → S → Prop)
    [DecidableRel gt]
    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → gt a c)
    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n)
    (f : Nat → S) :
    ∃ k, k < n ∧ ¬ gt (f (k + 1)) (f k) := by
  by_cases h : ∃ k, k < n ∧ ¬ gt (f (k + 1)) (f k)
  · exact h
  · exact absurd (fun k hk => if h' : gt (f (k + 1)) (f k) then h' else absurd ⟨k, hk, h'⟩ h)
      (finite_carrier_bound report gt hirr htrans hg n hrep f)

/-- The report order on `Nat` with reports `min x m`: `dom m a b` says the report of `b`
    is below the report of `a`. -/
def capReport (m x : Nat) : Nat := min x m

/-- Dominance by the capped report. -/
def capDom (m a b : Nat) : Prop := capReport m b < capReport m a

theorem capDom_grounded (m : Nat) : Grounded (capReport m) (capDom m) := by
  intro a a' b b' ha hb h
  unfold capDom at *
  omega

theorem capDom_irrefl (m : Nat) : ∀ a, ¬ capDom m a a := by
  intro a h
  unfold capDom at h
  omega

theorem capDom_trans (m : Nat) : ∀ a b c, capDom m a b → capDom m b c → capDom m a c := by
  intro a b c h1 h2
  unfold capDom at *
  omega

/-- Sharpness of the finite carrier bound, general in `n ≥ 1`: reports are below `n`,
    the relation is grounded, irreflexive and transitive, and the identity trajectory
    improves at every step `k + 1 < n`, so `n` cannot be replaced by `n - 1`. -/
theorem finite_carrier_bound_sharp (n : Nat) (hn : 1 ≤ n) :
    (∀ s, capReport (n - 1) s < n) ∧
    (∀ k, k + 1 < n → capDom (n - 1) (k + 1) k) ∧
    ¬ capDom (n - 1) n (n - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; unfold capReport; omega
  · intro k hk; unfold capDom capReport; omega
  · intro h; unfold capDom capReport at h; omega

/-- Budget horizon: if every improvement strictly lowers a `Nat` budget, some step
    `k < B 0 + 1` fails to improve. -/
theorem budget_horizon {S : Type} (gt : S → S → Prop) (f : Nat → S) (B : Nat → Nat)
    (hcharge : ∀ k, gt (f (k + 1)) (f k) → B (k + 1) < B k) :
    ¬ ∀ k, k < B 0 + 1 → gt (f (k + 1)) (f k) := by
  intro hall
  have key : ∀ j, j ≤ B 0 + 1 → B j + j ≤ B 0 := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hcharge j (hall j (by omega))
      omega
  have := key (B 0 + 1) (Nat.le_refl _)
  omega

/-- Charged horizon: grounded improvement over reports below `n`, every improvement
    charged to a strictly falling `Nat` budget. Some step `k < min n (B 0 + 1)` fails. -/
theorem charged_horizon {S : Type} (report : S → Nat) (gt : S → S → Prop)
    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → gt a c)
    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n)
    (f : Nat → S) (B : Nat → Nat)
    (hcharge : ∀ k, gt (f (k + 1)) (f k) → B (k + 1) < B k) :
    ¬ ∀ k, k < min n (B 0 + 1) → gt (f (k + 1)) (f k) := by
  intro hall
  rcases Nat.lt_or_ge (B 0 + 1) n with h | h
  · exact budget_horizon gt f B hcharge (fun k hk => hall k (by omega))
  · exact finite_carrier_bound report gt hirr htrans hg n hrep f (fun k hk => hall k (by omega))

/-- Both parts of the minimum are attained. For
    `m + 1 = min n (c + 1)` (which gives `m < n` and `m ≤ c`), the capped report dominance with the identity trajectory and
    the budget `c - k` has reports below `n`, every improvement is charged, and the
    trajectory improves at every step `k + 1 < min n (c + 1)`. -/
theorem charged_horizon_sharp (m n c : Nat)
    (h3 : m + 1 = min n (c + 1)) :
    (∀ s, capReport m s < n) ∧
    (∀ k, capDom m (k + 1) k → (c - (k + 1)) < c - k) ∧
    (∀ k, k + 1 < min n (c + 1) → capDom m (k + 1) k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; unfold capReport; omega
  · intro k hk; unfold capDom capReport at hk; omega
  · intro k hk; unfold capDom capReport; omega

/-- Carrier binding: carrier size 4, budget start 10; the minimum is 4, the carrier. -/
theorem carrier_binding_instance :
    (∀ s, capReport 3 s < 4) ∧
    (∀ k, capDom 3 (k + 1) k → (10 - (k + 1)) < 10 - k) ∧
    (∀ k, k + 1 < min 4 (10 + 1) → capDom 3 (k + 1) k) ∧
    min 4 (10 + 1) = 4 :=
  ⟨(charged_horizon_sharp 3 4 10 (by decide)).1,
   (charged_horizon_sharp 3 4 10 (by decide)).2.1,
   (charged_horizon_sharp 3 4 10 (by decide)).2.2, by decide⟩

/-- Budget binding: carrier size 10, budget start 3; the minimum is 4, the budget. -/
theorem budget_binding_instance :
    (∀ s, capReport 3 s < 10) ∧
    (∀ k, capDom 3 (k + 1) k → (3 - (k + 1)) < 3 - k) ∧
    (∀ k, k + 1 < min 10 (3 + 1) → capDom 3 (k + 1) k) ∧
    min 10 (3 + 1) = 4 :=
  ⟨(charged_horizon_sharp 3 10 3 (by decide)).1,
   (charged_horizon_sharp 3 10 3 (by decide)).2.1,
   (charged_horizon_sharp 3 10 3 (by decide)).2.2, by decide⟩

/-- Grounding is necessary: with one report value, `gt y x := x < y` on `Nat` and the
    identity trajectory, `gt` is irreflexive and transitive and every step improves, but
    `gt` is not grounded in the constant report. -/
theorem grounding_necessary :
    (∀ s : Nat, (fun _ : Nat => 0) s < 1) ∧
    (∀ a : Nat, ¬ (fun y x : Nat => x < y) a a) ∧
    (∀ a b c : Nat, (fun y x : Nat => x < y) a b → (fun y x : Nat => x < y) b c →
        (fun y x : Nat => x < y) a c) ∧
    (∀ k : Nat, (fun y x : Nat => x < y) (id (k + 1)) (id k)) ∧
    ¬ Grounded (fun _ : Nat => 0) (fun y x : Nat => x < y) := by
  refine ⟨fun _ => by show 0 < 1; decide, ?_, ?_, ?_, ?_⟩
  · intro a h; omega
  · intro a b c h1 h2; omega
  · intro k; show k < k + 1; omega
  · intro hg
    have := hg 1 0 0 0 rfl rfl (by decide)
    exact absurd this (by decide)

end OmegaCodex.ReportGroundedImprovement
