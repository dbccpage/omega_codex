import WitnessedDifference.ComponentReports

/-!
# Prefix versus endpoint admissibility for signed Int histories

Sources (read-only, pinned). LGGR (local_green_global_red_lggr) at
`0b026fac77076df047bcc77f2dfd6533d9e91f11`, read in full:
`lean4/LggrVIII.lean` (namespace `LggrVIII`: `historyEndpoint`, `EndpointBounded`,
`PrefixBounded`, `historyEndpoint_mem`, `prefix_implies_endpoint`,
`online_prefix_strictly_stronger_than_endpoint`, `prefix_violation_monotonicity`,
`unsignedStepMagnitudes`, `unsignedHistoryReport`, `endpointHistoryQuery`,
`streaming_unsigned_report_collision`, `stepDiffs`, `sumInt`, `streaming_chain_telescoping`,
`cross_branch_audit_splice_budget_breach`, `multi_stage_gluing_associativity_and_defect_bound`,
`coarsened_macro_stage_masks_internal_prefix_breach`, `openChainD0`, `cycleD1`,
`lossyChordDrop`, `streaming_transport_projection_vs_retraction`,
`non_injective_projection_blocks_retraction`, `streaming_observer_fiber_minimax_monotonicity`;
the first 551 lines agree with
`papers/080_lggr_viii_online_streaming_discovery_and_runtime_gluing/lean4/LggrVIII.lean` except for
the forward-cycle orientation of `incremental_cycle_closure_obstruction`, which is not carried),
and `lean4/LggrVII.lean`, identical to
`papers/070_lggr_vii_projection_residuals_and_witness_composition/lean4/LggrVII.lean` (namespace
`LggrVII`: `LocalStepsBounded`, `EndpointBounded`, `EveryPrefixBounded3`,
`local_steps_do_not_imply_endpoint_bound`, `every_prefix_strictly_stronger_than_endpoint`,
`unsignedTwoStepReport`, `endpointQueryBool`, `unsigned_report_collision_good_vs_bad`,
`observer_fiber_two_point_minimax`). This module is a Lean 4.33 core-only reconstruction from
the statements, not a copy.

Layer: formal distinction (prefix admissibility, endpoint admissibility, step admissibility
and checkpoint audits are different predicates on the same histories, with decided
separations) together with structural obstruction (no decoder of the endpoint verdict from
the unsigned step report; no left inverse of the chord drop). It is not an operational
specification of any monitor and not a performed witnessing.

Content, by Lean name.
* Histories are `List Int`; `endpoint` is the last state; `EndpointBounded B H` and
  `PrefixBounded B H` compare the last state, resp. every visited state, with the start state
  (both `True` on the empty history, as in the legacy).
* `prefix_implies_endpoint` (for every `B` and `H`), `endpoint_not_implies_prefix`
  (`[0, 1, 2, 1]`, `B = 1`), and `prefixBounded_iff_every_prefix_endpoint` (prefix
  admissibility is endpoint admissibility of every prefix `x0 :: xs.take k`), with the helpers
  `endpoint_mem`, `endpoint_take_mem`, `mem_endpoint_take`.
* Early stopping: `prefix_breach_persists` (a prefix breach of `H` is a prefix breach of every
  `H ++ H'`) and `endpoint_breach_not_persistent` (`[0, 2]` breaks `B = 1`, `[0, 2, 1]` meets it).
* Steps: `StepsBounded`, `steps_endpoint_bound` (`|x_end - x0| <= (number of steps) * B`),
  `steps_not_endpoint` (`[0, 1, 2]`, `B = 1`: steps meet the budget, the endpoint drift is `2`,
  equal to the bound), `rampTail` and `steps_endpoint_bound_attained` (the unit ramp
  `0, 1, ..., n` attains the bound `n * 1` at every length `n`). Splicing: `endpoint_splice`, `splice_endpoint_add` (budgets add),
  `splice_breach` (`[0, 2]` and `[2, 4]` meet `B = 3`, `[0, 2, 4]` does not).
* Reports: `unsignedReport`, `signedReport`, `sumInt`, `endpointQuery`;
  `unsigned_report_collision` (`[0, 1, 0]` and `[0, 1, 2]`, report `[1, 1]`, verdicts at
  `B = 1` differ), `unsigned_report_not_fiber_constant` (a `ComponentReports.Collision`, and
  not `ComponentReports.FiberConstant`), `sum_signedSteps` (telescoping),
  `signed_report_fiber_constant` (for `0 <= B` the signed report decides the verdict),
  `signed_report_negative_budget` (the hypothesis `0 <= B` is needed under the empty-history
  convention: for `B < 0` every non-empty history has verdict `false`, so the only countermodel
  is `[]` against `[0]`).
* Checkpoint audits: `stateAt`, `CheckpointBounded B H idx` (only the states at the listed
  indices are audited), `prefix_implies_checkpoint`, `checkpoint_cover_implies_prefix` (an
  index list covering every position gives prefix admissibility), with `stateAt_mem_or_default`
  and `mem_stateAt`; `coarsened_stage_masks_breach` (`[0, 1, 3, 1]`, `B = 2`, indices `1, 3`)
  and `regrouping_prefix_scope` (stage deltas `2, 2, -2`, history `[0, 2, 4, 2]`, `B = 2`).
* Chord drop: `TriExact`, `ChainExact`, `chordDrop`; `triExact_iff` (a triangle cochain
  `(h01, h12, h02)` is a coboundary iff `h01 + h12 = h02`), `chainExact_all`,
  `chord_drop_masks`, `chord_drop_exactness_collision`, `chord_drop_no_left_inverse`.

Admissions, by name.
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: histories are `List Int` (integer states only; rational data would need
  cleared denominators, and no real-valued claim is made); a triangle cochain is
  `Int × Int × Int` with edges `0->1`, `1->2`, `0->2`.
* Supplied data: the budget `B`, the index list `idx` of a checkpoint audit, and the
  reports (unsigned step magnitudes; signed steps without the start state).
* `|.|` is `ComponentReports.qabs`; the endpoint verdict is the Bool `decide` of
  `EndpointBounded`, with the `Decidable` instances defined here; `DecidableEq` on `Int` and
  `List Int` for the decided fixtures.
* The empty history is admissible for every predicate and has verdict `true` (legacy
  convention); it is the countermodel for a negative budget.

Bounds. `steps_endpoint_bound` is the only bound. TASK: bound the endpoint drift
`|x_end - x0|` of a history from per-step information. COMPARISON CLASS: every `Int` history
`x0 :: xs` all of whose consecutive differences have magnitude at most `B`. COST MEASURE: the
endpoint drift. The bound `xs.length * B` is attained with `B = 1` at every length `n` by the
ramp `0, 1, ..., n` (`steps_endpoint_bound_attained`; `steps_not_endpoint` is the case `n = 2`);
attainment for other budgets is not stated. No minimum is claimed.

Negative fixtures (all by `decide` or explicit witnesses): `endpoint_not_implies_prefix`,
`endpoint_breach_not_persistent`, `steps_not_endpoint`, `splice_breach`,
`unsigned_report_collision`, `unsigned_report_not_fiber_constant`,
`signed_report_negative_budget`, `coarsened_stage_masks_breach`, `regrouping_prefix_scope`,
`chord_drop_masks`, `chord_drop_exactness_collision`, `chord_drop_no_left_inverse`.

Differences from the legacy. (1) The legacy three-state `LocalStepsBounded` and four-state
`EveryPrefixBounded3` are restated on lists of any length (`StepsBounded`,
`prefixBounded_iff_every_prefix_endpoint`); the step-to-endpoint bound
`steps_endpoint_bound` and the additive splice bound `splice_endpoint_add` are added as the
positive side of the two legacy countermodels. (2) The legacy splice uses bare deltas
`2, 2` with `B = 3`; here they are the stage histories `[0, 2]`, `[2, 4]`. (3) The legacy
"non-associativity of thresholded gluing" on deltas `2, 2, -2` is restated as a prefix-scope
effect: signed sums are associative, and the two groupings differ only in which drifts they
audit. The legacy right grouping `d1 + (d2 + d3)` checks `|d2 + d3| <= B` (the drift `x3 - x1`,
relative to `x1`) and `|d1 + d2 + d3| <= B`; it is modelled here as the checkpoint audit at
indices `1, 3` relative to `x0` (`regrouping_prefix_scope`), not as the legacy check itself. The
associativity laws of `+` and `&&` are not restated: they are core `Int.add_assoc` and
`Bool.and_assoc`.
(4) The legacy coarsened macro step on four named states becomes the checkpoint audit
`CheckpointBounded` for any index list, with the covering criterion
`checkpoint_cover_implies_prefix`. (5) The legacy collision predicate is replaced by
`ComponentReports.Collision` and `FiberConstant`; the signed-report contrast
`signed_report_fiber_constant` and its budget countermodel are added. (6) The legacy chord
drop checks `cycleD1 1 1 1 != 0` and `openChainD0 0 1 2 = (1, 1)`; here exactness is the
existence of a potential, characterised by `triExact_iff`. The generic retraction-reflects-
repair law is on main as `CochainTransport.retraction_reflects_repair` and is cited, not
restated; `chord_drop_no_left_inverse` states that the chord drop is outside its hypotheses.
Not carried: the two-point fiber minimax (`LggrVII.observer_fiber_two_point_minimax`) and its
online monotonicity, which are on main as `FiberMinimaxAcceptor.pair_floor`,
`attained_fiber_minimax`, `addObs_spread_mono` and `ComponentReports.fiber_diameter_le`; the
generic left-inverse obstruction for an arbitrary non-injective map; the cycle closure and
L1 residual theorems; the forward-cycle orientation variant; all other LggrVIII sections.
Spec bookkeeping: the content of the second planned target `HistoryAudit.lean` (coarsening,
chord-drop masking, two-point minimax) is merged into this module; its minimax item is the one
found on main.
The predicate here is unrelated to `GuardedScheduleTopology.PrefixSafe`, a supply count on
start/finish words.
-/

namespace WitnessedDifference.PrefixEndpointAdmissibility

open WitnessedDifference.ComponentReports (qabs Collision FiberConstant)

/-! ## 1. Histories, endpoint and prefix admissibility -/

/-- The last state of a history (`0` on the empty history, which is never read). -/
def endpoint : List Int → Int
  | [] => 0
  | [x] => x
  | _ :: y :: ys => endpoint (y :: ys)

/-- Endpoint admissibility: the last state is within `B` of the start state. -/
def EndpointBounded (B : Int) : List Int → Prop
  | [] => True
  | x0 :: xs => qabs (endpoint (x0 :: xs) - x0) ≤ B

/-- Prefix admissibility: every visited state is within `B` of the start state. -/
def PrefixBounded (B : Int) : List Int → Prop
  | [] => True
  | x0 :: xs => ∀ x, x ∈ x0 :: xs → qabs (x - x0) ≤ B

instance decEndpointBounded (B : Int) : (H : List Int) → Decidable (EndpointBounded B H)
  | [] => isTrue True.intro
  | x0 :: xs => inferInstanceAs (Decidable (qabs (endpoint (x0 :: xs) - x0) ≤ B))

instance decPrefixBounded (B : Int) : (H : List Int) → Decidable (PrefixBounded B H)
  | [] => isTrue True.intro
  | x0 :: xs => inferInstanceAs (Decidable (∀ x, x ∈ x0 :: xs → qabs (x - x0) ≤ B))

/-- The endpoint of a non-empty history is one of its states. -/
theorem endpoint_mem : ∀ (x0 : Int) (xs : List Int), endpoint (x0 :: xs) ∈ x0 :: xs
  | _, [] => List.Mem.head []
  | x0, y :: ys => List.Mem.tail x0 (endpoint_mem y ys)

/-- Prefix admissibility implies endpoint admissibility, for every budget and history. -/
theorem prefix_implies_endpoint (B : Int) :
    ∀ H : List Int, PrefixBounded B H → EndpointBounded B H
  | [], _ => True.intro
  | x0 :: xs, h => h _ (endpoint_mem x0 xs)

/-- The converse fails: the excursion `[0, 1, 2, 1]` with `B = 1` ends within the budget and
visits the state `2` outside it. -/
theorem endpoint_not_implies_prefix :
    EndpointBounded 1 [0, 1, 2, 1] ∧ ¬ PrefixBounded 1 [0, 1, 2, 1] := by
  decide

/-- The endpoint of the prefix `x0 :: xs.take k` is a state of `x0 :: xs`. -/
theorem endpoint_take_mem : ∀ (x0 : Int) (xs : List Int) (k : Nat),
    endpoint (x0 :: xs.take k) ∈ x0 :: xs
  | x0, [], k => by cases k <;> exact List.Mem.head []
  | x0, _ :: _, 0 => List.Mem.head _
  | x0, y :: ys, k + 1 => List.Mem.tail x0 (endpoint_take_mem y ys k)

/-- Every state of `x0 :: xs` is the endpoint of some prefix `x0 :: xs.take k`. -/
theorem mem_endpoint_take : ∀ (x0 : Int) (xs : List Int) (x : Int),
    x ∈ x0 :: xs → ∃ k, endpoint (x0 :: xs.take k) = x
  | _, _, _, List.Mem.head _ => ⟨0, rfl⟩
  | _, y :: ys, x, List.Mem.tail _ hx =>
      let ⟨k, hk⟩ := mem_endpoint_take y ys x hx
      ⟨k + 1, hk⟩

/-- Prefix admissibility is endpoint admissibility of every prefix `x0 :: xs.take k`. -/
theorem prefixBounded_iff_every_prefix_endpoint (B x0 : Int) (xs : List Int) :
    PrefixBounded B (x0 :: xs) ↔ ∀ k : Nat, EndpointBounded B (x0 :: xs.take k) := by
  constructor
  · intro h k
    exact h _ (endpoint_take_mem x0 xs k)
  · intro h x hx
    obtain ⟨k, hk⟩ := mem_endpoint_take x0 xs x hx
    have := h k
    rw [← hk]
    exact this

/-! ## 2. Early stopping: prefix breaches persist, endpoint breaches do not -/

/-- A prefix breach persists under every extension `H ++ H'`, so stopping at the first
prefix breach is sound. -/
theorem prefix_breach_persists (B : Int) (H H' : List Int) (hv : ¬ PrefixBounded B H) :
    ¬ PrefixBounded B (H ++ H') := by
  cases H with
  | nil => exact absurd True.intro hv
  | cons x0 xs =>
    intro hext
    apply hv
    intro x hx
    exact hext x (List.mem_append_left H' hx)

/-- An endpoint breach does not persist: `[0, 2]` breaks `B = 1` at its endpoint and the
extension `[0, 2, 1]` meets it again, so stopping at an endpoint breach is unsound. -/
theorem endpoint_breach_not_persistent :
    ¬ EndpointBounded 1 [0, 2] ∧ EndpointBounded 1 ([0, 2] ++ [1]) := by
  decide

/-! ## 3. Step bounds versus the endpoint, and splicing -/

/-- Step admissibility: every consecutive difference has magnitude at most `B`. -/
def StepsBounded (B : Int) : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => qabs (y - x) ≤ B ∧ StepsBounded B (y :: ys)

instance decStepsBounded (B : Int) : (H : List Int) → Decidable (StepsBounded B H)
  | [] => isTrue True.intro
  | [_] => isTrue True.intro
  | x :: y :: ys =>
      have : Decidable (StepsBounded B (y :: ys)) := decStepsBounded B (y :: ys)
      inferInstanceAs (Decidable (qabs (y - x) ≤ B ∧ StepsBounded B (y :: ys)))

/-- Step bounds give an endpoint bound that grows with the number of steps:
`|x_end - x0| ≤ (number of steps) * B`. -/
theorem steps_endpoint_bound (B : Int) : ∀ (x0 : Int) (xs : List Int),
    StepsBounded B (x0 :: xs) → qabs (endpoint (x0 :: xs) - x0) ≤ (xs.length : Int) * B
  | x0, [], _ => by
    show qabs (x0 - x0) ≤ ((0 : Nat) : Int) * B
    rw [Int.ofNat_zero, Int.zero_mul]
    unfold qabs
    split <;> omega
  | x0, y :: ys, h => by
    have ih := steps_endpoint_bound B y ys h.2
    have h1 := h.1
    show qabs (endpoint (y :: ys) - x0) ≤ ((ys.length + 1 : Nat) : Int) * B
    rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    unfold qabs at *
    split <;> split at ih <;> split at h1 <;> omega

/-- Step bounds do not give the same endpoint bound: `[0, 1, 2]` has both steps of size `1`
and endpoint drift `2`, so `B = 1` fails at the endpoint; the drift equals the bound
`2 * 1` of `steps_endpoint_bound`. -/
theorem steps_not_endpoint :
    StepsBounded 1 [0, 1, 2] ∧ ¬ EndpointBounded 1 [0, 1, 2] ∧
      qabs (endpoint [0, 1, 2] - 0) = 2 := by
  decide

/-- The unit ramp `b, b + 1, ..., b + n - 1` (the states after the start). -/
def rampTail (b : Int) : Nat → List Int
  | 0 => []
  | n + 1 => b :: rampTail (b + 1) n

theorem ramp_steps_endpoint : ∀ (n : Nat) (a : Int),
    StepsBounded 1 (a :: rampTail (a + 1) n) ∧ endpoint (a :: rampTail (a + 1) n) = a + n ∧
      (rampTail (a + 1) n).length = n
  | 0, a => ⟨True.intro, by show a = a + ((0 : Nat) : Int); omega, rfl⟩
  | n + 1, a => by
    have ih := ramp_steps_endpoint n (a + 1)
    refine ⟨⟨?_, ih.1⟩, ?_, ?_⟩
    · show qabs (a + 1 - a) ≤ 1
      unfold qabs
      split <;> omega
    · show endpoint ((a + 1) :: rampTail (a + 1 + 1) n) = a + ((n + 1 : Nat) : Int)
      rw [ih.2.1, Int.natCast_add, Int.ofNat_one]
      omega
    · show (rampTail (a + 1 + 1) n).length + 1 = n + 1
      rw [ih.2.2]

/-- The step bound is attained at every length: the ramp `0, 1, ..., n` has `n` steps of
size `1` and endpoint drift `n`. -/
theorem steps_endpoint_bound_attained (n : Nat) :
    StepsBounded 1 (0 :: rampTail 1 n) ∧ (rampTail 1 n).length = n ∧
      qabs (endpoint (0 :: rampTail 1 n) - 0) = (n : Int) := by
  have h : StepsBounded 1 (0 :: rampTail 1 n) ∧ endpoint (0 :: rampTail 1 n) = 0 + n ∧
      (rampTail 1 n).length = n := ramp_steps_endpoint n 0
  refine ⟨h.1, h.2.2, ?_⟩
  rw [h.2.1]
  unfold qabs
  split <;> omega

/-- The endpoint of a spliced history `x0 :: (xs ++ ys)` is the endpoint of the second
history started at the endpoint of the first. -/
theorem endpoint_splice : ∀ (x0 : Int) (xs ys : List Int),
    endpoint (x0 :: (xs ++ ys)) = endpoint (endpoint (x0 :: xs) :: ys)
  | _, [], _ => rfl
  | _, y :: zs, ys => endpoint_splice y zs ys

/-- Endpoint budgets add under splicing: if the first history meets `B1` and the second,
started at the first endpoint, meets `B2`, the spliced history meets `B1 + B2`. -/
theorem splice_endpoint_add (B1 B2 x0 : Int) (xs ys : List Int)
    (h1 : EndpointBounded B1 (x0 :: xs))
    (h2 : EndpointBounded B2 (endpoint (x0 :: xs) :: ys)) :
    EndpointBounded (B1 + B2) (x0 :: (xs ++ ys)) := by
  show qabs (endpoint (x0 :: (xs ++ ys)) - x0) ≤ B1 + B2
  rw [endpoint_splice]
  have a : qabs (endpoint (x0 :: xs) - x0) ≤ B1 := h1
  have b : qabs (endpoint (endpoint (x0 :: xs) :: ys) - endpoint (x0 :: xs)) ≤ B2 := h2
  unfold qabs at *
  split <;> split at a <;> split at b <;> omega

/-- A common budget is not kept under splicing: stage histories `[0, 2]` and `[2, 4]` each
meet `B = 3`, the spliced `[0, 2, 4]` does not. -/
theorem splice_breach :
    EndpointBounded 3 [0, 2] ∧ EndpointBounded 3 [2, 4] ∧ ¬ EndpointBounded 3 [0, 2, 4] := by
  decide

/-! ## 4. Step reports: the unsigned report collides, the signed report decides -/

/-- Consecutive step magnitudes from a start state. -/
def unsignedSteps : Int → List Int → List Int
  | _, [] => []
  | x, y :: ys => qabs (y - x) :: unsignedSteps y ys

/-- The unsigned step report of a history. -/
def unsignedReport : List Int → List Int
  | [] => []
  | x0 :: xs => unsignedSteps x0 xs

/-- Consecutive signed differences from a start state. -/
def signedSteps : Int → List Int → List Int
  | _, [] => []
  | x, y :: ys => (y - x) :: signedSteps y ys

/-- The signed step report of a history. -/
def signedReport : List Int → List Int
  | [] => []
  | x0 :: xs => signedSteps x0 xs

/-- Sum of an Int list. -/
def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

/-- The endpoint query at budget `B`, as a Bool verdict. -/
def endpointQuery (B : Int) (H : List Int) : Bool := decide (EndpointBounded B H)

/-- `[0, 1, 0]` and `[0, 1, 2]` have the same unsigned report `[1, 1]` and different endpoint
verdicts at `B = 1`. -/
theorem unsigned_report_collision :
    unsignedReport [0, 1, 0] = [1, 1] ∧ unsignedReport [0, 1, 2] = [1, 1] ∧
      endpointQuery 1 [0, 1, 0] = true ∧ endpointQuery 1 [0, 1, 2] = false := by
  decide

/-- Hence the endpoint verdict is not a function of the unsigned report (a `Collision` in
the sense of `ComponentReports`, so no decoder exists). -/
theorem unsigned_report_not_fiber_constant :
    Collision unsignedReport (endpointQuery 1) ∧
      ¬ FiberConstant unsignedReport (endpointQuery 1) := by
  refine ⟨⟨[0, 1, 0], [0, 1, 2], by decide, by decide⟩, ?_⟩
  intro h
  have e := h [0, 1, 0] [0, 1, 2] (by decide)
  exact absurd e (by decide)

/-- Telescoping: the signed steps sum to the endpoint drift. -/
theorem sum_signedSteps : ∀ (x0 : Int) (xs : List Int),
    sumInt (signedSteps x0 xs) = endpoint (x0 :: xs) - x0
  | x0, [] => by
    show (0 : Int) = x0 - x0
    omega
  | x0, y :: ys => by
    have ih := sum_signedSteps y ys
    show (y - x0) + sumInt (signedSteps y ys) = endpoint (y :: ys) - x0
    omega

/-- The signed report decides the endpoint verdict for every nonnegative budget. -/
theorem signed_report_fiber_constant (B : Int) (hB : 0 ≤ B) :
    FiberConstant signedReport (endpointQuery B) := by
  have single : ∀ y0 : Int, endpointQuery B [y0] = true := by
    intro y0
    show decide (qabs (y0 - y0) ≤ B) = true
    apply decide_eq_true
    unfold qabs
    split <;> omega
  intro H H' hsame
  cases H with
  | nil =>
    cases H' with
    | nil => rfl
    | cons y0 ys =>
      cases ys with
      | nil => exact (single y0).symm
      | cons z zs => exact absurd hsame (by intro e; cases e)
  | cons x0 xs =>
    cases H' with
    | nil =>
      cases xs with
      | nil => exact single x0
      | cons z zs => exact absurd hsame (by intro e; cases e)
    | cons y0 ys =>
      have hs : signedSteps x0 xs = signedSteps y0 ys := hsame
      have hd : endpoint (x0 :: xs) - x0 = endpoint (y0 :: ys) - y0 := by
        rw [← sum_signedSteps, ← sum_signedSteps, hs]
      show decide (qabs (endpoint (x0 :: xs) - x0) ≤ B) =
        decide (qabs (endpoint (y0 :: ys) - y0) ≤ B)
      rw [hd]

/-- The nonnegative budget is needed under the empty-history convention: `[]` and `[0]` share the signed report `[]` and
differ on the endpoint verdict at `B = -1`. -/
theorem signed_report_negative_budget :
    signedReport [] = signedReport [0] ∧ endpointQuery (-1) [] = true ∧
      endpointQuery (-1) [0] = false := by
  decide

/-! ## 5. Checkpoint coarsening masks interior breaches -/

/-- The state at index `i`, with the default `d` past the end. -/
def stateAt (d : Int) : List Int → Nat → Int
  | [], _ => d
  | y :: _, 0 => y
  | _ :: ys, n + 1 => stateAt d ys n

/-- Checkpoint admissibility: only the states at the listed indices are compared with the
start state (a coarsened audit). -/
def CheckpointBounded (B : Int) (H : List Int) (idx : List Nat) : Prop :=
  match H with
  | [] => True
  | x0 :: xs => ∀ i, i ∈ idx → qabs (stateAt x0 (x0 :: xs) i - x0) ≤ B

instance decCheckpointBounded (B : Int) (H : List Int) (idx : List Nat) :
    Decidable (CheckpointBounded B H idx) :=
  match H with
  | [] => isTrue True.intro
  | x0 :: xs =>
      inferInstanceAs (Decidable (∀ i, i ∈ idx → qabs (stateAt x0 (x0 :: xs) i - x0) ≤ B))

theorem stateAt_mem_or_default (d : Int) : ∀ (L : List Int) (i : Nat),
    stateAt d L i ∈ L ∨ stateAt d L i = d
  | [], _ => Or.inr rfl
  | _ :: _, 0 => Or.inl (List.Mem.head _)
  | y :: ys, n + 1 =>
      match stateAt_mem_or_default d ys n with
      | Or.inl h => Or.inl (List.Mem.tail y h)
      | Or.inr h => Or.inr h

theorem mem_stateAt (d : Int) : ∀ (L : List Int) (x : Int),
    x ∈ L → ∃ i, i < L.length ∧ stateAt d L i = x
  | _ :: _, _, List.Mem.head _ => ⟨0, Nat.zero_lt_succ _, rfl⟩
  | _ :: ys, x, List.Mem.tail _ hx =>
      let ⟨i, hi, he⟩ := mem_stateAt d ys x hx
      ⟨i + 1, Nat.succ_lt_succ hi, he⟩

/-- Prefix admissibility implies every checkpoint audit, for every index list. -/
theorem prefix_implies_checkpoint (B : Int) (H : List Int) (idx : List Nat)
    (h : PrefixBounded B H) : CheckpointBounded B H idx := by
  cases H with
  | nil => exact True.intro
  | cons x0 xs =>
    intro i _
    cases stateAt_mem_or_default x0 (x0 :: xs) i with
    | inl hm => exact h _ hm
    | inr he => rw [he]; exact h x0 (List.Mem.head _)

/-- A checkpoint audit whose index list covers every position is prefix admissibility. -/
theorem checkpoint_cover_implies_prefix (B : Int) (H : List Int) (idx : List Nat)
    (hcover : ∀ i, i < H.length → i ∈ idx) (h : CheckpointBounded B H idx) :
    PrefixBounded B H := by
  cases H with
  | nil => exact True.intro
  | cons x0 xs =>
    intro x hx
    obtain ⟨i, hi, he⟩ := mem_stateAt x0 (x0 :: xs) x hx
    have := h i (hcover i hi)
    rw [he] at this
    exact this

/-- Coarsening steps 2 and 3 into one macro step: `[0, 1, 3, 1]` with `B = 2` passes the
audit at indices `1, 3` and breaks the prefix bound at index `2`. -/
theorem coarsened_stage_masks_breach :
    CheckpointBounded 2 [0, 1, 3, 1] [1, 3] ∧ ¬ PrefixBounded 2 [0, 1, 3, 1] := by
  decide

/-- Prefix-scope effect of regrouping: stage deltas `2, 2, -2` give the history
`[0, 2, 4, 2]`. The grouping `2 + (2 + -2)` is modelled here as the checkpoint audit at
indices `1, 3` (relative to the start; the legacy inner check `|d2 + d3|` is relative to `x1`)
and passes `B = 2`; the left-prefix grouping also audits the state `4` after stage 2 and
fails; the endpoint meets the budget. -/
theorem regrouping_prefix_scope :
    CheckpointBounded 2 [0, 2, 4, 2] [1, 3] ∧ ¬ CheckpointBounded 2 [0, 2, 4, 2] [1, 2, 3] ∧
      EndpointBounded 2 [0, 2, 4, 2] := by
  decide

/-! ## 6. Dropping the chord masks a triangle obstruction -/

/-- A triangle 1-cochain `(h01, h12, h02)` is exact: it is the coboundary of some vertex
potential. -/
def TriExact (h : Int × Int × Int) : Prop :=
  ∃ x0 x1 x2 : Int, x1 - x0 = h.1 ∧ x2 - x1 = h.2.1 ∧ x2 - x0 = h.2.2

/-- An open-chain 1-cochain `(h01, h12)` is exact. -/
def ChainExact (e : Int × Int) : Prop :=
  ∃ x0 x1 x2 : Int, x1 - x0 = e.1 ∧ x2 - x1 = e.2

/-- The projection that drops the chord `h02`. -/
def chordDrop (h : Int × Int × Int) : Int × Int := (h.1, h.2.1)

/-- A triangle cochain is exact iff its circulation vanishes. -/
theorem triExact_iff (h : Int × Int × Int) : TriExact h ↔ h.1 + h.2.1 = h.2.2 := by
  constructor
  · rintro ⟨x0, x1, x2, a, b, c⟩
    omega
  · intro e
    exact ⟨0, h.1, h.1 + h.2.1, by omega, by omega, by omega⟩

/-- Every open-chain cochain is exact. -/
theorem chainExact_all (e : Int × Int) : ChainExact e :=
  ⟨0, e.1, e.1 + e.2, by omega, by omega⟩

/-- The non-exact `(1, 1, 1)` is sent to the exact `(1, 1)`, and it collides with the exact
`(1, 1, 2)`. -/
theorem chord_drop_masks :
    ¬ TriExact (1, 1, 1) ∧ ChainExact (chordDrop (1, 1, 1)) ∧ TriExact (1, 1, 2) ∧
      chordDrop (1, 1, 1) = chordDrop (1, 1, 2) := by
  refine ⟨?_, chainExact_all _, (triExact_iff _).mpr (by decide), rfl⟩
  intro hx
  have := (triExact_iff _).mp hx
  exact absurd this (by decide)

/-- Exactness is not a function of the chord-dropped report. -/
theorem chord_drop_exactness_collision :
    Collision chordDrop (fun h : Int × Int × Int => decide (h.1 + h.2.1 = h.2.2)) :=
  ⟨(1, 1, 1), (1, 1, 2), rfl, by decide⟩

/-- The chord drop has no left inverse. -/
theorem chord_drop_no_left_inverse :
    ¬ ∃ G : Int × Int → Int × Int × Int, ∀ h, G (chordDrop h) = h := by
  rintro ⟨G, hG⟩
  have a := hG (1, 1, 1)
  have b := hG (1, 1, 2)
  have hc : chordDrop (1, 1, 1) = chordDrop (1, 1, 2) := rfl
  rw [hc, b] at a
  exact absurd a (by decide)

end WitnessedDifference.PrefixEndpointAdmissibility
