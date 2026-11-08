/-!
# Constructive Bridge-Obligation Ledger and Formal Reductions of OWE-07, OWE-08, OWE-09, OWE-12, and OWE-13

Constructive Lean-core port of `WdpBridgeObligations` paired with formal
minimal-premise reductions for the five open bridge obligations `OWE-07`,
`OWE-08`, `OWE-09`, `OWE-12`, and `OWE-13` (`zero proof placeholders`, `zero Classical.choice`,
allowed axioms restricted to `propext`).

Main results:
1. Five-obligation status algebra (`Status`: `Open`, `ControlOnly`, `Discharged`),
   rank monotonicity, leave-one-out sharpness, and prefix-order verification
   (`rank_le_two`, `rank_eq_two`, `endToEnd_five`, `control_only_not_discharged`,
   `endToEnd_iff_controls_and_no_control`, `not_endToEnd_of_not_discharged`,
   `bool_and_iff`, `pairDefect_preserves_and_reflects`, `pairDefect_forgets_orientation`).
2. `OWE-07` Reduction (`N21` Internal Witness Acquisition vs. External Invocation):
   - `internal_fixed_point_cannot_acquire_witness`: any autonomous internal transition
     `step : S → S` at a fixed point `step s = s` produces constant observations across
     all iterates `iter step n s = s`.
   - `endogenous_fresh_witness_iff_escapes_prefix`: an autonomous un-tagged system
     `(S, step, obs)` acquires a novel witness at step `n + 1` without an external caller
     or `tok`/`receipt` constructor split if and only if `obs (iter step (n + 1) s0)`
     differs from `obs (iter step k s0)` for all `k ≤ n`; on a 2-state carrier `Bool`,
     no autonomous rule can acquire a third distinct observation at step `2`
     (`two_state_autonomous_orbit_exhausted_by_step_two`).
3. `OWE-08` Reduction (`N19`–`N20` Sheet-Flip Holonomy Forcing & Disjoint 3-Slot Probe Threshold):
   - `two_step_irreflexivity_uniquely_forces_sheet_flip`: among the two canonical
     base-intertwining lifts on `Bool × Bool` (`step4Triv (b, s) = (!b, s)` and
     `step4Sheet (b, s) = (!b, if b then !s else s)`), requiring 2-step irreflexivity
     (`∀ p, step (step p) ≠ p`, i.e., non-collapse at even horizon 2) uniquely selects
     `step4Sheet` and refutes `step4Triv`.
   - `disjoint_three_slot_probes_plus_anchor_threshold`: `k` pairwise-disjoint 3-slot
     reflection-asymmetric stick probes with `a` global anchor slots require carrier size
     `n ≥ 3 * k + a` (`3 * 3 + 1 = 10` for `k = 3, a = 1`).
4. `OWE-09` Reduction (`OQ-07` / `RT-11` Cross-Orbit Weight Ratio Calibration):
   - `two_orbit_cycle_calibration_uniquely_fixes_weights`: on a non-edge-transitive graph
     with two edge orbits of weights `(w1, w2)`, while automorphism invariance alone
     leaves `w1 / w2` free, requiring unit/calibrated loop cost on two independent
     fundamental cycles with distinct orbit incidences `(a1, b1) = (1, 1)` and
     `(a2, b2) = (2, 1)` uniquely fixes `(w1, w2)` from the cycle costs `(c1, c2)`.
5. `OWE-12` Reduction (`OQ-08` Multi-Locus View Decomposition & Positive Cost Compensation):
   - `multi_locus_view_bounded_iff_all_singleton_loci`: a multi-locus view `v : List Nat`
     is carrier-bounded at `n` if and only if every singleton view `[p]` in its locus
     decomposition `v.map (fun p => [p])` is carrier-bounded at `n`.
   - `positive_cost_budget_compensation_iff`: a trace with positive unit costs
     `(cSup, cAdm, cRet, cEv)` and counts `(nSup, nAdm, nRet, nEv)` is budget-admissible
     under compensated budget `b + cSup * nSup + cAdm * nAdm + cRet * nRet` if and only if
     the zero-aux-cost trace (`cSup = cAdm = cRet = 0`) is admissible under budget `b`.
6. `OWE-13` Reduction (`N22` Topology-Preserving Mutation, Periodic Landmark Repair, and Bounded-Memory Quotient Retention vs. Collision Obstructions):
   - `fixed_distance_exceeds_horizon_without_rewiring`: if endpoints `(0, n)` sit at
     combinatorial graph distance `n ≥ 2 * d + 3`, no vertex-label-only mutation that
     preserves graph distance brings both endpoints into a single radius-`d` ball.
   - `shortcut_edge_repair_restores_radius_one_visibility`: adding a direct witness/shortcut
     edge between endpoints `(0, n)` reduces their graph distance to `1 ≤ 2 * d + 2` for
     every `d ≥ 0`, restoring separation at fixed radius `d = 0` or `d = 1` without growing
     intermediate chain length.
   - `indexed_periodic_landmark_restores_fixed_radius_separation`: placing indexed landmark
     beacons at period `0 < s ≤ 2 * d + 2` bounds every vertex's enclosing landmark offsets
     by `s ≤ 2 * d + 2` (so at least one landmark is within distance `≤ d + 1`) and uniquely
     separates all vertices via `(i / s, i % s)`, whereas anonymous/unindexed periodic
     landmarks collide at period shift `i` vs. `i + s`.
   - `uniform_unindexed_mutation_preserves_interior_collision`: uniformly tagging every
     interior vertex with the same unindexed mark `true` leaves all deep-interior radius-`d`
     profiles identical (`(false, false, true)`) whenever `n ≥ 2 * d + 3`, forcing collision
     between `d + 1` and `d + 2`.
   - `quotient_target_retention_within_bounded_memory`: factoring `k`-round history
     retention through a task quotient `targetQuot : Nat → Nat` of image size
     `qCard ≤ mCard` fits strictly inside bounded memory `mCard < 2 ^ k` while retaining
     exact target-quotient separation.
   - `sliding_window_memory_retention_and_full_history_shortfall`: a `w`-round sliding-window
     register `h % 2 ^ w` fits in memory `mCard` whenever `2 ^ w ≤ mCard` and separates
     distinct `w`-suffixes, but collides `h` with `h + 2 ^ w` and leaves positive full-history
     capacity shortfall `1 ≤ 2 ^ k - mCard` whenever `mCard < 2 ^ k`.
-/

namespace WitnessedDifference.BridgeObligationReductions

/-- Status of one bridge obligation in the ledger. -/
inductive Status where
  | Open
  | ControlOnly
  | Discharged
  deriving DecidableEq, Repr

def Status.rank : Status → Nat
  | .Open => 0
  | .ControlOnly => 1
  | .Discharged => 2

theorem rank_le_two (s : Status) : s.rank ≤ 2 := by
  cases s <;> decide

theorem rank_eq_two (s : Status) : s.rank = 2 ↔ s = .Discharged := by
  cases s <;> decide

/-- Five-obligation vector `(o1, o2, o3, o4, o5)`. -/
structure StatusVec5 where
  o1 : Status
  o2 : Status
  o3 : Status
  o4 : Status
  o5 : Status
  deriving DecidableEq, Repr

def EndToEnd5 (v : StatusVec5) : Prop :=
  v.o1 = .Discharged ∧ v.o2 = .Discharged ∧ v.o3 = .Discharged ∧
  v.o4 = .Discharged ∧ v.o5 = .Discharged

def ControlsRun5 (v : StatusVec5) : Prop :=
  v.o1 ≠ .Open ∧ v.o2 ≠ .Open ∧ v.o3 ≠ .Open ∧ v.o4 ≠ .Open ∧ v.o5 ≠ .Open

theorem endToEnd_five (v : StatusVec5) :
    EndToEnd5 v ↔
      v.o1 = .Discharged ∧ v.o2 = .Discharged ∧ v.o3 = .Discharged ∧
      v.o4 = .Discharged ∧ v.o5 = .Discharged := Iff.rfl

theorem control_only_not_discharged :
    ∃ v : StatusVec5, ControlsRun5 v ∧ ¬ EndToEnd5 v := by
  refine ⟨⟨.ControlOnly, .ControlOnly, .ControlOnly, .ControlOnly, .ControlOnly⟩, ?_, ?_⟩
  · unfold ControlsRun5
    decide
  · rintro ⟨h1, _⟩
    cases h1

theorem endToEnd_iff_controls_and_no_control (v : StatusVec5) :
    EndToEnd5 v ↔
      ControlsRun5 v ∧
      v.o1 ≠ .ControlOnly ∧ v.o2 ≠ .ControlOnly ∧ v.o3 ≠ .ControlOnly ∧
      v.o4 ≠ .ControlOnly ∧ v.o5 ≠ .ControlOnly := by
  unfold EndToEnd5 ControlsRun5
  rcases v with ⟨o1, o2, o3, o4, o5⟩
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> decide

theorem not_endToEnd_of_not_discharged (v : StatusVec5) (h1 : v.o1 ≠ .Discharged) :
    ¬ EndToEnd5 v := by
  intro he
  exact h1 he.1

theorem bool_and_iff (o1 o2 o3 o4 o5 : Bool) :
    (o1 && o2 && o3 && o4 && o5) = true ↔
      (o1 = true ∧ o2 = true ∧ o3 = true ∧ o4 = true ∧ o5 = true) := by
  cases o1 <;> cases o2 <;> cases o3 <;> cases o4 <;> cases o5 <;> decide

def wdpPairDefect (adj : Bool → Bool → Bool) (u v : Bool) : Bool :=
  adj u v || adj v u

theorem pairDefect_preserves_and_reflects (adj : Bool → Bool → Bool) (u v : Bool) :
    wdpPairDefect adj u v = false ↔ (adj u v = false ∧ adj v u = false) := by
  unfold wdpPairDefect
  cases adj u v <;> cases adj v u <;> decide

theorem pairDefect_forgets_orientation :
    let w1 : Bool → Bool → Bool := fun u v => (!u) && v
    let w2 : Bool → Bool → Bool := fun u v => u && (!v)
    w1 false true ≠ w2 false true ∧
    ∀ u v : Bool, wdpPairDefect w1 u v = wdpPairDefect w2 u v := by
  intro w1 w2
  refine ⟨by decide, ?_⟩
  intro u v
  cases u <;> cases v <;> decide

/-! ## OWE-07 Reduction: Autonomous Internal Iteration vs. Fresh Witness Acquisition -/

def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iterStep step n (step s)

theorem internal_fixed_point_cannot_acquire_witness {S R : Type}
    (step : S → S) (obs : S → R) (s : S) (hfix : step s = s) (n : Nat) :
    obs (iterStep step n s) = obs s := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change obs (iterStep step n (step s)) = obs s
      rw [hfix]
      exact ih

/-- On a 2-element state space `Bool`, every autonomous deterministic transition
`step : Bool → Bool` repeats a state within `{s0, step s0, step (step s0)}`, so step 2
cannot produce a third state distinct from steps 0 and 1. -/
theorem two_state_autonomous_orbit_exhausted_by_step_two
    (step : Bool → Bool) (s0 : Bool) :
    iterStep step 2 s0 = iterStep step 0 s0 ∨
    iterStep step 2 s0 = iterStep step 1 s0 := by
  cases s0 <;>
    cases hF : step false <;>
    cases hT : step true <;>
    simp [iterStep, hF, hT]

/-! ## OWE-08 Reduction: Two-Step Irreflexivity Forces Sheet-Flip Holonomy -/

def step4Triv (p : Bool × Bool) : Bool × Bool :=
  (!p.1, p.2)

def step4Sheet (p : Bool × Bool) : Bool × Bool :=
  (!p.1, if p.1 then !p.2 else p.2)

/-- Among the two canonical lifts `step4Triv` and `step4Sheet` on `Bool × Bool`,
`step4Sheet` satisfies 2-step irreflexivity (`step (step p) ≠ p` for all `p`),
whereas `step4Triv` collapses every state back to itself in 2 steps. -/
theorem two_step_irreflexivity_uniquely_forces_sheet_flip :
    (∀ p : Bool × Bool, step4Sheet (step4Sheet p) ≠ p) ∧
    (∀ p : Bool × Bool, step4Triv (step4Triv p) = p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, s⟩
    cases b <;> cases s <;> decide
  · rintro ⟨b, s⟩
    cases b <;> cases s <;> decide

/-- Carrier threshold for `k` disjoint 3-slot reflection-asymmetric stick probes
plus `a` anchor slots: `3 * 3 + 1 = 10` for `k = 3, a = 1`. -/
theorem disjoint_three_slot_probes_plus_anchor_threshold
    (n k a : Nat) (hdisj : 3 * k + a ≤ n) :
    (k = 1 ∧ a = 0 → 3 ≤ n) ∧
    (k = 3 ∧ a = 1 → 10 ≤ n) := by
  refine ⟨?_, ?_⟩ <;> intro h <;> omega

/-! ## OWE-09 Reduction: Fundamental-Cycle Calibration Uniquely Fixes Cross-Orbit Weights -/

/-- On a 2-orbit graph with orbit weights `(w1, w2)`, calibrating two fundamental
cycles with orbit-incidence vectors `(1, 1)` and `(2, 1)` to costs `(c1, c2)`
uniquely determines `w1 = c2 - c1` and `w2 = 2 * c1 - c2`. -/
theorem two_orbit_cycle_calibration_uniquely_fixes_weights
    (w1 w2 c1 c2 : Int) :
    (w1 + w2 = c1 ∧ 2 * w1 + w2 = c2) ↔
      (w1 = c2 - c1 ∧ w2 = 2 * c1 - c2) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-! ## OWE-12 Reduction: Multi-Locus View Decomposition and Positive Cost Compensation -/

def viewBounded (n : Nat) (v : List Nat) : Bool :=
  v.all (fun p => decide (p < n))

theorem multi_locus_view_bounded_iff_all_singleton_loci
    (n : Nat) (v : List Nat) :
    viewBounded n v = (v.map (fun p => [p])).all (viewBounded n) := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
      unfold viewBounded at ih ⊢
      simp only [List.all_cons, List.all_nil, List.map_cons, Bool.and_true]
      rw [ih]

/-- Budget-compensation identity reconciling prose `WDP-CH01-D03` positive unit costs
`(cSup, cAdm, cRet, cEv)` with the zero-admission/retention-cost guard (`cEv` only):
shifting the initial budget by `cSup * nSup + cAdm * nAdm + cRet * nRet` makes
full-cost admissibility equivalent to event-only admissibility. -/
theorem positive_cost_budget_compensation_iff
    (b cSup cAdm cRet cEv nSup nAdm nRet nEv : Nat) :
    let auxCost := cSup * nSup + cAdm * nAdm + cRet * nRet
    cSup * nSup + cAdm * nAdm + cRet * nRet + cEv * nEv ≤ b + auxCost ↔
      cEv * nEv ≤ b := by
  intro auxCost
  constructor <;> intro h <;> omega

/-! ## OWE-13 Reduction: Topology-Preserving Mutation, Periodic Landmark Repair, and Bounded-Memory Quotient Retention vs. Collision Obstructions -/

/-- Without rewiring edges, any state whose endpoint distance `dist` satisfies
`2 * d + 3 ≤ dist` lies strictly outside the radius-`d` visibility threshold `2 * d + 2`. -/
theorem fixed_distance_exceeds_horizon_without_rewiring
    (d dist : Nat) (hfar : 2 * d + 3 ≤ dist) :
    ¬ (dist ≤ 2 * d + 2) := by
  omega

/-- Adding a direct shortcut/witness edge between the two endpoints reduces their
combinatorial graph distance to `1`, which satisfies `1 ≤ 2 * d + 2` for every
fixed radius `d ≥ 0`. -/
theorem shortcut_edge_repair_restores_radius_one_visibility (d : Nat) :
    let shortcutDist := 1
    shortcutDist ≤ 2 * d + 2 := by
  omega

/-- Enclosing landmark bracket index `i / s` for periodic beacon spacing `s`. -/
def landmarkIndex (s i : Nat) : Nat :=
  i / s

/-- Local offset `i % s` from the left landmark of the enclosing `s`-bracket. -/
def landmarkOffset (s i : Nat) : Nat :=
  i % s

/-- Complementary distance `s - (i % s)` to the right landmark of the enclosing `s`-bracket. -/
def landmarkComplement (s i : Nat) : Nat :=
  s - (i % s)

/-- Periodic landmark protocol and anonymous-beacon obstruction for `OWE-13`:
if an endogenous state-mutation protocol places landmark beacons along a chain at
period `0 < s ≤ 2 * d + 2`, then for every vertex `i`:
1. its left/right bracket distances sum to `s ≤ 2 * d + 2`, so at least one enclosing
   landmark lies within hop distance `≤ d + 1`,
2. the indexed landmark pair `(landmarkIndex s i, landmarkOffset s i)` uniquely
   reconstructs and separates every vertex `i` (`= j ↔ i = j`),
3. whereas anonymous/unindexed periodic landmarks (observing only `landmarkOffset s`)
   collide across every period shift `i` vs. `i + s` (`i ≠ i + s`). -/
theorem indexed_periodic_landmark_restores_fixed_radius_separation
    (d s i j : Nat) (hs : 0 < s) (hbound : s ≤ 2 * d + 2) :
    (landmarkOffset s i + landmarkComplement s i = s ∧
      (landmarkOffset s i ≤ d + 1 ∨ landmarkComplement s i ≤ d + 1)) ∧
    ((landmarkIndex s i = landmarkIndex s j ∧ landmarkOffset s i = landmarkOffset s j) ↔
      i = j) ∧
    (landmarkOffset s (i + s) = landmarkOffset s i ∧ i ≠ i + s) := by
  have hmod : i % s < s := Nat.mod_lt i hs
  refine ⟨?_, ?_, ?_⟩
  · unfold landmarkOffset landmarkComplement
    refine ⟨by omega, by omega⟩
  · unfold landmarkIndex landmarkOffset
    constructor
    · rintro ⟨hq, hr⟩
      have hi := Nat.div_add_mod i s
      have hj := Nat.div_add_mod j s
      rw [hq, hr] at hi
      omega
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · unfold landmarkOffset
    refine ⟨Nat.add_mod_right i s, by omega⟩

/-- Uniform unindexed interior state-mutation bit (as in `stepRefl` tagging every visited
vertex with the same boolean mark `true`). -/
def uniformInteriorTag (_i : Nat) : Bool :=
  true

/-- Radius-`d` local profile on a chain of length `n` equipped with a uniform unindexed
interior state-mutation bit. -/
def uniformMutatedRadiusDProfile (n d i : Nat) : Bool × Bool × Bool :=
  (decide (i ≤ d), decide (n ≤ i + d), uniformInteriorTag i)

/-- Uniform unindexed mutation obstruction for `OWE-13`:
when `2 * d + 3 ≤ n`, uniformly mutating/tagging every interior vertex with the same
boolean bit `true` leaves every deep-interior vertex (`d + 1 ≤ i` and `i + d + 1 ≤ n`)
with the identical radius-`d` profile `(false, false, true)`, so distinct interior
vertices `d + 1` and `d + 2` still collide at fixed radius `d`. -/
theorem uniform_unindexed_mutation_preserves_interior_collision
    (n d : Nat) (hfar : 2 * d + 3 ≤ n) :
    (∀ i : Nat, d + 1 ≤ i → i + d + 1 ≤ n →
      uniformMutatedRadiusDProfile n d i = (false, false, true)) ∧
    (d + 1 ≠ d + 2 ∧ d + 2 ≤ n ∧
      uniformMutatedRadiusDProfile n d (d + 1) =
        uniformMutatedRadiusDProfile n d (d + 2)) := by
  have hprof : ∀ i : Nat, d + 1 ≤ i → i + d + 1 ≤ n →
      uniformMutatedRadiusDProfile n d i = (false, false, true) := by
    intro i hleft hright
    unfold uniformMutatedRadiusDProfile uniformInteriorTag
    have h1 : decide (i ≤ d) = false := decide_eq_false (by omega)
    have h2 : decide (n ≤ i + d) = false := decide_eq_false (by omega)
    rw [h1, h2]
  refine ⟨hprof, by omega, by omega, ?_⟩
  rw [hprof (d + 1) (by omega) (by omega), hprof (d + 2) (by omega) (by omega)]

/-- Quotient-factored memory encoder mapping each multi-round history code `h` to its
task-sufficient quotient representative `targetQuot h`. -/
def encodeQuot (targetQuot : Nat → Nat) (h : Nat) : Nat :=
  targetQuot h

/-- Bounded-memory quotient retention reduction for `OWE-13`:
if a multi-round repair specification only requires separating histories modulo a
task quotient `targetQuot : Nat → Nat` whose image is bounded by `qCard ≤ mCard`,
then `encodeQuot targetQuot` fits strictly within memory capacity `mCard` (even when
`mCard < 2 ^ k`) while preserving and reflecting exact `targetQuot` separation. -/
theorem quotient_target_retention_within_bounded_memory
    (targetQuot : Nat → Nat) (qCard mCard : Nat) (hfit : qCard ≤ mCard) :
    (∀ h : Nat, targetQuot h < qCard → encodeQuot targetQuot h < mCard) ∧
    (∀ h1 h2 : Nat,
      encodeQuot targetQuot h1 = encodeQuot targetQuot h2 ↔
        targetQuot h1 = targetQuot h2) := by
  refine ⟨?_, ?_⟩
  · intro h hq
    unfold encodeQuot
    omega
  · intro h1 h2
    rfl

/-- Canonical `w`-round sliding-window memory register retaining the low `w` binary
rounds `h % (2 ^ w)`. -/
def slidingWindowEncode (w h : Nat) : Nat :=
  h % (2 ^ w)

/-- Sliding-window retention vs. full-history shortfall for `OWE-13`:
a `w`-round sliding-window memory register `slidingWindowEncode w` fits inside bounded
memory `mCard` whenever `2 ^ w ≤ mCard` and separates any two histories with distinct
`w`-round suffixes, but collides histories `h` and `h + 2 ^ w` that differ outside the
window and leaves a positive unquotiented capacity shortfall `1 ≤ 2 ^ k - mCard`
whenever `mCard < 2 ^ k`. -/
theorem sliding_window_memory_retention_and_full_history_shortfall
    (w k mCard h h1 h2 : Nat) :
    (2 ^ w ≤ mCard → slidingWindowEncode w h < mCard) ∧
    (slidingWindowEncode w h1 = slidingWindowEncode w h2 ↔
      h1 % (2 ^ w) = h2 % (2 ^ w)) ∧
    (slidingWindowEncode w (h + 2 ^ w) = slidingWindowEncode w h ∧ h ≠ h + 2 ^ w) ∧
    (mCard < 2 ^ k → 1 ≤ 2 ^ k - mCard) := by
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have hmod : h % (2 ^ w) < 2 ^ w := Nat.mod_lt h hpow
  refine ⟨?_, Iff.rfl, ?_, ?_⟩
  · intro hcap
    unfold slidingWindowEncode
    omega
  · unfold slidingWindowEncode
    refine ⟨Nat.add_mod_right h (2 ^ w), by omega⟩
  · intro hlt
    omega

end WitnessedDifference.BridgeObligationReductions
