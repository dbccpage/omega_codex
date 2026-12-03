import WitnessedDifference.EmpiricalRepair
import projection_obstruction.dual_witness.LinearCertificates

/-!
  # DualWitness.CombinatorialCertificates
  Combinatorial dual certificates over `Int`: the value of a feasible flow is at most the capacity of every
  s-t cut; potentials `u_i + v_j <= c_ij` with zero gap make an assignment min-cost; a row set with fewer
  neighbouring columns than rows forbids a perfect assignment.

  Source: PFP (proposal_fidelity_protocol_pfp), revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths read:
  - `workflows/tasks/certified_challenges/c052_maxflow_mincut_certificates/judge_packet/exact_checker.py`
    (`check_solution`, the SOLVED branch: capacity bounds, conservation and net balance, `cut_S` with `s` in and
    `t` out, forward saturation, backward zero flow, cut capacity equal to the value),
  - `workflows/tasks/certified_challenges/c052_maxflow_mincut_certificates/participant_packet/examples/mf_ex_01_diamond.json`,
  - `workflows/tasks/certified_challenges/c055_assignment_with_potentials/judge_packet/exact_checker.py`
    (`check_exact`, kinds OPTIMAL and NO_PERFECT_ASSIGNMENT; `parse_strict_int`, `parse_cost_matrix_lenient`),
  - `workflows/tasks/certified_challenges/c055_assignment_with_potentials/CHALLENGE.md` (sections 1 to 4, the
    examples `as_ex_01` and `as_ex_04`), and `.../participant_packet/examples/as_ex_04.json`.
  The copies under `workflows/wf11_dual_certificate_synthesis/pilots/c052_maxflow_mincut_certificates/` and
  `.../pilots/c055_assignment_with_potentials/` (`judge_packet/exact_checker.py`) were read as well and are
  byte-identical to the `tasks/certified_challenges` copies. The source checks these
  certificates in Python with integer arithmetic; it states no Lean theorem. This file is a Lean 4.33 core-only
  reconstruction from the checked conditions, not a copy of any legacy text.

  Layer: structural obstruction. Every statement is certificate soundness: a supplied certificate that meets
  the checked conditions bounds or rules out every competitor. This is NOT a max-flow or Hungarian solver, NOT
  the max-flow min-cut theorem, NOT Hall's theorem (the converse direction) and NOT a statement that a
  certificate exists.

  Carrier. Reused from `EmpiricalRepair`: `sum` and its lemmas `sum_congr`, `sum_le`, `sum_add`, `sum_swap`;
  reused from `LinearCertificates`: `sum_sub`, `sum_eq_zero` and the fixture readers `mat`, `vec`.
  A network has nodes `v < N`, arcs `k < E` with `tail k`, `head k`, capacity `cap k` and flow `f k`; an s-t cut
  is `S : Nat -> Bool`, and a node is on the source side when `v < N` and `S v`. An assignment instance has rows
  and columns `< n`, a cost `c : Nat -> Nat -> Int` and an allowed-pair table `allowed : Nat -> Nat -> Bool`
  (the source's `null` is `allowed i j = false`); an assignment is `σ : Nat -> Nat`.

  Content.
  - `sum_ite_mem`, `sum_point`, `sum_update`, `sum_eq_of_le_of_sum_eq`: indicator, point-update and
    termwise-equality lemmas on `sum`.
  - `sum_comp_perm`: for every `τ` injective from `[0, n)` into `[0, n)`, `sum_i v (τ i) = sum_j v j`.
  - `source_side_netOut`, `netOut_source_eq_crossFlow`: under conservation, the net outflow at `s` equals the
    flow leaving the source side minus the flow entering it.
  - `flow_le_cut`: for every feasible flow and every s-t cut, `netOut s <= cutCap`.
  - `cut_certificate_optimal`: a feasible flow and a cut with `cutCap = netOut s` give a maximum flow and a
    minimum cut. `equal_cut_forces_slackness`: `cutCap = netOut s` forces every forward cut arc saturated and
    every backward cut arc empty, so the edgewise slackness check of the source is redundant;
    `slackness_gives_equal_cut` is the converse.
  - `potentials_lower_bound`, `potentials_zero_gap_optimal`: potentials with `u_i + v_j <= c_ij` on allowed
    pairs bound the cost of every perfect assignment by `sum u + sum v`; with zero gap at `σ`, the cost of `σ` is
    at most that of every perfect assignment. `σ` is not assumed perfect; when it is also perfect, the least cost over
    perfect assignments is attained and equals `sum u + sum v` (`potentials_certify_minimiser`).
  - `inj_length_le`, `hall_violator_cover`, `hall_violator_no_perfect`: if `S` is a duplicate-free list of rows
    below `n` and the columns allowed to rows of `S` (computed as `nbr`, or any list covering them) are fewer
    than `S`, there is no perfect assignment.

  Admissions, by name:
  - S0_lean_core_host: Lean 4.33 core only, no Mathlib or Std; axioms propext and Quot.sound only.
  - Chosen carrier: `Nat`-indexed data with explicit sizes `N`, `E`, `n`; `Int` capacities, flows, costs and
    potentials. Integer data only; rational data enter only after clearing denominators (scaling every
    capacity and flow, or every cost and potential, by one positive factor), and no real-valued version is
    claimed.
  - Supplied data: flows, cuts, permutations, potentials and Hall row sets are supplied, not computed.
  - Arc list indexing as in the source; parallel and antiparallel arcs are allowed; arcs with an endpoint
    outside `[0, N)` are allowed and such endpoints count as outside the source side.
  - DecidableEq on `Nat` (for `List.Nodup` and the `if` tests).

  Bounds and minima. `flow_le_cut`: TASK maximise the net outflow `netOut s` at the source; COMPARISON CLASS
  every integer flow with `0 <= f <= cap` on arcs `k < E` and conservation at every node `v < N` other than
  `s, t`; COST MEASURE `netOut s`, bounded by `cutCap S` for every s-t cut `S`. `cut_certificate_optimal`:
  the same TASK and COMPARISON CLASS for the flow part; for the cut part TASK minimise `cutCap S`, COMPARISON
  CLASS every `S : Nat -> Bool` with `S s` and not `S t`, COST MEASURE the summed capacity of arcs from the
  source side to its complement. `potentials_zero_gap_optimal`: TASK minimise `assignCost n c τ`; COMPARISON
  CLASS every perfect assignment `τ` (injective on `[0, n)`, into `[0, n)`, allowed pairs only); COST MEASURE
  `sum_i c i (τ i)`. `hall_violator_no_perfect` is an impossibility, not a bound.

  Fixtures, decided or with explicit witnesses. `dm_*`: the diamond network of `mf_ex_01_diamond` (arcs
  `0->1:3, 0->2:2, 1->2:1, 1->3:2, 2->3:3`) with flow `(3, 2, 1, 2, 3)` of value 5 and cut `{0}` of capacity 5
  (`dm_flow_feasible`, `dm_value`, `dm_cut`, `dm_max_flow`, `dm_min_cut`); the flow `(2, 2, 0, 2, 2)` is feasible
  of value 4 and the cut `{0, 2}` has capacity 6 (`dm_not_tight`). `as3_*`: the cost matrix
  `[[4,1,3],[2,0,5],[3,2,2]]` of `as_ex_01` with `σ = (1, 0, 2)`, `u = (3, 2, 2)`, `v = (0, -2, 0)`: all 9 dual
  inequalities and the sum 5 (`as3_potentials`, `as3_gap`), the bound against every perfect assignment
  (`as3_optimal`), the 6 permutations checked by `decide` (`as3_all_perms`), the identity costs 6
  (`as3_identity_cost`), and `u_0 = 4` breaks a dual inequality (`as3_potential_raised`). `hall4_*`: the
  pattern of `as_ex_04` (row 0 and row 1 allow only column 0, row 2 allows all), rows `{0, 1}` with `nbr = [0]`
  (`hall4_violator`, `hall4_no_perfect`), and rows `{0, 2}` meet Hall's condition (`hall4_not_violator`).
  Countermodels, each with all hypotheses but the named one and the conclusion false:
  `flow_le_cut_needs_flow_nonneg`, `flow_le_cut_needs_capacity`, `flow_le_cut_needs_conservation`,
  `flow_le_cut_needs_source_in`, `flow_le_cut_needs_sink_out`, `flow_le_cut_needs_source_node`,
  `potentials_needs_dual`, `potentials_needs_range`, `potentials_needs_allowed`, `potentials_needs_injective`,
  `hall_needs_nodup`, `hall_needs_rows_in_range`, `hall_needs_strict`.

  Differences from the legacy. The c052 checker also checks canonical decimal strings, `n > 0`, `s != t`,
  endpoints and nonnegative capacities, and sets malformed cases OUT_OF_SCOPE; these are input hygiene and are
  not carried (`s != t` follows from `S s` and not `S t`; nonnegative capacities follow from `0 <= f <= cap`).
  It checks the net inflow at `t` as well as the net outflow at `s`; only the outflow at `s` is the value here,
  and nothing about `t` beyond `S t = false` is used. Its edgewise slackness test is shown redundant
  (`equal_cut_forces_slackness`). The c055 checker also checks string canonicality, square shape and the
  `sense` field; maximisation (in negated or standard dual form) is not carried, being the minimisation of
  `-c`. Its permutation test `sorted(sigma) == range(n)` is restated as injectivity on `[0, n)` into `[0, n)`,
  which is equivalent on a finite range; the reindexing that the dual argument needs is `sum_comp_perm`.
  The Hall violator is restated with `S` a duplicate-free list with rows in `[0, n)`; both conditions are needed
  in this list formulation, which counts `S` by `length` (the source takes `len(set(hall_rows))`, so duplicates
  could never fake a violator there; see the countermodels) and `N(S)` computed as `nbr`; `hall_violator_cover`
  accepts any list covering `N(S)`. The pigeonhole step is carried by hand on lists (`inj_length_le`, through an
  injection `g`); main has the constructive subset form
  `OmegaCodex.Computation.CircuitCounting.nodup_length_le_of_subset` (`l₁.Nodup`, every member of `l₁` in `l₂`,
  give `l₁.length <= l₂.length`), which is cited and not imported (the injection form is the one the Hall step
  needs, and the import would pull a Computation module into ProjectionObstruction); the `Fin` statement
  `ObserverResolution.pigeonhole_resolution_limit` on main is the same content on a different carrier and is not
  imported. Not carried: the solvers, certificate production, the max-flow min-cut theorem and Hall's theorem
  (existence of certificates), and the LP formulation of either problem (these statements do not route through
  `LinearCertificates.weak_duality`).
-/

namespace ProjectionObstruction.DualWitness.CombinatorialCertificates

open WitnessedDifference.EmpiricalRepair
open ProjectionObstruction.DualWitness.LinearCertificates

/-! ## Sum lemmas -/

theorem sum_ite_mem (N a : Nat) (P : Nat → Prop) [DecidablePred P] (x : Int) :
    sum N (fun v => if P v ∧ v = a then x else 0) = if a < N ∧ P a then x else 0 := by
  induction N with
  | zero => simp [sum]
  | succ N ih =>
    rw [sum, ih]
    by_cases hN : N = a
    · subst hN
      have h1 : ¬ (N < N ∧ P N) := fun h => Nat.lt_irrefl N h.1
      by_cases hP : P N
      · simp [hP]
      · simp [hP]
    · have h2 : (a < N ∧ P a) ↔ (a < N + 1 ∧ P a) :=
        ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      have h3 : ¬ (P N ∧ N = a) := fun h => hN h.2
      rw [if_neg h3, Int.add_zero]
      by_cases h4 : a < N ∧ P a
      · rw [if_pos h4, if_pos (h2.mp h4)]
      · rw [if_neg h4, if_neg (fun h => h4 (h2.mpr h))]

theorem sum_point (N a : Nat) (x : Int) (h : a < N) :
    sum N (fun v => if v = a then x else 0) = x := by
  have e := sum_ite_mem N a (fun _ => True) x
  have e2 : sum N (fun v => if v = a then x else 0) =
      sum N (fun v => if True ∧ v = a then x else 0) :=
    sum_congr N _ _ (fun v _ => by simp)
  rw [e2, e, if_pos ⟨h, trivial⟩]

/-- Point update: `sum` of `f` with the value at `m` replaced by `a`. -/
theorem sum_update (N m : Nat) (f : Nat → Int) (a : Int) (h : m < N) :
    sum N (fun j => if j = m then a else f j) = sum N f - f m + a := by
  have e1 : sum N (fun j => if j = m then a else f j) =
      sum N (fun j => f j + ((if j = m then a else 0) - (if j = m then f m else 0))) :=
    sum_congr N _ _ (fun j _ => by
      by_cases hj : j = m
      · subst hj; rw [if_pos rfl, if_pos rfl, if_pos rfl]; omega
      · simp only [if_neg hj]; omega)
  rw [e1, sum_add, sum_sub, sum_point N m a h, sum_point N m (f m) h]
  omega

/-- Termwise `a <= b` and equal sums force termwise equality. -/
theorem sum_eq_of_le_of_sum_eq (n : Nat) (a b : Nat → Int) (h : ∀ k, k < n → a k ≤ b k)
    (he : sum n a = sum n b) : ∀ k, k < n → a k = b k := by
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have hle := sum_le n a b (fun k hk => h k (by omega))
    have hn := h n (by omega)
    simp only [sum] at he
    have hn' : a n = b n := by omega
    have hs : sum n a = sum n b := by omega
    intro k hk
    by_cases hkn : k = n
    · subst hkn; exact hn'
    · exact ih (fun j hj => h j (by omega)) hs k (by omega)

/-- Reindexing a sum by an injection of `[0, n)` into itself. -/
theorem sum_comp_perm (n : Nat) : ∀ (τ : Nat → Nat) (v : Nat → Int),
    (∀ i, i < n → τ i < n) → (∀ i, i < n → ∀ i', i' < n → τ i = τ i' → i = i') →
    sum n (fun i => v (τ i)) = sum n v := by
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro τ v hr hi
    let m := τ n
    have hm : m < n + 1 := hr n (by omega)
    let sw : Nat → Nat := fun a => if a = m then n else if a = n then m else a
    have sw_sw : ∀ a, sw (sw a) = a := by
      intro a
      simp only [sw]
      repeat' split
      all_goals omega
    have sw_lt : ∀ a, a < n + 1 → sw a < n + 1 := by
      intro a ha
      simp only [sw]
      repeat' split
      all_goals omega
    let τ' : Nat → Nat := fun i => sw (τ i)
    let w : Nat → Int := fun j => v (sw j)
    have hτn : τ' n = n := by simp only [τ', sw, m, if_pos rfl]
    have hτ'_inj : ∀ i, i < n + 1 → ∀ i', i' < n + 1 → τ' i = τ' i' → i = i' := by
      intro i hi1 i' hi1' he
      have := congrArg sw he
      simp only [τ', sw_sw] at this
      exact hi i hi1 i' hi1' this
    have hτ'_lt : ∀ i, i < n → τ' i < n := by
      intro i hin
      have h1 : τ' i < n + 1 := sw_lt _ (hr i (by omega))
      have h2 : τ' i ≠ n := fun he =>
        absurd (hτ'_inj i (by omega) n (by omega) (he.trans hτn.symm)) (by omega)
      omega
    have e1 : sum (n + 1) (fun i => v (τ i)) = sum (n + 1) (fun i => w (τ' i)) :=
      sum_congr _ _ _ (fun i _ => by simp only [w, τ', sw_sw])
    have e2 : sum n (fun i => w (τ' i)) = sum n w :=
      ih τ' w hτ'_lt (fun i hi1 i' hi1' he => hτ'_inj i (by omega) i' (by omega) he)
    have e3 : sum (n + 1) (fun i => w (τ' i)) = sum (n + 1) w := by
      rw [sum, sum, e2, hτn]
    rw [e1, e3]
    -- `sum (n + 1) (v ∘ sw) = sum (n + 1) v`: two point updates.
    by_cases hmn : m = n
    · apply sum_congr
      intro j _
      simp only [w, sw]
      by_cases h1 : j = m
      · rw [if_pos h1]; rw [h1, hmn]
      · rw [if_neg h1, if_neg (fun h => h1 (h.trans hmn.symm))]
    · have hmlt : m < n + 1 := hm
      have e4 : sum (n + 1) w = sum (n + 1) (fun j => if j = n then v m else
          (fun j' => if j' = m then v n else v j') j) :=
        sum_congr _ _ _ (fun j _ => by
          simp only [w, sw]
          by_cases h1 : j = m
          · rw [if_pos h1, if_neg (fun h => hmn (h1.symm.trans h)), if_pos h1]
          · rw [if_neg h1]
            by_cases h2 : j = n
            · rw [if_pos h2, if_pos h2]
            · rw [if_neg h2, if_neg h2, if_neg h1])
      rw [e4, sum_update (n + 1) n _ _ (by omega), sum_update (n + 1) m _ _ hmlt,
        if_neg (fun h => hmn h.symm)]
      omega

/-! ## Flows and cuts -/

/-- Net outflow at node `v`: flow on arcs leaving `v` minus flow on arcs entering `v`. -/
def netOut (E : Nat) (tail head : Nat → Nat) (f : Nat → Int) (v : Nat) : Int :=
  sum E (fun k => (if v = tail k then f k else 0) - (if v = head k then f k else 0))

/-- A node is on the source side of `S` when it is a node (`v < N`) and `S v` holds. -/
def SourceSide (N : Nat) (S : Nat → Bool) (v : Nat) : Prop := v < N ∧ S v = true

instance (N : Nat) (S : Nat → Bool) (v : Nat) : Decidable (SourceSide N S v) := by
  unfold SourceSide; exact inferInstance

/-- Capacity of the cut `S`: summed capacity of arcs from the source side to its complement. -/
def cutCap (N E : Nat) (tail head : Nat → Nat) (cap : Nat → Int) (S : Nat → Bool) : Int :=
  sum E (fun k => if SourceSide N S (tail k) ∧ ¬ SourceSide N S (head k) then cap k else 0)

/-- Flow leaving the source side minus flow entering it. -/
def crossFlow (N E : Nat) (tail head : Nat → Nat) (f : Nat → Int) (S : Nat → Bool) : Int :=
  sum E (fun k => (if SourceSide N S (tail k) then f k else 0) -
    (if SourceSide N S (head k) then f k else 0))

/-- Feasible flow: `0 <= f <= cap` on every arc, conservation at every node other than `s` and `t`. -/
def FlowFeasible (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int) : Prop :=
  (∀ k, k < E → 0 ≤ f k ∧ f k ≤ cap k) ∧
    ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0

/-- An s-t cut: `s` on the source side, `t` not in `S`. -/
def IsCut (N s t : Nat) (S : Nat → Bool) : Prop := s < N ∧ S s = true ∧ S t = false

instance (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int) :
    Decidable (FlowFeasible N E s t tail head cap f) := by
  unfold FlowFeasible; exact inferInstance

instance (N s t : Nat) (S : Nat → Bool) : Decidable (IsCut N s t S) := by
  unfold IsCut; exact inferInstance

/-- Summing net outflow over the source side gives the cross flow (no hypothesis on the flow). -/
theorem source_side_netOut (N E : Nat) (tail head : Nat → Nat) (f : Nat → Int) (S : Nat → Bool) :
    sum N (fun v => if S v = true then netOut E tail head f v else 0) =
      crossFlow N E tail head f S := by
  have e1 : sum N (fun v => if S v = true then netOut E tail head f v else 0) =
      sum N (fun v => sum E (fun k =>
        (if S v = true ∧ v = tail k then f k else 0) - (if S v = true ∧ v = head k then f k else 0))) :=
    sum_congr N _ _ (fun v _ => by
      unfold netOut
      by_cases hS : S v = true
      · rw [if_pos hS]
        exact sum_congr E _ _ (fun k _ => by simp [hS])
      · rw [if_neg hS]
        exact (sum_eq_zero E _ (fun k _ => by simp [hS])).symm)
  rw [e1, sum_swap]
  apply sum_congr
  intro k _
  rw [sum_sub, sum_ite_mem N (tail k) (fun v => S v = true), sum_ite_mem N (head k) (fun v => S v = true)]
  rfl

/-- Under conservation, the net outflow at `s` equals the cross flow of every s-t cut. -/
theorem netOut_source_eq_crossFlow (N E s t : Nat) (tail head : Nat → Nat) (f : Nat → Int)
    (S : Nat → Bool) (hcut : IsCut N s t S)
    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0) :
    netOut E tail head f s = crossFlow N E tail head f S := by
  rw [← source_side_netOut]
  have e : sum N (fun v => if S v = true then netOut E tail head f v else 0) =
      sum N (fun v => if v = s then netOut E tail head f s else 0) :=
    sum_congr N _ _ (fun v hv => by
      by_cases hvs : v = s
      · subst hvs; rw [if_pos hcut.2.1, if_pos rfl]
      · rw [if_neg hvs]
        by_cases hS : S v = true
        · have hvt : v ≠ t := fun h => by rw [h, hcut.2.2] at hS; exact Bool.false_ne_true hS
          rw [if_pos hS, hcons v hv hvs hvt]
        · rw [if_neg hS])
  rw [e, sum_point N s _ hcut.1]

theorem cross_term_le (p q : Prop) [Decidable p] [Decidable q] (x c : Int) (h0 : 0 ≤ x) (h1 : x ≤ c) :
    (if p then x else 0) - (if q then x else 0) ≤ if p ∧ ¬ q then c else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> omega

/-- Weak duality for flows: the value of every feasible flow is at most the capacity of every s-t cut. -/
theorem flow_le_cut (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int) (S : Nat → Bool)
    (hf : FlowFeasible N E s t tail head cap f) (hcut : IsCut N s t S) :
    netOut E tail head f s ≤ cutCap N E tail head cap S := by
  rw [netOut_source_eq_crossFlow N E s t tail head f S hcut hf.2]
  exact sum_le E _ _ (fun k hk => cross_term_le _ _ _ _ (hf.1 k hk).1 (hf.1 k hk).2)

/-- A feasible flow and an s-t cut of equal value certify a maximum flow and a minimum cut. -/
theorem cut_certificate_optimal (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int)
    (S : Nat → Bool) (hf : FlowFeasible N E s t tail head cap f) (hcut : IsCut N s t S)
    (heq : cutCap N E tail head cap S = netOut E tail head f s) :
    (∀ g, FlowFeasible N E s t tail head cap g → netOut E tail head g s ≤ netOut E tail head f s) ∧
    (∀ S', IsCut N s t S' → cutCap N E tail head cap S ≤ cutCap N E tail head cap S') := by
  refine ⟨fun g hg => ?_, fun S' hS' => ?_⟩
  · rw [← heq]; exact flow_le_cut N E s t tail head cap g S hg hcut
  · rw [heq]; exact flow_le_cut N E s t tail head cap f S' hf hS'

/-- Equal value forces the slackness conditions arc by arc. -/
theorem equal_cut_forces_slackness (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int)
    (S : Nat → Bool) (hf : FlowFeasible N E s t tail head cap f) (hcut : IsCut N s t S)
    (heq : cutCap N E tail head cap S = netOut E tail head f s) :
    ∀ k, k < E →
      (SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = cap k) ∧
      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0) := by
  intro k hk
  rw [netOut_source_eq_crossFlow N E s t tail head f S hcut hf.2] at heq
  have h := sum_eq_of_le_of_sum_eq E _ _
    (fun j hj => cross_term_le (SourceSide N S (tail j)) (SourceSide N S (head j)) (f j) (cap j)
      (hf.1 j hj).1 (hf.1 j hj).2) heq.symm k hk
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [if_pos h1, if_neg h2, if_pos (And.intro h1 h2)] at h; omega
  · simp only [if_neg h1, if_pos h2] at h
    have h3 : ¬ (SourceSide N S (tail k) ∧ ¬ SourceSide N S (head k)) := fun h' => h1 h'.1
    rw [if_neg h3] at h; omega

/-- Conversely, saturated forward arcs and empty backward arcs give a cut of equal value. -/
theorem slackness_gives_equal_cut (N E s t : Nat) (tail head : Nat → Nat) (cap f : Nat → Int)
    (S : Nat → Bool) (hcut : IsCut N s t S)
    (hcons : ∀ v, v < N → v ≠ s → v ≠ t → netOut E tail head f v = 0)
    (hsl : ∀ k, k < E →
      (SourceSide N S (tail k) → ¬ SourceSide N S (head k) → f k = cap k) ∧
      (¬ SourceSide N S (tail k) → SourceSide N S (head k) → f k = 0)) :
    netOut E tail head f s = cutCap N E tail head cap S := by
  rw [netOut_source_eq_crossFlow N E s t tail head f S hcut hcons]
  apply sum_congr
  intro k hk
  by_cases h1 : SourceSide N S (tail k) <;> by_cases h2 : SourceSide N S (head k)
  · simp [h1, h2]
  · rw [if_pos h1, if_neg h2, if_pos (And.intro h1 h2), (hsl k hk).1 h1 h2]; omega
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), (hsl k hk).2 h1 h2]; omega
  · simp [h1, h2]

/-! ## Assignment potentials -/

/-- A perfect assignment: `σ` maps `[0, n)` injectively into `[0, n)` using allowed pairs only. -/
def PerfectAssignment (n : Nat) (allowed : Nat → Nat → Bool) (σ : Nat → Nat) : Prop :=
  (∀ i, i < n → σ i < n) ∧ (∀ i, i < n → allowed i (σ i) = true) ∧
    ∀ i, i < n → ∀ i', i' < n → σ i = σ i' → i = i'

instance (n : Nat) (allowed : Nat → Nat → Bool) (σ : Nat → Nat) :
    Decidable (PerfectAssignment n allowed σ) := by
  unfold PerfectAssignment; exact inferInstance

def assignCost (n : Nat) (c : Nat → Nat → Int) (σ : Nat → Nat) : Int := sum n (fun i => c i (σ i))

/-- Dual feasibility of potentials: `u_i + v_j <= c_ij` on every allowed pair. -/
def PotentialsFeasible (n : Nat) (allowed : Nat → Nat → Bool) (c : Nat → Nat → Int)
    (u v : Nat → Int) : Prop :=
  ∀ i, i < n → ∀ j, j < n → allowed i j = true → u i + v j ≤ c i j

instance (n : Nat) (allowed : Nat → Nat → Bool) (c : Nat → Nat → Int) (u v : Nat → Int) :
    Decidable (PotentialsFeasible n allowed c u v) := by
  unfold PotentialsFeasible; exact inferInstance

theorem potentials_lower_bound (n : Nat) (allowed : Nat → Nat → Bool) (c : Nat → Nat → Int)
    (u v : Nat → Int) (hp : PotentialsFeasible n allowed c u v) (τ : Nat → Nat)
    (hτ : PerfectAssignment n allowed τ) :
    sum n u + sum n v ≤ assignCost n c τ := by
  rw [← sum_comp_perm n τ v hτ.1 hτ.2.2, ← sum_add]
  exact sum_le n _ _ (fun i hi => hp i hi (τ i) (hτ.1 i hi) (hτ.2.1 i hi))

theorem potentials_zero_gap_optimal (n : Nat) (allowed : Nat → Nat → Bool) (c : Nat → Nat → Int)
    (u v : Nat → Int) (σ : Nat → Nat) (hp : PotentialsFeasible n allowed c u v)
    (gap : sum n u + sum n v = assignCost n c σ) :
    ∀ τ, PerfectAssignment n allowed τ → assignCost n c σ ≤ assignCost n c τ := by
  intro τ hτ
  rw [← gap]
  exact potentials_lower_bound n allowed c u v hp τ hτ

/-- With `σ` also perfect, the least cost over perfect assignments is attained and equals `sum u + sum v`. -/
theorem potentials_certify_minimiser (n : Nat) (allowed : Nat → Nat → Bool) (c : Nat → Nat → Int)
    (u v : Nat → Int) (σ : Nat → Nat) (hp : PotentialsFeasible n allowed c u v)
    (hσ : PerfectAssignment n allowed σ) (gap : sum n u + sum n v = assignCost n c σ) :
    (∃ τ, PerfectAssignment n allowed τ ∧ assignCost n c τ = sum n u + sum n v) ∧
      ∀ τ, PerfectAssignment n allowed τ → sum n u + sum n v ≤ assignCost n c τ :=
  ⟨⟨σ, hσ, gap.symm⟩, fun τ hτ => potentials_lower_bound n allowed c u v hp τ hτ⟩

/-! ## Hall violator -/

/-- Remove every occurrence of `a`. -/
def eraseAll (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => if b = a then eraseAll a l else b :: eraseAll a l

theorem mem_eraseAll (a x : Nat) : ∀ l : List Nat, x ∈ l → x ≠ a → x ∈ eraseAll a l
  | [], h, _ => absurd h (List.not_mem_nil)
  | b :: l, h, hx => by
    unfold eraseAll
    cases h with
    | head => rw [if_neg hx]; exact List.Mem.head _
    | tail _ h' =>
      by_cases hb : b = a
      · rw [if_pos hb]; exact mem_eraseAll a x l h' hx
      · rw [if_neg hb]; exact List.Mem.tail _ (mem_eraseAll a x l h' hx)

theorem length_eraseAll_le (a : Nat) : ∀ l : List Nat, (eraseAll a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: l => by
    unfold eraseAll
    have := length_eraseAll_le a l
    by_cases hb : b = a
    · rw [if_pos hb]; simp only [List.length_cons]; omega
    · rw [if_neg hb]; simp only [List.length_cons]; omega

theorem length_eraseAll_lt (a : Nat) : ∀ l : List Nat, a ∈ l → (eraseAll a l).length < l.length
  | [], h => absurd h (List.not_mem_nil)
  | b :: l, h => by
    unfold eraseAll
    by_cases hb : b = a
    · rw [if_pos hb]; have := length_eraseAll_le a l; simp only [List.length_cons]; omega
    · rw [if_neg hb]
      cases h with
      | head => exact absurd rfl hb
      | tail _ h' =>
        have := length_eraseAll_lt a l h'; simp only [List.length_cons]; omega

/-- Pigeonhole on lists: an injection of a duplicate-free list into a list is no longer than it. -/
theorem inj_length_le (g : Nat → Nat) : ∀ (S T : List Nat), S.Nodup → (∀ x, x ∈ S → g x ∈ T) →
    (∀ x, x ∈ S → ∀ y, y ∈ S → g x = g y → x = y) → S.length ≤ T.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: S, T, hnd, hmem, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    have hrec := inj_length_le g S (eraseAll (g a) T) hnd'.2
      (fun x hx => mem_eraseAll _ _ T (hmem x (List.Mem.tail _ hx))
        (fun he => hnd'.1 (by
          rw [hinj x (List.Mem.tail _ hx) a (List.Mem.head _) he] at hx; exact hx)))
      (fun x hx y hy he => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) he)
    have hlt := length_eraseAll_lt (g a) T (hmem a (List.Mem.head _))
    simp only [List.length_cons]; omega

/-- Columns allowed to some row of `S`. -/
def nbr (n : Nat) (allowed : Nat → Nat → Bool) (S : List Nat) : List Nat :=
  (List.range n).filter (fun j => S.any (fun i => allowed i j))

theorem hall_violator_cover (n : Nat) (allowed : Nat → Nat → Bool) (S T : List Nat)
    (hnd : S.Nodup) (hS : ∀ i, i ∈ S → i < n)
    (hcover : ∀ i, i ∈ S → ∀ j, j < n → allowed i j = true → j ∈ T)
    (hlt : T.length < S.length) :
    ¬ ∃ σ, PerfectAssignment n allowed σ := by
  intro ⟨σ, hr, ha, hi⟩
  have := inj_length_le σ S T hnd
    (fun x hx => hcover x hx (σ x) (hr x (hS x hx)) (ha x (hS x hx)))
    (fun x hx y hy he => hi x (hS x hx) y (hS y hy) he)
  omega

theorem mem_nbr (n : Nat) (allowed : Nat → Nat → Bool) (S : List Nat) (i j : Nat)
    (hi : i ∈ S) (hj : j < n) (ha : allowed i j = true) : j ∈ nbr n allowed S := by
  unfold nbr
  rw [List.mem_filter, List.mem_range, List.any_eq_true]
  exact ⟨hj, i, hi, ha⟩

/-- A Hall violator: duplicate-free rows `S` below `n` with `|N(S)| < |S|` forbid a perfect assignment. -/
theorem hall_violator_no_perfect (n : Nat) (allowed : Nat → Nat → Bool) (S : List Nat)
    (hnd : S.Nodup) (hS : ∀ i, i ∈ S → i < n) (hlt : (nbr n allowed S).length < S.length) :
    ¬ ∃ σ, PerfectAssignment n allowed σ :=
  hall_violator_cover n allowed S _ hnd hS (fun i hi j hj ha => mem_nbr n allowed S i j hi hj ha) hlt

/-! ## Fixtures -/

/-- Assignment read from a list; rows off the list go to column 0. -/
def pm (l : List Nat) : Nat → Nat := fun i => l.getD i 0

/-- Allowed-pair table read from a list of rows; pairs off the list are forbidden. -/
def allow (l : List (List Bool)) : Nat → Nat → Bool := fun i j => (l.getD i []).getD j false

/-- The diamond network of `mf_ex_01_diamond`: `0->1:3, 0->2:2, 1->2:1, 1->3:2, 2->3:3`, `s = 0`, `t = 3`. -/
def dmTail : Nat → Nat := pm [0, 0, 1, 1, 2]
def dmHead : Nat → Nat := pm [1, 2, 2, 3, 3]
def dmCap : Nat → Int := vec [3, 2, 1, 2, 3]
def dmFlow : Nat → Int := vec [3, 2, 1, 2, 3]
def dmCut : Nat → Bool := fun v => v == 0

theorem dm_flow_feasible : FlowFeasible 4 5 0 3 dmTail dmHead dmCap dmFlow := by decide

theorem dm_cut : IsCut 4 0 3 dmCut ∧ cutCap 4 5 dmTail dmHead dmCap dmCut = 5 := by decide

theorem dm_value : netOut 5 dmTail dmHead dmFlow 0 = 5 := by decide

theorem dm_max_flow :
    ∀ g, FlowFeasible 4 5 0 3 dmTail dmHead dmCap g → netOut 5 dmTail dmHead g 0 ≤ 5 := by
  intro g hg
  have h := (cut_certificate_optimal 4 5 0 3 dmTail dmHead dmCap dmFlow dmCut dm_flow_feasible
    dm_cut.1 (by decide)).1 g hg
  rw [dm_value] at h; exact h

theorem dm_min_cut :
    ∀ S', IsCut 4 0 3 S' → 5 ≤ cutCap 4 5 dmTail dmHead dmCap S' := by
  intro S' hS'
  have h := (cut_certificate_optimal 4 5 0 3 dmTail dmHead dmCap dmFlow dmCut dm_flow_feasible
    dm_cut.1 (by decide)).2 S' hS'
  rw [dm_cut.2] at h; exact h

/-- A feasible flow of value 4 and an s-t cut of capacity 6 (against value 5 in `dm_value` and capacity 5
    in `dm_cut`). -/
theorem dm_not_tight :
    FlowFeasible 4 5 0 3 dmTail dmHead dmCap (vec [2, 2, 0, 2, 2]) ∧
    netOut 5 dmTail dmHead (vec [2, 2, 0, 2, 2]) 0 = 4 ∧
    IsCut 4 0 3 (fun v => v == 0 || v == 2) ∧
    cutCap 4 5 dmTail dmHead dmCap (fun v => v == 0 || v == 2) = 6 := by decide

/-- `as_ex_01`: cost `[[4,1,3],[2,0,5],[3,2,2]]`, all pairs allowed. -/
def as3C : Nat → Nat → Int := mat [[4, 1, 3], [2, 0, 5], [3, 2, 2]]
def as3A : Nat → Nat → Bool := fun _ _ => true
def as3U : Nat → Int := vec [3, 2, 2]
def as3V : Nat → Int := vec [0, -2, 0]

theorem as3_potentials : PotentialsFeasible 3 as3A as3C as3U as3V := by decide

theorem as3_gap : PerfectAssignment 3 as3A (pm [1, 0, 2]) ∧ assignCost 3 as3C (pm [1, 0, 2]) = 5 ∧
    sum 3 as3U + sum 3 as3V = 5 := by decide

theorem as3_optimal : ∀ τ, PerfectAssignment 3 as3A τ → 5 ≤ assignCost 3 as3C τ := by
  intro τ hτ
  have h := potentials_zero_gap_optimal 3 as3A as3C as3U as3V (pm [1, 0, 2]) as3_potentials
    (by decide) τ hτ
  rw [as3_gap.2.1] at h; exact h

/-- Brute force over the 6 permutations: each is perfect and costs at least 5. -/
theorem as3_all_perms :
    ∀ p, p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] →
      PerfectAssignment 3 as3A (pm p) ∧ 5 ≤ assignCost 3 as3C (pm p) := by decide

theorem as3_identity_cost : assignCost 3 as3C (pm [0, 1, 2]) = 6 := by decide

/-- Raising `u_0` to 4 breaks the dual inequality at `(0, 1)`. -/
theorem as3_potential_raised : ¬ PotentialsFeasible 3 as3A as3C (vec [4, 2, 2]) as3V := by decide

/-- `as_ex_04`: rows 0 and 1 allow only column 0, row 2 allows every column. -/
def hall4A : Nat → Nat → Bool := allow [[true, false, false], [true, false, false], [true, true, true]]

theorem hall4_violator : nbr 3 hall4A [0, 1] = [0] := by decide

theorem hall4_no_perfect : ¬ ∃ σ, PerfectAssignment 3 hall4A σ :=
  hall_violator_no_perfect 3 hall4A [0, 1] (by decide) (by decide) (by decide)

/-- Rows `{0, 2}` meet Hall's condition: their neighbourhood is every column. -/
theorem hall4_not_violator : nbr 3 hall4A [0, 2] = [0, 1, 2] := by decide

/-! ## Countermodels: each hypothesis is needed -/

/-- Drop `0 <= f`: arcs `0->1` (cap 1) and `1->0` (cap 0, flow -1); cut `{0}` has capacity 1, value 2. -/
theorem flow_le_cut_needs_flow_nonneg :
    (∀ k, k < 2 → vec [1, -1] k ≤ vec [1, 0] k) ∧
    (∀ v, v < 2 → v ≠ 0 → v ≠ 1 → netOut 2 (pm [0, 1]) (pm [1, 0]) (vec [1, -1]) v = 0) ∧
    IsCut 2 0 1 (fun v => v == 0) ∧
    ¬ netOut 2 (pm [0, 1]) (pm [1, 0]) (vec [1, -1]) 0 ≤
      cutCap 2 2 (pm [0, 1]) (pm [1, 0]) (vec [1, 0]) (fun v => v == 0) := by decide

/-- Drop `f <= cap`: one arc `0->1` with capacity 1 and flow 2. -/
theorem flow_le_cut_needs_capacity :
    (∀ k, k < 1 → 0 ≤ vec [2] k) ∧
    (∀ v, v < 2 → v ≠ 0 → v ≠ 1 → netOut 1 (pm [0]) (pm [1]) (vec [2]) v = 0) ∧
    IsCut 2 0 1 (fun v => v == 0) ∧
    ¬ netOut 1 (pm [0]) (pm [1]) (vec [2]) 0 ≤
      cutCap 2 1 (pm [0]) (pm [1]) (vec [1]) (fun v => v == 0) := by decide

/-- Drop conservation: arcs `0->1` (cap 1, flow 1) and `1->2` (cap 0); cut `{0, 1}` has capacity 0. -/
theorem flow_le_cut_needs_conservation :
    (∀ k, k < 2 → 0 ≤ vec [1, 0] k ∧ vec [1, 0] k ≤ vec [1, 0] k) ∧
    IsCut 3 0 2 (fun v => v == 0 || v == 1) ∧
    ¬ netOut 2 (pm [0, 1]) (pm [1, 2]) (vec [1, 0]) 0 ≤
      cutCap 3 2 (pm [0, 1]) (pm [1, 2]) (vec [1, 0]) (fun v => v == 0 || v == 1) := by decide

/-- Drop `S s`: one arc `0->1` with flow 1, `S` empty. -/
theorem flow_le_cut_needs_source_in :
    FlowFeasible 2 1 0 1 (pm [0]) (pm [1]) (vec [1]) (vec [1]) ∧
    (0 < 2 ∧ (fun _ => false : Nat → Bool) 1 = false) ∧
    ¬ netOut 1 (pm [0]) (pm [1]) (vec [1]) 0 ≤
      cutCap 2 1 (pm [0]) (pm [1]) (vec [1]) (fun _ => false) := by decide

/-- Drop `S t = false`: one arc `0->1` with flow 1, `S` everything. -/
theorem flow_le_cut_needs_sink_out :
    FlowFeasible 2 1 0 1 (pm [0]) (pm [1]) (vec [1]) (vec [1]) ∧
    (0 < 2 ∧ (fun _ => true : Nat → Bool) 0 = true) ∧
    ¬ netOut 1 (pm [0]) (pm [1]) (vec [1]) 0 ≤
      cutCap 2 1 (pm [0]) (pm [1]) (vec [1]) (fun _ => true) := by decide

/-- Drop `s < N`: no nodes, one arc `0->1` with flow 1; the source side is empty. -/
theorem flow_le_cut_needs_source_node :
    FlowFeasible 0 1 0 1 (pm [0]) (pm [1]) (vec [1]) (vec [1]) ∧
    ((fun v => v == 0 : Nat → Bool) 0 = true ∧ (fun v => v == 0 : Nat → Bool) 1 = false) ∧
    ¬ netOut 1 (pm [0]) (pm [1]) (vec [1]) 0 ≤
      cutCap 0 1 (pm [0]) (pm [1]) (vec [1]) (fun v => v == 0) := by decide

/-- Drop dual feasibility: `n = 1`, cost 0, `u = 1`, `v = 0`. -/
theorem potentials_needs_dual :
    PerfectAssignment 1 as3A (pm [0]) ∧ ¬ sum 1 (vec [1]) + sum 1 (vec [0]) ≤ assignCost 1 (mat [[0]]) (pm [0]) := by
  decide

/-- Drop `τ i < n`: `n = 1`, cost `[[1]]`, `u = 1`, `v = 0`, and `τ 0 = 5`, where the cost reads 0. -/
theorem potentials_needs_range :
    PotentialsFeasible 1 as3A (mat [[1]]) (vec [1]) (vec [0]) ∧
    (∀ i, i < 1 → as3A i (pm [5] i) = true) ∧
    (∀ i, i < 1 → ∀ i', i' < 1 → pm [5] i = pm [5] i' → i = i') ∧
    ¬ sum 1 (vec [1]) + sum 1 (vec [0]) ≤ assignCost 1 (mat [[1]]) (pm [5]) := by decide

/-- Drop allowed pairs: `n = 1`, the forbidden pair `(0, 0)` costs -10, `u = v = 0`. -/
theorem potentials_needs_allowed :
    PotentialsFeasible 1 (fun _ _ => false) (mat [[-10]]) (vec [0]) (vec [0]) ∧
    (∀ i, i < 1 → pm [0] i < 1) ∧
    (∀ i, i < 1 → ∀ i', i' < 1 → pm [0] i = pm [0] i' → i = i') ∧
    ¬ sum 1 (vec [0]) + sum 1 (vec [0]) ≤ assignCost 1 (mat [[-10]]) (pm [0]) := by decide

/-- Drop injectivity: cost `[[0,10],[0,10]]`, `u = 0`, `v = (0, 10)`; `τ = (0, 0)` costs 0 < 10. -/
theorem potentials_needs_injective :
    PotentialsFeasible 2 as3A (mat [[0, 10], [0, 10]]) (vec [0, 0]) (vec [0, 10]) ∧
    (∀ i, i < 2 → pm [0, 0] i < 2) ∧ (∀ i, i < 2 → as3A i (pm [0, 0] i) = true) ∧
    ¬ sum 2 (vec [0, 0]) + sum 2 (vec [0, 10]) ≤ assignCost 2 (mat [[0, 10], [0, 10]]) (pm [0, 0]) := by
  decide

/-- Drop `S.Nodup`: `n = 1`, all allowed, `S = [0, 0]` has `nbr = [0]`, yet the identity is perfect. -/
theorem hall_needs_nodup :
    (∀ i, i ∈ [0, 0] → i < 1) ∧ (nbr 1 as3A [0, 0]).length < [0, 0].length ∧
    PerfectAssignment 1 as3A (pm [0]) := by decide

/-- Drop rows below `n`: `n = 1`, all allowed, `S = [0, 5]` has `nbr = [0]`, yet the identity is perfect. -/
theorem hall_needs_rows_in_range :
    [0, 5].Nodup ∧ (nbr 1 as3A [0, 5]).length < [0, 5].length ∧
    PerfectAssignment 1 as3A (pm [0]) := by decide

/-- Drop `|nbr S| < |S|`: `n = 1`, all allowed, `S = [0]` has `nbr = [0]` and the identity is perfect. -/
theorem hall_needs_strict :
    [0].Nodup ∧ (∀ i, i ∈ [0] → i < 1) ∧ ¬ (nbr 1 as3A [0]).length < [0].length ∧
    PerfectAssignment 1 as3A (pm [0]) := by decide

end ProjectionObstruction.DualWitness.CombinatorialCertificates
