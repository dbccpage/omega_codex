import Init.Data.List.Nat.Pairwise
import Init.Data.List.Perm

namespace ReportGroundedRanking

-- A finite list splits a pointwise disjunction: either some member meets the
-- first alternative, or every member meets the second.
private theorem split_members {R : Type} (x : R) (rest : List R) :
    ∀ ys : List R, (∀ y ∈ ys, y = x ∨ y ∈ rest) → x ∈ ys ∨ ∀ y ∈ ys, y ∈ rest
  | [], _ => Or.inr (fun _ h => nomatch h)
  | y :: ys, h => by
    rcases h y (List.mem_cons_self) with same | inRest
    · exact Or.inl (same ▸ List.mem_cons_self)
    · rcases split_members x rest ys (fun z hz => h z (List.mem_cons_of_mem _ hz)) with
        found | all
      · exact Or.inl (List.mem_cons_of_mem _ found)
      · refine Or.inr (fun z hz => ?_)
        rcases List.mem_cons.mp hz with rfl | later
        · exact inRest
        · exact all z later

-- Pigeonhole on lists, stated without decidable equality.
private theorem list_pigeonhole {R : Type} :
    ∀ (xs carrier : List R), carrier.length < xs.length → (∀ x ∈ xs, x ∈ carrier) →
      ∃ a, [a, a].Sublist xs
  | [], _, long, _ => by simp at long
  | x :: xs, carrier, long, covered => by
    obtain ⟨l₁, l₂, split⟩ := List.append_of_mem (covered x List.mem_cons_self)
    have inside : ∀ y ∈ xs, y = x ∨ y ∈ l₁ ++ l₂ := by
      intro y hy
      have h := covered y (List.mem_cons_of_mem _ hy)
      rw [split] at h
      rcases List.mem_append.mp h with h | h
      · exact Or.inr (List.mem_append.mpr (Or.inl h))
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append.mpr (Or.inr h))
    rcases split_members x (l₁ ++ l₂) xs inside with again | all
    · exact ⟨x, List.Sublist.cons_cons x (List.singleton_sublist.mpr again)⟩
    · have shorter : (l₁ ++ l₂).length < xs.length := by
        have := congrArg List.length split
        simp only [List.length_append, List.length_cons] at this long
        simp only [List.length_append]
        omega
      obtain ⟨a, sub⟩ := list_pigeonhole xs (l₁ ++ l₂) shorter all
      exact ⟨a, List.Sublist.cons x sub⟩

-- A duplicate-free list inside a carrier is no longer than the carrier.
private theorem nodup_length_le {R : Type} (xs carrier : List R) (distinct : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ carrier) : xs.length ≤ carrier.length := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨a, sub⟩ := list_pigeonhole xs carrier long included
  have twice := distinct.sublist sub
  exact (List.nodup_cons.mp twice).1 (List.mem_singleton_self a)

-- For a decidable predicate, a bounded range either satisfies it throughout or
-- holds a failure.
private theorem all_or_fail (P : Nat → Prop) [DecidablePred P] :
    ∀ n, (∀ k < n, P k) ∨ ∃ k < n, ¬ P k
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | n + 1 => by
    rcases all_or_fail P n with all | ⟨k, before, bad⟩
    · by_cases h : P n
      · refine Or.inl (fun k before => ?_)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | rfl
        · exact all k lt
        · exact h
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩
    · exact Or.inr ⟨k, Nat.lt_succ_of_lt before, bad⟩

-- The earliest failure of a decidable predicate at or below a known failure.
private theorem first_fail (P : Nat → Prop) [DecidablePred P] (b : Nat) (failure : ¬ P b) :
    ∃ k ≤ b, ¬ P k ∧ ∀ j < k, P j := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases all_or_fail P b with all | ⟨j, before, bad⟩
    · exact ⟨b, Nat.le_refl _, failure, all⟩
    · obtain ⟨k, le, stop, prior⟩ := ih j before bad
      exact ⟨k, Nat.le_trans le (Nat.le_of_lt before), stop, prior⟩

def Grounded {S R : Type} (report : S → R) (dominates : S → S → Prop) : Prop :=
  ∀ x y x' y', report x = report x' → report y = report y' →
    dominates x y → dominates x' y'

theorem collision_excludes_dominance {S R : Type}
    (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (earlier later : S) (same : report later = report earlier) :
    ¬ dominates later earlier :=
  fun improved => irrefl earlier (grounded later earlier earlier earlier same rfl improved)

def AdjacentImprovement {S : Type} {n : Nat} (seq : Fin n → S)
    (dominates : S → S → Prop) : Prop :=
  ∀ i : Nat, ∀ bound : i + 1 < n,
    dominates (seq ⟨i + 1, bound⟩) (seq ⟨i, by omega⟩)

theorem adjacent_implies_pairwise {S : Type} {n : Nat} (seq : Fin n → S)
    (dominates : S → S → Prop) (step : AdjacentImprovement seq dominates)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (i j : Fin n) (before : i.val < j.val) : dominates (seq j) (seq i) := by
  obtain ⟨k, bound⟩ := j
  induction k with
  | zero =>
    exact absurd before (Nat.not_lt_zero _)
  | succ k ih =>
    change i.val < k + 1 at before
    have current := step k bound
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with lt | eq
    · exact trans _ _ _ current (ih (Nat.lt_of_succ_lt bound) lt)
    · have same : i = (⟨k, Nat.lt_of_succ_lt bound⟩ : Fin n) := Fin.ext eq
      rw [same]
      exact current

theorem grounded_trace_distinct {S R : Type} {n : Nat}
    (seq : Fin n → S) (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (step : AdjacentImprovement seq dominates) :
    (List.ofFn (fun i => report (seq i))).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj before
  simp only [List.getElem_ofFn]
  intro same
  exact collision_excludes_dominance report dominates grounded irrefl _ _ same.symm
    (adjacent_implies_pairwise seq dominates step trans _ _ before)

theorem distinct_reports_have_index_rank {R : Type} [DecidableEq R]
    (reports : List R) (distinct : reports.Nodup) :
    ∃ rank : R → Nat, ∀ i (within : i < reports.length), rank reports[i] = i :=
  ⟨fun r => reports.idxOf r, fun i within => distinct.idxOf_getElem i within⟩

theorem trace_rank_iff_distinct {S R : Type} [DecidableEq R] {n : Nat}
    (seq : Fin n → S) (report : S → R) :
    (∃ rank : R → Nat, AdjacentImprovement seq (fun x y => rank (report y) < rank (report x))) ↔
      (List.ofFn (fun i => report (seq i))).Nodup := by
  constructor
  · rintro ⟨rank, step⟩
    apply grounded_trace_distinct seq report
      (fun x y => rank (report y) < rank (report x)) _ _ _ step
    · intro x y x' y' sameX sameY h
      simpa only [← sameX, ← sameY] using h
    · exact fun _ => Nat.lt_irrefl _
    · exact fun _ _ _ xy yz => Nat.lt_trans yz xy
  · intro distinct
    obtain ⟨rank, index⟩ := distinct_reports_have_index_rank _ distinct
    refine ⟨rank, ?_⟩
    intro i bound
    have now := index i (by simp; omega)
    have next := index (i+1) (by simpa using bound)
    simp only [List.getElem_ofFn] at now next
    change rank (report (seq ⟨i, by omega⟩)) < rank (report (seq ⟨i+1, bound⟩))
    omega

theorem grounded_trace_carrier_bound {S R : Type} {n : Nat} (seq : Fin n → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (step : AdjacentImprovement seq dominates) : n ≤ carrier.length := by
  have distinct := grounded_trace_distinct seq report dominates
    grounded irrefl trans step
  have subset : List.ofFn (fun i => report (seq i)) ⊆ carrier := by
    intro r member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact covered i
  simpa using nodup_length_le _ _ distinct subset

#print axioms collision_excludes_dominance
#print axioms adjacent_implies_pairwise
#print axioms grounded_trace_distinct
#print axioms distinct_reports_have_index_rank
#print axioms trace_rank_iff_distinct
#print axioms grounded_trace_carrier_bound

def reportOrder {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (a b : R) : Prop :=
  ∃ x y, report x = a ∧ report y = b ∧ dominates x y

theorem report_order_agrees {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (x y : S) :
    reportOrder report dominates (report x) (report y) ↔ dominates x y := by
  constructor
  · rintro ⟨a, b, sameA, sameB, edge⟩
    exact grounded a b x y sameA sameB edge
  · intro edge
    exact ⟨x, y, rfl, rfl, edge⟩

theorem grounding_iff_report_factor {S R : Type} (report : S → R)
    (dominates : S → S → Prop) :
    Grounded report dominates ↔
      ∃ order : R → R → Prop, ∀ x y, order (report x) (report y) ↔ dominates x y := by
  constructor
  · exact fun grounded => ⟨reportOrder report dominates, report_order_agrees report dominates grounded⟩
  · rintro ⟨order, agrees⟩ x y x' y' hx hy edge
    apply (agrees x' y').mp
    rw [← hx, ← hy]
    exact (agrees x y).mpr edge

theorem report_factor_unique_on_image {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (order : R → R → Prop) (agrees : ∀ x y, order (report x) (report y) ↔ dominates x y)
    (x y : S) : order (report x) (report y) ↔ reportOrder report dominates (report x) (report y) :=
  (agrees x y).trans (report_order_agrees report dominates
    ((grounding_iff_report_factor report dominates).mpr ⟨order, agrees⟩) x y).symm

theorem report_order_strict {S R : Type} (report : S → R) (dominates : S → S → Prop)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z) :
    (∀ a, ¬ reportOrder report dominates a a) ∧
    (∀ a b c, reportOrder report dominates a b → reportOrder report dominates b c →
      reportOrder report dominates a c) := by
  constructor
  · rintro a ⟨x, y, hx, hy, h⟩
    exact irrefl y (grounded x y y y (hx.trans hy.symm) rfl h)
  · rintro a b c ⟨x, y, hx, hy, first⟩ ⟨y', z, hy', hz, second⟩
    exact ⟨x, z, hx, hz, trans x y z first
      (grounded y' z y z (hy'.trans hy.symm) rfl second)⟩

-- Any decidable step test that forces improvement fails before the carrier is used up.
private theorem test_fails_before_capacity {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (test : Nat → Prop) [DecidablePred test]
    (improves : ∀ k, test k → dominates (seq (k + 1)) (seq k)) :
    ∃ k < carrier.length, ¬ test k := by
  rcases all_or_fail test carrier.length with all | found
  · let trajectory (i : Fin (carrier.length + 1)) := seq i.val
    have steps : AdjacentImprovement trajectory dominates := by
      intro i bound
      exact improves i (all i (Nat.lt_of_succ_lt_succ bound))
    have size := grounded_trace_carrier_bound trajectory report dominates carrier
      (fun i => covered i.val) grounded irrefl trans steps
    exact absurd size (Nat.not_succ_le_self _)
  · exact found

theorem failed_step_before_capacity {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) [DecidableRel dominates] (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z) :
    ∃ k < carrier.length, ¬ dominates (seq (k+1)) (seq k) :=
  test_fails_before_capacity seq report dominates carrier covered grounded irrefl trans
    (fun k => dominates (seq (k+1)) (seq k)) (fun _ h => h)

theorem step_into_repeat_can_improve :
    let report (t : Nat) := if t = 1 then 0 else 1
    report 0 = report 2 ∧ report 0 ≠ report 1 ∧ report 1 < report 2 ∧ ¬ report 0 < report 1 := by
  decide

#print axioms report_order_agrees
#print axioms grounding_iff_report_factor
#print axioms report_factor_unique_on_image
#print axioms report_order_strict
#print axioms failed_step_before_capacity
#print axioms step_into_repeat_can_improve

theorem admitted_prefix_budget (budget : Nat → Nat) (admitted : Nat → Prop) (n : Nat)
    (charged : ∀ k, admitted k → budget (k + 1) < budget k)
    (prefixAdmitted : ∀ k < n, admitted k) : n + budget n ≤ budget 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior := ih (fun k hk => prefixAdmitted k (by omega))
    have drop := charged n (prefixAdmitted n (Nat.lt_succ_self n))
    omega

theorem admission_fails_by_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    [DecidablePred admitted]
    (charged : ∀ k, admitted k → budget (k + 1) < budget k) :
    ∃ k ≤ budget 0, ¬ admitted k := by
  rcases all_or_fail admitted (budget 0 + 1) with all | ⟨k, before, bad⟩
  · have limit := admitted_prefix_budget budget admitted (budget 0 + 1) charged all
    omega
  · exact ⟨k, Nat.le_of_lt_succ before, bad⟩

theorem admission_fails_by_combined_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (budget : Nat → Nat) (admitted : Nat → Prop) [DecidablePred admitted]
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (charged : ∀ k, admitted k → budget (k + 1) < budget k) :
    ∃ k ≤ min (carrier.length - 1) (budget 0), ¬ admitted k := by
  obtain ⟨a, before, fails⟩ :=
    test_fails_before_capacity seq report dominates carrier covered grounded irrefl trans
      admitted improves
  obtain ⟨b, under, unpaid⟩ := admission_fails_by_budget budget admitted charged
  have within : a ≤ carrier.length - 1 := by omega
  by_cases le : carrier.length - 1 ≤ budget 0
  · exact ⟨a, by rw [Nat.min_eq_left le]; exact within, fails⟩
  · have le' : budget 0 ≤ carrier.length - 1 := by omega
    exact ⟨b, by rw [Nat.min_eq_right le']; exact under, unpaid⟩

def SaturatingAdmissionTrace (reports initial tick : Nat) : Nat :=
  min tick (min (reports - 1) initial)

theorem combined_admission_bound_attained (reports initial : Nat) (nonempty : 0 < reports) :
    let cap := min (reports - 1) initial
    let state := SaturatingAdmissionTrace reports initial
    let budget := fun k => initial - state k
    let admitted := fun k => state k < state (k + 1)
    (∀ k, state k < reports) ∧
    (∀ k, admitted k → budget (k + 1) < budget k) ∧
    (∀ k, admitted k ↔ k < cap) := by
  dsimp [SaturatingAdmissionTrace]
  refine ⟨?_, ?_, ?_⟩
  · intro k
    omega
  · intro k improves
    omega
  · intro k
    exact ⟨fun h => by omega, fun h => by omega⟩

#print axioms admitted_prefix_budget
#print axioms admission_fails_by_budget
#print axioms admission_fails_by_combined_bound
#print axioms combined_admission_bound_attained

def UnchargedCount (charged : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => UnchargedCount charged n + if charged n then 0 else 1

theorem mixed_prefix_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : Nat → Bool) (n : Nat) (prefixAdmitted : ∀ k < n, admitted k)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k) :
    n + budget n ≤ budget 0 + UnchargedCount charged n := by
  induction n with
  | zero => simp [UnchargedCount]
  | succ n ih =>
    have prior := ih (fun k hk => prefixAdmitted k (by omega))
    have valid := prefixAdmitted n (Nat.lt_succ_self n)
    cases mark : charged n with
    | false =>
      have charge := monotone n valid
      simp [UnchargedCount, mark]
      omega
    | true =>
      have charge := drop n valid mark
      simp [UnchargedCount, mark]
      omega

theorem charged_count_within_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    (charged : Nat → Bool) (n : Nat) (prefixAdmitted : ∀ k < n, admitted k)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k) :
    n - UnchargedCount charged n + budget n ≤ budget 0 := by
  have count (m : Nat) : UnchargedCount charged m ≤ m := by
    induction m with
    | zero => simp [UnchargedCount]
    | succ n ih =>
      cases mark : charged n <;> simp [UnchargedCount, mark] <;> omega
  have bound := mixed_prefix_budget budget admitted charged n prefixAdmitted monotone drop
  have within := count n
  omega

theorem mixed_admission_fails_by_budget (budget : Nat → Nat) (admitted : Nat → Prop)
    [DecidablePred admitted]
    (charged : Nat → Bool) (allowance : Nat)
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k)
    (freeCap : ∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) :
    ∃ k ≤ budget 0 + allowance, ¬ admitted k := by
  rcases all_or_fail admitted (budget 0 + allowance + 1) with all | ⟨k, before, bad⟩
  · have limit := mixed_prefix_budget budget admitted charged _ all monotone drop
    have limitFree := freeCap _ all
    omega
  · exact ⟨k, Nat.le_of_lt_succ before, bad⟩

theorem mixed_admission_combined_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (budget : Nat → Nat) (admitted : Nat → Prop) [DecidablePred admitted]
    (charged : Nat → Bool) (allowance : Nat)
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (monotone : ∀ k, admitted k → budget (k + 1) ≤ budget k)
    (drop : ∀ k, admitted k → charged k = true → budget (k + 1) < budget k)
    (freeCap : ∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) :
    ∃ k ≤ min (carrier.length - 1) (budget 0 + allowance), ¬ admitted k := by
  obtain ⟨a, before, fails⟩ :=
    test_fails_before_capacity seq report dominates carrier covered grounded irrefl trans
      admitted improves
  obtain ⟨b, under, unpaid⟩ := mixed_admission_fails_by_budget budget admitted charged allowance
    monotone drop freeCap
  by_cases le : carrier.length - 1 ≤ budget 0 + allowance
  · exact ⟨a, by omega, fails⟩
  · exact ⟨b, by omega, unpaid⟩

theorem uncharged_chain_bypasses_budget (n : Nat) :
    let state := fun t => min t n
    let budget : Nat → Nat := fun _ => 0
    let charged : Nat → Bool := fun _ => false
    (∀ t, state t < n + 1) ∧
    (∀ t < n, state t < state (t + 1) ∧ budget (t + 1) ≤ budget t) ∧
    (∀ t, charged t = true → budget (t + 1) < budget t) := by
  dsimp
  refine ⟨fun t => by omega, fun t h => ⟨by omega, Nat.le_refl _⟩, ?_⟩
  simp

private theorem uncharged_after (threshold n : Nat) :
    UnchargedCount (fun k => decide (k < threshold)) n = n - threshold := by
  induction n with
  | zero => simp [UnchargedCount]
  | succ n ih =>
    by_cases before : n < threshold
    · simp [UnchargedCount, before, ih]
      omega
    · simp [UnchargedCount, before, ih]
      omega

theorem mixed_admission_bound_attained (reports initial allowance : Nat) (positive : 0 < reports) :
    let cap := min (reports - 1) (initial + allowance)
    let state := fun k => min k cap
    let budget := fun k => initial - state k
    let charged := fun k => decide (k < initial)
    let admitted := fun k => state k < state (k + 1)
    (∀ k, state k < reports) ∧
    (∀ k, admitted k → budget (k + 1) ≤ budget k) ∧
    (∀ k, admitted k → charged k = true → budget (k + 1) < budget k) ∧
    (∀ n, (∀ k < n, admitted k) → UnchargedCount charged n ≤ allowance) ∧
    (∀ k, admitted k ↔ k < cap) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    omega
  · intro k _
    omega
  · intro k advances marked
    have before := of_decide_eq_true marked
    omega
  · intro n prefixAdmitted
    rw [uncharged_after]
    have bound : n ≤ min (reports - 1) (initial + allowance) := by
      apply Nat.le_of_not_gt
      intro tooLong
      have step := prefixAdmitted _ tooLong
      omega
    omega
  · intro k
    exact ⟨fun h => by omega, fun h => by omega⟩

#print axioms mixed_prefix_budget
#print axioms charged_count_within_budget
#print axioms mixed_admission_fails_by_budget
#print axioms mixed_admission_combined_bound
#print axioms uncharged_chain_bypasses_budget
#print axioms mixed_admission_bound_attained

theorem decision_tick_bound (decision : Nat → Nat) (stride n : Nat)
    (first : decision 0 ≤ stride)
    (next : ∀ k < n, decision (k + 1) ≤ decision k + stride) :
    decision n ≤ (n + 1) * stride := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    have prior := ih (fun k hk => next k (by omega))
    have advance := next n (Nat.lt_succ_self n)
    rw [Nat.succ_mul]
    omega

theorem hold_sync_first_refusal_bound {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (carrier : List R)
    (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ s, ¬ dominates s s)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (admitted : Nat → Prop) [DecidablePred admitted]
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (decision : Nat → Nat) (hold : Nat) (first : decision 0 ≤ hold + 1)
    (next : ∀ k, admitted k → decision (k + 1) ≤ decision k + (hold + 1)) :
    ∃ k < carrier.length, (¬ admitted k) ∧
      (∀ j < k, admitted j) ∧ decision k ≤ carrier.length * (hold + 1) := by
  obtain ⟨bound, under, fails⟩ :=
    test_fails_before_capacity seq report dominates carrier covered grounded irrefl trans
      admitted improves
  obtain ⟨k, le, stop, prior⟩ := first_fail admitted bound fails
  have deadline := decision_tick_bound decision (hold + 1) k first (fun j hj => next j (prior j hj))
  exact ⟨k, by omega, stop, prior, Nat.le_trans deadline (Nat.mul_le_mul_right _ (by omega))⟩

theorem hold_sync_bound_attained (count hold : Nat) (positive : 0 < count) :
    let report := fun k => min k (count - 1)
    let sample := fun k (_ : Nat) => report (k + 1)
    let stable := fun k => ∀ j ≤ hold, sample k j = sample k 0
    let admitted := fun k => report k < sample k 0 ∧ stable k
    let decision := fun k => (k + 1) * (hold + 1)
    (∀ k, report k < count) ∧
    (∀ k, admitted k ↔ k < count - 1) ∧
    decision 0 = hold + 1 ∧
    (∀ k, decision (k + 1) = decision k + (hold + 1)) ∧
    decision (count - 1) = count * (hold + 1) := by
  dsimp
  refine ⟨fun k => by omega, ?_, by simp, fun k => Nat.succ_mul _ _, ?_⟩
  · intro k
    constructor
    · intro h
      have h1 := h.1
      clear h
      omega
    · intro h
      exact ⟨by omega, fun _ _ => rfl⟩
  · rw [show count - 1 + 1 = count by omega]

theorem hold_sync_refusal_can_be_fresh :
    let baseline := 0
    let sample := fun j : Nat => if j = 1 then 1 else 2
    baseline < sample 0 ∧ sample 0 = sample 2 ∧
      ¬ (∀ j ≤ 2, sample j = sample 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro stable
  have interior := stable 1 (by decide)
  contradiction

theorem untimed_admission_can_wait (ceiling hold : Nat) :
    ∃ decision : Nat → Nat,
      (∀ k, decision (k + 1) = decision k + (hold + 1)) ∧ ceiling < decision 0 := by
  refine ⟨fun k => ceiling + 1 + (k + 1) * (hold + 1), ?_, ?_⟩
  · intro k
    change ceiling + 1 + ((k + 1) + 1) * (hold + 1) =
      ceiling + 1 + (k + 1) * (hold + 1) + (hold + 1)
    rw [Nat.succ_mul, Nat.add_assoc (ceiling + 1)]
  · simp only [Nat.zero_add, Nat.one_mul]
    omega

#print axioms decision_tick_bound
#print axioms hold_sync_first_refusal_bound
#print axioms hold_sync_bound_attained
#print axioms hold_sync_refusal_can_be_fresh
#print axioms untimed_admission_can_wait

theorem covered_uniform_sync_repeats {V R : Type} (report : Nat → V → R) (lag : Nat)
    (observed : V → V → Prop) (coverage : ∀ v, ∃ observer, observed observer v)
    (agrees : ∀ observer v, observed observer v → report (lag - lag) v = report lag v) :
    report lag = report 0 := by
  funext v
  obtain ⟨observer, edge⟩ := coverage v
  simpa using (agrees observer v edge).symm

theorem uniform_sync_first_failure {S R : Type} (seq : Nat → S) (report : S → R)
    (dominates : S → S → Prop) (carrier : List R) (covered : ∀ i, report (seq i) ∈ carrier)
    (grounded : Grounded report dominates) (irrefl : ∀ x, ¬ dominates x x)
    (trans : ∀ x y z, dominates x y → dominates y z → dominates x z)
    (admitted : Nat → Prop) [DecidablePred admitted] (lag : Nat) (positive : 0 < lag)
    (improves : ∀ k, admitted k → dominates (seq (k + 1)) (seq k))
    (sync : admitted (lag - 1) → report (seq lag) = report (seq 0)) :
    ∃ k < min lag carrier.length, ¬ admitted k ∧ ∀ j < k, admitted j := by
  have lagFailure : ∃ k < lag, ¬ admitted k := by
    rcases all_or_fail admitted lag with all | found
    · exfalso
      let trace (i : Fin (lag + 1)) := seq i.val
      have steps : AdjacentImprovement trace dominates :=
        fun k bound => improves k (all k (by omega))
      have desc := adjacent_implies_pairwise trace dominates steps trans
        ⟨0, by omega⟩ ⟨lag, by omega⟩ positive
      exact collision_excludes_dominance report dominates grounded irrefl _ _
        (sync (all (lag - 1) (by omega))) desc
    · exact found
  have capacityFailure : ∃ k < carrier.length, ¬ admitted k :=
    test_fails_before_capacity seq report dominates carrier covered grounded irrefl trans
      admitted improves
  have witness : ∃ k < min lag carrier.length, ¬ admitted k := by
    by_cases short : lag ≤ carrier.length
    · obtain ⟨k, under, fail⟩ := lagFailure
      exact ⟨k, Nat.lt_min.mpr ⟨under, Nat.lt_of_lt_of_le under short⟩, fail⟩
    · obtain ⟨k, under, fail⟩ := capacityFailure
      exact ⟨k, Nat.lt_min.mpr ⟨Nat.lt_trans under (Nat.gt_of_not_le short), under⟩, fail⟩
  obtain ⟨k, under, fail⟩ := witness
  obtain ⟨m, le, stop, prior⟩ := first_fail admitted k fail
  exact ⟨m, Nat.lt_of_le_of_lt le under, stop, prior⟩

theorem uniform_sync_skip_bound_attained (count lag : Nat) (positive : 0 < count)
    (delay : 0 < lag) :
    let report := fun k => min k (count - 1)
    let admitted := fun k => report k < report (k + 1) ∧
      (lag ≤ k + 1 → report (k + 1 - lag) = report (k + 1))
    (∀ k, report k < count) ∧ (∀ k, admitted k ↔ k + 1 < min lag count) := by
  dsimp
  refine ⟨fun k => by omega, fun k => ?_⟩
  constructor
  · rintro ⟨step, compare⟩
    by_cases full : lag ≤ k + 1
    · have same := compare full
      clear compare
      omega
    · clear compare
      omega
  · intro before
    exact ⟨by omega, fun full => by omega⟩

theorem uniform_sync_clipped_first_failure {S R : Type} (seq : Nat → S)
    (report : S → R) (dominates : S → S → Prop) (lag : Nat) (positive : 0 < lag)
    (grounded : Grounded report dominates) (irrefl : ∀ x, ¬ dominates x x) :
    ¬ (dominates (seq 1) (seq 0) ∧ report (seq (1 - lag)) = report (seq 1)) := by
  rintro ⟨step, agrees⟩
  have zero : 1 - lag = 0 := by omega
  rw [zero] at agrees
  exact collision_excludes_dominance report dominates grounded irrefl _ _ agrees.symm step

theorem uniform_sync_refusal_routes (improves defined agrees : Prop) :
    (improves → defined → (¬ (improves ∧ defined ∧ agrees) ↔ ¬ agrees)) ∧
    (¬ defined → ¬ (improves ∧ defined ∧ agrees)) := by
  exact ⟨fun hi hd => by simp [hi, hd], fun missing admitted => missing admitted.2.1⟩

theorem uniform_sync_order_can_fail_before_lag :
    let report := fun k : Nat => if k < 2 then 0 else 1
    (∀ k, report k < 2) ∧ report 2 = 1 ∧
      ¬ (report 0 < report 1) ∧ ¬ (2 ≤ 1) := by
  refine ⟨fun k => ?_, by decide, by decide, by decide⟩
  change (if k < 2 then 0 else 1) < 2
  split <;> decide

#print axioms covered_uniform_sync_repeats
#print axioms uniform_sync_first_failure
#print axioms uniform_sync_skip_bound_attained
#print axioms uniform_sync_clipped_first_failure
#print axioms uniform_sync_refusal_routes
#print axioms uniform_sync_order_can_fail_before_lag

end ReportGroundedRanking
