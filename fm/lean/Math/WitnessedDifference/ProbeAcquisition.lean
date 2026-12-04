import WitnessedDifference.FamilyKnowledge

/-!
# Probe acquisition: the n(n-1)/2 worst-case bound, lower bound and sufficiency

Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b.
* `research/actor_institution/lean/ResearchActorInstitution/Acquisition.lean`
  (`run_congr`, `merge_agrees`, `uncovered_pair`, `lower_bound`, `no_acquisition_below_bound`,
  `no_acquisition_in_fewer_steps`, `no_acquisition_below_half_square`,
  `transcripts_identical_capabilities_differ`, `complete_evaluator_for_two`,
  `complete_table_acquires`, `acquisition_cost_exact`, `acquires_implies_fixes`,
  `empty_transcript_fixes_nothing`, `exact_promise_zero_probes_two`, `proposal_count_two`);
* `textbook/institutions/units/12_probing_an_actor.md`, `13_the_probe_lower_bound.md`,
  `14_the_complete_table_acquires.md`,
  `15_fixing_a_partition_and_the_promised_count_refutation.md` (prose for the same results).

Layer: operational specification (a protocol grammar with a cost count) with a structural
obstruction as its lower half. Nothing here is a performed witnessing.

The module has two named parts. Part A (lower bound): any adaptive equality-probe protocol that
asks fewer than n(n-1)/2 probes leaves some actor on the range `n` not sharply acquired, by the
merge adversary and a choice-free uncovered pair. Part B (sufficiency): the complete table of
n(n-1)/2 probes acquires every actor. `acquisition_cost_exact` combines them.

Minimum (task, class, cost). Task: for every actor `p : Nat -> Nat`, produce an evaluator that is
sharp for `p` on `0..n-1` (says "same" exactly when `p` agrees). Comparison class: adaptive
equality-probe protocols (the next probe is chosen from the transcript so far) together with an
external rule that builds the evaluator from the final transcript. Cost measure: the number of
probes asked, worst case over actors. The lower bound ranges over every protocol and every rule;
attainment is the scripted complete table with a fixed rule.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* probe grammar admitted: one probe is the question `p x = p y`; its cost is one; the protocol
  sees the actor only through answers (`runP`).
* protocol and rule are supplied external functions, not derived; no restriction on them.
* chosen carrier: actors are `Nat -> Nat`, the range is `0..n-1`, pairs are `Nat` pairs.
* chosen readout: an evaluator is a verdict function `Nat -> Nat -> Bool` read as "same class";
  sharpness is `Sharp n E p`. This replaces the legacy list-of-views `Evaluator` (see below).
* `DecidableEq` on `Nat` only; no choice principle. The counting step reuses the choice-free
  `nodup_length_le` of `FamilyKnowledge` (pairs are coded as two-element lists).
* the shared index (datum `x` is the same datum for protocol and actor) is supplied.

Differences from the legacy statements.
* Restated: the legacy `Evaluator` is a list of views and `Sharp` is read through `verdictB`
  of the sealed two-theorems tree, which Omega's lean4 does not have. Here an evaluator is a
  verdict function. The lower bound is then stronger in form (it covers any verdict function,
  hence any view-list evaluator read through a verdict); the sufficiency half is the weaker
  readout of the table (`sameT`), not the legacy one-view-per-datum table `tableE`.
* Not carried: `log_views`, `acquired_kernel`, `logE` (the view bound `ceil(log2 k)` from the
  two-theorems tree) and `classCount_congr`, `sharp_congr`; they need the sealed `pQ`
  and `sharpObserver`. OPEN here.
* `FactorsOn` of RetentionAndRefusal is not used. `WdpBatch7.allPairsCount` is arithmetic only
  and is cited, not imported; `allPairs` and its length are rebuilt here.
* The legacy remark that the promised-count refutation holds at every `n = N <= 6` is a model
  run in the legacy finite model and is not carried; only `n = N = 2` is decided here, and it is
  a countermodel to the promised count, stated as a refutation (`promised_count_refuted`).
* `run_consistent` is carried as a helper (it is not used by a later theorem); `classCount [0,1]
  [p]` of the legacy is the `information` of `FamilyKnowledge`.

Negative fixtures: `lower_bound_instance` (the hypotheses of the lower bound are satisfiable),
`fixed_family_cheap` (the bound is about every actor on the range; for the fixed family
`{id, merge 0 1}` one probe suffices), `empty_transcript_fixes_nothing` (the empty transcript does
not fix the partition, so `acquires_implies_fixes` has a non-trivial hypothesis),
`promised_count_refuted` (zero probes suffice at `n = N = 2` while the promised count is 1).
`acquisition_cost_exact` is attained at `k = n(n-1)/2`, so the strict inequality `k < ...` of the
lower bound cannot be relaxed.

OPEN/OWED: converse of `acquires_implies_fixes` (an evaluator computed from a partition-fixing
transcript); the view-count bound; no claim for non-adaptive-only or randomized protocols beyond
what the quantifier over `Proto` covers.
-/

namespace WitnessedDifference.ProbeAcquisition

/-- A transcript: probed pairs with the recorded answer. -/
abbrev Tr := List (Nat × Nat × Bool)
/-- An adaptive protocol: next pair from the transcript so far, or stop. -/
abbrev Proto := Tr → Option (Nat × Nat)
/-- An evaluator, read as a verdict "same class". -/
abbrev Eval := Nat → Nat → Bool

/-- The recorded answer of the actor `p` to the probe `pr`. -/
def answer (p : Nat → Nat) (pr : Nat × Nat) : Nat × Nat × Bool :=
  (pr.1, pr.2, decide (p pr.1 = p pr.2))

/-- Run the protocol against `p` for at most `k` steps. -/
def runP (pol : Proto) (p : Nat → Nat) : Nat → Tr
  | 0 => []
  | k + 1 =>
    match pol (runP pol p k) with
    | none => runP pol p k
    | some pr => runP pol p k ++ [answer p pr]

/-- The evaluator `E` is sharp for `p` on `0..n-1`. -/
def Sharp (n : Nat) (E : Eval) (p : Nat → Nat) : Prop :=
  ∀ x, x < n → ∀ y, y < n → (E x y = true ↔ p x = p y)

instance (n : Nat) (E : Eval) (p : Nat → Nat) : Decidable (Sharp n E p) := by
  unfold Sharp; infer_instance

/-- The actor `p` answers every entry of `T` as recorded. -/
def Consistent (T : Tr) (p : Nat → Nat) : Prop :=
  ∀ e, e ∈ T → decide (p e.1 = p e.2.1) = e.2.2

/-- The pair `(x, y)` is the unordered pair of the entry `e`. -/
def isPair (e : Nat × Nat × Bool) (x y : Nat) : Bool :=
  (decide (e.1 = x) && decide (e.2.1 = y)) || (decide (e.1 = y) && decide (e.2.1 = x))

theorem isPair_iff (e : Nat × Nat × Bool) (x y : Nat) :
    isPair e x y = true ↔ (e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x) := by
  simp only [isPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- The unordered pair `{x, y}` occurs in the transcript. -/
def asked (T : Tr) (x y : Nat) : Bool := T.any (fun e => isPair e x y)

theorem asked_iff (T : Tr) (x y : Nat) :
    asked T x y = true ↔ ∃ e, e ∈ T ∧ ((e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) := by
  simp only [asked, List.any_eq_true, isPair_iff]

/-! ## Part A: the lower bound -/

theorem run_succ_none {pol : Proto} {p : Nat → Nat} {k : Nat}
    (hyp : pol (runP pol p k) = none) : runP pol p (k + 1) = runP pol p k := by
  simp only [runP, hyp]

theorem run_succ_some {pol : Proto} {p : Nat → Nat} {k : Nat} {pr : Nat × Nat}
    (hyp : pol (runP pol p k) = some pr) : runP pol p (k + 1) = runP pol p k ++ [answer p pr] := by
  simp only [runP, hyp]

theorem run_mono (pol : Proto) (p : Nat → Nat) (k : Nat) (e : Nat × Nat × Bool)
    (hm : e ∈ runP pol p k) : e ∈ runP pol p (k + 1) := by
  cases hq : pol (runP pol p k) with
  | none => rw [run_succ_none hq]; exact hm
  | some pr => rw [run_succ_some hq]; exact List.mem_append_left _ hm

/-- At most one probe per step. -/
theorem run_length_le (pol : Proto) (p : Nat → Nat) : ∀ k, (runP pol p k).length ≤ k := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k IH =>
    cases hq : pol (runP pol p k) with
    | none => rw [run_succ_none hq]; omega
    | some pr =>
      rw [run_succ_some hq, List.length_append, List.length_singleton]
      omega

/-- The transcript an actor produces is consistent with that actor. -/
theorem run_consistent (pol : Proto) (p : Nat → Nat) : ∀ k, Consistent (runP pol p k) p := by
  intro k
  induction k with
  | zero => intro e hm; cases hm
  | succ k IH =>
    intro e hm
    cases hq : pol (runP pol p k) with
    | none => rw [run_succ_none hq] at hm; exact IH e hm
    | some pr =>
      rw [run_succ_some hq] at hm
      rcases List.mem_append.mp hm with hm | hm
      · exact IH e hm
      · rw [List.mem_singleton.mp hm]; rfl

/-- Transcripts depend only on the equality pattern of the actor on the pairs it was asked:
if `p'` answers every entry of the `p`-transcript as `p` does, the transcripts coincide. -/
theorem run_congr (pol : Proto) (p p' : Nat → Nat) :
    ∀ k, (∀ e, e ∈ runP pol p k → decide (p' e.1 = p' e.2.1) = decide (p e.1 = p e.2.1)) →
      runP pol p' k = runP pol p k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k IH =>
    intro hyp
    have IH' := IH (fun e hm => hyp e (run_mono pol p k e hm))
    cases hq : pol (runP pol p k) with
    | none =>
      rw [run_succ_none hq]
      have hπ' : pol (runP pol p' k) = none := by rw [IH']; exact hq
      rw [run_succ_none hπ', IH']
    | some pr =>
      have hin : answer p pr ∈ runP pol p (k + 1) := by
        rw [run_succ_some hq]; exact List.mem_append_right _ List.mem_cons_self
      have hdc : decide (p' pr.1 = p' pr.2) = decide (p pr.1 = p pr.2) := hyp _ hin
      have hπ' : pol (runP pol p' k) = some pr := by rw [IH']; exact hq
      rw [run_succ_some hq, run_succ_some hπ', IH']
      show runP pol p k ++ [(pr.1, pr.2, decide (p' pr.1 = p' pr.2))] =
        runP pol p k ++ [(pr.1, pr.2, decide (p pr.1 = p pr.2))]
      rw [hdc]

/-- The actor that sends `y` to `x` and fixes every other datum. -/
def mergeAct (x y : Nat) : Nat → Nat := fun z => if z = y then x else z

/-- Off the pair `{x, y}` the merge actor answers like the identity. -/
theorem merge_agrees {x y a b : Nat} (hna : ¬ (a = x ∧ b = y)) (hnb : ¬ (a = y ∧ b = x)) :
    (mergeAct x y a = mergeAct x y b) ↔ a = b := by
  unfold mergeAct
  cases Nat.decEq a y with
  | isTrue hya =>
    cases Nat.decEq b y with
    | isTrue hyb =>
      rw [if_pos hya, if_pos hyb]
      exact ⟨fun _ => by omega, fun _ => rfl⟩
    | isFalse hyb =>
      rw [if_pos hya, if_neg hyb]
      have hnx : b ≠ x := fun e => hnb ⟨hya, e⟩
      exact ⟨fun e => absurd e.symm hnx, fun e => by omega⟩
  | isFalse hya =>
    cases Nat.decEq b y with
    | isTrue hyb =>
      rw [if_neg hya, if_pos hyb]
      have hny : a ≠ x := fun e => hna ⟨e, hyb⟩
      exact ⟨fun e => absurd e hny, fun e => by omega⟩
    | isFalse hyb =>
      rw [if_neg hya, if_neg hyb]

/-- The merge actor identifies `x` and `y` when `x < y` (it separates them under the identity). -/
theorem merge_merges {x y : Nat} (hlt : x < y) : mergeAct x y x = mergeAct x y y := by
  show (if x = y then x else x) = (if y = y then x else y)
  rw [if_neg (Nat.ne_of_lt hlt), if_pos rfl]

/-- All unordered pairs `i < j < n`. -/
def allPairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => allPairs n ++ (List.range n).map (fun a => (a, n))

theorem mem_allPairs (i j : Nat) : ∀ n : Nat, (i, j) ∈ allPairs n ↔ i < j ∧ j < n := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro hyp; cases hyp
    · intro hyp; exact absurd hyp.2 (Nat.not_lt_zero j)
  | succ n IH =>
    show (i, j) ∈ allPairs n ++ (List.range n).map (fun a => (a, n)) ↔ _
    rw [List.mem_append, List.mem_map, IH]
    constructor
    · rintro (hyp | ⟨a, ha, hij⟩)
      · exact ⟨hyp.1, Nat.lt_succ_of_lt hyp.2⟩
      · have c1 := (Prod.mk.inj hij).1
        have c2 := (Prod.mk.inj hij).2
        have := List.mem_range.mp ha
        exact ⟨by omega, by omega⟩
    · rintro ⟨hij, hjn⟩
      cases Nat.decEq j n with
      | isTrue hyp => exact Or.inr ⟨i, List.mem_range.mpr (by omega), by rw [hyp]⟩
      | isFalse hyp => exact Or.inl ⟨hij, by omega⟩

theorem nodup_range_n : ∀ n : Nat, (List.range n).Nodup := by
  intro n
  induction n with
  | zero => exact List.nodup_nil
  | succ n IH =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨IH, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hbb
    rw [List.mem_singleton.mp hbb]
    exact Nat.ne_of_lt (List.mem_range.mp ha)

theorem allPairs_nodup : ∀ n : Nat, (allPairs n).Nodup := by
  intro n
  induction n with
  | zero => exact List.nodup_nil
  | succ n IH =>
    show (allPairs n ++ (List.range n).map (fun a => (a, n))).Nodup
    rw [List.nodup_append]
    refine ⟨IH, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hyp e => hyp (Prod.mk.inj e).1) (nodup_range_n n)
    · intro a ha b hbb
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbb
      obtain ⟨x, y⟩ := a
      have hlt := (mem_allPairs x y n).mp ha
      intro e
      have := (Prod.mk.inj e).2
      omega

/-- The pair count is `n(n-1)/2`: twice the number of pairs is `n(n-1)`. -/
theorem allPairs_length : ∀ n : Nat, 2 * (allPairs n).length = n * (n - 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ m IH =>
    show 2 * (allPairs m ++ (List.range m).map (fun a => (a, m))).length = (m + 1) * (m + 1 - 1)
    rw [List.length_append, List.length_map, List.length_range]
    cases m with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel] at IH ⊢
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at IH ⊢
      omega

/-- Either every pair of the list was asked, or some listed pair was not. -/
theorem all_or_witness (T : Tr) : ∀ L : List (Nat × Nat),
    (∀ pr, pr ∈ L → asked T pr.1 pr.2 = true) ∨ ∃ pr, pr ∈ L ∧ asked T pr.1 pr.2 = false
  | [] => Or.inl (fun _ hyp => by cases hyp)
  | a :: t => by
    cases hbb : asked T a.1 a.2 with
    | false => exact Or.inr ⟨a, List.mem_cons_self, hbb⟩
    | true =>
      rcases all_or_witness T t with hyp | ⟨pr, hpm, hf⟩
      · refine Or.inl fun pr hpm => ?_
        rcases List.mem_cons.mp hpm with e | e
        · rw [e]; exact hbb
        · exact hyp pr e
      · exact Or.inr ⟨pr, List.mem_cons_of_mem _ hpm, hf⟩

/-- Pairs coded as two-element lists, to reuse the choice-free `nodup_length_le`. -/
def code (pr : Nat × Nat) : List Nat := [pr.1, pr.2]

/-- The unordered pair of an entry, coded. -/
def entryCode (e : Nat × Nat × Bool) : List Nat := [min e.1 e.2.1, max e.1 e.2.1]

/-- A transcript shorter than the pair count leaves some pair `x < y < n` unprobed. -/
theorem uncovered_pair (n : Nat) (T : Tr) (hless : T.length < (allPairs n).length) :
    ∃ x y, x < y ∧ y < n ∧ asked T x y = false := by
  rcases all_or_witness T (allPairs n) with hcov | ⟨pr, hpm, hf⟩
  · exfalso
    have hss : (allPairs n).map code ⊆ T.map entryCode := by
      intro c hc
      obtain ⟨⟨x, y⟩, hlt, rfl⟩ := List.mem_map.mp hc
      have hlk := (mem_allPairs x y n).mp hlt
      obtain ⟨e, hm, hcs⟩ := (asked_iff T x y).mp (hcov (x, y) hlt)
      refine List.mem_map.mpr ⟨e, hm, ?_⟩
      unfold entryCode code
      have hlz := Nat.le_of_lt hlk.1
      rcases hcs with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rw [c1, c2, Nat.min_eq_left hlz, Nat.max_eq_right hlz]
      · rw [c1, c2, Nat.min_eq_right hlz, Nat.max_eq_left hlz]
    have hnq : ((allPairs n).map code).Nodup :=
      List.Pairwise.map code (fun a b hdf e => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        have h' := List.cons.inj e
        have h'' := List.cons.inj h'.2
        exact hdf (by
          have e1 : a1 = b1 := h'.1
          have e2 : a2 = b2 := h''.1
          rw [e1, e2])) (allPairs_nodup n)
    have hlq := FamilyKnowledge.nodup_length_le hnq hss
    rw [List.length_map, List.length_map] at hlq
    omega
  · obtain ⟨x, y⟩ := pr
    have hlt := (mem_allPairs x y n).mp hpm
    exact ⟨x, y, hlt.1, hlt.2, hf⟩

/-- **Merge adversary.** If the identity actor's transcript is shorter than the pair count,
some `mergeAct x y` with `x < y < n` produces the same transcript. -/
theorem lower_bound (n : Nat) (pol : Proto) (k : Nat)
    (hless : (runP pol (fun z => z) k).length < (allPairs n).length) :
    ∃ x y, x < y ∧ y < n ∧ runP pol (mergeAct x y) k = runP pol (fun z => z) k := by
  obtain ⟨x, y, hlt, hbd, hun⟩ := uncovered_pair n _ hless
  refine ⟨x, y, hlt, hbd, run_congr pol _ _ k ?_⟩
  intro e hm
  have hdf : ¬ ((e.1 = x ∧ e.2.1 = y) ∨ (e.1 = y ∧ e.2.1 = x)) := by
    intro hc
    have := (asked_iff _ x y).mpr ⟨e, hm, hc⟩
    rw [hun] at this
    cases this
  have hiq := merge_agrees (x := x) (y := y) (a := e.1) (b := e.2.1)
    (fun hyp => hdf (Or.inl hyp)) (fun hyp => hdf (Or.inr hyp))
  exact decide_eq_decide.mpr hiq

/-- Below the bound no rl rescues the protocol: some actor is not sharply acquired. -/
theorem no_acquisition_below_bound (n : Nat) (pol : Proto) (rl : Tr → Eval) (k : Nat)
    (hless : (runP pol (fun z => z) k).length < (allPairs n).length) :
    ∃ p : Nat → Nat, ¬ Sharp n (rl (runP pol p k)) p := by
  obtain ⟨x, y, hlt, hbd, htr⟩ := lower_bound n pol k hless
  have hxn : x < n := Nat.lt_trans hlt hbd
  cases hvv : rl (runP pol (fun z => z) k) x y with
  | true =>
    refine ⟨fun z => z, fun hsh => ?_⟩
    exact absurd ((hsh x hxn y hbd).mp hvv) (Nat.ne_of_lt hlt)
  | false =>
    refine ⟨mergeAct x y, fun hsh => ?_⟩
    rw [htr] at hsh
    have := (hsh x hxn y hbd).mpr (merge_merges hlt)
    rw [hvv] at this
    cases this

/-- The same, for a step budget `k` below the pair count. -/
theorem no_acquisition_in_fewer_steps (n : Nat) (pol : Proto) (rl : Tr → Eval) (k : Nat)
    (hkk : k < (allPairs n).length) : ∃ p : Nat → Nat, ¬ Sharp n (rl (runP pol p k)) p :=
  no_acquisition_below_bound n pol rl k (Nat.lt_of_le_of_lt (run_length_le pol _ k) hkk)

/-- In the seed's count: `2k < n(n-1)` steps never acquire every actor. -/
theorem no_acquisition_below_half_square (n : Nat) (pol : Proto) (rl : Tr → Eval) (k : Nat)
    (hkk : 2 * k < n * (n - 1)) : ∃ p : Nat → Nat, ¬ Sharp n (rl (runP pol p k)) p := by
  apply no_acquisition_in_fewer_steps n pol rl k
  have := allPairs_length n
  omega

/-- Transcript silence: below the bound, two actors with the same transcript differ in
capability on a pair of the range (one merges it, the other separates it). -/
theorem transcripts_silent_below_bound (n : Nat) (pol : Proto) (k : Nat)
    (hless : (runP pol (fun z => z) k).length < (allPairs n).length) :
    ∃ p p' : Nat → Nat, runP pol p k = runP pol p' k ∧
      ∃ x y, x < n ∧ y < n ∧ p x = p y ∧ p' x ≠ p' y := by
  obtain ⟨x, y, hlt, hbd, htr⟩ := lower_bound n pol k hless
  exact ⟨mergeAct x y, fun z => z, htr, x, y, Nat.lt_trans hlt hbd, hbd, merge_merges hlt,
    Nat.ne_of_lt hlt⟩

/-- Satisfiability of the lower-bound hypothesis: asking the single pair `(0,1)` on two points,
zero steps are below the bound. -/
theorem lower_bound_instance :
    (runP (fun _ => some (0, 1)) (fun z => z) 0).length < (allPairs 2).length := by
  decide

/-! ## The fixed family is cheap -/

/-- Probe `(0, 1)` always. -/
def probe01 : Proto := fun _ => some (0, 1)

/-! ## Part B: sufficiency, the complete table -/

/-- Ask the pairs of a script in order, then stop. -/
def scripted (L : List (Nat × Nat)) : Proto := fun T =>
  match L.drop T.length with
  | [] => none
  | pr :: _ => some pr

theorem run_scripted (L : List (Nat × Nat)) (p : Nat → Nat) :
    ∀ j, j ≤ L.length → runP (scripted L) p j = (L.take j).map (answer p) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j IH =>
    intro hjj
    have hlk : j < L.length := hjj
    have IH' := IH (Nat.le_of_lt hlk)
    have hln : (runP (scripted L) p j).length = j := by
      rw [IH', List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlk)]
    have hstp : scripted L (runP (scripted L) p j) = some L[j] := by
      show (match L.drop (runP (scripted L) p j).length with
        | [] => none
        | pr :: _ => some pr) = some L[j]
      rw [hln, List.drop_eq_getElem_cons hlk]
    rw [run_succ_some hstp, IH', ← List.take_append_getElem hlk, List.map_append,
      List.map_cons, List.map_nil]

/-- The complete table of answers on `0..n-1`. -/
def fullT (n : Nat) (p : Nat → Nat) : Tr := (allPairs n).map (answer p)

theorem run_complete (n : Nat) (p : Nat → Nat) :
    runP (scripted (allPairs n)) p (allPairs n).length = fullT n p := by
  rw [run_scripted _ _ _ (Nat.le_refl _), List.take_length]
  rfl

/-- Read "same class" off a transcript: equal data, or a probed pair answered "same". -/
def sameT (T : Tr) (a b : Nat) : Bool :=
  decide (a = b) || T.any (fun e => isPair e a b && e.2.2)

theorem sameT_full (n : Nat) (p : Nat → Nat) (a b : Nat) (ha : a < n) (hbb : b < n) :
    sameT (fullT n p) a b = true ↔ p a = p b := by
  unfold sameT fullT
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    List.mem_map, isPair_iff]
  constructor
  · rintro (hyp | ⟨e, ⟨pr, _, rfl⟩, hdisj, hvv⟩)
    · rw [hyp]
    · have hpq : p pr.1 = p pr.2 := of_decide_eq_true hvv
      rcases hdisj with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have c1' : pr.1 = a := c1
        have c2' : pr.2 = b := c2
        rw [← c1', ← c2']; exact hpq
      · have c1' : pr.1 = b := c1
        have c2' : pr.2 = a := c2
        rw [← c1', ← c2']; exact hpq.symm
  · intro hpe
    cases Nat.decEq a b with
    | isTrue e => exact Or.inl e
    | isFalse ne =>
      apply Or.inr
      cases Nat.lt_or_ge a b with
      | inl hna =>
        exact ⟨answer p (a, b), ⟨(a, b), (mem_allPairs a b n).mpr ⟨hna, hbb⟩, rfl⟩,
          Or.inl ⟨rfl, rfl⟩, decide_eq_true hpe⟩
      | inr hnb =>
        have hnb' : b < a := Nat.lt_of_le_of_ne hnb (fun e => ne e.symm)
        exact ⟨answer p (b, a), ⟨(b, a), (mem_allPairs b a n).mpr ⟨hnb', ha⟩, rfl⟩,
          Or.inr ⟨rfl, rfl⟩, decide_eq_true hpe.symm⟩

/-- **Sufficiency.** The complete table of probes, read by `sameT`, is sharp for every actor. -/
theorem complete_table_acquires (n : Nat) (p : Nat → Nat) :
    Sharp n (sameT (runP (scripted (allPairs n)) p (allPairs n).length)) p := by
  rw [run_complete]
  intro x hxn y hyn
  exact sameT_full n p x y hxn hyn

/-- **Exact worst-case cost.** Fewer than `n(n-1)/2` probes never acquire every actor (any
protocol, any rl); the complete table of exactly `n(n-1)/2` probes does; and the count is
`n(n-1)/2`. -/
theorem acquisition_cost_exact (n : Nat) :
    (∀ (pol : Proto) (rl : Tr → Eval) (k : Nat), k < (allPairs n).length →
      ∃ p : Nat → Nat, ¬ Sharp n (rl (runP pol p k)) p) ∧
    (∃ (pol : Proto) (rl : Tr → Eval),
      ∀ p : Nat → Nat, Sharp n (rl (runP pol p (allPairs n).length)) p) ∧
    2 * (allPairs n).length = n * (n - 1) :=
  ⟨fun pol rl k hkk => no_acquisition_in_fewer_steps n pol rl k hkk,
   ⟨scripted (allPairs n), sameT, fun p => complete_table_acquires n p⟩, allPairs_length n⟩

/-- **Fixed family: one probe suffices.** For `{id, merge 0 1}` on two points the single probe
`(0,1)` and the rl `sameT` acquire both members; this does not contradict the bound, which
quantifies over every actor on the range. -/
theorem fixed_family_cheap :
    Sharp 2 (sameT (runP probe01 (fun z => z) 1)) (fun z => z) ∧
    Sharp 2 (sameT (runP probe01 (mergeAct 0 1) 1)) (mergeAct 0 1) ∧
    runP probe01 (fun z => z) 1 ≠ runP probe01 (mergeAct 0 1) 1 := by
  decide

/-! ## Fixing the partition, and the refuted promised count -/

/-- The transcript fixes the partition on `0..n-1`: all consistent actors agree on every pair. -/
def Fixes (n : Nat) (T : Tr) : Prop :=
  ∀ p p', Consistent T p → Consistent T p' →
    ∀ x, x < n → ∀ y, y < n → (p x = p y ↔ p' x = p' y)

/-- An evaluator sharp for every actor consistent with `T` forces `T` to fix the partition. -/
theorem acquires_implies_fixes (n : Nat) (T : Tr) (E : Eval)
    (hyp : ∀ p, Consistent T p → Sharp n E p) : Fixes n T := by
  intro p p' hpc hpc' x hxn y hyn
  rw [← hyp p hpc x hxn y hyn, ← hyp p' hpc' x hxn y hyn]

/-- Fixture: the empty transcript fixes nothing on `0..1` (identity versus `mergeAct 0 1`). -/
theorem empty_transcript_fixes_nothing : ¬ Fixes 2 [] := by
  intro hyp
  have := (hyp (fun z => z) (mergeAct 0 1) (fun _ hm => by cases hm) (fun _ hm => by cases hm)
    0 (by decide) 1 (by decide)).mpr (by decide)
  exact absurd this (by decide)

/-- On two points an actor has two classes exactly when it separates them. -/
theorem classes_two_iff (p : Nat → Nat) :
    FamilyKnowledge.information [0, 1] [p] = 2 ↔ p 0 ≠ p 1 := by
  unfold FamilyKnowledge.information FamilyKnowledge.valueCount
  simp only [List.map_cons, List.map_nil, FamilyKnowledge.sig, FamilyKnowledge.dd]
  cases Nat.decEq (p 0) (p 1) with
  | isTrue hyp =>
    simp [hyp]
  | isFalse ne =>
    have : ¬ ([p 0] ∈ [[p 1]]) := by
      intro hm
      have := List.mem_singleton.mp hm
      exact ne (List.cons.inj this).1
    simp [this, ne]

/-- The count the promise reading offered at `n = N`: `N(N-1)/2 + (n-N)(N-1)`. -/
def promisedCount (n N : Nat) : Nat := N * (N - 1) / 2 + (n - N) * (N - 1)

/-- **Refutation of the promised count at `n = N = 2`.** The promised count is 1, yet when the
actor is promised to have exactly two classes on two points, the rl that ignores the transcript
(identity verdict) is sharp for every such actor: zero probes suffice. The promise exists
(the identity actor meets it), so this is not vacuous. -/
theorem promised_count_refuted :
    promisedCount 2 2 = 1 ∧
    (∀ p : Nat → Nat, FamilyKnowledge.information [0, 1] [p] = 2 →
      Sharp 2 (fun a b => decide (a = b)) p) ∧
    FamilyKnowledge.information [0, 1] [fun z => z] = 2 := by
  refine ⟨by decide, fun p hpc => ?_, by decide⟩
  have hdf := (classes_two_iff p).mp hpc
  intro x hxn y hyn
  simp only [decide_eq_true_eq]
  cases hxz : x with
  | zero =>
    cases hyz : y with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ y' =>
      have : y' = 0 := by omega
      subst this
      exact ⟨fun hyp => absurd hyp (by decide), fun hyp => absurd hyp hdf⟩
  | succ x' =>
    have : x' = 0 := by omega
    subst this
    cases hyz : y with
    | zero => exact ⟨fun hyp => absurd hyp (by decide), fun hyp => absurd hyp.symm hdf⟩
    | succ y' =>
      have : y' = 0 := by omega
      subst this
      exact ⟨fun _ => rfl, fun _ => rfl⟩

end WitnessedDifference.ProbeAcquisition
