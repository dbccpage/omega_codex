/-!
# Sorting-network obstructions: adjacent comparators, mirror closure, the four-channel minimum
and the zero-one principle

Source: PFP, `proposal_fidelity_protocol_pfp` at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`. Paths read, all under
`workflows/tasks/certified_challenges/c057_sorting_network_synthesis/`:
* `CHALLENGE.md` (Section 2, the zero-one principle cited from Knuth, TAOCP vol. 3, 5.3.4;
  Section 3, comparators `(i, j)` with `i < j` and the smaller value on channel `i`;
  Section 6, the reflection controls `i ↦ n - 1 - i` with orientation restored);
* `participant_packet/TASK.md` (Section 1, the zero-one principle; Section 3B, the proof code
  `FORBIDDEN_ADJACENT_COMPARATOR` and the size table entry 5 for `n = 4`);
* `judge_packet/exact_checker.py` (`admissible_infeasibility_codes`, the code
  `FORBIDDEN_ADJACENT_COMPARATOR` with its one-line reason, `PROVEN_OPTIMAL_SIZE`,
  `verify_01_bitparallel`);
* `judge_packet/independent_checker.py` (`admissible_codes`, the adjacent-comparator comment,
  `_independent_verdict` with its explicit 0-1 simulation);
* `reference_solver/sorting_network.py` (`KNOWN_OPTIMAL[4]`, `verify_01`,
  `synthesize_sorting_network` Strategy 1b, the mirror map `(i, j) ↦ (n-1-j, n-1-i)`);
* `judge_packet/cases/c057_case_01.json` (`n = 4`, `k = 5`, feasible) and
  `c057_case_25.json` (`n = 4`, `k = 4`, infeasible).
In the source the adjacent-comparator fact and the mirror map are prose (a proof code and a
solver comment), the zero-one principle is a literature citation, and the four-channel minimum
is a trusted table entry checked by the Python judges on cases. This module is a Lean 4.33
core-only reconstruction of the statements, not a copy; it has no imports.

Layer: structural obstruction (an input that every comparator other than `(i, i+1)` fixes;
the reverse-complement symmetry; the zero-one principle as commutation with monotone maps)
plus a stated minimum (five comparators for four channels, by an exhaustive Bool checker with a
soundness theorem).

Carrier. Channels are `Nat`; a comparator is `c : Nat × Nat`; a network is `List (Nat × Nat)`
applied left to right. An input is a function `Nat → α` on all channels. `cmpG lo hi c x`
puts `lo (x c.1) (x c.2)` on channel `c.1` and `hi (x c.1) (x c.2)` on channel `c.2`
(channel `c.1` wins when `c.1 = c.2`); the Bool instance uses `&&`, `||` (`cmpB`, `runB`),
the Nat instance `min`, `max` (`cmpN`, `runN`). `SortsB n net`: for every Bool input the
output is nondecreasing on channels `0, ..., n-1`; `SortsN n net` likewise for every `Nat`
input. Channels at or above `n` are allowed as scratch channels unless `InRange n net`
is a hypothesis. `Oriented net`: every comparator has `c.1 < c.2`.

Theorems.
* `adjacent_necessary`: for every `n`, every oriented `net` with `SortsB n net` and every
  `i` with `i + 1 < n`, `(i, i+1) ∈ net`. The input `adjInput i` (true exactly on channel `i`
  and on channels `≥ i + 2`) is fixed by every oriented comparator other than `(i, i+1)`
  (`adjInput_fixed`), and it is unsorted at `i`. No channel bound on the network is needed.
* `mirror_sorts`: if `InRange n net` and `SortsB n net` then `SortsB n (mirror n net)`,
  where `mirror n` sends `(p, q)` to `(n-1-q, n-1-p)`. Through `refl n x` (reverse and
  complement on channels below `n`): `cmp_mirror`, `run_mirror`, `refl_refl`,
  `sorted_refl`. `mirror_length`, `mirror_oriented` (orientation is restored),
  `mirror_inRange`, `mirror_mirror` (an involution on in-range networks).
* Checker. `allInputs m` lists `2^m` Bool inputs that cover every input on channels below `m`
  (`allInputs_cover`); `checkOn m n net` tests sortedness on `n` channels over that list.
  `checkOn_sound` (under `InRange m net` and `n ≤ m`): `checkOn m n net = true → SortsB n net`;
  `checkOn_complete`: `SortsB n net → checkOn m n net = true` (no hypothesis).
* Minimum for four channels. `opt4 = [(0,2),(1,3),(0,1),(2,3),(1,2)]` (`KNOWN_OPTIMAL[4]`)
  sorts (`opt4_sorts`). `none_of_length_four`: the explicit list `seqs comps4 4` of all
  `6^4 = 1296` networks of length four over the six oriented comparators on four channels
  contains no sorter, by `decide` on the checker. `no_sorter_le_four`: for every oriented
  `net` with `InRange 4 net` and `net.length ≤ 4`, `¬ SortsB 4 net` (shorter networks are
  padded in front by `(0, 1)`, `sorts_prepend`). `min_size_four` packages both.
  TASK: sort every Bool input on channels `0..3`. COMPARISON CLASS: oriented comparator lists
  with both endpoints below `4` (`Oriented`, `InRange 4`). COST MEASURE: list length (number of
  comparators). No depth bound and no other class is claimed.
* Zero-one principle. `run_map`: a map `f` that turns `lo, hi` into `lo', hi'` commutes with
  every network. `mono_min`, `mono_max`: a monotone `f : Nat → Bool` sends `min, max` to
  `&&, ||` (`run_mono`). `zero_one_principle`: for every `n` and `net`,
  `SortsB n net ↔ SortsN n net` (threshold maps one way, the 0/1 embedding `b2nat` the other).
  No hypothesis. `opt4_sorts_nat`.
* Fixtures (checker plus `decide`): the legacy examples `ex01` and `ex05` sort; `opt4`
  without its last comparator (`opt4_drop_last_fails`) and with its last two swapped
  (`opt4_swap_fails`) do not; `mirror 4 opt4` sorts by `mirror_sorts`;
  `no_sorter_without_01` follows from `adjacent_necessary`.

Countermodels for the hypotheses. `adjacent_needs_oriented`: on three channels
`[(1,0),(0,2),(0,1)]` sorts and has no `(1, 2)`. `adjacent_needs_bound`: `[(0,1)]` sorts two
channels and has no `(1, 2)`. `mirror_needs_inRange`: the oriented network
`[(0,1),(2,3),(1,3),(0,2),(1,2)]` sorts three channels with channel 3 as scratch, and its
mirror does not. `checkOn_needs_inRange`: `[(0,3),(0,1),(1,2)]` passes `checkOn 3 3` but
does not sort three channels. `checkOn_needs_le`: the empty network is in range `0` and passes
`checkOn 0 2`, but does not sort two channels. `opt4_sorts` shows the length bound in `no_sorter_le_four`
cannot be raised to five. The hypotheses `Oriented` and `InRange 4` of `no_sorter_le_four`
define the comparison class; an exhaustive Python search (outside this module) found no
sorter of length at most four without them on at most five channels, but this is not carried.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Chosen carrier: channels `Nat`, comparators `Nat × Nat`, inputs `Nat → Bool` or `Nat → Nat`,
  networks as lists applied left to right.
* Comparators oriented `c.1 < c.2` (`Oriented`) where it is a hypothesis; sortedness tested on
  Bool inputs for the obstruction and the minimum.
* DecidableEq on `Nat` and `Nat × Nat` (list membership in the fixtures and the checker).

Differences from the legacy. The source states the adjacent-comparator fact with a one-line
reason and checks it nowhere; here it is a theorem for every `n`, with an explicit fixed input
(the source's input is `0^i 1 0 1^(n-i-2)`; here channels above `n` are also `true`, which
makes a channel bound on the network unnecessary). The source's networks are in range by
definition (`CHALLENGE.md` Sections 3 and 4); this carrier allows scratch channels, so
`InRange` becomes an explicit hypothesis of `mirror_sorts`, and it is needed (countermodel).
Orientation is not needed. The source reaches the four-channel minimum through a trusted
literature table, the case labels and the information-theoretic bound
`⌈log₂ 4!⌉ = 5` (`INFO_THEORETIC_LOWER_BOUND[4]`, not carried);
here it is a decided exhaustive statement over the stated class, and the checker is a
plain per-input simulation in place of the bit-parallel one. The source cites the zero-one
principle; here both directions are stated, for `Nat` inputs only (no other linear orders,
no claim about real-valued inputs). Not carried: the information-theoretic bound
`⌈log₂ n!⌉`, the size table for `n ≥ 5`, prefixes, forbidden sets, the challenge protocol,
Batcher networks, the solver and the random integer tests.
-/

namespace OmegaCodex.Computation.SortingNetworkObstructions

/-! ## Comparators and networks -/

/-- A comparator with lower and upper operations. -/
def cmpG {α : Type} (lo hi : α → α → α) (c : Nat × Nat) (x : Nat → α) : Nat → α :=
  fun k => if k = c.1 then lo (x c.1) (x c.2) else if k = c.2 then hi (x c.1) (x c.2) else x k

/-- A network applied left to right. -/
def runG {α : Type} (lo hi : α → α → α) : List (Nat × Nat) → (Nat → α) → Nat → α
  | [], x => x
  | c :: net, x => runG lo hi net (cmpG lo hi c x)

def cmpB (c : Nat × Nat) (x : Nat → Bool) : Nat → Bool := cmpG (· && ·) (· || ·) c x
def runB (net : List (Nat × Nat)) (x : Nat → Bool) : Nat → Bool := runG (· && ·) (· || ·) net x
def runN (net : List (Nat × Nat)) (x : Nat → Nat) : Nat → Nat := runG min max net x

def SortedB (n : Nat) (y : Nat → Bool) : Prop := ∀ k, k + 1 < n → y k = true → y (k + 1) = true
def SortedN (n : Nat) (y : Nat → Nat) : Prop := ∀ k, k + 1 < n → y k ≤ y (k + 1)
def SortsB (n : Nat) (net : List (Nat × Nat)) : Prop := ∀ x, SortedB n (runB net x)
def SortsN (n : Nat) (net : List (Nat × Nat)) : Prop := ∀ x, SortedN n (runN net x)
def Oriented (net : List (Nat × Nat)) : Prop := ∀ c ∈ net, c.1 < c.2
def InRange (n : Nat) (net : List (Nat × Nat)) : Prop := ∀ c ∈ net, c.1 < n ∧ c.2 < n

instance (net : List (Nat × Nat)) : Decidable (Oriented net) := by
  unfold Oriented
  infer_instance

instance (n : Nat) (net : List (Nat × Nat)) : Decidable (InRange n net) := by
  unfold InRange
  infer_instance

/-- A comparator whose lower channel implies its upper channel changes nothing. -/
theorem cmpB_fix (c : Nat × Nat) (x : Nat → Bool) (h : x c.1 = true → x c.2 = true) :
    cmpB c x = x := by
  funext k
  unfold cmpB cmpG
  by_cases h1 : k = c.1
  · rw [if_pos h1, h1]
    cases hx : x c.1
    · rfl
    · rw [h hx]; rfl
  · rw [if_neg h1]
    by_cases h2 : k = c.2
    · rw [if_pos h2, h2]
      cases hx : x c.1
      · rfl
      · rw [h hx]; rfl
    · rw [if_neg h2]

theorem runB_fix (net : List (Nat × Nat)) (x : Nat → Bool) (h : ∀ c ∈ net, cmpB c x = x) :
    runB net x = x := by
  induction net with
  | nil => rfl
  | cons c t ih =>
    show runB t (cmpB c x) = x
    rw [h c (List.mem_cons_self), ih (fun d hd => h d (List.mem_cons_of_mem c hd))]

/-- Prepending any comparator to a sorter gives a sorter. -/
theorem sorts_prepend (n : Nat) (c : Nat × Nat) (net : List (Nat × Nat)) (h : SortsB n net) :
    SortsB n (c :: net) := fun x => h (cmpB c x)

theorem sorts_replicate (n : Nat) (c : Nat × Nat) (net : List (Nat × Nat)) (h : SortsB n net) :
    ∀ j, SortsB n (List.replicate j c ++ net) := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih => exact sorts_prepend n c _ ih

/-! ## Every sorter contains every adjacent comparator -/

/-- True exactly on channel `i` and on every channel from `i + 2` on. -/
def adjInput (i : Nat) : Nat → Bool := fun k => k == i || decide (i + 2 ≤ k)

theorem adjInput_true (i k : Nat) : adjInput i k = true ↔ k = i ∨ i + 2 ≤ k := by
  unfold adjInput
  rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_iff]

theorem adjInput_fixed (i : Nat) (c : Nat × Nat) (ho : c.1 < c.2) (hne : c ≠ (i, i + 1)) :
    cmpB c (adjInput i) = adjInput i := by
  apply cmpB_fix
  intro h1
  rw [adjInput_true] at h1 ⊢
  rcases h1 with h1 | h1
  · have hq : c.2 ≠ i + 1 := by
      intro hq
      apply hne
      obtain ⟨a, b⟩ := c
      simp only at h1 hq
      rw [h1, hq]
    exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem adjacent_necessary (n : Nat) (net : List (Nat × Nat)) (ho : Oriented net)
    (hs : SortsB n net) (i : Nat) (hi : i + 1 < n) : (i, i + 1) ∈ net := by
  cases Decidable.em ((i, i + 1) ∈ net) with
  | inl h => exact h
  | inr h =>
    have hfix : runB net (adjInput i) = adjInput i := by
      apply runB_fix
      intro c hc
      apply adjInput_fixed i c (ho c hc)
      intro he
      rw [he] at hc
      exact h hc
    have hsort := hs (adjInput i) i hi
    rw [hfix] at hsort
    have h1 : adjInput i i = true := (adjInput_true i i).2 (Or.inl rfl)
    have h2 := (adjInput_true i (i + 1)).1 (hsort h1)
    omega

/-! ## Mirror closure -/

def mirrorC (n : Nat) (c : Nat × Nat) : Nat × Nat := (n - 1 - c.2, n - 1 - c.1)
def mirror (n : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) := net.map (mirrorC n)

/-- Reverse and complement the channels below `n`. -/
def refl (n : Nat) (x : Nat → Bool) : Nat → Bool :=
  fun k => if k < n then !(x (n - 1 - k)) else x k

theorem cmp_mirror (n : Nat) (c : Nat × Nat) (h1 : c.1 < n) (h2 : c.2 < n) (x : Nat → Bool) :
    cmpB (mirrorC n c) (refl n x) = refl n (cmpB c x) := by
  funext k
  unfold cmpB cmpG refl mirrorC
  have e1 : n - 1 - c.2 < n := by omega
  have e2 : n - 1 - c.1 < n := by omega
  have f1 : n - 1 - (n - 1 - c.2) = c.2 := by omega
  have f2 : n - 1 - (n - 1 - c.1) = c.1 := by omega
  simp only [if_pos e1, if_pos e2, f1, f2]
  by_cases hk : k < n
  · simp only [if_pos hk]
    by_cases ha : k = n - 1 - c.2
    · have hb : n - 1 - k = c.2 := by omega
      simp only [if_pos ha, hb]
      by_cases hc : c.2 = c.1
      · simp only [hc]
        cases x c.1 <;> rfl
      · simp only [if_neg hc]
        cases x c.1 <;> cases x c.2 <;> rfl
    · simp only [if_neg ha]
      by_cases hb : k = n - 1 - c.1
      · have hb' : n - 1 - k = c.1 := by omega
        simp only [if_pos hb, hb']
        cases x c.1 <;> cases x c.2 <;> rfl
      · have g1 : ¬ n - 1 - k = c.1 := by omega
        have g2 : ¬ n - 1 - k = c.2 := by omega
        simp only [if_neg hb, if_neg g1, if_neg g2]
  · have g1 : ¬ k = n - 1 - c.2 := by omega
    have g2 : ¬ k = n - 1 - c.1 := by omega
    have g3 : ¬ k = c.1 := by omega
    have g4 : ¬ k = c.2 := by omega
    simp only [if_neg hk, if_neg g1, if_neg g2, if_neg g3, if_neg g4]

theorem run_mirror (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net) (x : Nat → Bool) :
    runB (mirror n net) (refl n x) = refl n (runB net x) := by
  induction net generalizing x with
  | nil => rfl
  | cons c t ih =>
    have hc := hr c List.mem_cons_self
    show runB (mirror n t) (cmpB (mirrorC n c) (refl n x)) = refl n (runB t (cmpB c x))
    rw [cmp_mirror n c hc.1 hc.2]
    exact ih (fun d hd => hr d (List.mem_cons_of_mem c hd)) _

theorem refl_refl (n : Nat) (x : Nat → Bool) : refl n (refl n x) = x := by
  funext k
  unfold refl
  by_cases hk : k < n
  · have e : n - 1 - k < n := by omega
    have f : n - 1 - (n - 1 - k) = k := by omega
    rw [if_pos hk, if_pos e, f, Bool.not_not]
  · rw [if_neg hk, if_neg hk]

theorem sorted_refl (n : Nat) (y : Nat → Bool) (h : SortedB n y) : SortedB n (refl n y) := by
  intro k hk hy
  unfold refl at hy ⊢
  rw [if_pos (by omega)] at hy
  rw [if_pos hk]
  have hs := h (n - 1 - (k + 1)) (by omega)
  have e : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
  rw [e] at hs
  cases hz : y (n - 1 - (k + 1))
  · rfl
  · rw [hs hz] at hy; exact hy

theorem mirror_sorts (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net)
    (hs : SortsB n net) : SortsB n (mirror n net) := by
  intro x
  rw [← refl_refl n x, run_mirror n net hr]
  exact sorted_refl n _ (hs _)

theorem mirror_length (n : Nat) (net : List (Nat × Nat)) :
    (mirror n net).length = net.length := List.length_map _

theorem mirror_oriented (n : Nat) (net : List (Nat × Nat)) (ho : Oriented net)
    (hr : InRange n net) : Oriented (mirror n net) := by
  intro d hd
  unfold mirror at hd
  rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩
  have h1 := ho c hc
  have h2 := hr c hc
  show n - 1 - c.2 < n - 1 - c.1
  omega

theorem mirror_inRange (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net) :
    InRange n (mirror n net) := by
  intro d hd
  unfold mirror at hd
  rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩
  have h2 := hr c hc
  show n - 1 - c.2 < n ∧ n - 1 - c.1 < n
  exact ⟨by omega, by omega⟩

theorem mirror_mirror (n : Nat) (net : List (Nat × Nat)) (hr : InRange n net) :
    mirror n (mirror n net) = net := by
  induction net with
  | nil => rfl
  | cons c t ih =>
    have hc := hr c List.mem_cons_self
    show mirrorC n (mirrorC n c) :: mirror n (mirror n t) = c :: t
    rw [ih (fun d hd => hr d (List.mem_cons_of_mem c hd))]
    have e1 : n - 1 - (n - 1 - c.1) = c.1 := by omega
    have e2 : n - 1 - (n - 1 - c.2) = c.2 := by omega
    show (n - 1 - (n - 1 - c.1), n - 1 - (n - 1 - c.2)) :: t = c :: t
    rw [e1, e2]

/-! ## A Bool checker with soundness -/

def setTrue (x : Nat → Bool) (m : Nat) : Nat → Bool := fun k => if k = m then true else x k

/-- `2^m` inputs, one for each pattern on channels below `m`. -/
def allInputs : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | m + 1 => (allInputs m).flatMap (fun y => [y, setTrue y m])

theorem allInputs_cover_aux (m : Nat) (x : Nat → Bool) :
    ∃ y ∈ allInputs m, ∀ k, (k < m → y k = x k) ∧ (m ≤ k → y k = false) := by
  induction m with
  | zero => exact ⟨fun _ => false, List.mem_singleton_self _, fun k => ⟨fun hk => absurd hk (by omega), fun _ => rfl⟩⟩
  | succ m ih =>
    rcases ih with ⟨y, hy, hyx⟩
    cases hxm : x m with
    | false =>
      refine ⟨y, List.mem_flatMap.2 ⟨y, hy, List.mem_cons_self⟩, fun k => ⟨fun hk => ?_, fun hk => (hyx k).2 (by omega)⟩⟩
      by_cases e : k = m
      · rw [e, hxm]; exact (hyx m).2 (Nat.le_refl m)
      · exact (hyx k).1 (by omega)
    | true =>
      refine ⟨setTrue y m, List.mem_flatMap.2 ⟨y, hy, List.mem_cons_of_mem _ List.mem_cons_self⟩,
        fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
      · unfold setTrue
        by_cases e : k = m
        · rw [if_pos e, e, hxm]
        · rw [if_neg e]; exact (hyx k).1 (by omega)
      · unfold setTrue
        rw [if_neg (by omega)]; exact (hyx k).2 (by omega)

theorem allInputs_cover (m : Nat) (x : Nat → Bool) :
    ∃ y ∈ allInputs m, ∀ k, k < m → y k = x k := by
  rcases allInputs_cover_aux m x with ⟨y, hy, h⟩
  exact ⟨y, hy, fun k hk => (h k).1 hk⟩

def sortedB (n : Nat) (y : Nat → Bool) : Bool :=
  (List.range (n - 1)).all (fun k => !y k || y (k + 1))

theorem sortedB_iff (n : Nat) (y : Nat → Bool) : sortedB n y = true ↔ SortedB n y := by
  unfold sortedB SortedB
  rw [List.all_eq_true]
  constructor
  · intro h k hk hy
    have := h k (List.mem_range.2 (by omega))
    rw [hy] at this
    exact this
  · intro h k hk
    have hk' := List.mem_range.1 hk
    cases hy : y k
    · rfl
    · rw [h k (by omega) hy]; rfl

/-- Sortedness on `n` channels over the `2^m` inputs of `allInputs m`. -/
def checkOn (m n : Nat) (net : List (Nat × Nat)) : Bool :=
  (allInputs m).all (fun x => sortedB n (runB net x))

theorem cmpB_congr (m : Nat) (c : Nat × Nat) (h1 : c.1 < m) (h2 : c.2 < m) (x x' : Nat → Bool)
    (h : ∀ k, k < m → x k = x' k) : ∀ k, k < m → cmpB c x k = cmpB c x' k := by
  intro k hk
  unfold cmpB cmpG
  rw [h c.1 h1, h c.2 h2, h k hk]

theorem runB_congr (m : Nat) (net : List (Nat × Nat)) (hr : InRange m net) (x x' : Nat → Bool)
    (h : ∀ k, k < m → x k = x' k) : ∀ k, k < m → runB net x k = runB net x' k := by
  induction net generalizing x x' with
  | nil => exact h
  | cons c t ih =>
    have hc := hr c List.mem_cons_self
    exact ih (fun d hd => hr d (List.mem_cons_of_mem c hd)) _ _
      (cmpB_congr m c hc.1 hc.2 x x' h)

theorem checkOn_sound (m n : Nat) (net : List (Nat × Nat)) (hr : InRange m net) (hn : n ≤ m)
    (h : checkOn m n net = true) : SortsB n net := by
  intro x
  rcases allInputs_cover m x with ⟨y, hy, hyx⟩
  have hs := (sortedB_iff n _).1 ((List.all_eq_true.1 h) y hy)
  have hc := runB_congr m net hr y x hyx
  intro k hk hx
  rw [← hc k (by omega)] at hx
  rw [← hc (k + 1) (by omega)]
  exact hs k hk hx

theorem checkOn_complete (m n : Nat) (net : List (Nat × Nat)) (h : SortsB n net) :
    checkOn m n net = true :=
  List.all_eq_true.2 (fun x _ => (sortedB_iff n _).2 (h x))

/-! ## Five comparators are the minimum on four channels -/

def opt4 : List (Nat × Nat) := [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]

def comps4 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- All lists of length `j` over `l`. -/
def seqs (l : List (Nat × Nat)) : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | j + 1 => l.flatMap (fun c => (seqs l j).map (c :: ·))

theorem mem_seqs (l net : List (Nat × Nat)) (h : ∀ c ∈ net, c ∈ l) : net ∈ seqs l net.length := by
  induction net with
  | nil => exact List.mem_singleton_self _
  | cons c t ih =>
    exact List.mem_flatMap.2 ⟨c, h c List.mem_cons_self,
      List.mem_map.2 ⟨t, ih (fun d hd => h d (List.mem_cons_of_mem c hd)), rfl⟩⟩

theorem comp_mem4 (a b : Nat) (hb : b < 4) (hab : a < b) : (a, b) ∈ comps4 := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl <;>
    first | decide | omega

theorem opt4_sorts : SortsB 4 opt4 :=
  checkOn_sound 4 4 opt4 (by decide) (Nat.le_refl 4) (by decide)

theorem none_of_length_four : (seqs comps4 4).all (fun net => !checkOn 4 4 net) = true := by
  decide +kernel

theorem no_sorter_le_four (net : List (Nat × Nat)) (ho : Oriented net) (hr : InRange 4 net)
    (hl : net.length ≤ 4) : ¬ SortsB 4 net := by
  intro hs
  let pad := List.replicate (4 - net.length) ((0, 1) : Nat × Nat) ++ net
  have hp : SortsB 4 pad := sorts_replicate 4 (0, 1) net hs _
  have hlen : pad.length = 4 := by
    show (List.replicate (4 - net.length) ((0, 1) : Nat × Nat) ++ net).length = 4
    rw [List.length_append, List.length_replicate]
    omega
  have hmem : pad ∈ seqs comps4 4 := by
    rw [← hlen]
    apply mem_seqs
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rw [List.eq_of_mem_replicate hc]; decide
    · exact comp_mem4 c.1 c.2 (hr c hc).2 (ho c hc)
  have hall := List.all_eq_true.1 none_of_length_four pad hmem
  rw [checkOn_complete 4 4 pad hp] at hall
  exact Bool.noConfusion hall

theorem min_size_four :
    (Oriented opt4 ∧ InRange 4 opt4 ∧ opt4.length = 5 ∧ SortsB 4 opt4) ∧
    ∀ net, Oriented net → InRange 4 net → SortsB 4 net → 5 ≤ net.length := by
  refine ⟨⟨by decide, by decide, rfl, opt4_sorts⟩, fun net ho hr hs => ?_⟩
  cases Nat.lt_or_ge net.length 5 with
  | inl h => exact absurd hs (no_sorter_le_four net ho hr (by omega))
  | inr h => exact h

/-! ## The zero-one principle -/

/-- A map that turns `lo, hi` into `lo', hi'` commutes with every network. -/
theorem run_map {α β : Type} (lo hi : α → α → α) (lo' hi' : β → β → β) (f : α → β)
    (hlo : ∀ u v, f (lo u v) = lo' (f u) (f v)) (hhi : ∀ u v, f (hi u v) = hi' (f u) (f v))
    (net : List (Nat × Nat)) (x : Nat → α) :
    (fun k => f (runG lo hi net x k)) = runG lo' hi' net (fun k => f (x k)) := by
  induction net generalizing x with
  | nil => rfl
  | cons c t ih =>
    show (fun k => f (runG lo hi t (cmpG lo hi c x) k)) =
      runG lo' hi' t (cmpG lo' hi' c (fun k => f (x k)))
    rw [ih]
    congr 1
    funext k
    unfold cmpG
    by_cases h1 : k = c.1
    · rw [if_pos h1, if_pos h1, hlo]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k = c.2
      · rw [if_pos h2, if_pos h2, hhi]
      · rw [if_neg h2, if_neg h2]

def Mono (f : Nat → Bool) : Prop := ∀ u v, u ≤ v → f u = true → f v = true

theorem mono_min (f : Nat → Bool) (hf : Mono f) (u v : Nat) : f (min u v) = (f u && f v) := by
  rw [Nat.min_def]
  by_cases h : u ≤ v
  · rw [if_pos h]
    cases hu : f u
    · rfl
    · rw [hf u v h hu]; rfl
  · rw [if_neg h]
    cases hv : f v
    · cases f u <;> rfl
    · rw [hf v u (by omega) hv]; rfl

theorem mono_max (f : Nat → Bool) (hf : Mono f) (u v : Nat) : f (max u v) = (f u || f v) := by
  rw [Nat.max_def]
  by_cases h : u ≤ v
  · rw [if_pos h]
    cases hu : f u
    · rfl
    · rw [hf u v h hu]; rfl
  · rw [if_neg h]
    cases hv : f v
    · cases f u <;> rfl
    · rw [hf v u (by omega) hv]; cases f u <;> rfl

/-- Every network commutes with every monotone map `Nat → Bool`. -/
theorem run_mono (f : Nat → Bool) (hf : Mono f) (net : List (Nat × Nat)) (x : Nat → Nat) :
    (fun k => f (runN net x k)) = runB net (fun k => f (x k)) :=
  run_map min max (· && ·) (· || ·) f (mono_min f hf) (mono_max f hf) net x

def b2nat (b : Bool) : Nat := if b then 1 else 0

theorem b2nat_and (a b : Bool) : b2nat (a && b) = min (b2nat a) (b2nat b) := by
  cases a <;> cases b <;> rfl

theorem b2nat_or (a b : Bool) : b2nat (a || b) = max (b2nat a) (b2nat b) := by
  cases a <;> cases b <;> rfl

theorem zero_one_principle (n : Nat) (net : List (Nat × Nat)) : SortsB n net ↔ SortsN n net := by
  constructor
  · intro hs x k hk
    let a := runN net x k
    let f : Nat → Bool := fun v => decide (a ≤ v)
    have hf : Mono f := by
      intro u v huv hu
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true hu) huv)
    have hb := hs (fun j => f (x j)) k hk
    rw [← run_mono f hf net x] at hb
    exact of_decide_eq_true (hb (decide_eq_true (Nat.le_refl a)))
  · intro hs x k hk hx
    have hn := hs (fun j => b2nat (x j)) k hk
    have e := run_map (· && ·) (· || ·) min max b2nat b2nat_and b2nat_or net x
    have hn' : b2nat (runB net x k) ≤ b2nat (runB net x (k + 1)) := by
      have h1 := congrFun e k
      have h2 := congrFun e (k + 1)
      unfold runN at hn
      unfold runB
      rw [h1, h2]
      exact hn
    rw [hx] at hn'
    cases hy : runB net x (k + 1)
    · rw [hy] at hn'; exact absurd hn' (by decide)
    · rfl

theorem opt4_sorts_nat : SortsN 4 opt4 := (zero_one_principle 4 opt4).1 opt4_sorts

/-! ## Fixtures -/

/-- Legacy example `sn_ex_01`. -/
def ex01 : List (Nat × Nat) := [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)]
/-- Legacy example `sn_ex_05` (prefix `(0,3)`, `(0,2)` forbidden). -/
def ex05 : List (Nat × Nat) := [(0, 3), (1, 2), (0, 1), (2, 3), (1, 2)]

theorem ex01_sorts : SortsB 4 ex01 := checkOn_sound 4 4 ex01 (by decide) (Nat.le_refl 4) (by decide)
theorem ex05_sorts : SortsB 4 ex05 := checkOn_sound 4 4 ex05 (by decide) (Nat.le_refl 4) (by decide)

theorem opt4_drop_last_fails : ¬ SortsB 4 [(0, 2), (1, 3), (0, 1), (2, 3)] := fun h =>
  absurd (checkOn_complete 4 4 _ h) (by decide)

theorem opt4_swap_fails : ¬ SortsB 4 [(0, 2), (1, 3), (0, 1), (1, 2), (2, 3)] := fun h =>
  absurd (checkOn_complete 4 4 _ h) (by decide)

theorem mirror_opt4_sorts : SortsB 4 (mirror 4 opt4) ∧ mirror 4 opt4 ≠ opt4 :=
  ⟨mirror_sorts 4 opt4 (by decide) opt4_sorts, by decide⟩

/-- A five-comparator network without `(0, 1)` is not a sorter, by the obstruction. -/
theorem no_sorter_without_01 : ¬ SortsB 4 [(0, 2), (1, 3), (0, 3), (2, 3), (1, 2)] := fun h =>
  absurd (adjacent_necessary 4 _ (by decide) h 0 (by decide)) (by decide)

/-! ## Countermodels for the hypotheses -/

theorem adjacent_needs_oriented :
    SortsB 3 [(1, 0), (0, 2), (0, 1)] ∧ (1, 2) ∉ [((1 : Nat), (0 : Nat)), (0, 2), (0, 1)] :=
  ⟨checkOn_sound 3 3 _ (by decide) (Nat.le_refl 3) (by decide), by decide⟩

theorem adjacent_needs_bound : SortsB 2 [(0, 1)] ∧ (1, 2) ∉ [((0 : Nat), (1 : Nat))] :=
  ⟨checkOn_sound 2 2 _ (by decide) (Nat.le_refl 2) (by decide), by decide⟩

theorem mirror_needs_inRange :
    Oriented [(0, 1), (2, 3), (1, 3), (0, 2), (1, 2)] ∧
    SortsB 3 [(0, 1), (2, 3), (1, 3), (0, 2), (1, 2)] ∧
    ¬ SortsB 3 (mirror 3 [(0, 1), (2, 3), (1, 3), (0, 2), (1, 2)]) :=
  ⟨by decide, checkOn_sound 4 3 _ (by decide) (by decide) (by decide),
    fun h => absurd (checkOn_complete 3 3 _ h) (by decide)⟩

theorem checkOn_needs_inRange :
    checkOn 3 3 [(0, 3), (0, 1), (1, 2)] = true ∧ ¬ SortsB 3 [(0, 3), (0, 1), (1, 2)] :=
  ⟨by decide, fun h => absurd (checkOn_complete 4 3 _ h) (by decide)⟩

theorem checkOn_needs_le : InRange 0 [] ∧ checkOn 0 2 [] = true ∧ ¬ SortsB 2 [] :=
  ⟨by decide, by decide, fun h => absurd (checkOn_complete 2 2 _ h) (by decide)⟩

end OmegaCodex.Computation.SortingNetworkObstructions
