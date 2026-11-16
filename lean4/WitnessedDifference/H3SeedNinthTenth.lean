import WitnessedDifference.IdentificationUndo

/-!
# Ninth and tenth seeds: orbit counts past the census bound, and tagged cost C-L2

Pin `H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

Sources, read and not copied:
`paper/ninth/paper.md` (D11, D16), `paper/ninth/claim_ledger.md`,
`paper/tenth/paper.md` (D12), `paper/tenth/claim_ledger.md` (C-L2),
`lean4/Ninth/Compare.lean`, `lean4/Ninth/Rename.lean`,
`lean4/Tenth/Compare.lean` (`StepTagged`, `ReachTagged`, `tagged_one_nothing`,
`tagged_cost_fails`, `tagged_extra`), `lean4/Tenth/Rename.lean`
(`leftover_swap_addTerm`, `leftover_swap_remove`),
`lean4/Tenth/State.lean`, `lean4/Tenth/Step.lean`,
`code/ninth/orbits.py`, `evidence/ninth/counts.csv`, `evidence/tenth/tagged.json`.

Ninth task: count two-relation renaming orbits at every total, including 7 and 8,
with no `n ≤ 3`, `total ≤ 6`, or `r ≤ 8` cap.
Ninth comparison class: lex-least representatives of eight multiplicities under
the swap of the two terms, and one-term states, which have a trivial renaming group.
Ninth cost measure: this count is not a minimum. It is
`(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.
Integer division is not linear: `(C(15, 7) + C(7, 3)) / 2 = 3235` and
`C(15, 7) / 2 = 3217`. The count at total 7 is 1716 and at total 8 is 3235.
The twenty-fourth L1 4-tuple reversal is a different count (18 at total 2);
this count at total 2 is 20.

Tenth task: reach the one-term state tagged clearable from `empty` tagged nothing-left.
Tenth comparison class: sequences of `PairExcessCost.Step` whose outgoing tag is
`Leftover.holds` of that step (reading C-L2). The incoming tag is not an input.
Tenth cost measure: the number of tagged steps. The minimum is 3.
The one-term state tagged nothing-left costs 1. `oneTerm.size = 1`, so this cost
is not the ninth size. OWE-36, totality of the three-outcome classification, is
not discharged. DER-146 is one-step undo. DER-172 is not this cost.

Live carrier, imported and not restated: `WitnessedDifference.PairExcessCost`,
`WitnessedDifference.TwoRelationChangeCost` (DER-99),
`WitnessedDifference.IdentificationUndo` (DER-146).
`fewest_changes_size` is not restated.

One layer is named on each theorem below.

## What is proved

* `tupleCount_choose`, `one_term_orbit_count`, `two_term_orbits_formula`,
  `round_at_most_two_pin`: operational specification. D11's counts with no
  `n ≤ 3`, `total ≤ 6`, or `r ≤ 8` cap. Two-term orbits are lex-least
  representatives of the swap of the two terms on eight multiplicities.
  One term has a trivial renaming group, so an orbit is a state.
  `roundAtMostTwo` adds the empty state at round 0, the one-term orbits, and
  the two-term orbits. It is not a minimum and it is not DER-99.
* `size_rename`, `wf_rename`, `rename_addTerm`, `rename_add`, `rename_remove`:
  formal distinction. A term map preserves size, well-formedness when it stays
  inside the terms, adding a term, adding an atom, and removing an atom.
* `rename_identify_fails`: structural obstruction. On this carrier `St.identify`
  compacts labels by `glue`. The pin's `rename9_identify` is not this statement.
* `exchange_symmetry`: operational specification. Exchanging the two relations
  preserves reach length from `empty`, size, and whether a term is present.
  It does not state a minimum.
* `leftover_swap_addition`, `leftover_swap_removal`: formal distinction.
  The pin's `leftoverOf` equality, read on `Leftover.holds`. An addition is
  uniquely nothing-left and a removal of an asserted atom of a well-formed
  state is uniquely clearable, on the exchanged state as on the original.
* `tagged_two_results`: formal distinction. The one-term state tagged
  nothing-left is one step from the start, and that tag is not clearable.
* `start_prefix`: operational specification. Through two tagged steps from
  the start, the tag is nothing-left.
* `tagged_clearable_minimum`: operational specification. The lower bound is
  stated immediately above that theorem.

## Not restated

`Ninth/Compare.lean` declarations that need the seventh carrier `NSt` or the
eighth carrier `DSt` (`results_ofR7`, `results_r_iff9`, `results_s_iff9`,
`proj_results9`, `cost_survives7`, `criterion_survives7`, `results_forget8_A`,
`results_forget8_B`, `results_name8`, `eighth_never_empty`, `criterion_survives8`,
`costA8_oneTerm9`, `eighth_cost_fails`, `names_merged_vacuous9`, `interaction9`).
`fewest_changes9_every_writing` is DER-99. `results_pair9` is not a separate
statement here. The identification half of relation exchange (pin O2) is not
stated. `Leftover.holds` is not a total function (OWE-36). DER-172 is a census
of the one-step bare criterion, not C-L2. The tagged census of 42 against 36
is not recomputed. Counts for three or more terms are the Rust enumeration,
not a closed form.

Core Lean only. Mathlib stays out. Each proof is closed. `del` is the one-occurrence
deletion from `PairExcessCost`, not `List.erase`.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedNinthTenth

open WitnessedDifference.PairExcessCost
open WitnessedDifference.IdentificationUndo
open WitnessedDifference.TwoRelationChangeCost

/-! ## Binomial and tuples -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_pascal (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero : ∀ n : Nat, choose n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem choose_gt : ∀ n k : Nat, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [choose_pascal, choose_gt n k (by omega), choose_gt n (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_pascal, choose_self n, choose_gt n (n + 1) (by omega)]

def countBlocks (c : Nat → Nat) : Nat → Nat
  | 0 => c 0
  | fuel + 1 => c (fuel + 1) + countBlocks c fuel

theorem countBlocks_congr {c d : Nat → Nat} (h : ∀ i, c i = d i) :
    ∀ t, countBlocks c t = countBlocks d t
  | 0 => h 0
  | t + 1 => by
    rw [countBlocks, countBlocks, h (t + 1), countBlocks_congr h t]

/-- `k + 1` parts summing to `t` number `C(t + k, k)`. -/
def tupleCount : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, t => countBlocks (tupleCount k) t

theorem countBlocks_tupleZero : ∀ t, countBlocks (tupleCount 0) t = 1
  | 0 => rfl
  | t + 1 => by
    rw [countBlocks]
    have : tupleCount 0 (t + 1) = 0 := rfl
    rw [this, Nat.zero_add, countBlocks_tupleZero t]

theorem tupleCount_one (i : Nat) : tupleCount 1 i = 1 := by
  have : tupleCount 1 i = countBlocks (tupleCount 0) i := rfl
  rw [this, countBlocks_tupleZero]

theorem countBlocks_one : ∀ t, countBlocks (fun _ => 1) t = t + 1
  | 0 => rfl
  | t + 1 => by
    rw [countBlocks, countBlocks_one t]
    omega

theorem countBlocks_hockey (r t : Nat) :
    countBlocks (fun i => choose (i + r) r) t = choose (t + r + 1) (r + 1) := by
  induction t with
  | zero =>
    rw [countBlocks, Nat.zero_add, choose_self, choose_self]
  | succ t ih =>
    rw [countBlocks, ih]
    have hsum : (t + 1) + r = t + r + 1 := by omega
    rw [hsum]
    exact (choose_pascal (t + r + 1) r).symm

/-- Layer: operational specification.
`k + 1` non-negative parts summing to `t` are `C(t + k, k)`, for every `k` and `t`. -/
theorem tupleCount_choose : ∀ k t : Nat, tupleCount (k + 1) t = choose (t + k) k := by
  intro k
  induction k with
  | zero =>
    intro t
    rw [tupleCount_one, choose_zero]
  | succ k ih =>
    intro t
    have eq1 : tupleCount (k + 1 + 1) t = countBlocks (tupleCount (k + 1)) t := rfl
    rw [eq1, countBlocks_congr (fun i => ih i), countBlocks_hockey k t, Nat.add_assoc]

/-- Layer: operational specification.
One term has only the identity renaming, so each state is an orbit.
A state is two multiplicities summing to `t`. There are `t + 1` of them, for every total. -/
theorem one_term_orbit_count (t : Nat) : tupleCount 2 t = t + 1 := by
  rw [show tupleCount 2 t = countBlocks (tupleCount 1) t from rfl,
    countBlocks_congr (fun i => tupleCount_one i), countBlocks_one]

/-! ## Lists of tuples -/

def listSum : List Nat → Nat
  | [] => 0
  | a :: l => a + listSum l

def tupleBlocks (tails : Nat → List (List Nat)) (t : Nat) : Nat → List (List Nat)
  | 0 => (tails 0).map (fun xs => t :: xs)
  | fuel + 1 =>
    (tails (fuel + 1)).map (fun xs => (t - (fuel + 1)) :: xs) ++ tupleBlocks tails t fuel

def allTuples : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, t => tupleBlocks (allTuples k) t t

theorem mem_tupleBlocks (tails : Nat → List (List Nat)) (t : Nat) :
    ∀ fuel, fuel ≤ t → ∀ xs : List Nat,
      xs ∈ tupleBlocks tails t fuel ↔
        ∃ hd tl, xs = hd :: tl ∧ hd ≤ t ∧ t - hd ≤ fuel ∧ tl ∈ tails (t - hd) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ xs
    constructor
    · intro h
      rw [tupleBlocks] at h
      obtain ⟨tl, htl, he⟩ := List.mem_map.1 h
      subst he
      have hz : t - t = 0 := Nat.sub_self t
      exact ⟨t, tl, rfl, Nat.le_refl _, Nat.le_of_eq hz, hz.symm ▸ htl⟩
    · rintro ⟨hd, tl, he, hle, hsub, htl⟩
      have hhd : hd = t := by omega
      rw [hhd] at he htl
      rw [he, tupleBlocks]
      have hz : t - t = 0 := Nat.sub_self t
      exact List.mem_map.2 ⟨tl, hz ▸ htl, rfl⟩
  | succ fuel ih =>
    intro hf xs
    have ih' := ih (by omega : fuel ≤ t)
    constructor
    · intro h
      rw [tupleBlocks, List.mem_append] at h
      cases h with
      | inl h =>
        obtain ⟨tl, htl, he⟩ := List.mem_map.1 h
        subst he
        refine ⟨t - (fuel + 1), tl, rfl, ?_, ?_, ?_⟩
        · omega
        · have hback : t - (t - (fuel + 1)) = fuel + 1 := by omega
          simp [hback]
        · have hback : t - (t - (fuel + 1)) = fuel + 1 := by omega
          simpa [hback] using htl
      | inr h =>
        obtain ⟨hd, tl, he, hle, hsub, htl⟩ := (ih' xs).1 h
        exact ⟨hd, tl, he, hle, Nat.le_trans hsub (Nat.le_succ _), htl⟩
    · rintro ⟨hd, tl, he, hle, hsub, htl⟩
      rw [tupleBlocks, List.mem_append]
      by_cases hhead : t - hd = fuel + 1
      · refine Or.inl ?_
        have hhd : hd = t - (fuel + 1) := by omega
        subst he
        subst hhd
        exact List.mem_map.2 ⟨tl, by simpa [hhead] using htl, rfl⟩
      · refine Or.inr ?_
        have hsub' : t - hd ≤ fuel := by omega
        exact (ih' xs).2 ⟨hd, tl, he, hle, hsub', htl⟩

theorem mem_allTuples : ∀ k t xs, xs ∈ allTuples k t ↔ xs.length = k ∧ listSum xs = t := by
  intro k
  induction k with
  | zero =>
    intro t xs
    cases t with
    | zero =>
      constructor
      · intro h
        rw [allTuples] at h
        have hxs : xs = [] := List.eq_of_mem_singleton h
        subst hxs
        exact ⟨rfl, rfl⟩
      · intro h
        rcases h with ⟨hlen, _⟩
        cases xs with
        | nil =>
          rw [allTuples]
          exact List.mem_singleton.2 rfl
        | cons _ _ =>
          rw [List.length_cons] at hlen
          cases hlen
    | succ _ =>
      constructor
      · intro h
        rw [allTuples] at h
        exact False.elim (List.not_mem_nil h)
      · intro h
        rcases h with ⟨hlen, hsum⟩
        cases xs with
        | nil =>
          rw [listSum] at hsum
          cases hsum
        | cons _ _ =>
          rw [List.length_cons] at hlen
          cases hlen
  | succ k ih =>
    intro t xs
    rw [allTuples, mem_tupleBlocks (allTuples k) t t (Nat.le_refl t)]
    constructor
    · rintro ⟨hd, tl, he, hle, _, htl⟩
      have ⟨hlen, hsum⟩ := (ih (t - hd) tl).1 htl
      subst he
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, hlen]
      · rw [listSum, hsum]
        exact Nat.add_sub_of_le hle
    · intro h
      cases xs with
      | nil =>
        have hlen := h.1
        rw [List.length_nil] at hlen
        cases hlen
      | cons hd tl =>
        have hlen : tl.length = k := by
          have hlen' := h.1
          rw [List.length_cons] at hlen'
          exact Nat.succ_inj.mp hlen'
        have hsum : hd + listSum tl = t := by
          have hs := h.2
          rw [listSum] at hs
          exact hs
        have hhd : hd ≤ t := hsum ▸ Nat.le_add_right hd (listSum tl)
        refine ⟨hd, tl, rfl, hhd, Nat.sub_le _ _, (ih (t - hd) tl).2 ?_⟩
        refine ⟨hlen, ?_⟩
        rw [← hsum]
        exact (Nat.add_sub_cancel_left hd (listSum tl)).symm

theorem nodup_map_cons (h : Nat) : ∀ {l : List (List Nat)}, l.Nodup →
    ((l.map (fun xs => h :: xs)).Nodup)
  | [], _ => by simp [List.map_nil, List.nodup_nil]
  | a :: l, hd => by
    have hd' := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_cons h hd'.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    injection he with _ eq
    exact hd'.1 (eq.symm ▸ hb)

theorem nodup_tupleBlocks (tails : Nat → List (List Nat)) (t : Nat) :
    ∀ fuel, fuel ≤ t → (∀ m, m ≤ t → (tails m).Nodup) → (tupleBlocks tails t fuel).Nodup := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ hn
    exact nodup_map_cons t (hn 0 (by omega))
  | succ fuel ih =>
    intro hf hn
    rw [tupleBlocks, List.nodup_append]
    refine ⟨nodup_map_cons _ (hn (fuel + 1) (by omega)), ih (by omega) hn, ?_⟩
    intro a ha b hb hab
    obtain ⟨tl, _, he⟩ := List.mem_map.1 ha
    obtain ⟨hd, tl2, he2, _, hsub, _⟩ :=
      (mem_tupleBlocks tails t fuel (by omega) b).1 hb
    subst he
    subst he2
    injection hab with hhd _
    have hback : t - hd = fuel + 1 := by omega
    omega

theorem allTuples_nodup : ∀ k t, (allTuples k t).Nodup := by
  intro k
  induction k with
  | zero =>
    intro t
    cases t with
    | zero =>
      rw [allTuples, List.nodup_cons]
      exact ⟨List.not_mem_nil, List.nodup_nil⟩
    | succ _ =>
      simp [allTuples, List.nodup_nil]
  | succ k ih =>
    intro t
    rw [allTuples]
    exact nodup_tupleBlocks (allTuples k) t t (Nat.le_refl _) (fun m _ => ih m)

theorem length_tupleBlocks (tails : Nat → List (List Nat)) (t : Nat) :
    ∀ fuel, (tupleBlocks tails t fuel).length = countBlocks (fun m => (tails m).length) fuel
  | 0 => by simp [tupleBlocks, countBlocks, List.length_map]
  | fuel + 1 => by
    rw [tupleBlocks, countBlocks, List.length_append, List.length_map,
      length_tupleBlocks tails t fuel]

theorem length_allTuples : ∀ k t, (allTuples k t).length = tupleCount k t
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, t => by
    rw [allTuples, tupleCount, length_tupleBlocks]
    exact countBlocks_congr (fun m => length_allTuples k m) t

/-! ## The swap of eight multiplicities -/

def swap8 : List Nat → List Nat
  | a :: b :: c :: d :: e :: f :: g :: h :: [] =>
    d :: c :: b :: a :: h :: g :: f :: e :: []
  | v => v

theorem swap8_eight (a b c d e f g h : Nat) :
    swap8 (a :: b :: c :: d :: e :: f :: g :: h :: []) =
      d :: c :: b :: a :: h :: g :: f :: e :: [] := rfl

def lexLe : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLe as bs

theorem lexLe_refl : ∀ v : List Nat, lexLe v v = true
  | [] => rfl
  | a :: v => by
    unfold lexLe
    rw [if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl a)]
    exact lexLe_refl v

theorem lexLe_antisymm : ∀ v w : List Nat, lexLe v w = true → lexLe w v = true → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, _, h2 => by
    unfold lexLe at h2
    cases h2
  | _ :: _, [], h1, _ => by
    unfold lexLe at h1
    cases h1
  | a :: v, b :: w, h1, h2 => by
    rcases Nat.lt_trichotomy a b with hab | heq | hba
    · unfold lexLe at h2
      have hba' : ¬ b < a := by omega
      rw [if_neg hba', if_pos hab] at h2
      cases h2
    · subst heq
      unfold lexLe at h1 h2
      rw [if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl a)] at h1
      rw [if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl a)] at h2
      exact congrArg (fun t => a :: t) (lexLe_antisymm v w h1 h2)
    · unfold lexLe at h1
      have hab' : ¬ a < b := by omega
      rw [if_neg hab', if_pos hba] at h1
      cases h1

theorem lexLe_total : ∀ v w : List Nat, lexLe v w = true ∨ lexLe w v = true
  | [], [] => Or.inl rfl
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: v, b :: w => by
    rcases Nat.lt_trichotomy a b with hab | heq | hba
    · exact Or.inl (by unfold lexLe; rw [if_pos hab])
    · subst heq
      rcases lexLe_total v w with h | h
      · exact Or.inl (by
          unfold lexLe
          rw [if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl a)]
          exact h)
      · exact Or.inr (by
          unfold lexLe
          rw [if_neg (Nat.lt_irrefl a), if_neg (Nat.lt_irrefl a)]
          exact h)
    · exact Or.inr (by unfold lexLe; rw [if_pos hba])

theorem bool_eq_false {b : Bool} (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact absurd rfl h

theorem lex_exclusive {v w : List Nat} (hne : v ≠ w) :
    (lexLe v w = true ∧ lexLe w v = false) ∨
      (lexLe v w = false ∧ lexLe w v = true) := by
  rcases lexLe_total v w with hv | hw
  · by_cases hrev : lexLe w v = true
    · exact absurd (lexLe_antisymm v w hv hrev) hne
    · exact Or.inl ⟨hv, bool_eq_false hrev⟩
  · by_cases hfwd : lexLe v w = true
    · exact absurd (lexLe_antisymm v w hfwd hw) hne
    · exact Or.inr ⟨bool_eq_false hfwd, hw⟩

def isRep (v : List Nat) : Bool := lexLe v (swap8 v)

def isFix (v : List Nat) : Bool := decide (v = swap8 v)

def repCount (l : List (List Nat)) : Nat := (l.filter isRep).length

def fixCount (l : List (List Nat)) : Nat := (l.filter isFix).length

def bit (b : Bool) : Nat := if b = true then 1 else 0

theorem bit_split {a b : Bool}
    (h : (a = true ∧ b = false) ∨ (a = false ∧ b = true)) : bit a + bit b = 1 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [bit, ha, hb]

theorem isRep_swap {v : List Nat} (h : swap8 (swap8 v) = v) :
    isRep (swap8 v) = lexLe (swap8 v) v := by
  unfold isRep
  rw [h]

theorem isFix_iff {v : List Nat} : isFix v = true ↔ v = swap8 v := by
  unfold isFix
  exact decide_eq_true_iff

theorem repCount_cons (v : List Nat) (t : List (List Nat)) :
    repCount (v :: t) = bit (isRep v) + repCount t := by
  unfold repCount bit
  by_cases h : isRep v = true
  · rw [List.filter_cons_of_pos h, List.length_cons, if_pos h]
    omega
  · rw [List.filter_cons_of_neg h, if_neg h]
    omega

theorem fixCount_cons (v : List Nat) (t : List (List Nat)) :
    fixCount (v :: t) = bit (isFix v) + fixCount t := by
  unfold fixCount bit
  by_cases h : isFix v = true
  · rw [List.filter_cons_of_pos h, List.length_cons, if_pos h]
    omega
  · rw [List.filter_cons_of_neg h, if_neg h]
    omega

theorem length_filter_del {α : Type} [DecidableEq α] (p : α → Bool) (a : α) {l : List α}
    (h : a ∈ l) : (l.filter p).length = ((del a l).filter p).length + bit (p a) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      rw [del_cons_self]
      by_cases hp : p b = true
      · rw [List.filter_cons_of_pos hp, List.length_cons, bit, if_pos hp]
      · rw [List.filter_cons_of_neg hp, bit, if_neg hp]
        omega
    · rw [del_cons_ne _ hb]
      have h' : a ∈ l := by
        rcases List.mem_cons.1 h with e | hm
        · exact absurd e.symm hb
        · exact hm
      have ih' := ih h'
      by_cases hp : p b = true
      · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hp, List.length_cons,
          List.length_cons, ih']
        omega
      · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hp, ih']

theorem mem_del_of_mem_ne {α : Type} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, b ∈ l → b ≠ a → b ∈ del a l
  | [], h, _ => absurd h List.not_mem_nil
  | c :: l, h, hne => by
    by_cases hc : c = a
    · subst hc
      rw [del_cons_self]
      rcases List.mem_cons.1 h with e | h'
      · exact absurd e hne
      · exact h'
    · rw [del_cons_ne _ hc]
      rcases List.mem_cons.1 h with e | h'
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_del_of_mem_ne h' hne)

theorem nodup_del {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → (del a l).Nodup
  | [], _ => by simp [del, List.nodup_nil]
  | b :: l, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases h : b = a
    · subst h
      rw [del_cons_self]
      exact hd'.2
    · rw [del_cons_ne _ h, List.nodup_cons]
      refine ⟨?_, nodup_del a hd'.2⟩
      intro hm
      exact hd'.1 (mem_of_mem_del hm)

theorem not_mem_del {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → a ∉ del a l
  | [], _ => by simp [del]
  | b :: l, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases h : b = a
    · subst h
      rw [del_cons_self]
      exact hd'.1
    · rw [del_cons_ne _ h]
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact h e.symm
      · exact not_mem_del a hd'.2 hm

theorem natStrong {P : Nat → Prop}
    (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  have acc : ∀ k, k ≤ n → P k := by
    induction n with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      subst this
      exact h 0 (fun m hm => absurd hm (Nat.not_lt_zero m))
    | succ n ih =>
      intro k hk
      by_cases hle : k ≤ n
      · exact ih k hle
      · have hk : k = n + 1 := by omega
        rw [hk]
        exact h (n + 1) (fun m hm => ih m (by omega))
  exact acc n (Nat.le_refl n)

theorem rep_fix_double (l : List (List Nat)) (hd : l.Nodup)
    (hinv : ∀ v ∈ l, swap8 (swap8 v) = v) (hcl : ∀ v ∈ l, swap8 v ∈ l) :
    2 * repCount l = l.length + fixCount l := by
  have main : ∀ n, (∀ l, l.length = n → l.Nodup →
      (∀ v ∈ l, swap8 (swap8 v) = v) → (∀ v ∈ l, swap8 v ∈ l) →
      2 * repCount l = l.length + fixCount l) := by
    refine natStrong ?_
    intro n ih l hn hd hinv hcl
    match l with
    | [] =>
      cases hn
      rfl
    | v :: t =>
      have hd' := List.nodup_cons.mp hd
      have v_not : v ∉ t := hd'.1
      have htlen : t.length + 1 = n := by simpa [List.length_cons] using hn
      by_cases hfix : v = swap8 v
      · have hcl_t : ∀ x ∈ t, swap8 x ∈ t := by
          intro x hx
          have hx' := hcl x (List.mem_cons_of_mem _ hx)
          rcases List.mem_cons.1 hx' with e | ht
          · have hinvx := hinv x (List.mem_cons_of_mem _ hx)
            rw [e] at hinvx
            rw [← hfix] at hinvx
            exact absurd (hinvx.symm ▸ hx) v_not
          · exact ht
        have hinv_t : ∀ x ∈ t, swap8 (swap8 x) = x :=
          fun x hx => hinv x (List.mem_cons_of_mem _ hx)
        have iht := ih t.length (by omega) t rfl hd'.2 hinv_t hcl_t
        have hrep : isRep v = true := by
          unfold isRep
          rw [hfix.symm]
          exact lexLe_refl v
        have hfixb : isFix v = true := (isFix_iff).2 hfix
        rw [repCount_cons, fixCount_cons, hrep, hfixb]
        simp [bit]
        omega
      · have hv : swap8 v ∈ t := by
          have hm := hcl v (show v ∈ v :: t from List.mem_cons_self)
          rcases List.mem_cons.1 hm with e | ht
          · exact absurd e.symm hfix
          · exact ht
        let t' := del (swap8 v) t
        have hlen' : t'.length + 1 = t.length := length_del hv
        have hd'' : t'.Nodup := nodup_del (swap8 v) hd'.2
        have hinv' : ∀ x ∈ t', swap8 (swap8 x) = x := by
          intro x hx
          exact hinv x (List.mem_cons_of_mem _ (mem_of_mem_del hx))
        have hcl' : ∀ x ∈ t', swap8 x ∈ t' := by
          intro x hx
          have hx_t : x ∈ t := mem_of_mem_del hx
          have hxs := hcl x (List.mem_cons_of_mem _ hx_t)
          have hxne : x ≠ swap8 v := by
            intro e
            have hx' : swap8 v ∈ del (swap8 v) t := by simpa [t', e] using hx
            exact not_mem_del (swap8 v) hd'.2 hx'
          have hsw_ne_v : swap8 x ≠ v := by
            intro e
            have hinvx := hinv x (List.mem_cons_of_mem _ hx_t)
            rw [e] at hinvx
            exact hxne hinvx.symm
          have hsw_ne : swap8 x ≠ swap8 v := by
            intro e
            have hinvx := hinv x (List.mem_cons_of_mem _ hx_t)
            have hinvv := hinv v (show v ∈ v :: t from List.mem_cons_self)
            rw [e, hinvv] at hinvx
            exact absurd (hinvx.symm ▸ hx_t) v_not
          have hmem : swap8 x ∈ t := by
            rcases List.mem_cons.1 hxs with e | ht
            · exact absurd e hsw_ne_v
            · exact ht
          exact mem_del_of_mem_ne hmem hsw_ne
        have iht := ih t'.length (by omega) t' rfl hd'' hinv' hcl'
        have hinvv := hinv v (show v ∈ v :: t from List.mem_cons_self)
        have hrep_sw := isRep_swap (v := v) hinvv
        have hbits : bit (isRep v) + bit (isRep (swap8 v)) = 1 := by
          rcases lex_exclusive hfix with ⟨hvL, hwL⟩ | ⟨hvL, hwL⟩
          · refine bit_split (Or.inl ⟨?_, ?_⟩)
            · simpa [isRep] using hvL
            · rw [hrep_sw]; exact hwL
          · refine bit_split (Or.inr ⟨?_, ?_⟩)
            · simpa [isRep] using hvL
            · rw [hrep_sw]; exact hwL
        have hfixv : isFix v = false := by
          unfold isFix
          exact decide_eq_false hfix
        have hfixs : isFix (swap8 v) = false := by
          unfold isFix
          rw [hinvv]
          exact decide_eq_false (Ne.symm hfix)
        have hrep_t : repCount t = repCount t' + bit (isRep (swap8 v)) := by
          simpa [repCount, t'] using length_filter_del isRep (swap8 v) hv
        have hfix_t : fixCount t = fixCount t' + bit (isFix (swap8 v)) := by
          simpa [fixCount, t'] using length_filter_del isFix (swap8 v) hv
        have hone : (if isRep v = true then 1 else 0) +
            (if isRep (swap8 v) = true then 1 else 0) = 1 := by simpa [bit] using hbits
        have hfv : (if isFix v = true then 1 else 0) = 0 := by simp [hfixv]
        have hfs : (if isFix (swap8 v) = true then 1 else 0) = 0 := by simp [hfixs]
        rw [repCount_cons, fixCount_cons, hrep_t, hfix_t]
        simp only [bit, hfv, hfs, Nat.add_zero, Nat.zero_add]
        rw [Nat.add_left_comm (if isRep v = true then 1 else 0) (repCount t')
          (if isRep (swap8 v) = true then 1 else 0)]
        rw [hone, List.length_cons, ← hlen']
        have htwo : 2 * (repCount t' + 1) = 2 * repCount t' + 2 := by omega
        rw [htwo, iht]
        omega
  exact main l.length l rfl hd hinv hcl

theorem dest4 (v : List Nat) (h : v.length = 4) :
    ∃ a b c d, v = a :: b :: c :: d :: [] := by
  match v with
  | [] => simp [List.length_nil] at h
  | [_] => simp [List.length_cons, List.length_nil] at h
  | [_, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _] => simp [List.length_cons, List.length_nil] at h
  | a :: b :: c :: d :: [] => exact ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ => simp [List.length_cons] at h

theorem dest8 (v : List Nat) (h : v.length = 8) :
    ∃ a b c d e f g i, v = a :: b :: c :: d :: e :: f :: g :: i :: [] := by
  match v with
  | [] => simp [List.length_nil] at h
  | [_] => simp [List.length_cons, List.length_nil] at h
  | [_, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _, _, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _, _, _, _] => simp [List.length_cons, List.length_nil] at h
  | [_, _, _, _, _, _, _] => simp [List.length_cons, List.length_nil] at h
  | a :: b :: c :: d :: e :: f :: g :: i :: [] => exact ⟨a, b, c, d, e, f, g, i, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [List.length_cons] at h

theorem consEq8 {a b c d e f g h a' b' c' d' e' f' g' h' : Nat}
    (eq : a :: b :: c :: d :: e :: f :: g :: h :: [] =
        a' :: b' :: c' :: d' :: e' :: f' :: g' :: h' :: []) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  injection eq with h1 eq
  injection eq with h2 eq
  injection eq with h3 eq
  injection eq with h4 eq
  injection eq with h5 eq
  injection eq with h6 eq
  injection eq with h7 eq
  injection eq with h8 _
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

def pack4 : List Nat → List Nat
  | a :: b :: c :: d :: [] => a :: b :: b :: a :: c :: d :: d :: c :: []
  | v => v

def take4 : List Nat → List Nat
  | a :: b :: _ :: _ :: e :: f :: _ :: _ :: [] => a :: b :: e :: f :: []
  | v => v

theorem fixed_spec {v : List Nat} (hl : v.length = 8) (hf : swap8 v = v) :
    pack4 (take4 v) = v ∧ (take4 v).length = 4 ∧ 2 * listSum (take4 v) = listSum v := by
  obtain ⟨a, b, c, d, e, f, g, i, hv⟩ := dest8 v hl
  subst hv
  have hs := hf
  simp only [swap8_eight] at hs
  obtain ⟨h1, h2, _, _, h5, h6, _, h8⟩ := consEq8 hs
  subst h1
  subst h2
  subst h5
  subst h6
  refine ⟨rfl, rfl, ?_⟩
  simp [listSum, take4]
  omega

theorem pack_spec {w : List Nat} (hl : w.length = 4) :
    (pack4 w).length = 8 ∧ listSum (pack4 w) = 2 * listSum w ∧
      swap8 (pack4 w) = pack4 w ∧ take4 (pack4 w) = w := by
  obtain ⟨a, b, c, d, hw⟩ := dest4 w hl
  subst hw
  refine ⟨rfl, ?_, rfl, rfl⟩
  simp [listSum, pack4]
  omega

theorem pack4_inj {v w : List Nat} (hv : v.length = 4) (hw : w.length = 4)
    (h : pack4 v = pack4 w) : v = w := by
  obtain ⟨a, b, c, d, hv⟩ := dest4 v hv
  obtain ⟨a', b', c', d', hw⟩ := dest4 w hw
  subst hv
  subst hw
  have h8 : a :: b :: b :: a :: c :: d :: d :: c :: [] =
      a' :: b' :: b' :: a' :: c' :: d' :: d' :: c' :: [] := by
    simpa [pack4] using h
  obtain ⟨ha, hb, _, _, hc, hd, _, _⟩ := consEq8 h8
  subst ha
  subst hb
  subst hc
  subst hd
  rfl

theorem swap8_invol_len {v : List Nat} (hl : v.length = 8) : swap8 (swap8 v) = v := by
  obtain ⟨a, b, c, d, e, f, g, i, hv⟩ := dest8 v hl
  subst hv
  rfl

theorem length_swap8 {v : List Nat} (hl : v.length = 8) : (swap8 v).length = 8 := by
  obtain ⟨a, b, c, d, e, f, g, i, hv⟩ := dest8 v hl
  subst hv
  rfl

theorem listSum_swap8 {v : List Nat} (hl : v.length = 8) : listSum (swap8 v) = listSum v := by
  obtain ⟨a, b, c, d, e, f, g, i, hv⟩ := dest8 v hl
  subst hv
  simp [listSum, swap8_eight]
  omega

theorem mem_filter_iff {α : Type} {p : α → Bool} {a : α} {l : List α} :
    a ∈ l.filter p ↔ a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.filter]
  | cons b l ih =>
    by_cases hp : p b = true
    · rw [List.filter_cons_of_pos hp]
      constructor
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨List.mem_cons.2 (Or.inl rfl), hp⟩
        · obtain ⟨hm, hp'⟩ := ih.1 h
          exact ⟨List.mem_cons.2 (Or.inr hm), hp'⟩
      · intro h
        rcases List.mem_cons.1 h.1 with rfl | hm
        · exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih.2 ⟨hm, h.2⟩))
    · rw [List.filter_cons_of_neg hp]
      constructor
      · intro h
        obtain ⟨hm, hp'⟩ := ih.1 h
        exact ⟨List.mem_cons.2 (Or.inr hm), hp'⟩
      · intro h
        rcases List.mem_cons.1 h.1 with rfl | hm
        · exact absurd h.2 hp
        · exact ih.2 ⟨hm, h.2⟩

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => by simp [List.filter, List.nodup_nil]
  | a :: l, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.nodup_cons]
      refine ⟨?_, nodup_filter p hd'.2⟩
      intro hm
      exact hd'.1 ((mem_filter_iff.1 hm).1)
    · rw [List.filter_cons_of_neg hp]
      exact nodup_filter p hd'.2

theorem count_of_nodup_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → l.count a = if a ∈ l then 1 else 0
  | [], _ => by simp
  | b :: l, hd => by
    have hd' := List.nodup_cons.mp hd
    by_cases hab : a = b
    · subst hab
      rw [List.count_cons_self, count_of_nodup_mem a hd'.2]
      simp [hd'.1, List.mem_cons]
    · rw [List.count_cons_of_ne (Ne.symm hab), count_of_nodup_mem a hd'.2]
      simp [List.mem_cons, hab]

theorem length_of_same_mem {α : Type} [DecidableEq α] {l s : List α}
    (hl : l.Nodup) (hs : s.Nodup) (h : ∀ a, a ∈ l ↔ a ∈ s) : l.length = s.length := by
  have hp : l.Perm s := perm_of_count fun a => by
    rw [count_of_nodup_mem a hl, count_of_nodup_mem a hs]
    by_cases ha : a ∈ l
    · simp [ha, (h a).1 ha]
    · have hs' : a ∉ s := fun hm => ha ((h a).2 hm)
      simp [ha, hs']
  exact List.Perm.length_eq hp

theorem nodup_map_pack : ∀ {l : List (List Nat)}, l.Nodup →
    (∀ v ∈ l, v.length = 4) → (l.map pack4).Nodup
  | [], _, _ => by simp [List.map_nil, List.nodup_nil]
  | a :: l, hd, hlen => by
    have hd' := List.nodup_cons.mp hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_pack hd'.2 (fun v hv => hlen v (List.mem_cons_of_mem _ hv))⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have : b = a := pack4_inj (hlen b (List.mem_cons_of_mem _ hb))
      (hlen a List.mem_cons_self) he
    exact hd'.1 (this ▸ hb)

theorem not_true_of_eq_false {b : Bool} (h : b = false) : ¬ b = true := by
  intro ht
  rw [h] at ht
  cases ht

theorem filter_eq_nil {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = false) : l.filter p = [] := by
  induction l with
  | nil => simp [List.filter]
  | cons a t ih =>
    rw [List.filter_cons_of_neg (not_true_of_eq_false (h a (List.mem_cons.2 (Or.inl rfl))))]
    exact ih (fun b hb => h b (List.mem_cons.2 (Or.inr hb)))

theorem even_of_fixed {v : List Nat} {t : Nat} (hv : v ∈ allTuples 8 t) (hf : swap8 v = v) :
    t % 2 = 0 := by
  have ⟨hl, hs⟩ := (mem_allTuples 8 t v).1 hv
  have spec := fixed_spec hl hf
  have hm : t = 2 * listSum (take4 v) := by
    rw [← hs, spec.2.2]
  rw [hm, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]

/-- Orbits of two-term multiplicity tables of total `t`: one lex-least writing
of each swap-pair, counting a swap-fixed table once. -/
def twoTermOrbits (t : Nat) : Nat := repCount (allTuples 8 t)

theorem two_term_orbits_double (t : Nat) :
    2 * twoTermOrbits t = tupleCount 8 t + fixCount (allTuples 8 t) := by
  have hd := allTuples_nodup 8 t
  have hinv : ∀ v ∈ allTuples 8 t, swap8 (swap8 v) = v := by
    intro v hv
    exact swap8_invol_len ((mem_allTuples 8 t v).1 hv).1
  have hcl : ∀ v ∈ allTuples 8 t, swap8 v ∈ allTuples 8 t := by
    intro v hv
    have ⟨hl, hs⟩ := (mem_allTuples 8 t v).1 hv
    exact (mem_allTuples 8 t (swap8 v)).2 ⟨length_swap8 hl, (listSum_swap8 hl).trans hs⟩
  have h := rep_fix_double (allTuples 8 t) hd hinv hcl
  simpa [twoTermOrbits, length_allTuples] using h

theorem fixCount_formula (t : Nat) :
    fixCount (allTuples 8 t) = if t % 2 = 0 then tupleCount 4 (t / 2) else 0 := by
  by_cases he : t % 2 = 0
  · rw [if_pos he]
    have hm : t = 2 * (t / 2) := by
      have h := Nat.div_add_mod t 2
      rw [he, Nat.add_zero] at h
      exact h.symm
    have hsame : fixCount (allTuples 8 t) = (allTuples 4 (t / 2)).length := by
      have hlen : ((allTuples 8 t).filter isFix).length =
          ((allTuples 4 (t / 2)).map pack4).length := by
        apply length_of_same_mem
        · exact nodup_filter isFix (allTuples_nodup 8 t)
        · exact nodup_map_pack (allTuples_nodup 4 (t / 2))
            (fun v hv => ((mem_allTuples 4 (t / 2) v).1 hv).1)
        · intro a
          constructor
          · intro ha
            have ⟨hmem, hfix⟩ := (mem_filter_iff (p := isFix)).1 ha
            have hf : swap8 a = a := ((isFix_iff).1 hfix).symm
            have ⟨hl, hs⟩ := (mem_allTuples 8 t a).1 hmem
            have spec := fixed_spec hl hf
            have hsum : listSum (take4 a) = t / 2 := by
              have : 2 * listSum (take4 a) = t := by rw [← hs, spec.2.2]
              exact (Nat.div_eq_of_eq_mul_right (by decide) this.symm).symm
            have htake : take4 a ∈ allTuples 4 (t / 2) :=
              (mem_allTuples 4 (t / 2) (take4 a)).2 ⟨spec.2.1, hsum⟩
            exact List.mem_map.2 ⟨take4 a, htake, spec.1⟩
          · intro ha
            obtain ⟨w, hw, heq⟩ := List.mem_map.1 ha
            have ⟨hlen, hsum⟩ := (mem_allTuples 4 (t / 2) w).1 hw
            have spec := pack_spec hlen
            subst heq
            refine (mem_filter_iff (p := isFix)).2 ⟨?_, ?_⟩
            · exact (mem_allTuples 8 t (pack4 w)).2 ⟨spec.1, by
                rw [spec.2.1, hsum, ← hm]⟩
            · exact (isFix_iff).2 spec.2.2.1.symm
      rw [fixCount, hlen, List.length_map]
    rw [hsame, length_allTuples]
  · rw [if_neg he]
    have hnil : (allTuples 8 t).filter isFix = [] := by
      apply filter_eq_nil
      intro a ha
      cases hfix : isFix a with
      | false => rfl
      | true => exact absurd (even_of_fixed ha ((isFix_iff).1 hfix).symm) he
    simp [fixCount, hnil, List.length_nil]

theorem fix_as_choose (t : Nat) :
    fixCount (allTuples 8 t) =
      if t % 2 = 0 then choose (t / 2 + 3) 3 else 0 := by
  rw [fixCount_formula]
  by_cases he : t % 2 = 0
  · rw [if_pos he, if_pos he, tupleCount_choose]
  · rw [if_neg he, if_neg he]

/-- Layer: operational specification.
Task counted: two-term states of total `t`, up to swapping the two terms.
Comparison class: the `C(t + 7, 7)` tables of eight multiplicities, paired by that swap.
Cost is not this count. The orbit count is `(C(t + 7, 7) + [t even] · C(t / 2 + 3, 3)) / 2`
for every total, with no `total ≤ 6` cap. -/
theorem two_term_orbits_formula (t : Nat) :
    twoTermOrbits t =
      (choose (t + 7) 7 + (if t % 2 = 0 then choose (t / 2 + 3) 3 else 0)) / 2 := by
  have h := two_term_orbits_double t
  rw [fix_as_choose, tupleCount_choose] at h
  exact (Nat.div_eq_of_eq_mul_right (by decide) h.symm).symm

/-- Layer: operational specification.
At totals 7 and 8 the closed form is 1716 and 3235. Dropping the even fixed term
and dividing `C(15, 7)` by 2 yields 3217, which is not the count at total 8. -/
theorem two_term_orbits_past_bound :
    twoTermOrbits 7 = 1716 ∧ twoTermOrbits 8 = 3235 ∧
      choose 15 7 / 2 = 3217 ∧ choose 15 7 / 2 ≠ twoTermOrbits 8 := by
  have h7 := two_term_orbits_formula 7
  have h8 := two_term_orbits_formula 8
  constructor
  · rw [h7]; decide
  · constructor
    · rw [h8]; decide
    · constructor
      · decide
      · rw [h8]; decide

def roundAtMostTwo (r : Nat) : Nat :=
  (if r = 0 then 1 else 0) + (if 0 < r then r else 0) +
    (if 1 < r then twoTermOrbits (r - 2) else 0)

theorem mod_two_sub_two (r : Nat) (hr : 2 ≤ r) : (r - 2) % 2 = r % 2 := by
  have h : r = (r - 2) + 2 := by omega
  rw [h]
  exact (Nat.add_mod_right (r - 2) 2).symm

theorem half_even_sub (r : Nat) (he : r % 2 = 0) (hr : 2 ≤ r) :
    (r - 2) / 2 + 3 = r / 2 + 2 := by
  have hd : 2 * (r / 2) = r := by
    have h := Nat.div_add_mod r 2
    rw [he, Nat.add_zero] at h
    exact h
  have hsub : r - 2 = 2 * (r / 2 - 1) := by omega
  have hdiv : (r - 2) / 2 = r / 2 - 1 :=
    Nat.div_eq_of_eq_mul_right (by decide) hsub
  omega

theorem two_term_pin_shift (r : Nat) (hr : 1 < r) :
    choose ((r - 2) + 7) 7 +
        (if (r - 2) % 2 = 0 then choose ((r - 2) / 2 + 3) 3 else 0) =
      choose (r + 5) 7 + (if r % 2 = 0 then choose (r / 2 + 2) 3 else 0) := by
  have hr2 : 2 ≤ r := by omega
  have hadd : (r - 2) + 7 = r + 5 := by omega
  rw [hadd, mod_two_sub_two r hr2]
  by_cases he : r % 2 = 0
  · rw [if_pos he, if_pos he, half_even_sub r he hr2]
  · rw [if_neg he, if_neg he]

/-- Layer: operational specification.
Round `r` with at most two terms, for every `r`. The empty state contributes 1 at
round 0. One term contributes `r` orbits when `r ≥ 1` (`one_term_orbit_count` at
total `r - 1`). Two terms contribute `twoTermOrbits (r - 2)` when `r ≥ 2`.
The sum is the pin's closed form. It is not a minimum. -/
theorem round_at_most_two_pin (r : Nat) :
    roundAtMostTwo r =
      (if r = 0 then 1 else 0) + (if 0 < r then r else 0) +
        (if 1 < r then
          (choose (r + 5) 7 + (if r % 2 = 0 then choose (r / 2 + 2) 3 else 0)) / 2
        else 0) := by
  unfold roundAtMostTwo
  have hthird :
      (if 1 < r then twoTermOrbits (r - 2) else 0) =
        (if 1 < r then
          (choose (r + 5) 7 + (if r % 2 = 0 then choose (r / 2 + 2) 3 else 0)) / 2
        else 0) := by
    by_cases hr : 1 < r
    · rw [if_pos hr, if_pos hr, two_term_orbits_formula (r - 2)]
      apply congrArg (fun n => n / 2)
      exact two_term_pin_shift r hr
    · rw [if_neg hr, if_neg hr]
  rw [hthird]

/-! ## Renaming terms, and where glue refuses it -/

end WitnessedDifference.H3SeedNinthTenth

namespace WitnessedDifference.PairExcessCost

def St.rename (f : Nat → Nat) (G : St) : St := ⟨G.n, G.A.map (Atom.mapT f)⟩

end WitnessedDifference.PairExcessCost

namespace WitnessedDifference.H3SeedNinthTenth

open WitnessedDifference.PairExcessCost
open WitnessedDifference.IdentificationUndo
open WitnessedDifference.TwoRelationChangeCost

/-- Layer: formal distinction. Renaming terms keeps the size. -/
theorem size_rename (f : Nat → Nat) (G : St) : (G.rename f).size = G.size := by
  simp [St.rename, St.size, List.length_map]

/-- Layer: formal distinction. A map that sends present terms to present terms keeps well-formedness. -/
theorem wf_rename {f : Nat → Nat} {G : St} (hw : G.WF)
    (hf : ∀ x, x < G.n → f x < G.n) : (G.rename f).WF := by
  intro a ha
  obtain ⟨b, hb, he⟩ := List.mem_map.1 ha
  subst he
  exact ⟨hf _ (hw b hb).1, hf _ (hw b hb).2⟩

/-- Layer: formal distinction. Renaming commutes with adding a term. -/
theorem rename_addTerm (f : Nat → Nat) (G : St) :
    (G.addTerm).rename f = (G.rename f).addTerm := rfl

/-- Layer: formal distinction. Renaming commutes with adding an atom. -/
theorem rename_add (f : Nat → Nat) (G : St) (a : Atom) :
    (G.add a).rename f = (G.rename f).add (a.mapT f) := by
  simp [St.rename, St.add, Atom.mapT, List.map_cons]

theorem mapT_inj {f : Nat → Nat} (hf : ∀ x y, f x = f y → x = y)
    {a b : Atom} (h : a.mapT f = b.mapT f) : a = b := by
  cases a with
  | mk q x y =>
    cases b with
    | mk q' x' y' =>
      simp only [Atom.mapT] at h
      injection h with hq hx hy
      have hx' : x = x' := hf x x' hx
      have hy' : y = y' := hf y y' hy
      subst hq
      subst hx'
      subst hy'
      rfl

theorem del_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : ∀ x y, f x = f y → x = y) (a : α) :
    ∀ l : List α, (del a l).map f = del (f a) (l.map f)
  | [] => by simp [del, List.map_nil]
  | b :: l => by
    by_cases h : b = a
    · subst h
      simp [del_cons_self, List.map_cons]
    · have hf' : f b ≠ f a := fun e => h (hf b a e)
      simp [del_cons_ne l h, List.map_cons, del_cons_ne _ hf', del_map f hf a l]

/-- Layer: formal distinction. An injective term map commutes with removing one atom. -/
theorem rename_remove {f : Nat → Nat} (hf : ∀ x y, f x = f y → x = y)
    (G : St) (a : Atom) :
    (G.remove a).rename f = (G.rename f).remove (a.mapT f) := by
  apply congrArg (fun A => St.mk G.n A)
  exact del_map (Atom.mapT f) (fun x y h => mapT_inj hf h) a G.A

def fswap (x : Nat) : Nat := if x = 0 then 2 else if x = 2 then 0 else x

def glueWitness : St := ⟨3, [⟨Rel.r, 0, 0⟩]⟩

/-- Layer: structural obstruction.
`glue` writes the last term into the freed place, so renaming after identifying
`0` with `1` in `⟨3, [⟨r, 0, 0⟩]⟩` is `⟨2, [⟨r, 2, 2⟩]⟩`, while renaming first by the
swap of `0` and `2` and then identifying the images is `⟨2, [⟨r, 1, 1⟩]⟩`.
The pin's `rename9_identify` is a fibre sum on multiplicity functions. It is not this equality. -/
theorem rename_identify_fails :
    (glueWitness.identify 0 1).rename fswap ≠
      (glueWitness.rename fswap).identify (fswap 0) (fswap 1) := by
  have hL : (glueWitness.identify 0 1).rename fswap = ⟨2, [⟨.r, 2, 2⟩]⟩ := rfl
  have hR : (glueWitness.rename fswap).identify (fswap 0) (fswap 1) = ⟨2, [⟨.r, 1, 1⟩]⟩ := rfl
  rw [hL, hR]
  decide

/-! ## Exchange of the two relations -/

end WitnessedDifference.H3SeedNinthTenth

namespace WitnessedDifference.PairExcessCost

def Atom.swapQ (a : Atom) : Atom := ⟨a.q.other, a.x, a.y⟩

def St.swapQ (G : St) : St := ⟨G.n, G.A.map Atom.swapQ⟩

end WitnessedDifference.PairExcessCost

namespace WitnessedDifference.H3SeedNinthTenth

open WitnessedDifference.PairExcessCost
open WitnessedDifference.IdentificationUndo
open WitnessedDifference.TwoRelationChangeCost

theorem Atom.swapQ_swapQ (a : Atom) : a.swapQ.swapQ = a := by
  cases a with
  | mk q x y =>
    cases q <;> rfl

theorem Atom.swapQ_inj {a b : Atom} (h : a.swapQ = b.swapQ) : a = b := by
  simpa [Atom.swapQ_swapQ] using congrArg Atom.swapQ h

theorem swapQ_addTerm (G : St) : G.swapQ.addTerm = G.addTerm.swapQ := rfl

theorem swapQ_add (G : St) (a : Atom) : (G.add a).swapQ = G.swapQ.add a.swapQ := by
  simp [St.swapQ, St.add, Atom.swapQ, List.map_cons]

theorem swapQ_remove (G : St) (a : Atom) :
    (G.remove a).swapQ = G.swapQ.remove a.swapQ := by
  apply congrArg (fun A => St.mk G.n A)
  simpa [St.swapQ, St.remove] using
    del_map Atom.swapQ (fun x y h => Atom.swapQ_inj h) a G.A

theorem mapT_swapQ (f : Nat → Nat) (a : Atom) : (a.mapT f).swapQ = a.swapQ.mapT f := rfl

theorem swapQ_identify (G : St) (u v : Nat) :
    (G.identify u v).swapQ = G.swapQ.identify u v := by
  apply congrArg (fun A => St.mk (G.n - 1) A)
  simp only [St.identify, St.swapQ, List.map_map]
  induction G.A with
  | nil => rfl
  | cons a t ih =>
    simp [List.map_cons, mapT_swapQ, ih]

theorem step_swapQ {G H : St} (h : Step G H) : Step G.swapQ H.swapQ := by
  cases h with
  | addTerm =>
    rw [← swapQ_addTerm]
    exact Step.addTerm _
  | add a hx hy =>
    rw [swapQ_add]
    exact Step.add _ a.swapQ hx hy
  | remove a ha =>
    rw [swapQ_remove]
    exact Step.remove _ a.swapQ (List.mem_map_of_mem ha)
  | identify u v hu hv huv =>
    rw [swapQ_identify]
    exact Step.identify _ u v hu hv huv

theorem reach_swapQ {G H : St} {k : Nat} (h : Reach G H k) : Reach G.swapQ H.swapQ k := by
  induction h with
  | refl => exact Reach.refl _
  | step _ st ih => exact Reach.step ih (step_swapQ st)

theorem wf_swapQ {G : St} (hw : G.WF) : G.swapQ.WF := by
  intro a ha
  obtain ⟨b, hb, he⟩ := List.mem_map.1 ha
  subst he
  exact hw b hb

/-- Layer: operational specification.
Exchanging `r` with `s` sends a sequence from `empty` to a sequence of the same
length, keeps the size, and keeps whether a term is present. This is not a minimum. -/
theorem exchange_symmetry {g : St} {k : Nat} (h : Reach empty g k) :
    Reach empty g.swapQ k ∧ g.swapQ.size = g.size ∧ (0 < g.swapQ.n ↔ 0 < g.n) :=
  ⟨by simpa [St.swapQ, empty, List.map_nil] using reach_swapQ h,
    by simp [St.swapQ, St.size, List.length_map], Iff.rfl⟩

/-! ## Tenth rename: leftover of an addition and of a removal -/

theorem swapQ_addStep {G H : St} (h : AddStep G H) : AddStep G.swapQ H.swapQ := by
  cases h with
  | addTerm =>
    rw [← swapQ_addTerm]
    exact AddStep.addTerm _
  | add a hx hy =>
    rw [swapQ_add]
    exact AddStep.add _ a.swapQ hx hy

/-- Layer: formal distinction.
An addition leaves nothing, and neither other outcome holds, after the relations are exchanged.
The identification case is not stated. -/
theorem leftover_swap_addition {G H : St} (h : AddStep G H) :
    Leftover.holds .nothingLeft G.swapQ H.swapQ ∧
      ¬ Leftover.holds .clearable G.swapQ H.swapQ ∧
        ¬ Leftover.holds .uncleared G.swapQ H.swapQ :=
  addition_nothing_left (swapQ_addStep h)

/-- Layer: formal distinction.
Removing an asserted atom of a well-formed state is clearable, and neither other outcome holds,
after the relations are exchanged. The identification case is not stated. -/
theorem leftover_swap_removal {G : St} {a : Atom} (hw : G.WF) (ha : a ∈ G.A) :
    Leftover.holds .clearable G.swapQ (G.swapQ.remove a.swapQ) ∧
      ¬ Leftover.holds .nothingLeft G.swapQ (G.swapQ.remove a.swapQ) ∧
        ¬ Leftover.holds .uncleared G.swapQ (G.swapQ.remove a.swapQ) := by
  have hw' : G.swapQ.WF := wf_swapQ hw
  have ha' : a.swapQ ∈ G.swapQ.A := List.mem_map_of_mem ha
  exact ⟨removal_clearable hw' ha', (removal_only_clearable hw' ha').1,
    (removal_only_clearable hw' ha').2⟩

/-! ## C-L2 -/

inductive StepTagged : St × Leftover → St × Leftover → Prop
  | step {G H : St} {L L' : Leftover} (st : Step G H) (ho : Leftover.holds L' G H) :
      StepTagged (G, L) (H, L')

inductive ReachTagged : St × Leftover → St × Leftover → Nat → Prop
  | refl (s : St × Leftover) : ReachTagged s s 0
  | step {a b c : St × Leftover} {k : Nat} :
      ReachTagged a b k → StepTagged b c → ReachTagged a c (k + 1)

def taggedStart : St × Leftover := (empty, .nothingLeft)

theorem clearable_ne_nothing : Leftover.clearable ≠ Leftover.nothingLeft := by
  intro h
  cases h

/-- Layer: operational specification.
Every tagged sequence of length at most 2 from the start carries the tag nothing-left. -/
theorem start_prefix {p : St × Leftover} {k : Nat} (h : ReachTagged taggedStart p k) :
    (k = 0 ∧ p = taggedStart) ∨
      (k = 1 ∧ p = (oneTerm, .nothingLeft)) ∨
        (k = 2 ∧ p.2 = .nothingLeft) ∨
          3 ≤ k := by
  induction h with
  | refl =>
    exact Or.inl ⟨rfl, rfl⟩
  | step _ st ih =>
    rcases ih with ⟨hk, hp⟩ | ⟨hk, hp⟩ | ⟨hk, _⟩ | hk
    · subst hk
      subst hp
      cases st with
      | @step _ _ _ L' s ho =>
        have e := first_change_adds_term s
        subst e
        have nl := addition_nothing_left (AddStep.addTerm empty)
        cases L' with
        | nothingLeft => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | clearable => exact absurd ho nl.2.1
        | uncleared => exact absurd ho nl.2.2
    · subst hk
      subst hp
      cases st with
      | @step _ _ _ L' s ho =>
        cases s with
        | addTerm =>
          have nl := addition_nothing_left (AddStep.addTerm oneTerm)
          cases L' with
          | nothingLeft => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          | clearable => exact absurd ho nl.2.1
          | uncleared => exact absurd ho nl.2.2
        | add a hx hy =>
          have nl := addition_nothing_left (AddStep.add oneTerm a hx hy)
          cases L' with
          | nothingLeft => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          | clearable => exact absurd ho nl.2.1
          | uncleared => exact absurd ho nl.2.2
        | remove a ha =>
          simp [oneTerm] at ha
        | identify u v hu hv huv =>
          have hu' : u < 1 := by simpa [oneTerm] using hu
          have hv' : v < 1 := by simpa [oneTerm] using hv
          exact False.elim (by omega)
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Layer: formal distinction.
The one-term state tagged nothing-left is reached in one addition, and that pair is not
the clearable pair. -/
theorem tagged_two_results :
    ReachTagged taggedStart (oneTerm, Leftover.nothingLeft) 1 ∧
      (oneTerm, Leftover.nothingLeft) ≠ (oneTerm, Leftover.clearable) := by
  refine ⟨?_, ?_⟩
  · have ad : AddStep empty oneTerm := AddStep.addTerm empty
    exact ReachTagged.step (ReachTagged.refl _)
      (StepTagged.step (AddStep.step ad) (addition_nothing_left ad).1)
  · intro h
    exact absurd (congrArg Prod.snd h).symm clearable_ne_nothing

/-!
Lower bound.

Task: reach the one-term state tagged clearable from `taggedStart`
(`empty` tagged nothing-left).

Comparison class: sequences `ReachTagged`, each step a `PairExcessCost.Step`,
whose outgoing tag is `Leftover.holds` of that step. The incoming tag is not an input.

Cost measure: the number of tagged steps.

The minimum is 3. `oneTerm.size = 1`, so this cost is not the ninth size.
`fewest_changes_size` is not restated. DER-146 is one-step undo. DER-172 is not this cost.
-/

/-- Layer: operational specification. The minimum just stated is 3. -/
theorem tagged_clearable_minimum :
    oneTerm.size = 1 ∧
      ReachTagged taggedStart (oneTerm, .clearable) 3 ∧
        ∀ k, ReachTagged taggedStart (oneTerm, .clearable) k → 3 ≤ k := by
  refine ⟨rfl, ?_, ?_⟩
  · have s0 : StepTagged taggedStart (oneTerm, .nothingLeft) := by
      have ad : AddStep empty oneTerm := AddStep.addTerm empty
      exact StepTagged.step (AddStep.step ad) (addition_nothing_left ad).1
    have s1 : StepTagged (oneTerm, .nothingLeft) (twoEmpty, .nothingLeft) := by
      have ad : AddStep oneTerm twoEmpty := AddStep.addTerm oneTerm
      exact StepTagged.step (AddStep.step ad) (addition_nothing_left ad).1
    have s2 : StepTagged (twoEmpty, .nothingLeft) (oneTerm, .clearable) := by
      have st : Step twoEmpty (twoEmpty.identify 0 1) :=
        Step.identify _ 0 1 (by decide) (by decide) (by decide)
      have raw : StepTagged (twoEmpty, .nothingLeft)
          (twoEmpty.identify 0 1, .clearable) :=
        StepTagged.step st (twoEmpty_identify_restored).2.2
      simpa [(twoEmpty_identify_restored).1] using raw
    exact ReachTagged.step (ReachTagged.step (ReachTagged.step (ReachTagged.refl _) s0) s1) s2
  · intro k h
    rcases start_prefix h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hL⟩ | hk
    · exact absurd (congrArg Prod.snd hp) clearable_ne_nothing
    · exact absurd (congrArg Prod.snd hp) clearable_ne_nothing
    · exact absurd hL clearable_ne_nothing
    · exact hk

end WitnessedDifference.H3SeedNinthTenth
