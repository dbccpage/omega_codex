import computation.ReachCertificate

/-!
# Checking against searching: counted costs for the reach checker

Milestone 9 of `dag/derivations/08_spine/milestones/top_ten_milestones.md` (P versus NP:
search against checking), sub-derivations 1 and 5: keep the cost of checking a certificate
and the cost of finding one separate, on a declared cost model. New statements; nothing is
copied from a legacy repository. Builds on the checker of `Computation.ReachCertificate`
(DER-702).

Cost model (declared, one of many). Every function below returns its answer together with a
count of unit operations: one unit per mark compared (`stripC`, `eqC`), one per list cell
walked (`getC`, `dropC`) and one per mark written into a new word (`applyMoveC`). The answer
part of each counted function is the uncounted function of DER-702 (`stripC_fst`, `getC_fst`,
`dropC_fst`, `applyMoveC_fst`, `runC_fst`, `checkC_fst`), so the count is attached to the
same computation, not to a new one.

Section 1, checking. With `R` rules whose sides have length at most `L`:
* one move costs at most `R + 1 + 2|w| + 2L` (`applyMoveC_cost_le`), and a successful move
  lengthens the word by at most `L` (`applyMove_length_le`);
* a run of `n` moves from `s` costs at most `n (R + 1 + 2(|s| + nL) + 2L)` (`runC_cost_le`);
* checking a certificate `c` from `s` to `t` costs at most
  `|c| (R + 1 + 2(|s| + |c| L) + 2L) + |t| + 1` (`checkC_cost_le`);
* with one number `N` bounding `R`, `L`, `|s|`, `|t|` and `|c|`, that is at most
  `5 (N + 1)^3` (`checkC_cost_cubic`).

Section 2, blind search. `movesUpTo R B` lists the `R (B + 1)` moves with rule index below
`R` and offset at most `B` (`length_movesUpTo`, `mem_movesUpTo`); `certs ms n` lists the
`|ms|^n` certificates of length `n` over `ms` (`length_certs`, `mem_certs`). `firstAccepted`
tries candidates in order and counts the tries: what it returns is accepted and listed
(`firstAccepted_sound`), it returns something when an accepted candidate is listed
(`firstAccepted_complete`), it tries at most all of them (`firstAccepted_tries_le`), and a
refusal tries every one (`firstAccepted_none_tries`). For `blindSearch` over certificates of
length `n` this gives soundness for reach (`blindSearch_sound`), completeness for any
accepted certificate with indices below `R` and offsets at most `B`
(`blindSearch_complete`), at most `(R (B + 1))^n` checks (`blindSearch_tries_le`), and
exactly `(R (B + 1))^n` checks on a refusal (`blindSearch_refusal_tries`).

Fixture (decided). The swap rule `1 2 -> 2 1` moves a `1` past three `2`s: the certificate
`(0,0), (0,1), (0,2)` checks at cost 29 (`swap3_check_cost`; the budget of
`checkC_cost_le` with `L = 2` is 83), and blind search over the
`4^3 = 64` certificates of length 3 with offsets at most 3 finds it on try 7
(`swap3_search`); the wrong target `[2, 1, 2, 2]` is refused after all 64 tries
(`swap3_refusal`). One `1` past five `2`s: the certificate of 5 moves checks at cost 62
(`swap5_check_cost`), and blind search over the `6^5 = 7776` certificates of length 5 with
offsets at most 5 finds it on try 311 (`swap5_search`), so discovery here costs 311 checks
against one.

What this does not say. The search counted here is one algorithm, blind enumeration in a fixed
order. Its count is an upper bound on discovery cost for this algorithm only. No lower bound
for any search algorithm is stated, and nothing here bears on P versus NP (OWE-51) or on the
hardness of search over a family of presentations (OWE-119). Reach under an arbitrary rule
list is not bounded by any certificate length given in advance; the search is complete only
for the declared length `n` and offset bound `B`.

Terms: Lean 4.33 core as host; marks are `Nat`; the cost model above (unit costs per compared
mark, walked cell and written mark) is chosen, and another model gives other constants; the
side bound `L` and offset bound `B` are supplied. Rust replay:
`code/rust/src/spine/check_search_cost.rs`.
-/

namespace OmegaCodex.Computation.CheckSearchCost

open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.ReachCertificate

/-! ## 1. Counted checking -/

/-- `stripPrefix` with one unit per mark compared. -/
def stripC : Word → Word → Option Word × Nat
  | [], w => (some w, 0)
  | _ :: _, [] => (none, 0)
  | a :: l, b :: w => if a = b then ((stripC l w).1, (stripC l w).2 + 1) else (none, 1)

theorem stripC_fst : ∀ (l w : Word), (stripC l w).1 = stripPrefix l w
  | [], w => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: w => by
    by_cases h : a = b
    · simp [stripC, stripPrefix, h, stripC_fst l w]
    · simp [stripC, stripPrefix, h]

theorem stripC_cost_le : ∀ (l w : Word), (stripC l w).2 ≤ l.length
  | [], w => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | a :: l, b :: w => by
    by_cases h : a = b
    · simp only [stripC, h, if_true, List.length_cons]
      exact Nat.succ_le_succ (stripC_cost_le l w)
    · simp only [stripC, h, if_false, List.length_cons]
      exact Nat.succ_le_succ (Nat.zero_le _)

/-- List lookup with one unit per cell walked. -/
def getC : Rules → Nat → Option (Word × Word) × Nat
  | [], _ => (none, 1)
  | x :: _, 0 => (some x, 1)
  | _ :: xs, i + 1 => ((getC xs i).1, (getC xs i).2 + 1)

theorem getC_fst : ∀ (RL : Rules) (i : Nat), (getC RL i).1 = RL[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp [getC, getC_fst xs i]

theorem getC_cost_le : ∀ (RL : Rules) (i : Nat), (getC RL i).2 ≤ RL.length + 1
  | [], _ => Nat.le_refl 1
  | _ :: _, 0 => by simp [getC]
  | _ :: xs, i + 1 => by
    simp only [getC, List.length_cons]
    exact Nat.succ_le_succ (getC_cost_le xs i)

/-- `List.drop` with one unit per cell walked. -/
def dropC : Nat → Word → Word × Nat
  | 0, w => (w, 0)
  | _ + 1, [] => ([], 0)
  | k + 1, _ :: w => ((dropC k w).1, (dropC k w).2 + 1)

theorem dropC_fst : ∀ (k : Nat) (w : Word), (dropC k w).1 = w.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: w => by simp [dropC, dropC_fst k w]

theorem dropC_cost_le : ∀ (k : Nat) (w : Word), (dropC k w).2 ≤ w.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | k + 1, _ :: w => by
    simp only [dropC, List.length_cons]
    exact Nat.succ_le_succ (dropC_cost_le k w)

/-- One move, counted: walk to the rule, walk to the offset, compare the left side, and write
the new word one mark at a time. -/
def applyMoveC (RL : Rules) (w : Word) (m : Move) : Option Word × Nat :=
  match (getC RL m.1).1 with
  | none => (none, (getC RL m.1).2)
  | some (l, r) =>
    match (stripC l (dropC m.2 w).1).1 with
    | none => (none, (getC RL m.1).2 + (dropC m.2 w).2 + (stripC l (dropC m.2 w).1).2)
    | some v =>
      (some (w.take m.2 ++ r ++ v),
        (getC RL m.1).2 + (dropC m.2 w).2 + (stripC l (dropC m.2 w).1).2
          + (w.take m.2 ++ r ++ v).length)

theorem applyMoveC_fst (RL : Rules) (w : Word) (m : Move) :
    (applyMoveC RL w m).1 = applyMove RL w m := by
  unfold applyMoveC applyMove
  rw [getC_fst]
  cases RL[m.1]? with
  | none => rfl
  | some lr =>
    obtain ⟨l, r⟩ := lr
    simp only []
    rw [stripC_fst, dropC_fst]
    cases stripPrefix l (w.drop m.2) with
    | none => rfl
    | some v => rfl

/-- The sides of every rule have length at most `L`. -/
def SidesLe (RL : Rules) (L : Nat) : Prop := ∀ p ∈ RL, p.1.length ≤ L ∧ p.2.length ≤ L

theorem out_length_le {w l r v : Word} {k : Nat} (hd : w.drop k = l ++ v) :
    (w.take k ++ r ++ v).length ≤ w.length + r.length := by
  have h1 : (w.drop k).length = l.length + v.length := by rw [hd, List.length_append]
  have h2 := List.length_take (i := k) (l := w)
  have h3 := List.length_drop (i := k) (l := w)
  simp only [List.length_append]
  omega

theorem applyMoveC_cost_le {RL : Rules} {L : Nat} (hL : SidesLe RL L) (w : Word) (m : Move) :
    (applyMoveC RL w m).2 ≤ RL.length + 1 + 2 * w.length + 2 * L := by
  have hg := getC_cost_le RL m.1
  have hdc := dropC_cost_le m.2 w
  unfold applyMoveC
  cases hr : (getC RL m.1).1 with
  | none => simp only []; omega
  | some lr =>
    obtain ⟨l, r⟩ := lr
    have hmem : (l, r) ∈ RL := by
      rw [getC_fst] at hr; exact List.mem_iff_getElem?.mpr ⟨m.1, hr⟩
    have hl : l.length ≤ L := (hL (l, r) hmem).1
    have hrr : r.length ≤ L := (hL (l, r) hmem).2
    have hs := stripC_cost_le l (dropC m.2 w).1
    simp only []
    cases hv : (stripC l (dropC m.2 w).1).1 with
    | none => simp only []; omega
    | some v =>
      simp only []
      have hd : w.drop m.2 = l ++ v := by
        rw [stripC_fst, dropC_fst] at hv
        exact (stripPrefix_eq_some_iff l _ v).mp hv
      have ho := out_length_le (r := r) hd
      omega

theorem applyMove_length_le {RL : Rules} {L : Nat} (hL : SidesLe RL L) {w w' : Word}
    {m : Move} (h : applyMove RL w m = some w') : w'.length ≤ w.length + L := by
  unfold applyMove at h
  cases hr : RL[m.1]? with
  | none => rw [hr] at h; cases h
  | some lr =>
    obtain ⟨l, r⟩ := lr
    rw [hr] at h
    dsimp only at h
    cases hs : stripPrefix l (w.drop m.2) with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      cases h
      have hd := (stripPrefix_eq_some_iff l _ v).mp hs
      have hrr : r.length ≤ L := (hL (l, r) (List.mem_iff_getElem?.mpr ⟨m.1, hr⟩)).2
      have ho := out_length_le (r := r) hd
      omega

/-- A run of moves, counted. -/
def runC (RL : Rules) : Word → List Move → Option Word × Nat
  | w, [] => (some w, 0)
  | w, m :: ms =>
    match (applyMoveC RL w m).1 with
    | none => (none, (applyMoveC RL w m).2)
    | some w' => ((runC RL w' ms).1, (applyMoveC RL w m).2 + (runC RL w' ms).2)

theorem runC_fst (RL : Rules) : ∀ (w : Word) (ms : List Move), (runC RL w ms).1 = run RL w ms
  | w, [] => rfl
  | w, m :: ms => by
    simp only [runC, run]
    rw [applyMoveC_fst]
    cases applyMove RL w m with
    | none => rfl
    | some w' => exact runC_fst RL w' ms

/-- The per-move budget at word length `a`. -/
def moveBudget (R L a : Nat) : Nat := R + 1 + 2 * a + 2 * L

theorem moveBudget_mono {R L a b : Nat} (h : a ≤ b) : moveBudget R L a ≤ moveBudget R L b := by
  unfold moveBudget; omega

theorem runC_cost_le {RL : Rules} {L : Nat} (hL : SidesLe RL L) :
    ∀ (w : Word) (ms : List Move),
      (runC RL w ms).2 ≤ ms.length * moveBudget RL.length L (w.length + ms.length * L)
  | w, [] => by simp [runC]
  | w, m :: ms => by
    have hA := applyMoveC_cost_le hL w m
    have hAm : (applyMoveC RL w m).2 ≤ moveBudget RL.length L (w.length + (ms.length + 1) * L) :=
      Nat.le_trans hA (by
        have : w.length ≤ w.length + (ms.length + 1) * L := Nat.le_add_right _ _
        unfold moveBudget; omega)
    simp only [runC, List.length_cons]
    cases hw : (applyMoveC RL w m).1 with
    | none =>
      simp only []
      exact Nat.le_trans hAm (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    | some w' =>
      simp only []
      have hlen : w'.length ≤ w.length + L := by
        rw [applyMoveC_fst] at hw; exact applyMove_length_le hL hw
      have ih := runC_cost_le hL w' ms
      have hb : moveBudget RL.length L (w'.length + ms.length * L)
          ≤ moveBudget RL.length L (w.length + (ms.length + 1) * L) := by
        apply moveBudget_mono
        rw [Nat.add_mul, Nat.one_mul]; omega
      have ih' := Nat.le_trans ih (Nat.mul_le_mul_left ms.length hb)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Word comparison with one unit per mark compared, plus one for the end. -/
def eqC : Word → Word → Bool × Nat
  | [], [] => (true, 1)
  | [], _ :: _ => (false, 1)
  | _ :: _, [] => (false, 1)
  | a :: x, b :: y => if a = b then ((eqC x y).1, (eqC x y).2 + 1) else (false, 1)

theorem eqC_fst_iff : ∀ (x y : Word), (eqC x y).1 = true ↔ x = y
  | [], [] => by simp [eqC]
  | [], _ :: _ => by simp [eqC]
  | _ :: _, [] => by simp [eqC]
  | a :: x, b :: y => by
    by_cases h : a = b
    · subst h; simp [eqC, eqC_fst_iff x y]
    · simp [eqC, h]

theorem eqC_cost_le : ∀ (x y : Word), (eqC x y).2 ≤ y.length + 1
  | [], [] => Nat.le_refl 1
  | [], _ :: _ => by simp [eqC]
  | _ :: _, [] => Nat.le_refl 1
  | a :: x, b :: y => by
    by_cases h : a = b
    · simp only [eqC, h, if_true, List.length_cons]
      exact Nat.succ_le_succ (eqC_cost_le x y)
    · simp [eqC, h]

/-- The checker, counted: run the moves, then compare with the target. -/
def checkC (RL : Rules) (s t : Word) (c : List Move) : Bool × Nat :=
  match (runC RL s c).1 with
  | none => (false, (runC RL s c).2)
  | some x => ((eqC x t).1, (runC RL s c).2 + (eqC x t).2)

theorem checkC_fst (RL : Rules) (s t : Word) (c : List Move) :
    (checkC RL s t c).1 = check RL s t c := by
  unfold checkC check
  rw [runC_fst]
  cases run RL s c with
  | none => rfl
  | some x =>
    simp only []
    cases h : (eqC x t).1 with
    | true => exact (beq_iff_eq.mpr ((eqC_fst_iff x t).mp h)).symm
    | false =>
      have hne : x ≠ t := fun he => by rw [(eqC_fst_iff x t).mpr he] at h; cases h
      cases hb : (x == t) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp hb) hne

/-- The checking budget. -/
def checkBudget (R L s t n : Nat) : Nat := n * moveBudget R L (s + n * L) + t + 1

theorem checkC_cost_le {RL : Rules} {L : Nat} (hL : SidesLe RL L) (s t : Word)
    (c : List Move) :
    (checkC RL s t c).2 ≤ checkBudget RL.length L s.length t.length c.length := by
  have hr := runC_cost_le hL s c
  unfold checkC checkBudget
  cases (runC RL s c).1 with
  | none => simp only []; omega
  | some x =>
    simp only []
    have he := eqC_cost_le x t
    omega

theorem checkBudget_cubic {R L s t n N : Nat} (hR : R ≤ N) (hL : L ≤ N) (hs : s ≤ N)
    (ht : t ≤ N) (hn : n ≤ N) : checkBudget R L s t n ≤ 5 * ((N + 1) * (N + 1) * (N + 1)) := by
  unfold checkBudget moveBudget
  have h1 : n * L ≤ N * N := Nat.mul_le_mul hn hL
  have h2 : n * (R + 1 + 2 * (s + n * L) + 2 * L) ≤ N * (N + 1 + 2 * (N + N * N) + 2 * N) :=
    Nat.mul_le_mul hn (by omega)
  have e : N * (N + 1 + 2 * (N + N * N) + 2 * N) = 2 * (N * (N * N)) + 5 * (N * N) + N := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm N 2]
    omega
  have e3 : (N + 1) * (N + 1) * (N + 1) = N * (N * N) + 3 * (N * N) + 3 * N + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  rw [e3]; rw [e] at h2
  omega

theorem checkC_cost_cubic {RL : Rules} {L N : Nat} (hL : SidesLe RL L) (s t : Word)
    (c : List Move) (hR : RL.length ≤ N) (hLN : L ≤ N) (hs : s.length ≤ N) (ht : t.length ≤ N)
    (hc : c.length ≤ N) : (checkC RL s t c).2 ≤ 5 * ((N + 1) * (N + 1) * (N + 1)) :=
  Nat.le_trans (checkC_cost_le hL s t c) (checkBudget_cubic hR hLN hs ht hc)

/-! ## 2. Blind search, counted in checks -/

/-- Every move with rule index below `R` and offset at most `B`. -/
def movesUpTo (R B : Nat) : List Move :=
  (List.range R).flatMap (fun i => (List.range (B + 1)).map (fun k => (i, k)))

theorem sum_map_const {α : Type} (k : Nat) :
    ∀ l : List α, (l.map (fun _ => k)).sum = l.length * k
  | [] => by simp
  | _ :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_const k l, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem length_movesUpTo (R B : Nat) : (movesUpTo R B).length = R * (B + 1) := by
  unfold movesUpTo
  simp only [List.length_flatMap, List.length_map, List.length_range]
  rw [sum_map_const, List.length_range]

theorem mem_movesUpTo {R B : Nat} {m : Move} : m ∈ movesUpTo R B ↔ m.1 < R ∧ m.2 ≤ B := by
  unfold movesUpTo
  obtain ⟨i, k⟩ := m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨ha, by omega⟩
  · rintro ⟨hi, hk⟩; exact ⟨i, hi, k, by omega, rfl, rfl⟩

/-- Every certificate of length `n` over the moves `ms`. -/
def certs (ms : List Move) : Nat → List (List Move)
  | 0 => [[]]
  | n + 1 => (certs ms n).flatMap (fun c => ms.map (fun m => c ++ [m]))

theorem length_certs (ms : List Move) : ∀ n, (certs ms n).length = ms.length ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [certs, List.length_flatMap, List.length_map]
    rw [sum_map_const, length_certs ms n, Nat.pow_succ]

theorem mem_certs (ms : List Move) :
    ∀ (n : Nat) (c : List Move), c ∈ certs ms n ↔ c.length = n ∧ ∀ m ∈ c, m ∈ ms
  | 0, c => by
    simp only [certs, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | n + 1, c => by
    simp only [certs, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨d, hd, m, hm, rfl⟩
      have ⟨hl, hall⟩ := (mem_certs ms n d).mp hd
      refine ⟨by simp [hl], ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hall x h
      · rw [List.mem_singleton.mp h]; exact hm
    · rintro ⟨hl, hall⟩
      obtain ⟨d, m, rfl⟩ : ∃ d m, c = d ++ [m] := by
        cases List.eq_nil_or_concat c with
        | inl h => rw [h] at hl; cases hl
        | inr h => obtain ⟨d, m, h⟩ := h; exact ⟨d, m, h.trans List.concat_eq_append⟩
      refine ⟨d, (mem_certs ms n d).mpr ⟨?_, ?_⟩, m, hall m (by simp), rfl⟩
      · simp at hl; exact hl
      · intro x hx; exact hall x (List.mem_append_left _ hx)

/-- Try candidates in order; return the first accepted one and the number of tries. -/
def firstAccepted (p : List Move → Bool) : List (List Move) → Option (List Move) × Nat
  | [] => (none, 0)
  | c :: cs => if p c then (some c, 1) else ((firstAccepted p cs).1, (firstAccepted p cs).2 + 1)

theorem firstAccepted_sound (p : List Move → Bool) :
    ∀ (cs : List (List Move)) (c : List Move),
      (firstAccepted p cs).1 = some c → p c = true ∧ c ∈ cs
  | [], c, h => by cases h
  | d :: cs, c, h => by
    by_cases hp : p d = true
    · simp only [firstAccepted, hp, if_true, Option.some.injEq] at h
      subst h; exact ⟨hp, List.mem_cons_self⟩
    · simp only [firstAccepted, hp, if_false, Bool.false_eq_true] at h
      have ⟨h1, h2⟩ := firstAccepted_sound p cs c h
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem firstAccepted_complete (p : List Move → Bool) :
    ∀ (cs : List (List Move)) (c : List Move),
      c ∈ cs → p c = true → ∃ d, (firstAccepted p cs).1 = some d
  | [], c, h, _ => by cases h
  | d :: cs, c, h, hc => by
    by_cases hp : p d = true
    · exact ⟨d, by simp [firstAccepted, hp]⟩
    · simp only [firstAccepted, hp, if_false, Bool.false_eq_true]
      rcases List.mem_cons.mp h with h | h
      · subst h; exact absurd hc hp
      · exact firstAccepted_complete p cs c h hc

theorem firstAccepted_tries_le (p : List Move → Bool) :
    ∀ cs : List (List Move), (firstAccepted p cs).2 ≤ cs.length
  | [] => Nat.le_refl 0
  | d :: cs => by
    by_cases hp : p d = true
    · simp [firstAccepted, hp]
    · simp only [firstAccepted, hp, if_false, Bool.false_eq_true, List.length_cons]
      exact Nat.succ_le_succ (firstAccepted_tries_le p cs)

theorem firstAccepted_none_tries (p : List Move → Bool) :
    ∀ cs : List (List Move), (firstAccepted p cs).1 = none → (firstAccepted p cs).2 = cs.length
  | [], _ => rfl
  | d :: cs, h => by
    by_cases hp : p d = true
    · simp [firstAccepted, hp] at h
    · simp only [firstAccepted, hp, if_false, Bool.false_eq_true, List.length_cons] at h ⊢
      rw [firstAccepted_none_tries p cs h]

/-- Blind search for a certificate of length `n` with offsets at most `B`. -/
def blindSearch (RL : Rules) (s t : Word) (B n : Nat) : Option (List Move) × Nat :=
  firstAccepted (check RL s t) (certs (movesUpTo RL.length B) n)

theorem blindSearch_sound {RL : Rules} {s t : Word} {B n : Nat} {c : List Move}
    (h : (blindSearch RL s t B n).1 = some c) : Reach (inRules RL) s t ∧ c.length = n :=
  have ⟨hc, hm⟩ := firstAccepted_sound _ _ c h
  ⟨check_sound hc, ((mem_certs _ n c).mp hm).1⟩

theorem blindSearch_complete {RL : Rules} {s t : Word} {B : Nat} {c : List Move}
    (hc : check RL s t c = true) (hm : ∀ m ∈ c, m.1 < RL.length ∧ m.2 ≤ B) :
    ∃ d, (blindSearch RL s t B c.length).1 = some d :=
  firstAccepted_complete _ _ c
    ((mem_certs _ _ c).mpr ⟨rfl, fun m h => mem_movesUpTo.mpr (hm m h)⟩) hc

theorem blindSearch_tries_le (RL : Rules) (s t : Word) (B n : Nat) :
    (blindSearch RL s t B n).2 ≤ (RL.length * (B + 1)) ^ n := by
  have := firstAccepted_tries_le (check RL s t) (certs (movesUpTo RL.length B) n)
  rw [length_certs, length_movesUpTo] at this
  exact this

theorem blindSearch_refusal_tries {RL : Rules} {s t : Word} {B n : Nat}
    (h : (blindSearch RL s t B n).1 = none) :
    (blindSearch RL s t B n).2 = (RL.length * (B + 1)) ^ n := by
  have := firstAccepted_none_tries (check RL s t) (certs (movesUpTo RL.length B) n) h
  unfold blindSearch
  rw [this, length_certs, length_movesUpTo]

/-! ### Fixture: one `1` past three `2`s -/

theorem swap3_check_cost :
    checkC swapRules [1, 2, 2, 2] [2, 2, 2, 1] [(0, 0), (0, 1), (0, 2)] = (true, 29) := by
  decide

theorem swap3_search :
    blindSearch swapRules [1, 2, 2, 2] [2, 2, 2, 1] 3 3 = (some [(0, 0), (0, 1), (0, 2)], 7) := by
  decide

theorem swap3_refusal :
    blindSearch swapRules [1, 2, 2, 2] [2, 1, 2, 2] 3 3 = (none, 64) := by
  decide

theorem swap3_budget : checkBudget 1 2 4 4 3 = 83 := by decide

theorem swap5_check_cost :
    checkC swapRules [1, 2, 2, 2, 2, 2] [2, 2, 2, 2, 2, 1]
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] = (true, 62) := by
  decide

theorem swap5_search :
    blindSearch swapRules [1, 2, 2, 2, 2, 2] [2, 2, 2, 2, 2, 1] 5 5
      = (some [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)], 311) := by
  decide +kernel

end OmegaCodex.Computation.CheckSearchCost
