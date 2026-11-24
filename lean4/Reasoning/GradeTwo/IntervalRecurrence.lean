import Reasoning.GradeTwo.EndpointCoverage

namespace Reasoning.GradeTwo.IntervalRecurrence

open IntervalBounds EndpointCoverage Lean.Grind Std
open WitnessedDifference.FiniteHermitianization WitnessedDifference.ConstructiveRationalHost

/-! Repeat-free minimax for an interval-report alphabet.
The state is a candidate list and the unused-channel list. Prices are nonnegative
rationals. A query removes its channel. An empty signature list is not a solution.
The ideal cost compares independent interval readings. A physical joint report is a
separate term. Solver caps are outside this bound.
-/

variable {X Ans Vis Chan : Type}
variable [DecidableEq X] [DecidableEq Ans] [DecidableEq Vis] [DecidableEq Chan]

def sameAnswer (answer : X → Ans) : List X → Bool
  | [] => true
  | x :: xs => xs.all fun y => answer y == answer x

def meet (C S : List X) : List X := C.filter fun x => S.elem x

def selectSome {α β : Type} (xs : List α) (f : α → Option β) : List β :=
  match xs with
  | [] => []
  | a :: as =>
    match f a with
    | none => selectSome as f
    | some b => b :: selectSome as f

def qmin (a b : Q) : Q := if a ≤ b then a else b
def qmax (a b : Q) : Q := if a ≤ b then b else a

theorem le_of_not_le {a b : Q} (h : ¬ a ≤ b) : b ≤ a :=
  match WitnessedDifference.ConstructiveRationalHost.le_total a b with
  | Or.inl hab => absurd hab h
  | Or.inr hba => hba

theorem le_of_not_lt {a b : Q} (h : ¬ a < b) : b ≤ a := by
  by_cases hba : b ≤ a
  · exact hba
  · exact absurd ((LawfulOrderLT.lt_iff a b).mpr ⟨le_of_not_le hba, hba⟩) h

theorem qmin_le_left (a b : Q) : qmin a b ≤ a := by
  unfold qmin
  split
  · exact Std.le_refl _
  · next h => exact le_of_not_le h

theorem qmin_le_right (a b : Q) : qmin a b ≤ b := by
  unfold qmin
  split
  · next h => exact h
  · exact Std.le_refl _

theorem le_qmin {c a b : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ qmin a b := by
  unfold qmin
  split
  · exact ha
  · exact hb

theorem qmin_mem (a b : Q) : qmin a b = a ∨ qmin a b = b := by
  unfold qmin
  split <;> simp

theorem le_qmax_left (a b : Q) : a ≤ qmax a b := by
  unfold qmax
  split
  · next h => exact h
  · exact Std.le_refl _

theorem le_qmax_right (a b : Q) : b ≤ qmax a b := by
  unfold qmax
  split
  · exact Std.le_refl _
  · next h => exact le_of_not_le h

theorem qmax_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : qmax a b ≤ c := by
  unfold qmax
  split
  · exact hb
  · exact ha

theorem qmax_mem (a b : Q) : qmax a b = a ∨ qmax a b = b := by
  unfold qmax
  split <;> simp

theorem qmax_comm (a b : Q) : qmax a b = qmax b a := by
  apply Std.le_antisymm
  · exact qmax_le (le_qmax_right b a) (le_qmax_left b a)
  · exact qmax_le (le_qmax_right a b) (le_qmax_left a b)

theorem qmax_right_of_le {b a : Q} (h : b ≤ a) : qmax b a = a := by
  unfold qmax
  simp [h]

theorem add_le_add_right {a b c : Q} (h : a ≤ b) : a + c ≤ b + c :=
  (OrderedAdd.add_le_left_iff c).mp h

theorem add_le_add_left {a b c : Q} (h : a ≤ b) : c + a ≤ c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]
  exact add_le_add_right h

theorem le_add_of_nonneg_left {p c : Q} (hp : 0 ≤ p) : c ≤ p + c := by
  have h := (OrderedAdd.add_le_left_iff c).mp hp
  simpa [Q.zero_add] using h

theorem add_nonneg {p w : Q} (hp : 0 ≤ p) (hw : 0 ≤ w) : 0 ≤ p + w := by
  have h0 : 0 ≤ p + 0 := by simpa [Q.add_zero] using hp
  exact Std.le_trans h0 (add_le_add_left hw)

/-- Maximum of a nonempty list. The empty list contributes the additive identity. -/
def worst : List Q → Q
  | [] => 0
  | [a] => a
  | a :: b :: rest => qmax a (worst (b :: rest))

theorem worst_nil : worst [] = 0 := rfl

theorem worst_singleton (a : Q) : worst [a] = a := rfl

theorem worst_mem : ∀ {xs : List Q}, xs ≠ [] → worst xs ∈ xs
  | [], h => (h rfl).elim
  | [_], _ => by simp [worst]
  | a :: b :: rest, _ => by
    have ih := worst_mem (xs := b :: rest) (by intro eq; cases eq)
    rw [show worst (a :: b :: rest) = qmax a (worst (b :: rest)) from rfl]
    rcases qmax_mem a (worst (b :: rest)) with hq | hq
    · rw [hq]; exact @List.mem_cons_self _ a (b :: rest)
    · rw [hq]; exact List.mem_cons_of_mem a ih

theorem le_worst_mem : ∀ {x : Q} {xs : List Q}, x ∈ xs → x ≤ worst xs
  | _, [], h => by cases h
  | _, [a], h => by
    have hx := List.mem_singleton.mp h
    subst hx
    simp [worst]
  | _, a :: b :: rest, h => by
    rw [worst]
    rcases List.mem_cons.mp h with heq | hmem
    · rw [heq]
      exact le_qmax_left _ _
    · exact Std.le_trans (le_worst_mem hmem) (le_qmax_right a _)

theorem worst_le {xs : List Q} {b : Q} (hne : xs ≠ []) (h : ∀ x ∈ xs, x ≤ b) :
    worst xs ≤ b :=
  h _ (worst_mem hne)

theorem worst_nonneg {xs : List Q} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ worst xs := by
  cases xs with
  | nil => exact Std.le_refl _
  | cons _ _ => exact h _ (worst_mem (by intro eq; cases eq))

theorem le_foldl_qmax_start (z : Q) : ∀ xs : List Q, z ≤ List.foldl qmax z xs
  | [] => Std.le_refl _
  | a :: as => by
    rw [List.foldl]
    exact Std.le_trans (le_qmax_left z a) (le_foldl_qmax_start (qmax z a) as)

theorem le_foldl_qmax_mem (z : Q) : ∀ xs : List Q, ∀ x, x ∈ xs → x ≤ List.foldl qmax z xs
  | [], _, h => by cases h
  | a :: as, x, h => by
    rw [List.foldl]
    rcases List.mem_cons.mp h with heq | hmem
    · rw [heq]
      exact Std.le_trans (le_qmax_right z a) (le_foldl_qmax_start _ as)
    · exact le_foldl_qmax_mem (qmax z a) as x hmem

theorem foldl_qmax_le (b z : Q) (hz : z ≤ b) :
    ∀ xs : List Q, (∀ x ∈ xs, x ≤ b) → List.foldl qmax z xs ≤ b
  | [], _ => by simpa [List.foldl] using hz
  | a :: as, h => by
    rw [List.foldl]
    exact foldl_qmax_le b (qmax z a) (qmax_le hz (h a (@List.mem_cons_self _ a as))) as
      (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem fold_zero_eq_worst {xs : List Q} (h : ∀ x ∈ xs, 0 ≤ x) :
    List.foldl qmax 0 xs = worst xs := by
  cases xs with
  | nil => simp [worst, List.foldl]
  | cons a as =>
    have hne : a :: as ≠ [] := by intro eq; cases eq
    apply Std.le_antisymm
    · exact foldl_qmax_le (worst (a :: as)) 0 (h _ (worst_mem hne)) (a :: as)
        (fun x hx => le_worst_mem hx)
    · exact le_foldl_qmax_mem 0 (a :: as) _ (worst_mem hne)

def allSomeCons (a : Q) : Option (List Q) → Option (List Q)
  | none => none
  | some ys => some (a :: ys)

def allSome : List (Option Q) → Option (List Q)
  | [] => some []
  | none :: _ => none
  | some a :: rest => allSomeCons a (allSome rest)

def worstOpt (xs : List (Option Q)) : Option Q :=
  (allSome xs).map worst

theorem allSome_map (xs : List Q) : allSome (xs.map some) = some xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map, allSome, ih, allSomeCons]

theorem worstOpt_map (xs : List Q) : worstOpt (xs.map some) = some (worst xs) := by
  simp [worstOpt, allSome_map]

def bestStep (a : Q) : Option Q → Q
  | none => a
  | some b => qmin a b

def best : List Q → Option Q
  | [] => none
  | a :: as => some (bestStep a (best as))

theorem best_nil : best [] = none := rfl

theorem best_some_mem {xs : List Q} {v : Q} (h : best xs = some v) :
    v ∈ xs ∧ ∀ x ∈ xs, v ≤ x := by
  induction xs generalizing v with
  | nil => simp [best] at h
  | cons a as ih =>
    rw [best] at h
    cases htail : best as with
    | none =>
      simp [htail, bestStep] at h
      have : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ =>
          rw [best] at htail
          cases htail
      subst this
      cases h
      refine ⟨@List.mem_cons_self _ a [], ?_⟩
      intro x hx
      have hx' := List.mem_singleton.mp hx
      subst hx'
      exact Std.le_refl _
    | some t =>
      simp [htail, bestStep] at h
      have ht := ih (v := t) htail
      cases h
      refine ⟨?_, ?_⟩
      · rcases qmin_mem a t with hq | hq
        · rw [hq]; exact @List.mem_cons_self _ a as
        · rw [hq]; exact List.mem_cons_of_mem a ht.1
      · intro x hx
        rcases List.mem_cons.mp hx with heq | hx
        · rw [heq]
          exact qmin_le_left a t
        · exact Std.le_trans (qmin_le_right a t) (ht.2 x hx)

theorem best_of_minimum {xs : List Q} {v : Q}
    (hm : v ∈ xs) (hall : ∀ x ∈ xs, v ≤ x) : best xs = some v := by
  induction xs generalizing v with
  | nil => cases hm
  | cons a as ih =>
    cases htail : best as with
    | none =>
      have : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ =>
          rw [best] at htail
          cases htail
      subst this
      rw [best, htail, bestStep]
      rcases List.mem_cons.mp hm with heq | hm
      · rw [heq]
      · cases hm
    | some t =>
      have ht := best_some_mem htail
      have hv : qmin a t = v := by
        apply Std.le_antisymm
        · rcases List.mem_cons.mp hm with heq | hm
          · rw [heq]
            exact qmin_le_left a t
          · exact Std.le_trans (qmin_le_right a t) (ht.2 v hm)
        · exact le_qmin (hall a (@List.mem_cons_self _ a as))
            (hall t (List.mem_cons_of_mem a ht.1))
      rw [best, htail, bestStep, hv]

theorem best_spec {xs : List Q} {v : Q} :
    best xs = some v ↔ v ∈ xs ∧ ∀ x ∈ xs, v ≤ x :=
  ⟨best_some_mem, fun h => best_of_minimum h.1 h.2⟩

theorem best_le_of_mem {xs : List Q} {v : Q} (hm : v ∈ xs) :
    ∃ m, best xs = some m ∧ m ≤ v := by
  have hex : ∃ m, best xs = some m := by
    cases xs with
    | nil => cases hm
    | cons a as =>
      rw [best]
      cases best as <;> exact ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ := hex
  exact ⟨m, hm', (best_some_mem hm').2 v hm⟩

theorem best_nonneg {xs : List Q} {v : Q} (hv : best xs = some v)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ v :=
  h v (best_some_mem hv).1

theorem length_erase_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), a ∈ l → (l.erase a).length + 1 = l.length
  | [], _, h => by cases h
  | b :: l, a, h => by
    by_cases hb : b = a
    · subst hb
      rw [List.erase_cons_head]
      rfl
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hb
        · exact h
      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hb), List.length_cons, List.length_cons,
        length_erase_mem l a ha]

theorem mem_erase_of_ne {α : Type} [DecidableEq α] :
    ∀ {l : List α} {a b : α}, a ≠ b → a ∈ l → a ∈ l.erase b
  | [], _, _, _, h => by cases h
  | c :: l, a, b, hne, h => by
    by_cases hc : c = b
    · subst hc
      rw [List.erase_cons_head]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hne
      · exact h
    · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hc)]
      rcases List.mem_cons.mp h with rfl | h
      · exact @List.mem_cons_self _ a _
      · exact List.mem_cons_of_mem c (mem_erase_of_ne hne h)

theorem not_mem_of_not_mem_erase {α : Type} [DecidableEq α] {l : List α} {a b : α}
    (hne : a ≠ b) (h : a ∉ l.erase b) : a ∉ l :=
  fun ha => h (mem_erase_of_ne hne ha)

def childOpts (alphabet : Chan → List (List X)) (recur : List X → List Chan → Option Q)
    (C : List X) (next : List Chan) (i : Chan) : List (Option Q) :=
  selectSome (alphabet i) fun sig =>
    let child := meet C sig
    if child.isEmpty then none else some (recur child next)

def queryCost (alphabet : Chan → List (List X)) (price : Chan → Q)
    (recur : List X → List Chan → Option Q)
    (C : List X) (next : List Chan) (i : Chan) : Option Q :=
  if (childOpts alphabet recur C next i).isEmpty = true then none
  else
    match worstOpt (childOpts alphabet recur C next i) with
    | none => none
    | some w => some (price i + w)

/-- Rust accumulator: start at 0 and refuse when a nonempty child is infeasible. -/
def rustAccumStep (a : Q) : Option Q → Option Q
  | none => none
  | some b => some (qmax b a)

def rustAccum : List (Option Q) → Option Q
  | [] => some 0
  | none :: _ => none
  | some a :: rest => rustAccumStep a (rustAccum rest)

def rustStep (pricei : Q) (opts : List (Option Q)) : Option Q :=
  match rustAccum opts with
  | none => none
  | some w => some (pricei + w)

def bestPresent (xs : List (Option Q)) : Option Q := best (selectSome xs fun o => o)

def valueFuel (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q) :
    Nat → List X → List Chan → Option Q
  | 0, C, _ => if sameAnswer answer C then some 0 else none
  | n + 1, C, U =>
    if sameAnswer answer C then some 0
    else bestPresent (U.map fun i =>
      queryCost alphabet price (valueFuel alphabet answer price n) C (U.erase i) i)

def value (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (C : List X) (U : List Chan) : Option Q :=
  valueFuel alphabet answer price U.length C U

theorem nil_of_length_zero {α : Type} {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => simp [List.length_cons] at h

theorem map_congr {α β : Type} {f g : α → β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [List.map, h a (@List.mem_cons_self _ a as),
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem selectSome_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : selectSome xs f = selectSome xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp [selectSome, h a (@List.mem_cons_self _ a as),
      ih fun x hx => h x (List.mem_cons_of_mem a hx)]

theorem selectSome_mem {α β : Type} {xs : List α} {f : α → Option β} {b : β} :
    b ∈ selectSome xs f ↔ ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp [selectSome]
  | cons a as ih =>
    cases hf : f a with
    | none =>
      rw [selectSome, hf]
      constructor
      · intro h
        obtain ⟨a', ha, hf'⟩ := ih.mp h
        exact ⟨a', List.mem_cons_of_mem a ha, hf'⟩
      · intro ⟨a', ha, hf'⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · cases hf'.symm.trans hf
        · exact ih.mpr ⟨a', ha, hf'⟩
    | some b' =>
      rw [selectSome, hf]
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨a, @List.mem_cons_self _ a as, hf⟩
        · obtain ⟨a', ha, hf'⟩ := ih.mp h
          exact ⟨a', List.mem_cons_of_mem a ha, hf'⟩
      · intro ⟨a', ha, hf'⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · have he : some b' = some b := hf.symm.trans hf'
          injection he with hbb
          subst hbb
          exact @List.mem_cons_self _ b' (selectSome as f)
        · exact List.mem_cons_of_mem b' (ih.mpr ⟨a', ha, hf'⟩)

theorem valueFuel_resolved (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    {n : Nat} {C : List X} {U : List Chan}
    (hs : sameAnswer answer C = true) (hn : U.length ≤ n) :
    valueFuel alphabet answer price n C U = some 0 := by
  induction n generalizing U with
  | zero =>
    have hU : U = [] := nil_of_length_zero (Nat.le_zero.mp hn)
    subst hU
    simp [valueFuel, hs]
  | succ n _ =>
    simp [valueFuel, hs]

theorem value_resolved (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    {C : List X} {U : List Chan} (hs : sameAnswer answer C = true) :
    value alphabet answer price C U = some 0 :=
  valueFuel_resolved alphabet answer price hs (Nat.le_refl _)

/-- A decision tree. Repeat-free use is a separate predicate on the unused list. -/
inductive Plan where
  | leaf : Plan
  | query : Chan → List (List X × Plan) → Plan

theorem mem_meet {C S : List X} {x : X} : x ∈ meet C S ↔ x ∈ C ∧ x ∈ S := by
  simp [meet, List.mem_filter]

theorem meet_eq_of_subset {C S : List X} (h : ∀ x ∈ C, x ∈ S) : meet C S = C := by
  induction C with
  | nil => rfl
  | cons a as ih =>
    have ha : List.elem a S = true := List.elem_iff.mpr (h a (@List.mem_cons_self _ a as))
    unfold meet
    rw [List.filter_cons_of_pos (p := fun x => List.elem x S) (a := a) (l := as) ha]
    exact congrArg (a :: ·) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem meet_nonempty_of_mem {C S : List X} {x : X} (hC : x ∈ C) (hS : x ∈ S) :
    (meet C S).isEmpty = false := by
  have hx : x ∈ meet C S := mem_meet.mpr ⟨hC, hS⟩
  exact (List.isEmpty_eq_false_iff_exists_mem).mpr ⟨x, hx⟩

omit [DecidableEq X] in
theorem sameAnswer_spec (answer : X → Ans) (C : List X) :
    sameAnswer answer C = true ↔ ∀ a ∈ C, ∀ b ∈ C, answer a = answer b := by
  induction C with
  | nil => simp [sameAnswer]
  | cons x xs ih =>
    rw [sameAnswer, List.all_eq_true]
    constructor
    · intro h a ha b hb
      have hy : ∀ y ∈ xs, answer y = answer x := by
        intro y hy
        exact LawfulBEq.eq_of_beq (h y hy)
      rcases List.mem_cons.mp ha with heqa | ha
      · rcases List.mem_cons.mp hb with heqb | hb
        · rw [heqa, heqb]
        · rw [heqa]
          exact (hy b hb).symm
      · rcases List.mem_cons.mp hb with heqb | hb
        · rw [heqb]
          exact hy a ha
        · exact (hy a ha).trans (hy b hb).symm
    · intro h y hy
      exact beq_iff_eq.mpr (h y (List.mem_cons_of_mem x hy) x (@List.mem_cons_self _ x xs))

omit [DecidableEq Chan] in
theorem childOpts_mem (alphabet : Chan → List (List X)) (recur : List X → List Chan → Option Q)
    {C : List X} {next : List Chan} {i : Chan} {o : Option Q} :
    o ∈ childOpts alphabet recur C next i ↔
      ∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false ∧ o = recur (meet C sig) next := by
  unfold childOpts
  rw [selectSome_mem]
  constructor
  · intro ⟨sig, hsig, hf⟩
    cases he : (meet C sig).isEmpty with
    | true => simp [he] at hf
    | false =>
      simp [he] at hf
      exact ⟨sig, hsig, he, by cases hf; rfl⟩
  · intro ⟨sig, hsig, he, ho⟩
    refine ⟨sig, hsig, ?_⟩
    simp [he, ho]

omit [DecidableEq Chan] in
theorem queryCost_congr (alphabet : Chan → List (List X)) (price : Chan → Q)
    (recur1 recur2 : List X → List Chan → Option Q)
    (C : List X) (next : List Chan) (i : Chan)
    (h : ∀ sig, sig ∈ alphabet i → recur1 (meet C sig) next = recur2 (meet C sig) next) :
    queryCost alphabet price recur1 C next i = queryCost alphabet price recur2 C next i := by
  have hopts : childOpts alphabet recur1 C next i = childOpts alphabet recur2 C next i := by
    unfold childOpts
    apply selectSome_congr
    intro sig hsig
    cases he : (meet C sig).isEmpty with
    | true => simp [he]
    | false => simp [he, h sig hsig]
  simp [queryCost, hopts]

theorem value_unfold_unresolved (alphabet : Chan → List (List X)) (answer : X → Ans)
    (price : Chan → Q) {C : List X} {U : List Chan}
    (hs : sameAnswer answer C = false) :
    value alphabet answer price C U =
      bestPresent (U.map fun i =>
        queryCost alphabet price (value alphabet answer price) C (U.erase i) i) := by
  cases hlen : U.length with
  | zero =>
    have hU := nil_of_length_zero hlen
    subst hU
    simp [value, valueFuel, hs, bestPresent, selectSome, best, List.map]
  | succ k =>
    rw [value, hlen]
    simp [valueFuel, hs]
    apply congrArg bestPresent
    apply map_congr
    intro i hi
    apply queryCost_congr
    intro sig _
    have hE := length_erase_mem U i hi
    have hk : (U.erase i).length = k := by omega
    rw [value, hk]

theorem valueFuel_eq_of_le (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (n : Nat) (C : List X) (U : List Chan) (hn : U.length ≤ n) :
    valueFuel alphabet answer price n C U = value alphabet answer price C U := by
  induction n generalizing C U with
  | zero =>
    have hU := nil_of_length_zero (Nat.le_zero.mp hn)
    subst hU
    rfl
  | succ n ih =>
    cases hs : sameAnswer answer C with
    | true =>
      rw [valueFuel_resolved alphabet answer price hs hn, value_resolved alphabet answer price hs]
    | false =>
      rw [value_unfold_unresolved alphabet answer price hs]
      have hExp : valueFuel alphabet answer price (n + 1) C U =
          bestPresent (U.map fun i =>
            queryCost alphabet price (valueFuel alphabet answer price n) C (U.erase i) i) := by
        simp [valueFuel, hs]
      rw [hExp]
      apply congrArg bestPresent
      apply map_congr
      intro i hi
      apply queryCost_congr
      intro sig _
      apply ih
      have hE := length_erase_mem U i hi
      omega

theorem selectSome_of_map_some (xs : List Q) :
    selectSome (xs.map some) (fun o => o) = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.map, selectSome, ih]

theorem worstOpt_of_all_some {xs : List (Option Q)} {ys : List Q}
    (h : xs = ys.map some) : worstOpt xs = some (worst ys) := by
  rw [h]; exact worstOpt_map ys

theorem bestPresent_le_of_option {xs : List (Option Q)} {v : Q} (hm : some v ∈ xs) :
    ∃ m, bestPresent xs = some m ∧ m ≤ v := by
  have hsel : v ∈ selectSome xs (fun o => o) :=
    selectSome_mem.mpr ⟨some v, hm, rfl⟩
  simpa [bestPresent] using best_le_of_mem hsel

theorem allSome_mem {xs : List (Option Q)} {ys : List Q} (h : allSome xs = some ys) :
    ∀ c, c ∈ ys ↔ some c ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp [allSome] at h
    subst h
    intro c
    simp
  | cons o os ih =>
    cases o with
    | none => simp [allSome] at h
    | some a =>
      rw [allSome] at h
      cases htail : allSome os with
      | none => simp [htail, allSomeCons] at h
      | some zs =>
        simp [htail, allSomeCons] at h
        subst h
        intro c
        constructor
        · intro hc
          rcases List.mem_cons.mp hc with heq | hc
          · rw [heq]
            exact @List.mem_cons_self _ (some a) os
          · exact List.mem_cons_of_mem (some a) ((ih htail c).mp hc)
        · intro hc
          rcases List.mem_cons.mp hc with heq | hc
          · injection heq with hca
            rw [hca]
            exact @List.mem_cons_self _ a zs
          · exact List.mem_cons_of_mem a ((ih htail c).mpr hc)

theorem allSome_of_none : ∀ {xs : List (Option Q)}, none ∈ xs → allSome xs = none
  | [], h => by cases h
  | o :: os, h => by
    rcases List.mem_cons.mp h with heq | hmem
    · subst heq
      rfl
    · cases o with
      | none => rfl
      | some _ =>
        rw [allSome, allSome_of_none hmem, allSomeCons]

theorem allSome_of_no_none : ∀ xs : List (Option Q), none ∉ xs → ∃ ys, allSome xs = some ys
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => (h (@List.mem_cons_self _ none _)).elim
  | some a :: os, h => by
    obtain ⟨ys, hys⟩ := allSome_of_no_none os (fun hm => h (List.mem_cons_of_mem (some a) hm))
    exact ⟨a :: ys, by rw [allSome, hys, allSomeCons]⟩

theorem allSome_eq_nil {xs : List (Option Q)} {ys : List Q}
    (h : allSome xs = some ys) : ys = [] ↔ xs = [] := by
  cases xs with
  | nil =>
    simp [allSome] at h
    subst h
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons o os =>
    cases o with
    | none =>
      simp [allSome] at h
    | some a =>
      rw [allSome] at h
      cases hrest : allSome os with
      | none =>
        simp [hrest, allSomeCons] at h
      | some zs =>
        simp [hrest, allSomeCons] at h
        subst h
        refine ⟨?_, ?_⟩
        · intro heq
          cases heq
        · intro heq
          cases heq

omit [DecidableEq Chan] in
theorem child_values_of_query (alphabet : Chan → List (List X))
    (recur : List X → List Chan → Option Q) (price : Chan → Q)
    {C : List X} {next : List Chan} {i : Chan} {total : Q}
    (hq : queryCost alphabet price recur C next i = some total) :
    ∃ w, total = price i + w ∧
      (∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
        ∃ c, recur (meet C sig) next = some c ∧ c ≤ w) ∧
      (∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false ∧
        recur (meet C sig) next = some w) := by
  cases hempty : (childOpts alphabet recur C next i).isEmpty with
  | true => simp [queryCost, hempty] at hq
  | false =>
    simp [queryCost, hempty, worstOpt] at hq
    let opts := childOpts alphabet recur C next i
    have hopts : opts = childOpts alphabet recur C next i := rfl
    rw [← hopts] at hq
    cases hall : allSome opts with
    | none => simp [hall] at hq
    | some ys =>
      simp [hall] at hq
      refine ⟨worst ys, hq.symm, ?_, ?_⟩
      · intro sig hsig hsigne
        have ho : recur (meet C sig) next ∈ opts := by
          rw [hopts]
          exact (childOpts_mem alphabet recur).mpr ⟨sig, hsig, hsigne, rfl⟩
        cases hrec : recur (meet C sig) next with
        | none =>
          have : allSome opts = none := allSome_of_none (by simpa [hrec] using ho)
          simp [this] at hall
        | some c =>
          have hcmem : some c ∈ opts := by simpa [hrec] using ho
          have hin : c ∈ ys := (allSome_mem hall c).mpr hcmem
          exact ⟨c, rfl, le_worst_mem hin⟩
      · have hysne : ys ≠ [] := by
          intro heq
          have hemptyOpts : opts = [] := (allSome_eq_nil hall).mp heq
          have htrue : (childOpts alphabet recur C next i).isEmpty = true := by
            rw [← hopts, hemptyOpts]
            rfl
          rw [htrue] at hempty
          cases hempty
        have hwmem : worst ys ∈ ys := worst_mem hysne
        have hsome : some (worst ys) ∈ opts := (allSome_mem hall _).mp hwmem
        rw [hopts] at hsome
        obtain ⟨sig, hsig, hsigne, hrec⟩ := (childOpts_mem alphabet recur).mp hsome
        exact ⟨sig, hsig, hsigne, hrec.symm⟩

def gapMidpoints : List Q → List Q
  | [] => []
  | [_] => []
  | a :: b :: rest => midpoint a b :: gapMidpoints (b :: rest)

theorem gapMidpoints_length : ∀ xs : List Q, (gapMidpoints xs).length = xs.length - 1
  | [] => rfl
  | _ :: [] => rfl
  | _ :: b :: rest => by
    rw [gapMidpoints, List.length_cons, gapMidpoints_length (b :: rest),
      List.length_cons, List.length_cons, List.length_cons]
    omega

theorem representatives_length (endpoints : List Q) :
    (endpoints ++ gapMidpoints endpoints).length =
      endpoints.length + (endpoints.length - 1) := by
  rw [List.length_append, gapMidpoints_length]

theorem finite_interval_alphabet {states : Nat} {endpoints : List Q}
    (hn : 0 < states) (he : endpoints.length ≤ 2 * states) :
    (endpoints ++ gapMidpoints endpoints).length ≤ 4 * states - 1 := by
  rw [representatives_length]
  exact nonempty_signature_alphabet_bound states endpoints.length hn he

def endpointBag (lo hi : X → Q) : List X → List Q
  | [] => []
  | s :: ss => lo s :: hi s :: endpointBag lo hi ss

omit [DecidableEq X] in
theorem endpoint_card (lo hi : X → Q) :
    ∀ states : List X, (endpointBag lo hi states).length = 2 * states.length
  | [] => rfl
  | _ :: ss => by
    rw [endpointBag, List.length_cons, List.length_cons, endpoint_card lo hi ss, List.length_cons]
    omega

theorem open_gap_membership_constant (a b x y lo hi : Q) (ax : a < x) (xb : x < b)
    (ay : a < y) (yb : y < b) (lower : lo ≤ a ∨ b ≤ lo) (upper : hi ≤ a ∨ b ≤ hi) :
    inReport lo hi x ↔ inReport lo hi y :=
  matched_gap_membership a b x y lo hi ax xb ay yb lower upper

theorem sampled_nonempty_signature {State : Type} (lo hi : State → Q)
    (endpoints : List Q) (sorted : endpoints.Pairwise (· < ·))
    (listed : ∀ s, lo s ∈ endpoints ∧ hi s ∈ endpoints) (x : Q)
    (nonempty : ∃ s, inReport (lo s) (hi s) x) :
    ∃ value, (value ∈ endpoints ∨ ∃ a b, Adjacent endpoints a b ∧ value = midpoint a b) ∧
      ∀ s, inReport (lo s) (hi s) x ↔ inReport (lo s) (hi s) value :=
  nonempty_signature_representative lo hi endpoints sorted listed x nonempty

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

theorem dedup_length_le {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedup xs).length ≤ xs.length
  | [] => Nat.le_refl _
  | a :: as => by
    by_cases h : a ∈ as
    · rw [dedup, if_pos h]
      exact Std.le_trans (dedup_length_le as) (Nat.le_succ _)
    · rw [dedup, if_neg h, List.length_cons, List.length_cons]
      have hle := dedup_length_le as
      omega

def nonemptySupports (supports : List (List X)) : List (List X) :=
  supports.filter fun s => !s.isEmpty

omit [DecidableEq X] in
theorem nonemptySupports_length_le (supports : List (List X)) :
    (nonemptySupports supports).length ≤ supports.length := by
  simpa [nonemptySupports] using List.length_filter_le (fun s => !s.isEmpty) supports

theorem finite_signature_count {states : Nat} {endpoints : List Q}
    {supports : List (List X)} (hn : 0 < states) (he : endpoints.length ≤ 2 * states)
    (hs : supports.length ≤ (endpoints ++ gapMidpoints endpoints).length) :
    (dedup (nonemptySupports supports)).length ≤ 4 * states - 1 :=
  Std.le_trans (dedup_length_le (nonemptySupports supports))
    (Std.le_trans (nonemptySupports_length_le supports)
      (Std.le_trans hs (finite_interval_alphabet hn he)))

def supportAt (states : List X) (lo hi : X → Q) (value : Q) : List X :=
  states.filter fun s => decide (lo s ≤ value) && decide (value ≤ hi s)

omit [DecidableEq X] in
theorem mem_supportAt {states : List X} {lo hi : X → Q} {value : Q} {s : X} :
    s ∈ supportAt states lo hi value ↔ s ∈ states ∧ lo s ≤ value ∧ value ≤ hi s := by
  simp [supportAt, List.mem_filter, Bool.and_eq_true]

theorem interval_alphabet_covers (lo hi : X → Q) (endpoints : List Q)
    (sorted : endpoints.Pairwise (· < ·))
    (listed : ∀ s, lo s ∈ endpoints ∧ hi s ∈ endpoints)
    (states : List X) (C : List X) (x : X)
    (hx : x ∈ C) (hC : x ∈ states) (hord : lo x ≤ hi x) :
    ∃ value, (value ∈ endpoints ∨ ∃ a b, Adjacent endpoints a b ∧ value = midpoint a b) ∧
      (meet C (supportAt states lo hi value)).isEmpty = false := by
  have hin : inReport (lo x) (hi x) (lo x) := ⟨Std.le_refl _, hord⟩
  obtain ⟨value, hloc, hsame⟩ :=
    nonempty_signature_representative lo hi endpoints sorted listed (lo x) ⟨x, hin⟩
  have hin' : inReport (lo x) (hi x) value := (hsame x).mp hin
  have hxsup : x ∈ supportAt states lo hi value :=
    mem_supportAt.mpr ⟨hC, hin'.1, hin'.2⟩
  exact ⟨value, hloc, meet_nonempty_of_mem hx hxsup⟩

def overlapPoint (lo _hi lo' _hi' : Q) : Q :=
  if lo ≤ lo' then lo' else lo

theorem overlap_in_both (lo hi lo' hi' : Q) (h : lo ≤ hi) (h' : lo' ≤ hi')
    (hover : ¬ (hi < lo' ∨ hi' < lo)) :
    inReport lo hi (overlapPoint lo hi lo' hi') ∧
      inReport lo' hi' (overlapPoint lo hi lo' hi') := by
  have hlo' : lo' ≤ hi := le_of_not_lt fun hlt => hover (Or.inl hlt)
  have hlo : lo ≤ hi' := le_of_not_lt fun hlt => hover (Or.inr hlt)
  unfold overlapPoint inReport
  split
  · next hle => exact ⟨⟨hle, hlo'⟩, ⟨Std.le_refl _, h'⟩⟩
  · next hle =>
    exact ⟨⟨Std.le_refl _, h⟩, ⟨le_of_not_le hle, hlo⟩⟩

theorem pair_separator_or_reading (lo hi lo' hi' : Chan → Q) (mask : List Chan)
    (hord : ∀ i ∈ mask, lo i ≤ hi i ∧ lo' i ≤ hi' i) :
    (∃ i ∈ mask, hi i < lo' i ∨ hi' i < lo i) ∨
      (∃ f : Chan → Q, ∀ i ∈ mask,
        inReport (lo i) (hi i) (f i) ∧ inReport (lo' i) (hi' i) (f i)) := by
  induction mask with
  | nil => exact Or.inr ⟨fun _ => 0, fun i hi => by cases hi⟩
  | cons i is ih =>
    by_cases hsep : hi i < lo' i ∨ hi' i < lo i
    · exact Or.inl ⟨i, @List.mem_cons_self _ i is, hsep⟩
    · rcases ih fun j hj => hord j (List.mem_cons_of_mem i hj) with
        ⟨j, hj, hjs⟩ | ⟨f, hf⟩
      · exact Or.inl ⟨j, List.mem_cons_of_mem i hj, hjs⟩
      · refine Or.inr ⟨fun k =>
          if k = i then overlapPoint (lo i) (hi i) (lo' i) (hi' i) else f k, ?_⟩
        intro k hk
        by_cases hk' : k = i
        · subst hk'
          simp
          exact overlap_in_both (lo k) (hi k) (lo' k) (hi' k)
            (hord k (@List.mem_cons_self _ k is)).1
            (hord k (@List.mem_cons_self _ k is)).2 hsep
        · simp [hk']
          rcases List.mem_cons.mp hk with heq | hkmem
          · exact absurd heq hk'
          · exact hf k hkmem

theorem fixed_mask_iff_no_product_reading (lo hi lo' hi' : Chan → Q) (mask : List Chan)
    (hord : ∀ i ∈ mask, lo i ≤ hi i ∧ lo' i ≤ hi' i) :
    (∃ i ∈ mask, hi i < lo' i ∨ hi' i < lo i) ↔
      ¬ ∃ f : Chan → Q, ∀ i ∈ mask,
        inReport (lo i) (hi i) (f i) ∧ inReport (lo' i) (hi' i) (f i) := by
  constructor
  · intro ⟨i, himem, hsep⟩ ⟨f, hf⟩
    exact (fixed_pair_separation (lo i) (hi i) (lo' i) (hi' i)
      (hord i himem).1 (hord i himem).2).mpr hsep ⟨f i, hf i himem⟩
  · intro hno
    rcases pair_separator_or_reading lo hi lo' hi' mask hord with hsep | ⟨f, hf⟩
    · exact hsep
    · exact False.elim (hno ⟨f, hf⟩)

inductive Subseq {α : Type} : List α → List α → Prop where
  | nil : Subseq [] []
  | skip {a : α} {ys xs : List α} : Subseq ys xs → Subseq ys (a :: xs)
  | keep {a : α} {ys xs : List α} : Subseq ys xs → Subseq (a :: ys) (a :: xs)

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as =>
    let rest := sublists as
    rest.map (fun t => a :: t) ++ rest

theorem mem_sublists {α : Type} : ∀ (xs ys : List α), ys ∈ sublists xs ↔ Subseq ys xs
  | [], ys => by
    constructor
    · intro h
      simp [sublists] at h
      subst h
      exact Subseq.nil
    · intro h
      cases h
      simp [sublists]
  | x :: xs, ys => by
    constructor
    · intro h
      rw [sublists] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨zs, hzs, heq⟩ := List.mem_map.mp h
        subst heq
        exact Subseq.keep ((mem_sublists xs zs).mp hzs)
      · exact Subseq.skip ((mem_sublists xs ys).mp h)
    · intro h
      rw [sublists]
      cases h with
      | skip h =>
        exact List.mem_append.mpr (Or.inr ((mem_sublists xs _).mpr h))
      | keep h =>
        exact List.mem_append.mpr
          (Or.inl (List.mem_map.mpr ⟨_, (mem_sublists xs _).mpr h, rfl⟩))

def priceSum (price : Chan → Q) : List Chan → Q
  | [] => 0
  | i :: is => price i + priceSum price is

def separatingPrices (price : Chan → Q) (channels : List Chan)
    (keep : List Chan → Bool) : List Q :=
  selectSome (sublists channels) fun mask =>
    if keep mask = true then some (priceSum price mask) else none

def fixedOpt (price : Chan → Q) (channels : List Chan) (keep : List Chan → Bool) : Option Q :=
  best (separatingPrices price channels keep)

omit [DecidableEq Chan] in
theorem fixed_price_minimum (price : Chan → Q) (channels : List Chan)
    (keep : List Chan → Bool) {v : Q} :
    fixedOpt price channels keep = some v ↔
      (∃ mask, mask ∈ sublists channels ∧ keep mask = true ∧ priceSum price mask = v) ∧
        (∀ mask, mask ∈ sublists channels → keep mask = true → v ≤ priceSum price mask) := by
  unfold fixedOpt separatingPrices
  rw [best_spec]
  constructor
  · intro ⟨hm, hall⟩
    obtain ⟨mask, hmask, hf⟩ := selectSome_mem.mp hm
    cases hkeep : keep mask with
    | false => simp [hkeep] at hf
    | true =>
      simp [hkeep] at hf
      refine ⟨⟨mask, hmask, hkeep, hf⟩, ?_⟩
      intro mask' hmask' hkeep'
      exact hall _ (selectSome_mem.mpr ⟨mask', hmask', by simp [hkeep']⟩)
  · intro ⟨⟨mask, hmask, hkeep, hv⟩, hall⟩
    refine ⟨?_, ?_⟩
    · have hmem : priceSum price mask ∈
          selectSome (sublists channels) fun mask =>
            if keep mask = true then some (priceSum price mask) else none :=
        selectSome_mem.mpr ⟨mask, hmask, by simp [hkeep]⟩
      simpa [hv] using hmem
    · intro c hc
      obtain ⟨mask', hmask', hf⟩ := selectSome_mem.mp hc
      cases hkeep' : keep mask' with
      | false => simp [hkeep'] at hf
      | true =>
        simp [hkeep'] at hf
        rw [← hf]
        exact hall mask' hmask' hkeep'

theorem rustAccum_of_none : ∀ {xs : List (Option Q)}, none ∈ xs → rustAccum xs = none
  | [], h => by cases h
  | o :: os, h => by
    rcases List.mem_cons.mp h with heq | hmem
    · subst heq
      rfl
    · cases o with
      | none => rfl
      | some _ => rw [rustAccum, rustAccum_of_none hmem, rustAccumStep]

theorem rustAccum_of_some : ∀ {xs : List (Option Q)} {ys : List Q},
    allSome xs = some ys → (∀ c ∈ ys, 0 ≤ c) → rustAccum xs = some (worst ys)
  | [], _, h, _ => by
    simp [allSome] at h
    subst h
    rfl
  | none :: _, _, h, _ => by simp [allSome] at h
  | some a :: os, _, h, hnn => by
    rw [allSome] at h
    cases htail : allSome os with
    | none => simp [htail, allSomeCons] at h
    | some zs =>
      simp [htail, allSomeCons] at h
      subst h
      rw [rustAccum, rustAccum_of_some htail (fun c hc => hnn c (List.mem_cons_of_mem a hc)),
        rustAccumStep]
      cases zs with
      | nil =>
        have ha : 0 ≤ a := hnn a (@List.mem_cons_self _ a [])
        rw [worst_nil, worst_singleton, qmax_right_of_le ha]
      | cons _ _ =>
        rw [worst, qmax_comm]

omit [DecidableEq Chan] in
theorem queryCost_le_of_children (alphabet : Chan → List (List X)) (price : Chan → Q)
    (recur : List X → List Chan → Option Q)
    {C : List X} {next : List Chan} {i : Chan} {paid : Q}
    (hnonempty : ∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false)
    (hchild : ∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
      ∃ c, recur (meet C sig) next = some c ∧ c ≤ paid) :
    ∃ total, queryCost alphabet price recur C next i = some total ∧ total ≤ price i + paid := by
  have hno : none ∉ childOpts alphabet recur C next i := by
    intro hn
    obtain ⟨sig, hsig, hne, ho⟩ := (childOpts_mem alphabet recur).mp hn
    obtain ⟨c, hc, _⟩ := hchild sig hsig hne
    rw [← ho] at hc
    cases hc
  obtain ⟨ys, hall⟩ := allSome_of_no_none (childOpts alphabet recur C next i) hno
  have hysne : ys ≠ [] := by
    intro heq
    have hempty := (allSome_eq_nil hall).mp heq
    obtain ⟨sig, hsig, hsigne⟩ := hnonempty
    obtain ⟨c, hc, _⟩ := hchild sig hsig hsigne
    have ho : some c ∈ childOpts alphabet recur C next i :=
      (childOpts_mem alphabet recur).mpr ⟨sig, hsig, hsigne, hc.symm⟩
    rw [hempty] at ho
    cases ho
  have hle : ∀ c ∈ ys, c ≤ paid := by
    intro c hc
    have hsome : some c ∈ childOpts alphabet recur C next i := (allSome_mem hall c).mp hc
    obtain ⟨sig, hsig, hne, hrec⟩ := (childOpts_mem alphabet recur).mp hsome
    obtain ⟨c', hc', hle'⟩ := hchild sig hsig hne
    have heqc : some c = some c' := hrec.trans hc'
    injection heqc with heq
    subst heq
    exact hle'
  have hflag : (childOpts alphabet recur C next i).isEmpty = false := by
    cases hopts : childOpts alphabet recur C next i with
    | nil =>
      have hall' : allSome [] = some ys := by simpa [hopts] using hall
      simp [allSome] at hall'
      subst hall'
      exact (hysne rfl).elim
    | cons _ _ => rfl
  have hcost : queryCost alphabet price recur C next i = some (price i + worst ys) := by
    simp [queryCost, hflag, worstOpt, hall]
  exact ⟨price i + worst ys, hcost, add_le_add_left (worst_le hysne hle)⟩

def fiberOf (visible : X → Vis) (label : Vis) (states : List X) : List X :=
  states.filter fun x => visible x == label

def fiberValues (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (visible : X → Vis) (labels : List Vis) (states : List X) (U : List Chan) : List (Option Q) :=
  labels.map fun label => value alphabet answer price (fiberOf visible label states) U

def adaptiveCost (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (visible : X → Vis) (labels : List Vis) (states : List X) (U : List Chan) : Option Q :=
  worstOpt (fiberValues alphabet answer price visible labels states U)

theorem adaptive_cost_is_worst_fiber (alphabet : Chan → List (List X)) (answer : X → Ans)
    (price : Chan → Q) (visible : X → Vis) (labels : List Vis) (states : List X)
    (U : List Chan) (costs : List Q)
    (h : fiberValues alphabet answer price visible labels states U = costs.map some) :
    adaptiveCost alphabet answer price visible labels states U = some (worst costs) := by
  simpa [adaptiveCost, h] using worstOpt_map costs

theorem fiber_value_mem (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (visible : X → Vis) (labels : List Vis) (states : List X) (U : List Chan) (costs : List Q)
    (h : fiberValues alphabet answer price visible labels states U = costs.map some)
    {label : Vis} (hl : label ∈ labels) :
    ∃ v, value alphabet answer price (fiberOf visible label states) U = some v ∧ v ∈ costs := by
  have hmem : value alphabet answer price (fiberOf visible label states) U ∈ costs.map some := by
    rw [← h]
    exact List.mem_map.mpr ⟨label, hl, rfl⟩
  obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
  exact ⟨v, heq.symm, hv⟩

theorem none_of_allSome_none : ∀ xs : List (Option Q), allSome xs = none → none ∈ xs
  | [], h => by simp [allSome] at h
  | none :: _, _ => @List.mem_cons_self _ none _
  | some a :: os, h => by
    rw [allSome] at h
    cases htail : allSome os with
    | none => exact List.mem_cons_of_mem (some a) (none_of_allSome_none os htail)
    | some _ => simp [htail, allSomeCons] at h

theorem valueFuel_nonneg (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (hp : ∀ i, 0 ≤ price i) :
    ∀ n C U v, U.length ≤ n → valueFuel alphabet answer price n C U = some v → 0 ≤ v
  | 0, C, U, v, hn, hv => by
    have hU := nil_of_length_zero (Nat.eq_zero_of_le_zero hn)
    subst hU
    cases hs : sameAnswer answer C with
    | true =>
      simp [valueFuel, hs] at hv
      subst hv
      exact Std.le_refl _
    | false => simp [valueFuel, hs] at hv
  | n + 1, C, U, v, hn, hv => by
    cases hs : sameAnswer answer C with
    | true =>
      simp [valueFuel, hs] at hv
      subst hv
      exact Std.le_refl _
    | false =>
      simp [valueFuel, hs, bestPresent] at hv
      have hnn : ∀ c ∈ selectSome (U.map fun i =>
          queryCost alphabet price (valueFuel alphabet answer price n) C (U.erase i) i)
          (fun o => o), 0 ≤ c := by
        intro c hc
        obtain ⟨o, ho, hf⟩ := selectSome_mem.mp hc
        obtain ⟨i, hi, ho'⟩ := List.mem_map.mp ho
        have hq : queryCost alphabet price (valueFuel alphabet answer price n) C (U.erase i) i =
            some c := ho'.trans hf
        obtain ⟨w, hw, _, hatt⟩ := child_values_of_query alphabet
          (valueFuel alphabet answer price n) price hq
        obtain ⟨sig, _, hne, hrec⟩ := hatt
        have hlen : (U.erase i).length ≤ n := by
          have hE := length_erase_mem U i hi
          omega
        have hw0 := valueFuel_nonneg alphabet answer price hp n (meet C sig) (U.erase i) w hlen hrec
        rw [hw]
        exact add_nonneg (hp i) hw0
      exact best_nonneg hv hnn

theorem value_nonneg (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (hp : ∀ i, 0 ≤ price i) {C : List X} {U : List Chan} {v : Q}
    (hv : value alphabet answer price C U = some v) : 0 ≤ v :=
  valueFuel_nonneg alphabet answer price hp U.length C U v (Nat.le_refl _) (by rw [value] at hv; exact hv)

omit [DecidableEq Chan] in
theorem covered_step_matches_rust_branch (alphabet : Chan → List (List X)) (price : Chan → Q)
    (recur : List X → List Chan → Option Q)
    {C : List X} {next : List Chan} {i : Chan}
    (hnonempty : ∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false)
    (hnn : ∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
      ∀ c, recur (meet C sig) next = some c → 0 ≤ c) :
    queryCost alphabet price recur C next i =
      rustStep (price i) (childOpts alphabet recur C next i) := by
  cases hall : allSome (childOpts alphabet recur C next i) with
  | none =>
    have hn := none_of_allSome_none _ hall
    have hflag : (childOpts alphabet recur C next i).isEmpty = false := by
      cases hopts : childOpts alphabet recur C next i with
      | nil => simp [hopts] at hn
      | cons _ _ => rfl
    simp [queryCost, rustStep, hflag, worstOpt, hall, rustAccum_of_none hn]
  | some ys =>
    have hflag : (childOpts alphabet recur C next i).isEmpty = false := by
      cases hopts : childOpts alphabet recur C next i with
      | nil =>
        have hall' : allSome [] = some ys := by simpa [hopts] using hall
        simp [allSome] at hall'
        subst hall'
        obtain ⟨sig, hsig, hne⟩ := hnonempty
        cases hrec : recur (meet C sig) next with
        | none =>
          have ho : none ∈ childOpts alphabet recur C next i :=
            (childOpts_mem alphabet recur).mpr ⟨sig, hsig, hne, hrec.symm⟩
          rw [hopts] at ho
          cases ho
        | some c =>
          have ho : some c ∈ childOpts alphabet recur C next i :=
            (childOpts_mem alphabet recur).mpr ⟨sig, hsig, hne, hrec.symm⟩
          rw [hopts] at ho
          cases ho
      | cons _ _ => rfl
    have hysnn : ∀ c ∈ ys, 0 ≤ c := by
      intro c hc
      have hsome : some c ∈ childOpts alphabet recur C next i := (allSome_mem hall c).mp hc
      obtain ⟨sig, hsig, hne, hrec⟩ := (childOpts_mem alphabet recur).mp hsome
      exact hnn sig hsig hne c hrec.symm
    have hrust := rustAccum_of_some hall hysnn
    have hysne : ys ≠ [] := by
      intro heq
      have hempty := (allSome_eq_nil hall).mp heq
      rw [hempty] at hflag
      cases hflag
    simp [queryCost, rustStep, hflag, worstOpt, hall, hrust]

theorem value_matches_rust_step (alphabet : Chan → List (List X)) (answer : X → Ans)
    (price : Chan → Q) (hp : ∀ i, 0 ≤ price i) {C : List X} {U : List Chan}
    (hs : sameAnswer answer C = false)
    (hcover : ∀ i, i ∈ U → ∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false) :
    value alphabet answer price C U =
      bestPresent (U.map fun i =>
        rustStep (price i)
          (childOpts alphabet (value alphabet answer price) C (U.erase i) i)) := by
  rw [value_unfold_unresolved alphabet answer price hs]
  apply congrArg bestPresent
  apply map_congr
  intro i hi
  apply covered_step_matches_rust_branch
  · exact hcover i hi
  · intro sig _ _ c hc
    exact value_nonneg alphabet answer price hp hc

mutual
def planDepth : @Plan X Chan → Nat
  | .leaf => 0
  | .query _ branches => 1 + depthAcc 0 branches

def depthAcc (z : Nat) : List (List X × @Plan X Chan) → Nat
  | [] => z
  | bp :: rest => depthAcc (Nat.max z (planDepth bp.2)) rest
end

mutual
def planCost (price : Chan → Q) : @Plan X Chan → Q
  | .leaf => 0
  | .query i branches => price i + branchWorst price branches

def branchWorst (price : Chan → Q) : List (List X × @Plan X Chan) → Q
  | [] => 0
  | [bp] => planCost price bp.2
  | bp :: bq :: more => qmax (planCost price bp.2) (branchWorst price (bq :: more))
end

omit [DecidableEq X] [DecidableEq Chan] in
theorem branchWorst_eq (price : Chan → Q) :
    ∀ xs : List (List X × @Plan X Chan),
      branchWorst price xs = worst (xs.map fun bp => planCost price bp.2)
  | [] => rfl
  | [_] => rfl
  | bp :: bq :: more => by
    have htail := branchWorst_eq price (bq :: more)
    calc
      branchWorst price (bp :: bq :: more)
          = qmax (planCost price bp.2) (branchWorst price (bq :: more)) := rfl
      _ = qmax (planCost price bp.2)
            (worst ((bq :: more).map fun t => planCost price t.2)) := by rw [htail]
      _ = worst ((bp :: bq :: more).map fun t => planCost price t.2) := rfl

mutual
def feasible (alphabet : Chan → List (List X)) (answer : X → Ans)
    (C : List X) (U : List Chan) : @Plan X Chan → Prop
  | .leaf => sameAnswer answer C = true
  | .query i branches =>
      i ∈ U ∧ branches ≠ [] ∧
      (∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
        ∃ p, (sig, p) ∈ branches) ∧
      branchListOk alphabet answer i C U branches

def branchListOk (alphabet : Chan → List (List X)) (answer : X → Ans)
    (i : Chan) (C : List X) (U : List Chan) : List (List X × @Plan X Chan) → Prop
  | [] => True
  | bp :: rest =>
      bp.1 ∈ alphabet i ∧ (meet C bp.1).isEmpty = false ∧
      feasible alphabet answer (meet C bp.1) (U.erase i) bp.2 ∧
      branchListOk alphabet answer i C U rest
end

theorem branchListOk_mem (alphabet : Chan → List (List X)) (answer : X → Ans)
    (i : Chan) (C : List X) (U : List Chan) :
    ∀ xs, branchListOk alphabet answer i C U xs →
      ∀ bp, bp ∈ xs →
        bp.1 ∈ alphabet i ∧ (meet C bp.1).isEmpty = false ∧
          feasible alphabet answer (meet C bp.1) (U.erase i) bp.2
  | [], _, _, h => by cases h
  | _ :: _, hok, bp, hmem => by
    rw [branchListOk] at hok
    rcases List.mem_cons.mp hmem with heq | hrest
    · subst heq
      exact ⟨hok.1, hok.2.1, hok.2.2.1⟩
    · exact branchListOk_mem alphabet answer i C U _ hok.2.2.2 bp hrest

theorem branchListOk_of_all (alphabet : Chan → List (List X)) (answer : X → Ans)
    (i : Chan) (C : List X) (U : List Chan) :
    ∀ xs, (∀ bp, bp ∈ xs →
        bp.1 ∈ alphabet i ∧ (meet C bp.1).isEmpty = false ∧
          feasible alphabet answer (meet C bp.1) (U.erase i) bp.2) →
      branchListOk alphabet answer i C U xs
  | [], _ => trivial
  | b :: rest, hall => by
    rw [branchListOk]
    refine ⟨(hall b (@List.mem_cons_self _ b rest)).1,
      (hall b (@List.mem_cons_self _ b rest)).2.1,
      (hall b (@List.mem_cons_self _ b rest)).2.2, ?_⟩
    exact branchListOk_of_all alphabet answer i C U rest
      fun bp hmem => hall bp (List.mem_cons_of_mem b hmem)

omit [DecidableEq X] [DecidableEq Chan] in
theorem depthAcc_ge (z : Nat) : ∀ xs : List (List X × @Plan X Chan), z ≤ depthAcc z xs
  | [] => Nat.le_refl _
  | _ :: rest => by
    rw [depthAcc]
    exact Std.le_trans (Nat.le_max_left _ _) (depthAcc_ge _ rest)

omit [DecidableEq X] [DecidableEq Chan] in
theorem depthAcc_ge_mem (z : Nat) :
    ∀ xs (bp : List X × @Plan X Chan), bp ∈ xs → planDepth bp.2 ≤ depthAcc z xs
  | [], _, h => by cases h
  | b :: rest, bp, h => by
    rw [depthAcc]
    rcases List.mem_cons.mp h with heq | hmem
    · subst heq
      exact Std.le_trans (Nat.le_max_right _ _) (depthAcc_ge _ rest)
    · exact depthAcc_ge_mem _ rest bp hmem

omit [DecidableEq X] [DecidableEq Chan] in
theorem planDepth_branch {i : Chan} {branches : List (List X × @Plan X Chan)}
    {bp : List X × @Plan X Chan}
    (h : bp ∈ branches) : planDepth bp.2 < planDepth (Plan.query i branches) := by
  have hle := depthAcc_ge_mem 0 branches bp h
  rw [planDepth]
  omega

omit [DecidableEq X] [DecidableEq Chan] in
theorem planDepth_zero {plan : @Plan X Chan} (h : planDepth plan = 0) : plan = .leaf := by
  cases plan with
  | leaf => rfl
  | query _ branches =>
    rw [planDepth] at h
    rw [Nat.one_add] at h
    exact absurd h (Nat.succ_ne_zero (depthAcc 0 branches))

theorem worst_eq_of_bounds {xs : List Q} {w : Q} (hne : xs ≠ []) (hw : w ∈ xs)
    (hall : ∀ x ∈ xs, x ≤ w) : worst xs = w :=
  Std.le_antisymm (worst_le hne hall) (le_worst_mem hw)

theorem feasible_value_le (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (hp : ∀ i, 0 ≤ price i) :
    ∀ n (plan : @Plan X Chan) C U, planDepth plan ≤ n → feasible alphabet answer C U plan →
      ∃ v, value alphabet answer price C U = some v ∧ v ≤ planCost price plan
  | 0, plan, C, _, hn, hf => by
    have hleaf := planDepth_zero (Nat.eq_zero_of_le_zero hn)
    subst hleaf
    exact ⟨0, value_resolved alphabet answer price hf, by rw [planCost]; exact Std.le_refl _⟩
  | n + 1, plan, C, U, hn, hf => by
    cases plan with
    | leaf =>
      exact ⟨0, value_resolved alphabet answer price hf, by rw [planCost]; exact Std.le_refl _⟩
    | query i branches =>
      rcases hf with ⟨hi, hbr, hcover, hok⟩
      cases hs : sameAnswer answer C with
      | true =>
        have hcosts : ∀ bp ∈ branches, 0 ≤ planCost price bp.2 := by
          intro bp hbp
          have hle : planDepth bp.2 ≤ n := by
            have hlt := planDepth_branch (i := i) hbp
            omega
          have hfchild := (branchListOk_mem alphabet answer i C U branches hok bp hbp).2.2
          obtain ⟨v, hv, hle2⟩ := feasible_value_le alphabet answer price hp n bp.2
            (meet C bp.1) (U.erase i) hle hfchild
          exact Std.le_trans (value_nonneg alphabet answer price hp hv) hle2
        have hne : branches.map (fun bp => planCost price bp.2) ≠ [] := by
          intro hempty
          cases branches with
          | nil => exact hbr rfl
          | cons _ _ => simp [List.map] at hempty
        have hworst : 0 ≤ worst (branches.map fun bp => planCost price bp.2) :=
          worst_nonneg fun c hc => by
            obtain ⟨bp, hbp, heq⟩ := List.mem_map.mp hc
            rw [← heq]
            exact hcosts bp hbp
        rw [planCost, branchWorst_eq]
        exact ⟨0, value_resolved alphabet answer price hs,
          Std.le_trans (Std.le_refl _) (add_nonneg (hp i) hworst)⟩
      | false =>
        let paid := worst (branches.map fun bp => planCost price bp.2)
        have hbound : ∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
            ∃ c, value alphabet answer price (meet C sig) (U.erase i) = some c ∧ c ≤ paid := by
          intro sig hsig hne
          obtain ⟨p, hpmem⟩ := hcover sig hsig hne
          have hfchild := (branchListOk_mem alphabet answer i C U branches hok (sig, p) hpmem).2.2
          have hle : planDepth p ≤ n := by
            have hlt : planDepth p < planDepth (Plan.query i branches) :=
              planDepth_branch (i := i) (bp := (sig, p)) hpmem
            omega
          obtain ⟨c, hc, hcle⟩ :=
            feasible_value_le alphabet answer price hp n p (meet C sig) (U.erase i) hle hfchild
          have hmem : planCost price p ∈ branches.map fun bp => planCost price bp.2 :=
            List.mem_map.mpr ⟨(sig, p), hpmem, rfl⟩
          exact ⟨c, hc, Std.le_trans hcle (le_worst_mem hmem)⟩
        have hnonempty : ∃ sig, sig ∈ alphabet i ∧ (meet C sig).isEmpty = false := by
          cases hnil : branches with
          | nil => exact absurd hnil hbr
          | cons bp _ =>
            have hbp : bp ∈ branches := by rw [hnil]; exact @List.mem_cons_self _ bp _
            exact ⟨bp.1, (branchListOk_mem alphabet answer i C U branches hok bp hbp).1,
              (branchListOk_mem alphabet answer i C U branches hok bp hbp).2.1⟩
        obtain ⟨total, hq, hle⟩ :=
          queryCost_le_of_children alphabet price (value alphabet answer price)
            hnonempty hbound
        have hmem : some total ∈ U.map fun j =>
            queryCost alphabet price (value alphabet answer price) C (U.erase j) j :=
          List.mem_map.mpr ⟨i, hi, hq⟩
        obtain ⟨m, hm, hmle⟩ := bestPresent_le_of_option hmem
        have hv : value alphabet answer price C U = some m := by
          rw [value_unfold_unresolved alphabet answer price hs]
          exact hm
        rw [planCost, branchWorst_eq]
        exact ⟨m, hv, Std.le_trans hmle hle⟩

theorem assemble_branches (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q)
    (next : List Chan) (C : List X) (paid : Q)
    (ih : ∀ C' v, value alphabet answer price C' next = some v →
      ∃ plan, feasible alphabet answer C' next plan ∧ planCost price plan = v)
    (sigs : List (List X))
    (hvals : ∀ sig, sig ∈ sigs → (meet C sig).isEmpty = false →
      ∃ c, value alphabet answer price (meet C sig) next = some c ∧ c ≤ paid) :
    ∃ branches : List (List X × @Plan X Chan),
      (∀ sig, sig ∈ sigs → (meet C sig).isEmpty = false →
        ∃ p c, (sig, p) ∈ branches ∧ value alphabet answer price (meet C sig) next = some c ∧
          planCost price p = c ∧ c ≤ paid) ∧
      (∀ bp, bp ∈ branches → bp.1 ∈ sigs ∧ (meet C bp.1).isEmpty = false ∧
        feasible alphabet answer (meet C bp.1) next bp.2 ∧ planCost price bp.2 ≤ paid) := by
  induction sigs with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · intro sig hs
      cases hs
    · intro bp hb
      cases hb
  | cons sig rest ihrest =>
    obtain ⟨restB, hcover, hok⟩ := ihrest fun s hs hne =>
      hvals s (List.mem_cons_of_mem sig hs) hne
    cases hempty : (meet C sig).isEmpty with
    | true =>
      refine ⟨restB, ?_, ?_⟩
      · intro s hs hne
        rcases List.mem_cons.mp hs with heq | hs
        · subst heq
          rw [hempty] at hne
          cases hne
        · exact hcover s hs hne
      · intro bp hb
        have h := hok bp hb
        exact ⟨List.mem_cons_of_mem sig h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    | false =>
      obtain ⟨c, hc, hcle⟩ := hvals sig (@List.mem_cons_self _ sig rest) hempty
      obtain ⟨p, hf, hcost⟩ := ih (meet C sig) c hc
      refine ⟨(sig, p) :: restB, ?_, ?_⟩
      · intro s hs hne
        rcases List.mem_cons.mp hs with heq | hs
        · subst heq
          exact ⟨p, c, @List.mem_cons_self _ (s, p) restB, hc, hcost, hcle⟩
        · obtain ⟨p', c', hp', hv', hcost', hle'⟩ := hcover s hs hne
          exact ⟨p', c', List.mem_cons_of_mem (sig, p) hp', hv', hcost', hle'⟩
      · intro bp hb
        rcases List.mem_cons.mp hb with heq | hb
        · subst heq
          exact ⟨@List.mem_cons_self _ sig rest, hempty, hf, by rw [hcost]; exact hcle⟩
        · have h := hok bp hb
          exact ⟨List.mem_cons_of_mem sig h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem value_has_plan (alphabet : Chan → List (List X)) (answer : X → Ans) (price : Chan → Q) :
    ∀ n C U v, U.length ≤ n → value alphabet answer price C U = some v →
      ∃ plan, feasible alphabet answer C U plan ∧ planCost price plan = v
  | 0, C, U, v, hn, hv => by
    have hU := nil_of_length_zero (Nat.eq_zero_of_le_zero hn)
    subst hU
    cases hs : sameAnswer answer C with
    | true =>
      simp [value, valueFuel, hs] at hv
      subst hv
      exact ⟨.leaf, hs, rfl⟩
    | false => simp [value, valueFuel, hs] at hv
  | n + 1, C, U, v, hn, hv => by
    cases hs : sameAnswer answer C with
    | true =>
      have hv0 := value_resolved alphabet answer price (U := U) hs
      have heq : some v = some 0 := by rw [← hv, hv0]
      injection heq with hvz
      subst hvz
      exact ⟨.leaf, hs, rfl⟩
    | false =>
      rw [value_unfold_unresolved alphabet answer price hs] at hv
      have hbest := best_some_mem (by simpa [bestPresent] using hv)
      obtain ⟨o, ho, hf⟩ := selectSome_mem.mp hbest.1
      have hq0 : o = some v := hf
      obtain ⟨i, hi, hq⟩ := List.mem_map.mp ho
      have hquery : queryCost alphabet price (value alphabet answer price) C (U.erase i) i =
          some v := hq.trans hq0
      obtain ⟨w, hw, hchild, hatt⟩ :=
        child_values_of_query alphabet (value alphabet answer price) price hquery
      obtain ⟨sig0, hsig0, hne0, hrec0⟩ := hatt
      have hvals : ∀ sig, sig ∈ alphabet i → (meet C sig).isEmpty = false →
          ∃ c, value alphabet answer price (meet C sig) (U.erase i) = some c ∧ c ≤ w := by
        intro sig hsig hne
        exact hchild sig hsig hne
      have ihNext : ∀ C' v', value alphabet answer price C' (U.erase i) = some v' →
          ∃ plan, feasible alphabet answer C' (U.erase i) plan ∧ planCost price plan = v' := by
        intro C' v' hv'
        have hlen : (U.erase i).length ≤ n := by
          have hE := length_erase_mem U i hi
          omega
        exact value_has_plan alphabet answer price n C' (U.erase i) v' hlen hv'
      obtain ⟨branches, hcover, hok⟩ :=
        assemble_branches alphabet answer price (U.erase i) C w ihNext (alphabet i) hvals
      obtain ⟨p0, c0, hp0, hc0, hcost0, _⟩ := hcover sig0 hsig0 hne0
      have hc0w : c0 = w := by
        have heqc : some c0 = some w := by rw [← hc0, hrec0]
        injection heqc
      have hbr : branches ≠ [] := by
        intro hempty
        have hp0' := hp0
        rw [hempty] at hp0'
        cases hp0'
      have hle : ∀ c ∈ branches.map fun bp => planCost price bp.2, c ≤ w := by
        intro c hc
        obtain ⟨bp, hbp, heq⟩ := List.mem_map.mp hc
        rw [← heq]
        exact (hok bp hbp).2.2.2
      have hwmem : w ∈ branches.map fun bp => planCost price bp.2 := by
        rw [← hc0w, ← hcost0]
        exact List.mem_map.mpr ⟨(sig0, p0), hp0, rfl⟩
      have hworst : worst (branches.map fun bp => planCost price bp.2) = w :=
        worst_eq_of_bounds (by
          intro hempty
          have : w ∈ ([] : List Q) := by simp [hempty] at hwmem
          cases this) hwmem hle
      have hfeas : feasible alphabet answer C U (Plan.query i branches) := by
        refine ⟨hi, hbr, ?_, ?_⟩
        · intro sig hsig hne
          obtain ⟨p, _, hp, _, _, _⟩ := hcover sig hsig hne
          exact ⟨p, hp⟩
        · apply branchListOk_of_all
          intro bp hbp
          have h := hok bp hbp
          exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hplan : planCost price (Plan.query i branches) = v := by
        rw [planCost, branchWorst_eq, hworst]
        exact hw.symm
      exact ⟨Plan.query i branches, hfeas, hplan⟩

theorem repeat_free_minimax (alphabet : Chan → List (List X)) (answer : X → Ans)
    (price : Chan → Q) (hp : ∀ i, 0 ≤ price i) {C : List X} {U : List Chan} {v : Q} :
    value alphabet answer price C U = some v ↔
      ∃ plan : @Plan X Chan, feasible alphabet answer C U plan ∧ planCost price plan = v ∧
        ∀ plan' : @Plan X Chan, feasible alphabet answer C U plan' → v ≤ planCost price plan' := by
  constructor
  · intro hv
    obtain ⟨plan, hf, hcost⟩ := value_has_plan alphabet answer price U.length C U v (Nat.le_refl _) hv
    refine ⟨plan, hf, hcost, ?_⟩
    intro plan' hf'
    obtain ⟨v', hv', hle⟩ :=
      feasible_value_le alphabet answer price hp (planDepth plan') plan' C U (Nat.le_refl _) hf'
    have heq : some v = some v' := by rw [← hv, hv']
    injection heq with h
    subst h
    exact hle
  · intro ⟨plan, hf, hcost, hall⟩
    obtain ⟨v', hv', hle⟩ :=
      feasible_value_le alphabet answer price hp (planDepth plan) plan C U (Nat.le_refl _) hf
    obtain ⟨plan', hf', hcost'⟩ :=
      value_has_plan alphabet answer price U.length C U v' (Nat.le_refl _) hv'
    have hle' : v ≤ v' := by
      have h := hall plan' hf'
      rw [hcost'] at h
      exact h
    have heq : v' = v := Std.le_antisymm (hcost ▸ hle) hle'
    rw [heq] at hv'
    exact hv'

theorem repeat_does_not_lower_cost (alphabet : Chan → List (List X)) (answer : X → Ans)
    (price : Chan → Q) (hp : ∀ i, 0 ≤ price i) {i : Chan}
    {branches : List (List X × @Plan X Chan)} {C : List X} {U : List Chan}
    (hseen : ∃ sig p, (sig, p) ∈ branches ∧ meet C sig = C ∧ feasible alphabet answer C U p)
    (hall : ∀ bp, bp ∈ branches → feasible alphabet answer C U bp.2) :
    ∃ v, value alphabet answer price C U = some v ∧
      v ≤ planCost price (Plan.query i branches) := by
  have hne : branches ≠ [] := by
    intro hempty
    obtain ⟨_, _, hp, _, _⟩ := hseen
    rw [hempty] at hp
    cases hp
  obtain ⟨v, hv, hleAll⟩ : ∃ v, value alphabet answer price C U = some v ∧
      ∀ bp, bp ∈ branches → v ≤ planCost price bp.2 := by
    obtain ⟨sig, p, hpmem, _, hf⟩ := hseen
    obtain ⟨v, hv, hle⟩ := feasible_value_le alphabet answer price hp (planDepth p) p C U
      (Nat.le_refl _) hf
    refine ⟨v, hv, ?_⟩
    intro bp hbp
    obtain ⟨v', hv', hle'⟩ := feasible_value_le alphabet answer price hp (planDepth bp.2) bp.2 C U
      (Nat.le_refl _) (hall bp hbp)
    have heq : some v = some v' := by rw [← hv, hv']
    injection heq with h
    subst h
    exact hle'
  have hge : ∀ c ∈ branches.map fun bp => planCost price bp.2, v ≤ c := by
    intro c hc
    obtain ⟨bp, hbp, heq⟩ := List.mem_map.mp hc
    rw [← heq]
    exact hleAll bp hbp
  have hcostsNe : branches.map (fun bp => planCost price bp.2) ≠ [] := by
    intro hempty
    cases branches with
    | nil => exact hne rfl
    | cons _ _ => simp [List.map] at hempty
  have hworst : v ≤ worst (branches.map fun bp => planCost price bp.2) :=
    hge _ (worst_mem hcostsNe)
  rw [planCost, branchWorst_eq]
  exact ⟨v, hv, Std.le_trans hworst (le_add_of_nonneg_left (hp i))⟩

def anySep (lo hi lo' hi' : Chan → Q) : List Chan → Bool
  | [] => false
  | i :: is => decide (hi i < lo' i) || decide (hi' i < lo i) || anySep lo hi lo' hi' is

omit [DecidableEq Chan] in
theorem anySep_spec (lo hi lo' hi' : Chan → Q) :
    ∀ mask, anySep lo hi lo' hi' mask = true ↔ ∃ i ∈ mask, hi i < lo' i ∨ hi' i < lo i
  | [] => by simp [anySep]
  | i :: is => by
    rw [anySep, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      anySep_spec lo hi lo' hi' is]
    constructor
    · intro h
      rcases h with (h | h) | h
      · exact ⟨i, @List.mem_cons_self _ i is, Or.inl h⟩
      · exact ⟨i, @List.mem_cons_self _ i is, Or.inr h⟩
      · obtain ⟨j, hj, hsep⟩ := h
        exact ⟨j, List.mem_cons_of_mem i hj, hsep⟩
    · intro ⟨j, hj, hsep⟩
      rcases List.mem_cons.mp hj with heq | hj
      · subst heq
        rcases hsep with hsep | hsep
        · exact Or.inl (Or.inl hsep)
        · exact Or.inl (Or.inr hsep)
      · exact Or.inr ⟨j, hj, hsep⟩

theorem subseq_mem {α : Type} : ∀ {ys xs : List α} {y : α}, Subseq ys xs → y ∈ ys → y ∈ xs
  | _, _, _, Subseq.nil, h => by cases h
  | _, _, _, Subseq.skip hsub, h => List.mem_cons_of_mem _ (subseq_mem hsub h)
  | _, _, y, Subseq.keep hsub, h => by
    rcases List.mem_cons.mp h with heq | h
    · subst heq
      exact @List.mem_cons_self _ y _
    · exact List.mem_cons_of_mem _ (subseq_mem hsub h)

theorem fixed_pair_price (price : Chan → Q) (channels : List Chan)
    (lo hi lo' hi' : Chan → Q)
    (hord : ∀ i ∈ channels, lo i ≤ hi i ∧ lo' i ≤ hi' i) {v : Q} :
    fixedOpt price channels (anySep lo hi lo' hi') = some v ↔
      (∃ mask, Subseq mask channels ∧
        (¬ ∃ f : Chan → Q, ∀ i ∈ mask,
          inReport (lo i) (hi i) (f i) ∧ inReport (lo' i) (hi' i) (f i)) ∧
        priceSum price mask = v) ∧
      (∀ mask, Subseq mask channels →
        (¬ ∃ f : Chan → Q, ∀ i ∈ mask,
          inReport (lo i) (hi i) (f i) ∧ inReport (lo' i) (hi' i) (f i)) →
        v ≤ priceSum price mask) := by
  rw [fixed_price_minimum]
  constructor
  · intro ⟨⟨mask, hmask, hkeep, hv⟩, hall⟩
    have hsub : Subseq mask channels := (mem_sublists channels mask).mp hmask
    have hordm : ∀ i ∈ mask, lo i ≤ hi i ∧ lo' i ≤ hi' i :=
      fun i hi => hord i (subseq_mem hsub hi)
    have hsep := (anySep_spec lo hi lo' hi' mask).mp hkeep
    have hno := (fixed_mask_iff_no_product_reading lo hi lo' hi' mask hordm).mp hsep
    refine ⟨⟨mask, hsub, hno, hv⟩, ?_⟩
    intro mask' hsub' hno'
    have hord' : ∀ i ∈ mask', lo i ≤ hi i ∧ lo' i ≤ hi' i :=
      fun i hi => hord i (subseq_mem hsub' hi)
    have hsep' := (fixed_mask_iff_no_product_reading lo hi lo' hi' mask' hord').mpr hno'
    have hkeep' := (anySep_spec lo hi lo' hi' mask').mpr hsep'
    exact hall mask' ((mem_sublists channels mask').mpr hsub') hkeep'
  · intro ⟨⟨mask, hsub, hno, hv⟩, hall⟩
    have hmask := (mem_sublists channels mask).mpr hsub
    have hordm : ∀ i ∈ mask, lo i ≤ hi i ∧ lo' i ≤ hi' i :=
      fun i hi => hord i (subseq_mem hsub hi)
    have hsep := (fixed_mask_iff_no_product_reading lo hi lo' hi' mask hordm).mpr hno
    have hkeep := (anySep_spec lo hi lo' hi' mask).mpr hsep
    refine ⟨⟨mask, hmask, hkeep, hv⟩, ?_⟩
    intro mask' hmask' hkeep'
    have hsub' := (mem_sublists channels mask').mp hmask'
    have hord' : ∀ i ∈ mask', lo i ≤ hi i ∧ lo' i ≤ hi' i :=
      fun i hi => hord i (subseq_mem hsub' hi)
    have hsep' := (anySep_spec lo hi lo' hi' mask').mp hkeep'
    have hno' := (fixed_mask_iff_no_product_reading lo hi lo' hi' mask' hord').mp hsep'
    exact hall mask' hsub' hno'

end Reasoning.GradeTwo.IntervalRecurrence
