/-! Report equality under finite words of deterministic updates. -/

namespace ReportFibers

-- Lean 4.33 port shim (omega_codex, 2026-11-17): 4.35 names for if_pos/if_neg/dif_pos.
private theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
private theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
private theorem dite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    (h : c) : dite c a b = a h := dif_pos h

def runWord {S U : Type} (step : U → S → S) : List U → S → S
  | [], s => s
  | u :: us, s => runWord step us (step u s)

def PreservesFibers {S U R : Type} (report : S → R) (step : U → S → S) : Prop :=
  ∀ u s t, report s = report t → report (step u s) = report (step u t)

theorem report_eq_after_word {S U R : Type} (report : S → R) (step : U → S → S)
    (preserves : PreservesFibers report step) (word : List U) (s t : S)
    (same : report s = report t) :
    report (runWord step word s) = report (runWord step word t) := by
  induction word generalizing s t with
  | nil => exact same
  | cons u rest inductionHypothesis =>
      exact inductionHypothesis (step u s) (step u t) (preserves u s t same)

theorem fibers_preserved_from_all_words {S U R : Type} (report : S → R) (step : U → S → S)
    (preservesWords : ∀ (word : List U) (s t : S), report s = report t →
      report (runWord step word s) = report (runWord step word t)) :
    PreservesFibers report step := by
  intro u s t same
  exact preservesWords [u] s t same

#print axioms report_eq_after_word
#print axioms fibers_preserved_from_all_words

def SameAtDepth {S A R : Type} (step : A → S → S) (report : S → R) :
    Nat → S → S → Prop
  | 0, s, t => report s = report t
  | n + 1, s, t =>
      SameAtDepth step report n s t ∧
        ∀ a, SameAtDepth step report n (step a s) (step a t)

theorem sameAtDepth_iff_bounded_words {S A R : Type} (step : A → S → S)
    (report : S → R) (n : Nat) (s t : S) :
    SameAtDepth step report n s t ↔
      ∀ w, w.length ≤ n → report (runWord step w s) = report (runWord step w t) := by
  induction n generalizing s t with
  | zero =>
    constructor
    · intro same w h
      cases w with
      | nil => exact same
      | cons _ _ => simp at h
    · intro agrees
      exact agrees [] (Nat.le_refl 0)
  | succ n ih =>
    constructor
    · intro ⟨earlier, successors⟩ w h
      cases w with
      | nil => exact (ih s t).mp earlier [] (Nat.zero_le n)
      | cons a rest =>
        exact (ih (step a s) (step a t)).mp (successors a) rest (Nat.le_of_succ_le_succ h)
    · intro agrees
      exact ⟨(ih s t).mpr (fun w h => agrees w (Nat.le_trans h (Nat.le_succ n))),
        fun a => (ih (step a s) (step a t)).mpr
          (fun w h => agrees (a :: w) (Nat.succ_le_succ h))⟩

theorem fixed_depth_iff_all_words {S A R : Type} (step : A → S → S)
    (report : S → R) (n : Nat)
    (fixed : ∀ s t, SameAtDepth step report n s t → SameAtDepth step report (n + 1) s t)
    (s t : S) :
    SameAtDepth step report n s t ↔
      ∀ w, report (runWord step w s) = report (runWord step w t) := by
  constructor
  · intro same w
    induction w generalizing s t with
    | nil =>
      exact (sameAtDepth_iff_bounded_words step report n s t).mp same [] (Nat.zero_le n)
    | cons a rest ih =>
      exact ih (step a s) (step a t) ((fixed s t same).2 a)
  · intro agrees
    exact (sameAtDepth_iff_bounded_words step report n s t).mpr (fun w _ => agrees w)

#print axioms sameAtDepth_iff_bounded_words
#print axioms fixed_depth_iff_all_words

def Distinguishes {S A R : Type} (step : A → S → S) (report : S → R)
    (s t : S) (word : List A) : Prop :=
  report (runWord step word s) ≠ report (runWord step word t)

-- Lean 4.33 port (omega_codex, 2026-11-17): choice-free helpers. Equality of
-- reports is decidable and the actions are listed by `actions`, so splitting
-- at depth `n` is decidable and a distinguishing word can be found by search.
private theorem exists_not_of_not_forall_mem {A : Type} (P : A → Prop) [DecidablePred P] :
    ∀ (l : List A), ¬ (∀ a ∈ l, P a) → ∃ a, ¬ P a
  | [], h => absurd (fun _ m => nomatch m) h
  | x :: xs, h => by
    by_cases px : P x
    · refine exists_not_of_not_forall_mem P xs (fun hall => h ?_)
      intro a m
      cases m with
      | head => exact px
      | tail _ m => exact hall a m
    · exact ⟨x, px⟩

private def sameAtDepthDecidable {S A R : Type} [DecidableEq R] (step : A → S → S)
    (report : S → R) (actions : List A) (allActions : ∀ a, a ∈ actions) :
    ∀ (n : Nat) (s t : S), Decidable (SameAtDepth step report n s t)
  | 0, s, t => inferInstanceAs (Decidable (report s = report t))
  | n + 1, s, t =>
    have : DecidablePred (fun a => SameAtDepth step report n (step a s) (step a t)) :=
      fun a => sameAtDepthDecidable step report actions allActions n (step a s) (step a t)
    have : Decidable (SameAtDepth step report n s t) :=
      sameAtDepthDecidable step report actions allActions n s t
    decidable_of_iff (SameAtDepth step report n s t ∧
        ∀ a ∈ actions, SameAtDepth step report n (step a s) (step a t))
      (by
        constructor
        · intro ⟨p, q⟩; exact ⟨p, fun a => q a (allActions a)⟩
        · intro ⟨p, q⟩; exact ⟨p, fun a _ => q a⟩)

private theorem split_has_short_word {S A R : Type} [DecidableEq R] (step : A → S → S)
    (report : S → R) (actions : List A) (allActions : ∀ a, a ∈ actions) :
    ∀ (n : Nat) (s t : S), ¬ SameAtDepth step report n s t →
      ∃ w, w.length ≤ n ∧ Distinguishes step report s t w
  | 0, _, _, h => ⟨[], Nat.le_refl 0, h⟩
  | n + 1, s, t, h => by
    have := sameAtDepthDecidable step report actions allActions
    by_cases p : SameAtDepth step report n s t
    · have notAll : ¬ (∀ a ∈ actions, SameAtDepth step report n (step a s) (step a t)) :=
        fun q => h ⟨p, fun a => q a (allActions a)⟩
      obtain ⟨a, na⟩ := exists_not_of_not_forall_mem _ actions notAll
      obtain ⟨w, len, d⟩ :=
        split_has_short_word step report actions allActions n (step a s) (step a t) na
      exact ⟨a :: w, Nat.succ_le_succ len, d⟩
    · obtain ⟨w, len, d⟩ := split_has_short_word step report actions allActions n s t p
      exact ⟨w, Nat.le_succ_of_le len, d⟩

/-- Lean 4.33 port (omega_codex, 2026-11-17): stated with `[DecidableEq R]` and a
complete list `actions` of the action type, which make the search for a
splitting word choice-free. -/
theorem first_split_iff_shortest_word {S A R : Type} [DecidableEq R]
    (actions : List A) (allActions : ∀ a, a ∈ actions)
    (step : A → S → S) (report : S → R)
    (n : Nat) (s t : S) :
    (¬ SameAtDepth step report n s t ∧
      ∀ m, m < n → SameAtDepth step report m s t) ↔
    ∃ word, word.length = n ∧ Distinguishes step report s t word ∧
      ∀ other, Distinguishes step report s t other → n ≤ other.length := by
  constructor
  · intro ⟨split, earlier⟩
    have witness : ∃ w, w.length ≤ n ∧ Distinguishes step report s t w :=
      split_has_short_word step report actions allActions n s t split
    have minimal (w : List A) (differs : Distinguishes step report s t w) :
        n ≤ w.length := by
      apply Nat.le_of_not_gt
      intro shorter
      exact differs ((sameAtDepth_iff_bounded_words step report w.length s t).mp
        (earlier w.length shorter) w (Nat.le_refl _))
    obtain ⟨w, length, differs⟩ := witness
    exact ⟨w, Nat.le_antisymm length (minimal w differs), differs, minimal⟩
  · intro ⟨word, length, differs, minimal⟩
    constructor
    · intro same
      exact differs ((sameAtDepth_iff_bounded_words step report n s t).mp same word
        (Nat.le_of_eq length))
    · intro m earlier
      apply (sameAtDepth_iff_bounded_words step report m s t).mpr
      intro other bounded
      apply Decidable.byContradiction
      intro different
      exact Nat.not_le_of_gt earlier (Nat.le_trans (minimal other different) bounded)

private theorem runWord_append {S A : Type} (step : A → S → S)
    (initial suffix : List A) (s : S) :
    runWord step (initial ++ suffix) s = runWord step suffix (runWord step initial s) := by
  induction initial generalizing s with
  | nil => rfl
  | cons a rest ih => exact ih (step a s)

theorem shortest_word_has_no_pair_loop {S A R : Type} (step : A → S → S) (report : S → R)
    (s t : S) (initial middle suffix : List A)
    (nonempty : 0 < middle.length)
    (loopLeft : runWord step (initial ++ middle) s = runWord step initial s)
    (loopRight : runWord step (initial ++ middle) t = runWord step initial t)
    (shortest : ∀ w, Distinguishes step report s t w →
      ((initial ++ middle) ++ suffix).length ≤ w.length) :
    ¬ Distinguishes step report s t ((initial ++ middle) ++ suffix) := by
  intro different
  have shorterDiffers : Distinguishes step report s t (initial ++ suffix) := by
    unfold Distinguishes at *
    simpa only [runWord_append, loopLeft, loopRight] using different
  have length := shortest (initial ++ suffix) shorterDiffers
  simp only [List.length_append] at length
  omega

#print axioms first_split_iff_shortest_word
#print axioms shortest_word_has_no_pair_loop

def guardedStep {S A : Type} (safe : S → Prop) [DecidablePred safe]
    (step : A → S → S) (action : A) (state : S) : S :=
  if safe (step action state) then step action state else state

theorem guarded_step_accepts {S A : Type} (safe : S → Prop) [DecidablePred safe]
    (step : A → S → S) (action : A) (state : S) (allowed : safe (step action state)) :
    guardedStep safe step action state = step action state := by
  unfold guardedStep
  rw [ite_eq_left allowed]

theorem guarded_step_retains {S A : Type} (safe : S → Prop) [DecidablePred safe]
    (step : A → S → S) (action : A) (state : S) (refused : ¬ safe (step action state)) :
    guardedStep safe step action state = state := by
  unfold guardedStep
  split
  next allowed => exact False.elim (refused allowed)
  next => rfl

theorem guarded_run_preserves {S A : Type} (safe : S → Prop) [DecidablePred safe]
    (step : A → S → S) (word : List A) (state : S) (initial : safe state) :
    safe (runWord (guardedStep safe step) word state) := by
  induction word generalizing state with
  | nil => exact initial
  | cons action rest ih =>
    apply ih
    unfold guardedStep
    split
    next allowed => exact allowed
    next => exact initial

#print axioms guarded_step_accepts
#print axioms guarded_step_retains
#print axioms guarded_run_preserves

def admissiblePair (state : Bool × Bool) : Prop := state ≠ (true, true)

instance (state : Bool × Bool) : Decidable (admissiblePair state) :=
  inferInstanceAs (Decidable (state ≠ (true, true)))

theorem guarded_overwrite_refuses (state : Bool × Bool) :
    guardedStep admissiblePair (fun proposed _ => proposed) (true, true) state = state :=
  guarded_step_retains _ _ _ _ (fun admissible => admissible rfl)

theorem guarded_overwrites_preserve (word : List (Bool × Bool)) :
    admissiblePair (runWord (guardedStep admissiblePair (fun proposed _ => proposed))
      word (false, false)) :=
  guarded_run_preserves _ _ _ _ (by decide)

#print axioms guarded_overwrite_refuses
#print axioms guarded_overwrites_preserve

theorem encoded_run_commutes {S A M : Type} (step : A → S → S)
    (update : A → M → M) (encode : S → M)
    (commutes : ∀ a s, encode (step a s) = update a (encode s))
    (word : List A) (state : S) :
    encode (runWord step word state) = runWord update word (encode state) := by
  induction word generalizing state with
  | nil => rfl
  | cons action rest ih =>
    change encode (runWord step rest (step action state)) =
      runWord update rest (update action (encode state))
    rw [ih, commutes]

theorem decoded_run_agrees {S A M R : Type} (step : A → S → S)
    (update : A → M → M) (encode : S → M) (decode : M → R) (report : S → R)
    (commutes : ∀ a s, encode (step a s) = update a (encode s))
    (reads : ∀ s, decode (encode s) = report s) (word : List A) (state : S) :
    decode (runWord update word (encode state)) = report (runWord step word state) := by
  rw [← encoded_run_commutes step update encode commutes word state, reads]

theorem equal_memory_preserves_future {S A M R : Type} (step : A → S → S)
    (update : A → M → M) (encode : S → M) (decode : M → R) (report : S → R)
    (commutes : ∀ a s, encode (step a s) = update a (encode s))
    (reads : ∀ s, decode (encode s) = report s) (word : List A) (s t : S)
    (same : encode s = encode t) :
    report (runWord step word s) = report (runWord step word t) := by
  rw [← decoded_run_agrees step update encode decode report commutes reads word s,
    ← decoded_run_agrees step update encode decode report commutes reads word t, same]

#print axioms encoded_run_commutes
#print axioms decoded_run_agrees
#print axioms equal_memory_preserves_future

private def reversePair (state : Bool × Bool) : Bool × Bool := (state.2, state.1)

private def pairStep (swap : Bool) (state : Bool × Bool) : Bool × Bool :=
  if swap then reversePair state else state

theorem reversed_pair_commutes (swap : Bool) (state : Bool × Bool) :
    reversePair (pairStep swap state) = pairStep swap (reversePair state) := by
  cases swap <;> rfl

theorem reversed_pair_reads_after_word (word : List Bool) (state : Bool × Bool) :
    (runWord pairStep word (reversePair state)).2 = (runWord pairStep word state).1 :=
  decoded_run_agrees pairStep pairStep reversePair Prod.snd Prod.fst reversed_pair_commutes
    (fun _ => rfl) word state

theorem first_bit_fails_after_swap :
    (false, false).1 = (false, true).1 ∧
      (pairStep true (false, false)).1 ≠ (pairStep true (false, true)).1 := by
  decide

#print axioms reversed_pair_commutes
#print axioms reversed_pair_reads_after_word
#print axioms first_bit_fails_after_swap

-- Lean 4.33 port (omega_codex, 2026-11-17): a local choice-free bound for nodup
-- sublists, since the core `List.Nodup.length_le_of_subset` uses Classical.choice.
private def remOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: remOne x ys

private theorem remOne_length {α : Type} [DecidableEq α] (x : α) :
    ∀ {m : List α}, x ∈ m → (remOne x m).length + 1 = m.length
  | [], h => nomatch h
  | y :: ys, h => by
    unfold remOne
    by_cases e : y = x
    · rw [if_pos e]; rfl
    · rw [if_neg e]
      have : x ∈ ys := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h => exact h
      simp only [List.length_cons, remOne_length x this]

private theorem mem_remOne {α : Type} [DecidableEq α] {x z : α} (hne : z ≠ x) :
    ∀ {m : List α}, z ∈ m → z ∈ remOne x m
  | [], h => nomatch h
  | y :: ys, h => by
    unfold remOne
    by_cases e : y = x
    · rw [if_pos e]
      cases h with
      | head => exact absurd e hne
      | tail _ h => exact h
    · rw [if_neg e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (mem_remOne hne h)

private theorem nodup_len_le {α : Type} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → l ⊆ m → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, m, nd, sub => by
    have hx : x ∈ m := sub (List.mem_cons_self ..)
    have nd' := List.nodup_cons.mp nd
    have sub' : xs ⊆ remOne x m := by
      intro y hy
      have hne : y ≠ x := fun e => nd'.1 (e ▸ hy)
      exact mem_remOne hne (sub (List.mem_cons_of_mem _ hy))
    have ih := nodup_len_le nd'.2 sub'
    have := remOne_length x hx
    simp only [List.length_cons]
    omega

theorem future_classes_require_memory {S A R : Type} {classes capacity : Nat}
    (step : A → S → S) (update : A → Fin capacity → Fin capacity)
    (encode : S → Fin capacity) (decode : Fin capacity → R) (report : S → R)
    (commutes : ∀ a s, encode (step a s) = update a (encode s))
    (reads : ∀ s, decode (encode s) = report s) (representative : Fin classes → S)
    (separates : ∀ i j, (∀ w, report (runWord step w (representative i)) =
      report (runWord step w (representative j))) → i = j) :
    classes ≤ capacity := by
  let f := fun i => encode (representative i)
  have injective : ∀ i j, f i = f j → i = j := by
    intro i j same
    exact separates i j (fun w =>
      equal_memory_preserves_future step update encode decode report commutes reads w _ _ same)
  have unique : ((List.finRange classes).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange classes).imp (fun different same => different (injective _ _ same))
  have included : (List.finRange classes).map f ⊆ List.finRange capacity :=
    fun {_} _ => List.mem_finRange _
  simpa only [List.length_map, List.length_finRange] using nodup_len_le unique included

theorem stable_partition_realizes_memory {S A M R : Type} (step : A → S → S)
    (report : S → R) (encode : S → M) (representative : M → S)
    (sectionLaw : ∀ m, encode (representative m) = m)
    (reads : ∀ s t, encode s = encode t → report s = report t)
    (stable : PreservesFibers encode step) :
    (∀ s, report (representative (encode s)) = report s) ∧
      (∀ a s, encode (step a s) = encode (step a (representative (encode s)))) := by
  constructor
  · intro s
    exact reads _ _ (sectionLaw (encode s))
  · intro a s
    exact stable a _ _ (sectionLaw (encode s)).symm

#print axioms future_classes_require_memory
#print axioms stable_partition_realizes_memory

end ReportFibers
