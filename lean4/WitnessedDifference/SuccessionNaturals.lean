import WitnessedDifference.Succession

/-!
# DER-500. The naturals recovered from succession, with the composition law priced

Spine rung 3 exit test: "Counting and the naturals recovered from succession of
occurrences, with the composition law priced."

A pointed step structure is a carrier with an origin and a step. Three clauses are
kept apart so that the price of each is visible:

* (I) `StepInjective`: the step is injective;
* (O) `OriginFresh`: the origin is not a step image;
* (M) `Minimal`: every predicate that holds at the origin and is closed under the
  step holds everywhere.

Results (layer: formal distinction; no physical reading):

1. Recovery. The iterate map `iter S : Nat → α` commutes with origin and step and is
   the only such map (no clause). It is injective under I and O, surjective under M,
   and it is a bijection exactly when all three clauses hold (`iter_bijective_iff`).
   `Nat` with zero and successor is one such structure and its iterate map is the
   identity. The bijection is stated as injective plus surjective; no inverse
   function is built.
2. Prices. Three countermodels, one per clause, each satisfying the other two:
   `boolRho` (I fails), `cycle n` (O fails), `twoChain` (M fails). In each the
   iterate map is not a bijection.
3. Composition law. `Plus S a b c` says: c is reached from a by as many steps as
   reach b from the origin. Identity laws, the step law and associativity in
   existence form use no clause. Totality and commutativity use M. Single-valuedness
   uses `Coherent`, which follows from M alone and from I with O. Cancellation uses I
   (with Coherent or M) and fails in `boolRho`. That only the origin has an additive
   inverse uses O and fails in `cycle (n+1)`. Without M the law is not total and not
   commutative (`twoChain`); with I alone it is not single-valued (`loopSwap`).
4. Occurrences. Histories are finite lists of occurrences. Extending by one
   occurrence is a step; length sends it to the successor whatever the occurrence
   is; histories of one kind of occurrence (`List Unit`) satisfy I, O and M; and
   length is the only map to `Nat` that is additive over append and sends each
   single occurrence to 1.

What is admitted and stays admitted: the step itself is supplied (OWE-07). The host
supplies `Nat` as the index of iteration and `List` as the carrier of histories
(OWE-01). Nothing here derives that anything happens next.
-/

namespace WitnessedDifference.SuccessionNaturals

universe u v

/-- A carrier with an origin and a step. No clause is assumed. -/
structure Pointed (α : Type u) where
  origin : α
  step : α → α

/-- Clause (I): the step is injective. -/
def StepInjective {α : Type u} (S : Pointed α) : Prop :=
  ∀ a b : α, S.step a = S.step b → a = b

/-- Clause (O): the origin is not a step image. -/
def OriginFresh {α : Type u} (S : Pointed α) : Prop :=
  ∀ a : α, S.step a ≠ S.origin

/-- Clause (M): minimality, in the form of induction. -/
def Minimal {α : Type u} (S : Pointed α) : Prop :=
  ∀ P : α → Prop, P S.origin → (∀ a, P a → P (S.step a)) → ∀ a, P a

/-- The three clauses together, each a separate field. -/
structure IsSuccession {α : Type u} (S : Pointed α) : Prop where
  inj : StepInjective S
  fresh : OriginFresh S
  minimal : Minimal S

/-- n steps from a. -/
def stepN {α : Type u} (S : Pointed α) : Nat → α → α
  | 0, a => a
  | n + 1, a => S.step (stepN S n a)

/-- The iterate map: n steps from the origin. -/
def iter {α : Type u} (S : Pointed α) (n : Nat) : α := stepN S n S.origin

/-- The iterate map is injective and surjective. No inverse function is built. -/
def IterBijective {α : Type u} (S : Pointed α) : Prop :=
  (∀ m n, iter S m = iter S n → m = n) ∧ (∀ a, ∃ n, iter S n = a)

section General

variable {α : Type u} {S : Pointed α}

theorem iter_zero (S : Pointed α) : iter S 0 = S.origin := rfl

theorem iter_succ (S : Pointed α) (n : Nat) : iter S (n + 1) = S.step (iter S n) := rfl

theorem stepN_add (S : Pointed α) (m n : Nat) (a : α) :
    stepN S (m + n) a = stepN S n (stepN S m a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show S.step (stepN S (m + n) a) = S.step (stepN S n (stepN S m a))
      rw [ih]

theorem stepN_iter (S : Pointed α) (m n : Nat) :
    stepN S n (iter S m) = iter S (m + n) :=
  (stepN_add S m n S.origin).symm

/-- Uniqueness: a map from `Nat` that commutes with origin and step is the iterate
map. No clause is used. -/
theorem iter_unique (S : Pointed α) (f : Nat → α) (h0 : f 0 = S.origin)
    (hs : ∀ n, f (n + 1) = S.step (f n)) : ∀ n, f n = iter S n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
      show f (n + 1) = S.step (iter S n)
      rw [hs, ih]

/-- Injectivity of the iterate map uses I and O. -/
theorem iter_injective (hI : StepInjective S) (hO : OriginFresh S) :
    ∀ m n, iter S m = iter S n → m = n := by
  intro m
  induction m with
  | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n => exact absurd h.symm (hO (iter S n))
  | succ m ih =>
      intro n h
      cases n with
      | zero => exact absurd h (hO (iter S m))
      | succ n =>
          have h' : S.step (iter S m) = S.step (iter S n) := h
          exact congrArg (· + 1) (ih n (hI _ _ h'))

/-- Surjectivity of the iterate map uses M. -/
theorem iter_surjective (hM : Minimal S) : ∀ a, ∃ n, iter S n = a :=
  hM (fun a => ∃ n, iter S n = a) ⟨0, rfl⟩
    (fun a h => h.elim fun n hn =>
      ⟨n + 1, show S.step (iter S n) = S.step a by rw [hn]⟩)

theorem iter_bijective (h : IsSuccession S) : IterBijective S :=
  ⟨iter_injective h.inj h.fresh, iter_surjective h.minimal⟩

theorem minimal_of_iter_surjective (hs : ∀ a, ∃ n, iter S n = a) : Minimal S := by
  intro P h0 hstep a
  have key : ∀ n, P (iter S n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact hstep _ ih
  cases hs a with
  | intro n hn => rw [← hn]; exact key n

theorem stepInjective_of_iter_bijective (h : IterBijective S) : StepInjective S := by
  intro a b hab
  cases h.2 a with
  | intro m hm =>
    cases h.2 b with
    | intro n hn =>
      have e : iter S (m + 1) = iter S (n + 1) := by
        show S.step (iter S m) = S.step (iter S n)
        rw [hm, hn]; exact hab
      have e' : m = n := Nat.succ.inj (h.1 _ _ e)
      rw [← hm, ← hn, e']

theorem originFresh_of_iter_bijective (h : IterBijective S) : OriginFresh S := by
  intro a ha
  cases h.2 a with
  | intro m hm =>
    have e : iter S (m + 1) = iter S 0 := by
      show S.step (iter S m) = S.origin
      rw [hm]; exact ha
    exact Nat.succ_ne_zero m (h.1 _ _ e)

/-- Recovery, both directions: the iterate map is a bijection exactly when the three
clauses hold. -/
theorem iter_bijective_iff :
    IterBijective S ↔ StepInjective S ∧ OriginFresh S ∧ Minimal S :=
  ⟨fun h => ⟨stepInjective_of_iter_bijective h, originFresh_of_iter_bijective h,
      minimal_of_iter_surjective h.2⟩,
   fun h => iter_bijective ⟨h.1, h.2.1, h.2.2⟩⟩

end General

/-! ## `Nat` is a succession structure -/

/-- `Nat` with zero and successor. -/
def natSucc : Pointed Nat := ⟨0, Nat.succ⟩

theorem natSucc_injective : StepInjective natSucc := fun _ _ h => Nat.succ.inj h

theorem natSucc_fresh : OriginFresh natSucc := fun a => Nat.succ_ne_zero a

theorem natSucc_minimal : Minimal natSucc := by
  intro P h0 hs a
  induction a with
  | zero => exact h0
  | succ n ih => exact hs n ih

theorem natSucc_isSuccession : IsSuccession natSucc :=
  ⟨natSucc_injective, natSucc_fresh, natSucc_minimal⟩

theorem stepN_natSucc (n a : Nat) : stepN natSucc n a = a + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show Nat.succ (stepN natSucc n a) = a + (n + 1)
      rw [ih]; rfl

theorem iter_natSucc (n : Nat) : iter natSucc n = n := by
  show stepN natSucc n 0 = n
  rw [stepN_natSucc, Nat.zero_add]

/-! ## Any two succession structures correspond -/

/-- a and b are reached by the same number of steps. -/
def Corr {α : Type u} {β : Type v} (S : Pointed α) (T : Pointed β) (a : α) (b : β) : Prop :=
  ∃ n, iter S n = a ∧ iter T n = b

/-- Between two structures satisfying the three clauses, `Corr` is total and
single-valued in both directions and respects origin and step. -/
theorem corr_bijective {α : Type u} {β : Type v} {S : Pointed α} {T : Pointed β}
    (hS : IsSuccession S) (hT : IsSuccession T) :
    (∀ a, ∃ b, Corr S T a b) ∧ (∀ b, ∃ a, Corr S T a b) ∧
    (∀ a b b', Corr S T a b → Corr S T a b' → b = b') ∧
    (∀ a a' b, Corr S T a b → Corr S T a' b → a = a') ∧
    Corr S T S.origin T.origin ∧
    (∀ a b, Corr S T a b → Corr S T (S.step a) (T.step b)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨0, rfl, rfl⟩, ?_⟩
  · intro a
    cases iter_surjective hS.minimal a with
    | intro n hn => exact ⟨iter T n, n, hn, rfl⟩
  · intro b
    cases iter_surjective hT.minimal b with
    | intro n hn => exact ⟨iter S n, n, rfl, hn⟩
  · intro a b b' h h'
    cases h with
    | intro n hn =>
      cases h' with
      | intro n' hn' =>
        have e : n = n' := iter_injective hS.inj hS.fresh _ _ (hn.1.trans hn'.1.symm)
        rw [← hn.2, ← hn'.2, e]
  · intro a a' b h h'
    cases h with
    | intro n hn =>
      cases h' with
      | intro n' hn' =>
        have e : n = n' := iter_injective hT.inj hT.fresh _ _ (hn.2.trans hn'.2.symm)
        rw [← hn.1, ← hn'.1, e]
  · intro a b h
    cases h with
    | intro n hn =>
      refine ⟨n + 1, ?_, ?_⟩
      · show S.step (iter S n) = S.step a
        rw [hn.1]
      · show T.step (iter T n) = T.step b
        rw [hn.2]

/-! ## The composition law -/

/-- c is reached from a by as many steps as reach b from the origin. -/
def Plus {α : Type u} (S : Pointed α) (a b c : α) : Prop :=
  ∃ n, iter S n = b ∧ stepN S n a = c

/-- Two step counts that reach the same element from the origin act the same way
everywhere. -/
def Coherent {α : Type u} (S : Pointed α) : Prop :=
  ∀ m n, iter S m = iter S n → ∀ a, stepN S m a = stepN S n a

section Composition

variable {α : Type u} {S : Pointed α}

/-- M alone gives coherence. -/
theorem coherent_of_minimal (hM : Minimal S) : Coherent S := by
  intro m n h a
  cases iter_surjective hM a with
  | intro k hk =>
    have e : ∀ j, stepN S j (iter S k) = stepN S k (iter S j) := by
      intro j
      rw [stepN_iter, stepN_iter, Nat.add_comm]
    rw [← hk, e m, e n, h]

/-- I and O give coherence. -/
theorem coherent_of_inj_fresh (hI : StepInjective S) (hO : OriginFresh S) : Coherent S := by
  intro m n h a
  rw [iter_injective hI hO m n h]

/-- Right identity. No clause. -/
theorem plus_origin_right (S : Pointed α) (a : α) : Plus S a S.origin a := ⟨0, rfl, rfl⟩

/-- Left identity, value. No clause. -/
theorem plus_origin_left_eq {b c : α} (h : Plus S S.origin b c) : c = b :=
  h.elim fun _ hn => hn.2.symm.trans hn.1

/-- Left identity, existence. Uses M. -/
theorem plus_origin_left (hM : Minimal S) (b : α) : Plus S S.origin b b :=
  (iter_surjective hM b).elim fun n hn => ⟨n, hn, hn⟩

/-- The step law a + s b = s (a + b). No clause. -/
theorem plus_step_right {a b c : α} (h : Plus S a b c) :
    Plus S a (S.step b) (S.step c) :=
  h.elim fun n hn =>
    ⟨n + 1, show S.step (iter S n) = S.step b by rw [hn.1],
      show S.step (stepN S n a) = S.step c by rw [hn.2]⟩

/-- Totality uses M. -/
theorem plus_total (hM : Minimal S) (a b : α) : ∃ c, Plus S a b c :=
  (iter_surjective hM b).elim fun n hn => ⟨stepN S n a, n, hn, rfl⟩

/-- Single-valuedness uses coherence. -/
theorem plus_functional (hC : Coherent S) {a b c c' : α}
    (h : Plus S a b c) (h' : Plus S a b c') : c = c' := by
  cases h with
  | intro n hn =>
    cases h' with
    | intro n' hn' =>
      rw [← hn.2, ← hn'.2]
      exact hC n n' (hn.1.trans hn'.1.symm) a

/-- Commutativity uses M. -/
theorem plus_comm (hM : Minimal S) {a b c : α} (h : Plus S a b c) : Plus S b a c := by
  cases h with
  | intro n hn =>
    cases iter_surjective hM a with
    | intro m hm =>
      refine ⟨m, hm, ?_⟩
      rw [← hn.1, ← hn.2, ← hm, stepN_iter, stepN_iter, Nat.add_comm]

/-- Associativity in existence form. No clause. -/
theorem plus_assoc_exists {a b c ab bc : α} (h1 : Plus S a b ab) (h2 : Plus S b c bc) :
    ∃ abc, Plus S ab c abc ∧ Plus S a bc abc := by
  cases h1 with
  | intro n hn =>
    cases h2 with
    | intro k hk =>
      refine ⟨stepN S k ab, ⟨k, hk.1, rfl⟩, ⟨n + k, ?_, ?_⟩⟩
      · rw [← hk.2, ← hn.1, stepN_iter]
      · rw [stepN_add, hn.2]

/-- Associativity as an equation between given sums uses coherence. -/
theorem plus_assoc (hC : Coherent S) {a b c ab bc abc : α}
    (h1 : Plus S a b ab) (h2 : Plus S ab c abc) (h3 : Plus S b c bc) :
    Plus S a bc abc := by
  cases plus_assoc_exists h1 h3 with
  | intro x hx =>
    have e : x = abc := plus_functional hC hx.1 h2
    rw [← e]; exact hx.2

theorem stepN_injective (hI : StepInjective S) (n : Nat) {a b : α}
    (h : stepN S n a = stepN S n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (hI _ _ h)

/-- Right cancellation uses I, with coherence. -/
theorem plus_cancel_right (hI : StepInjective S) (hC : Coherent S) {a b c d : α}
    (h1 : Plus S a c d) (h2 : Plus S b c d) : a = b := by
  cases h1 with
  | intro n hn =>
    cases h2 with
    | intro n' hn' =>
      exact stepN_injective hI n
        (hn.2.trans (hn'.2.symm.trans (hC n' n (hn'.1.trans hn.1.symm) b)))

/-- Left cancellation uses I and M. -/
theorem plus_cancel_left (hI : StepInjective S) (hM : Minimal S) {a b c d : α}
    (h1 : Plus S c a d) (h2 : Plus S c b d) : a = b :=
  plus_cancel_right hI (coherent_of_minimal hM) (plus_comm hM h1) (plus_comm hM h2)

/-- Only the origin has an additive inverse. Uses O. -/
theorem plus_conical (hO : OriginFresh S) {a b : α} (h : Plus S a b S.origin) :
    a = S.origin ∧ b = S.origin := by
  cases h with
  | intro n hn =>
    cases n with
    | zero => exact ⟨hn.2, hn.1.symm⟩
    | succ n => exact absurd hn.2 (hO (stepN S n a))

theorem law_iter (f : α → α → α) (h0 : ∀ a, f a S.origin = a)
    (hs : ∀ a b, f a (S.step b) = S.step (f a b)) (a : α) (n : Nat) :
    f a (iter S n) = stepN S n a := by
  induction n with
  | zero => exact h0 a
  | succ n ih =>
      show f a (S.step (iter S n)) = S.step (stepN S n a)
      rw [hs, ih]

/-- The law is forced by the step: any operation with a + o = a and
a + s b = s (a + b) agrees with `Plus`. No clause. -/
theorem plus_unique_law (f : α → α → α) (h0 : ∀ a, f a S.origin = a)
    (hs : ∀ a b, f a (S.step b) = S.step (f a b)) {a b c : α} (h : Plus S a b c) :
    f a b = c := by
  cases h with
  | intro n hn => rw [← hn.1, ← hn.2]; exact law_iter f h0 hs a n

/-- Under I and O the law on iterates is addition of step counts. -/
theorem plus_iter_iff (hI : StepInjective S) (hO : OriginFresh S) (m n k : Nat) :
    Plus S (iter S m) (iter S n) (iter S k) ↔ m + n = k := by
  constructor
  · intro h
    cases h with
    | intro j hj =>
      have e : j = n := iter_injective hI hO _ _ hj.1
      have h2 := hj.2
      rw [e, stepN_iter] at h2
      exact iter_injective hI hO _ _ h2
  · intro h
    exact ⟨n, rfl, by rw [stepN_iter, h]⟩

end Composition

/-- On `Nat` the law is `Nat` addition. -/
theorem nat_plus_iff (a b c : Nat) : Plus natSucc a b c ↔ a + b = c := by
  constructor
  · intro h
    cases h with
    | intro n hn =>
      have h1 := hn.1
      have h2 := hn.2
      rw [iter_natSucc] at h1
      rw [stepN_natSucc, h1] at h2
      exact h2
  · intro h
    exact ⟨b, iter_natSucc b, by rw [stepN_natSucc]; exact h⟩

/-! ## Price of (I): two elements, both stepping to the same one -/

/-- Origin `false`; every element steps to `true`. O and M hold, I fails. -/
def boolRho : Pointed Bool := ⟨false, fun _ => true⟩

theorem boolRho_fresh : OriginFresh boolRho := by
  intro a
  show true ≠ false
  decide

theorem boolRho_minimal : Minimal boolRho := by
  intro P h0 hs a
  cases a with
  | false => exact h0
  | true => exact hs false h0

theorem boolRho_not_injective : ¬ StepInjective boolRho :=
  fun h => absurd (h false true rfl) (by decide)

theorem boolRho_iter_collision : iter boolRho 1 = iter boolRho 2 := rfl

theorem boolRho_not_bijective : ¬ IterBijective boolRho :=
  fun h => absurd (h.1 1 2 boolRho_iter_collision) (by decide)

/-- Cancellation fails without I. -/
theorem boolRho_cancel_fails :
    Plus boolRho false true true ∧ Plus boolRho true true true ∧ false ≠ true :=
  ⟨⟨1, rfl, rfl⟩, ⟨1, rfl, rfl⟩, by decide⟩

/-! ## Price of (O): a cycle -/

/-- A cycle on n + 1 elements with origin 0. I and M hold, O fails. -/
def cycle (n : Nat) : Pointed (Fin (n + 1)) :=
  ⟨⟨0, Nat.succ_pos n⟩,
   fun i => if h : i.val + 1 < n + 1 then ⟨i.val + 1, h⟩ else ⟨0, Nat.succ_pos n⟩⟩

theorem cycle_step_val (n : Nat) (i : Fin (n + 1)) :
    ((cycle n).step i).val = if i.val + 1 < n + 1 then i.val + 1 else 0 := by
  show (if h : i.val + 1 < n + 1 then (⟨i.val + 1, h⟩ : Fin (n + 1))
    else ⟨0, Nat.succ_pos n⟩).val = _
  by_cases h : i.val + 1 < n + 1
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

theorem cycle_injective (n : Nat) : StepInjective (cycle n) := by
  intro a b h
  have hv := congrArg Fin.val h
  rw [cycle_step_val, cycle_step_val] at hv
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  split at hv <;> split at hv <;> omega

theorem cycle_minimal (n : Nat) : Minimal (cycle n) := by
  intro P h0 hs a
  have key : ∀ k (hk : k < n + 1), P ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
        intro hk
        have h' := hs ⟨k, Nat.lt_of_succ_lt hk⟩ (ih (Nat.lt_of_succ_lt hk))
        have e : (cycle n).step ⟨k, Nat.lt_of_succ_lt hk⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          rw [cycle_step_val]
          exact if_pos hk
        rw [e] at h'
        exact h'
  exact key a.val a.isLt

theorem cycle_step_last (n : Nat) :
    (cycle n).step ⟨n, Nat.lt_succ_self n⟩ = (cycle n).origin := by
  apply Fin.ext
  rw [cycle_step_val]
  exact if_neg (Nat.lt_irrefl (n + 1))

theorem cycle_not_fresh (n : Nat) : ¬ OriginFresh (cycle n) :=
  fun h => h ⟨n, Nat.lt_succ_self n⟩ (cycle_step_last n)

theorem cycle_iter_val (n : Nat) : ∀ k, k < n + 1 → (iter (cycle n) k).val = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      show ((cycle n).step (iter (cycle n) k)).val = k + 1
      rw [cycle_step_val, ih (Nat.lt_of_succ_lt hk)]
      exact if_pos hk

theorem cycle_iter_wrap (n : Nat) : iter (cycle n) (n + 1) = iter (cycle n) 0 := by
  apply Fin.ext
  show ((cycle n).step (iter (cycle n) n)).val = 0
  rw [cycle_step_val, cycle_iter_val n n (Nat.lt_succ_self n)]
  exact if_neg (Nat.lt_irrefl (n + 1))

theorem cycle_not_bijective (n : Nat) : ¬ IterBijective (cycle n) :=
  fun h => Nat.succ_ne_zero n (h.1 _ _ (cycle_iter_wrap n))

/-- Without O a non-origin element has an additive inverse. -/
theorem cycle_conical_fails (n : Nat) :
    Plus (cycle (n + 1)) (iter (cycle (n + 1)) 1) (iter (cycle (n + 1)) (n + 1))
      (cycle (n + 1)).origin ∧
    iter (cycle (n + 1)) 1 ≠ (cycle (n + 1)).origin := by
  constructor
  · refine ⟨n + 1, rfl, ?_⟩
    rw [stepN_iter]
    exact (congrArg (iter (cycle (n + 1))) (Nat.add_comm 1 (n + 1))).trans
      (cycle_iter_wrap (n + 1))
  · intro h
    have hv := congrArg Fin.val h
    rw [cycle_iter_val (n + 1) 1 (Nat.succ_lt_succ (Nat.succ_pos n))] at hv
    exact Nat.succ_ne_zero 0 hv

/-! ## Price of (M): a second chain that the origin never reaches -/

/-- Two copies of `Nat`, origin in the left one. I and O hold, M fails. -/
def twoChain : Pointed (Sum Nat Nat) :=
  ⟨Sum.inl 0, fun x => match x with
    | Sum.inl k => Sum.inl (k + 1)
    | Sum.inr k => Sum.inr (k + 1)⟩

theorem twoChain_injective : StepInjective twoChain := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (Nat.succ.inj (Sum.inl.inj h))
    | inr b =>
        have h' : (Sum.inl (a + 1) : Sum Nat Nat) = Sum.inr (b + 1) := h
        cases h'
  | inr a =>
    cases b with
    | inl b =>
        have h' : (Sum.inr (a + 1) : Sum Nat Nat) = Sum.inl (b + 1) := h
        cases h'
    | inr b => exact congrArg Sum.inr (Nat.succ.inj (Sum.inr.inj h))

theorem twoChain_fresh : OriginFresh twoChain := by
  intro a h
  cases a with
  | inl a => exact Nat.succ_ne_zero a (Sum.inl.inj h)
  | inr a =>
      have h' : (Sum.inr (a + 1) : Sum Nat Nat) = Sum.inl 0 := h
      cases h'

theorem iter_twoChain (n : Nat) : iter twoChain n = Sum.inl n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show twoChain.step (iter twoChain n) = Sum.inl (n + 1)
      rw [ih]; rfl

theorem twoChain_not_surjective : ¬ ∃ n, iter twoChain n = Sum.inr 0 := by
  intro h
  cases h with
  | intro n hn => rw [iter_twoChain] at hn; cases hn

theorem twoChain_not_minimal : ¬ Minimal twoChain :=
  fun hM => twoChain_not_surjective (iter_surjective hM (Sum.inr 0))

theorem twoChain_not_bijective : ¬ IterBijective twoChain :=
  fun h => twoChain_not_surjective (h.2 (Sum.inr 0))

/-- Without M the law is not total. -/
theorem twoChain_plus_not_total (a : Sum Nat Nat) :
    ¬ ∃ c, Plus twoChain a (Sum.inr 0) c := by
  intro h
  cases h with
  | intro c hc =>
    cases hc with
    | intro n hn => exact twoChain_not_surjective ⟨n, hn.1⟩

/-- Without M the law is not commutative. -/
theorem twoChain_comm_fails :
    Plus twoChain (Sum.inr 0) (Sum.inl 1) (Sum.inr 1) ∧
    ¬ Plus twoChain (Sum.inl 1) (Sum.inr 0) (Sum.inr 1) :=
  ⟨⟨1, rfl, rfl⟩, fun h => twoChain_plus_not_total _ ⟨_, h⟩⟩

/-! ## I alone does not make the law single-valued -/

/-- Origin `none` with a loop; `some false` and `some true` swap. I holds; O and M
fail. -/
def loopSwap : Pointed (Option Bool) := ⟨none, fun x => x.map not⟩

theorem loopSwap_injective : StepInjective loopSwap := by
  intro a b
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem loopSwap_not_functional :
    Plus loopSwap (some true) none (some true) ∧
    Plus loopSwap (some true) none (some false) ∧ some true ≠ some false :=
  ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, by decide⟩

theorem loopSwap_not_coherent : ¬ Coherent loopSwap :=
  fun h => absurd (h 0 1 rfl (some true)) (by decide)

/-! ## Succession of occurrences -/

/-- Histories of occurrences of type ω, extended by the occurrence x. -/
def history {ω : Type u} (x : ω) : Pointed (List ω) := ⟨[], fun h => x :: h⟩

/-- Histories of one kind of occurrence. -/
def unitHistory : Pointed (List Unit) := history ()

/-- Forget which occurrence each entry is. -/
def forget {ω : Type u} (l : List ω) : List Unit := l.map (fun _ => ())

theorem history_injective {ω : Type u} (x : ω) : StepInjective (history x) :=
  fun _ _ h => (List.cons.inj h).2

theorem history_fresh {ω : Type u} (x : ω) : OriginFresh (history x) :=
  fun a h => List.cons_ne_nil x a h

theorem unitHistory_minimal : Minimal unitHistory := by
  intro P h0 hs l
  induction l with
  | nil => exact h0
  | cons u t ih => exact hs t ih

/-- Histories of one kind of occurrence satisfy I, O and M. -/
theorem unitHistory_isSuccession : IsSuccession unitHistory :=
  ⟨history_injective (), history_fresh (), unitHistory_minimal⟩

/-- Length sends "one more occurrence" to the successor, whatever the occurrence. -/
theorem length_step {ω : Type u} (x : ω) (h : List ω) :
    ((history x).step h).length = natSucc.step h.length := rfl

/-- The step on lengths does not depend on which histories or occurrences are used. -/
theorem length_class_step {ω : Type u} (x y : ω) (h h' : List ω)
    (e : h.length = h'.length) : (x :: h).length = (y :: h').length := by
  rw [List.length_cons, List.length_cons, e]

theorem history_length_iter {ω : Type u} (x : ω) (n : Nat) :
    (iter (history x) n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (x :: iter (history x) n).length = n + 1
      rw [List.length_cons, ih]

/-- Forgetting which occurrences happened leaves the iterate of the length. -/
theorem forget_eq_iter {ω : Type u} (l : List ω) :
    forget l = iter unitHistory l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
      show () :: forget t = () :: iter unitHistory t.length
      rw [ih]

theorem count_append {ω : Type u} (a b : List ω) :
    (a ++ b).length = a.length + b.length := List.length_append

theorem count_single {ω : Type u} (x : ω) : [x].length = 1 := rfl

/-- Appending histories is the composition law on their lengths. -/
theorem count_append_plus {ω : Type u} (a b : List ω) :
    Plus natSucc a.length b.length (a ++ b).length :=
  (nat_plus_iff _ _ _).2 (count_append a b).symm

/-- Counting is the count of occurrences: length is the only map to `Nat` that is
additive over append and sends each single occurrence to 1. -/
theorem count_unique {ω : Type u} (f : List ω → Nat)
    (hadd : ∀ a b, f (a ++ b) = f a + f b) (hone : ∀ x, f [x] = 1) :
    ∀ l, f l = l.length := by
  intro l
  induction l with
  | nil =>
      have h : f [] = f [] + f [] := hadd [] []
      show f [] = 0
      omega
  | cons x t ih =>
      have h : f (x :: t) = f [x] + f t := hadd [x] t
      rw [h, hone x, ih, List.length_cons, Nat.add_comm]

/-! ## Relation to `FinitePath` (TFQ-0550, TFQ-0551) -/

/-- The number of steps of a finite path. -/
def steps {Vertex : Type u} {Next : Vertex → Vertex → Prop} :
    {a b : Vertex} → FinitePath Next a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => steps tail + 1

theorem steps_cons {Vertex : Type u} {Next : Vertex → Vertex → Prop} {a b c : Vertex}
    (s : Next a b) (tail : FinitePath Next b c) :
    steps (FinitePath.cons s tail) = natSucc.step (steps tail) := rfl

theorem steps_append {Vertex : Type u} {Next : Vertex → Vertex → Prop} {a b c : Vertex}
    (p : FinitePath Next a b) (q : FinitePath Next b c) :
    steps (FinitePath.append p q) = steps p + steps q := by
  induction p with
  | nil => simp [FinitePath.append, steps]
  | cons s tail ih =>
      simp only [FinitePath.append, steps, ih]
      omega

/-- `Nat` addition as a value of the Core `AddMonoid` class; not registered as an instance. -/
@[instance_reducible] def natAddMonoid : AddMonoid Nat where
  add := Nat.add
  zero := 0
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero

/-- The step count is the TFQ-0550 duration with every step weighted 1. -/
theorem steps_eq_duration {Vertex : Type u} {Next : Vertex → Vertex → Prop} {a b : Vertex}
    (p : FinitePath Next a b) :
    @FinitePath.duration Vertex Nat Next natAddMonoid (fun _ => 1) a b p = steps p := by
  induction p with
  | nil => rfl
  | cons s tail ih =>
      show Nat.add 1 (@FinitePath.duration Vertex Nat Next natAddMonoid (fun _ => 1) _ _ tail)
        = steps tail + 1
      rw [ih]
      exact Nat.add_comm 1 (steps tail)

end WitnessedDifference.SuccessionNaturals
