import InternalMetatheory

/-!
# Additions-only reachability is containment; unique length; no return

Core-only reconstruction of the legacy repository `H3V7N5QF`
(revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`), files
`lean4/Third/Cost.lean` (`Step2.size_eq`, `Reach2.length_unique`, `Reach2.antisymm`,
`Reach2.no_return`, `reach2_iff`), `lean4/Third/Rename.lean` (`reach2_iff_some_writing`, read
only), `lean4/Fourth/Cost.lean` (`reach4_iff`, `Reach4.length_unique`, `Reach4.antisymm`),
`lean4/Fourth/Contain.lean` (`Reach4.mult_le`) and `lean4/Fourth/Compare.lean`
(`reach4_iff_reach2`, `contains4_iff_contains`). The legacy is Mathlib based (`Finset`,
`Equiv.Perm`); nothing is copied, the carrier is restated on Bool and Nat valued functions.

Layer: formal distinction. The module states facts about two small transition systems whose
steps only add; it is a worked example, not a statement about any physical or general process.

Carrier and bound (admissions, chosen): a state of the third seed is a record of a term
predicate `T : Nat -> Bool`, an assertion predicate `A : Nat -> Nat -> Bool` and two names
`a b : Nat`; a counted state of the fourth seed has `M : Nat -> Nat -> Nat` in place of `A`.
Finite support is given by an explicit bound `N`: terms are numbers below `N`, size counts
terms below `N` plus assertions (or multiplicity mass) on pairs below `N`; every step adds only
inside the bound, and `Wf N g` states that `g` lives inside it. Size is `cnt` / `cnt2`, plain
structural sums over `range N`, with `ind b = 1` for `true`. All Bool equalities are decided by
the Bool instance (`DecidableEq` on `Nat` is used for term names).

Steps: `Step N` adds a new term below `N` or a new assertion between two present distinct terms
(and the assertion must be new); `Step4 N` adds a term or raises one multiplicity by one between
two present distinct terms. `Chain` is the generic step-counting reachability (`Chain Step s t n`:
`n` steps); `Reach N` and `Reach4 N` are its two instances.

Carried, third seed: one step raises size by exactly one (`step_size`); a chain of `n` steps
raises it by `n` (`reach_size`); all chains between two states have one length
(`reach_length_unique`); reaching both ways forces zero steps and equality (`reach_antisymm`);
no return along a nonempty chain (`reach_no_return`, which uses
`OmegaCodex.InternalMetatheory.strict_measure_no_return`, DER-18, imported: the strict
measure law is reused, not restated); a legal state with bounded support and closed assertions
is reachable from `s` iff it contains `s` (`reach_iff_contains`, both directions; containment
is terms, assertions and names fixed); and the length is exactly the size difference, attained
and unique (`exact_length`, `reach_iff_contains_size`).

Carried, fourth seed (counted): `step4_size`, `reach4_size`, `reach4_length_unique`,
`reach4_antisymm`, `reach4_no_return` as above; multiplicities never fall (`reach4_mult_le`);
reachability is counted containment (terms contained, `M p <= M' p` pointwise, names fixed:
`reach4_iff_contains`, `exact_length4`).

Comparison: on simple states (`M <= 1`) the support map `supp` turns counted containment into
third-seed containment (`contains4_iff_contains`), keeps size (`size_supp`), and counted
reachability of simple legal closed states equals third-seed reachability of the supports in the
same number of steps (`reach4_iff_reach`).

Minimum data where a length is stated as a cost (`exact_length`, `exact_length4`): task = reach
`t` from `s`; comparison class = additions-only sequences (chains of `Step N`, respectively
`Step4 N`); cost measure = number of steps. The statement is a lower bound over that class and
attainment (every such sequence has the length, one such sequence exists).

Negative fixtures: a state with a loop assertion is contained, closed, not legal and
unreachable (`loop_unreachable`, `loop_unreachable4`): legality cannot be dropped; a state with
a dangling assertion is contained, legal, not closed and unreachable (`dangling_unreachable`,
`dangling_unreachable4`): closure cannot be dropped; a doubled multiplicity is reached in two
steps by the counted seed, while the supports are reached in one step by the third seed
(`not_simple_length_differs`): target simplicity cannot be dropped from `reach4_iff_reach`;
a non-simple source with the same support as a simple target reaches it in zero steps on the
support side but not on the counted side (`source_simple_needed`): source simplicity cannot be
dropped either; a term above the bound is contained, legal, closed and unreachable
(`big_term_unreachable`): the bound clause of `Wf` cannot be dropped; and the
legacy size (this one is a size comparison only, not tied to `Step4`), which counts multiplicity only between present terms, rises by two in one step on a
state with off-term mass (`restricted_size_jump`). Concrete instances to which the main
theorems apply: `third_example`, `counted_example`.

Differences from the legacy. (1) Carrier restated (functions with a bound `N`), the legacy is
unbounded `Finset`. (2) The legacy `WF` has the closure of assertions and two name clauses (the names are
terms); here `Wf` keeps the closure, drops the name clauses (no statement uses them) and adds
the bound clause (support below `N`), which the criterion needs (`big_term_unreachable`). (3) The legacy `reach4_iff` needs `WF` on the source `s`, because its
total sums multiplicity over pairs of present terms only; here the total sums over the whole
bounded grid, so no hypothesis on `s` is used and none is carried: the source hypothesis is
dropped, and `restricted_size_jump` shows why the legacy needs it (its size would not rise by
one on a state with off-term mass). (4) No hypothesis on `s` is used for the third seed either
(the legacy needs none). (5) The statement `reach4_iff_reach` is PARTIAL against the legacy `reach4_iff_reach2`:
it puts simplicity on both states and adds legality and the bound/closure on the target
(`Legal4 t`, `Wf4 N t`), which the legacy lacks; no well-formedness of the source is used.
Both simplicity hypotheses are needed: `not_simple_length_differs` (target) and
`source_simple_needed` (source, where only it fails).

Small bounds: at `N = 0` no step exists (every chain is empty, so `reach_no_return` and the
size statements hold vacuously and the criterion says only `s = g`), and at `N = 1` only terms
can be added (no assertion or raise step). The assertion content starts at `N = 2`;
`third_example` and `counted_example` use `N = 3`.

NOT carried: the legacy clause "up to writing iff some embedding" (`Rename.lean`), because it
needs a renaming notion for states that is not built here. OPEN: nothing else of the five named
legacy results. This module does NOT discharge OWE-04 (M1 carrier multiplicity): the counted
seed is a worked example of reachability with multiplicities and is no statement about the
carrier question.

Admissions: `S0_lean_core_host`; `M1_carrier_multiplicity` (the counted seed puts
multiplicities `M : Nat -> Nat -> Nat` on assertions); `M3_step_history_dynamics` (step
sequences with step counts); chosen carrier and the bound `N`; the size measure.
-/

set_option autoImplicit false

namespace WitnessedDifference.AdditiveReachContainment

open OmegaCodex.InternalMetatheory

/-! ## Generic step chains -/

/-- `Chain Step s t n`: `t` is reached from `s` by `n` steps of `Step`. -/
inductive Chain {S : Type} (Step : S → S → Prop) : S → S → Nat → Prop where
  | refl (s : S) : Chain Step s s 0
  | step {s t u : S} {n : Nat} : Chain Step s t n → Step t u → Chain Step s u (n + 1)

theorem Chain.trans {S : Type} {Step : S → S → Prop} {s t u : S} {n m : Nat}
    (h1 : Chain Step s t n) (h2 : Chain Step t u m) : Chain Step s u (n + m) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Chain.step ih st

theorem Chain.eq_of_zero {S : Type} {Step : S → S → Prop} {s t : S}
    (h : Chain Step s t 0) : s = t := by
  cases h
  rfl

theorem chain_measure {S : Type} {Step : S → S → Prop} (μ : S → Nat)
    (hμ : ∀ a b, Step a b → μ b = μ a + 1) {s t : S} {n : Nat}
    (h : Chain Step s t n) : μ t = μ s + n := by
  induction h with
  | refl => rfl
  | step _ st ih =>
    have := hμ _ _ st
    omega

theorem chain_length_unique {S : Type} {Step : S → S → Prop} (μ : S → Nat)
    (hμ : ∀ a b, Step a b → μ b = μ a + 1) {s t : S} {n m : Nat}
    (h1 : Chain Step s t n) (h2 : Chain Step s t m) : n = m := by
  have e1 := chain_measure μ hμ h1
  have e2 := chain_measure μ hμ h2
  omega

theorem chain_antisymm {S : Type} {Step : S → S → Prop} (μ : S → Nat)
    (hμ : ∀ a b, Step a b → μ b = μ a + 1) {s t : S} {n m : Nat}
    (h1 : Chain Step s t n) (h2 : Chain Step t s m) : n = 0 ∧ m = 0 ∧ s = t := by
  have e1 := chain_measure μ hμ h1
  have e2 := chain_measure μ hμ h2
  have hn : n = 0 := by omega
  have hm : m = 0 := by omega
  subst hn
  exact ⟨rfl, hm, h1.eq_of_zero⟩

theorem chain_plus_succ {S : Type} {Step : S → S → Prop} {s : S} :
    ∀ (n : Nat) (t : S), Chain Step s t (n + 1) → PlusStep Step s t := by
  intro n
  induction n with
  | zero =>
    intro t h
    cases h with
    | step h' st =>
      have e := h'.eq_of_zero
      subst e
      exact PlusStep.single st
  | succ k ih =>
    intro t h
    cases h with
    | step h' st => exact PlusStep.tail (ih _ h') st

theorem chain_plus {S : Type} {Step : S → S → Prop} {s t : S} {n : Nat}
    (h : Chain Step s t n) (hn : 0 < n) : PlusStep Step s t := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact chain_plus_succ k t h

/-- No return along a nonempty chain, from the imported strict-measure law (DER-18). -/
theorem chain_no_return {S : Type} {Step : S → S → Prop} (μ : S → Nat)
    (hμ : ∀ a b, Step a b → μ b = μ a + 1) {s t : S} {n m : Nat}
    (h1 : Chain Step s t n) (hn : 0 < n) (h2 : Chain Step t s m) : False := by
  have hloop : PlusStep Step s s := chain_plus (h1.trans h2) (by omega)
  exact strict_measure_no_return Step μ (fun a b hab => by have := hμ a b hab; omega) s hloop

/-! ## Counting helpers -/

/-- Bool as 0 or 1. -/
def ind (b : Bool) : Nat := cond b 1 0

/-- Sum of `f i` over `i < n`. -/
def cnt (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt f n + f n

/-- Sum of `g i j` over `i < m`, `j < n`. -/
def cnt2 (g : Nat → Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => cnt2 g n m + cnt (g m) n

/-- Bounded search: `anyLt f n` is true iff some `i < n` has `f i = true`. -/
def anyLt (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => anyLt f n || f n

theorem anyLt_eq_true {f : Nat → Bool} {n : Nat} :
    anyLt f n = true ↔ ∃ i, i < n ∧ f i = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      cases h
    · rintro ⟨i, hi, _⟩
      omega
  | succ n ih =>
    show (anyLt f n || f n) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hf⟩ | hf)
      · exact ⟨i, by omega, hf⟩
      · exact ⟨n, by omega, hf⟩
    · rintro ⟨i, hi, hf⟩
      rcases Nat.lt_or_ge i n with h | h
      · exact Or.inl ⟨i, h, hf⟩
      · have e : i = n := by omega
        subst e
        exact Or.inr hf

theorem anyLt_false {f : Nat → Bool} {n : Nat} (h : anyLt f n = false) {i : Nat}
    (hi : i < n) : f i = false := by
  cases hf : f i with
  | false => rfl
  | true =>
    have := anyLt_eq_true.2 ⟨i, hi, hf⟩
    rw [h] at this
    cases this

theorem cnt_congr {f f' : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = f' i) :
    cnt f n = cnt f' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cnt f n + f n = cnt f' n + f' n
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cnt_mono {f f' : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ f' i) :
    cnt f n ≤ cnt f' n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show cnt f n + f n ≤ cnt f' n + f' n
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem cnt_bump {f f' : Nat → Nat} {t n : Nat}
    (h : ∀ i, f' i = f i + (if i = t then 1 else 0)) (ht : t < n) :
    cnt f' n = cnt f n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    show cnt f' n + f' n = (cnt f n + f n) + 1
    rcases Nat.lt_or_ge t n with h1 | h1
    · have e : f' n = f n := by
        rw [h n, if_neg (by omega), Nat.add_zero]
      rw [ih h1, e]
      omega
    · have e : t = n := by omega
      subst e
      have e1 : cnt f' t = cnt f t :=
        cnt_congr (fun i hi => by rw [h i, if_neg (by omega), Nat.add_zero])
      have e2 : f' t = f t + 1 := by rw [h t, if_pos rfl]
      rw [e1, e2]
      omega

theorem cnt2_congr {g g' : Nat → Nat → Nat} {n m : Nat}
    (h : ∀ i j, i < m → j < n → g i j = g' i j) : cnt2 g n m = cnt2 g' n m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show cnt2 g n m + cnt (g m) n = cnt2 g' n m + cnt (g' m) n
    rw [ih (fun i j hi hj => h i j (by omega) hj),
      cnt_congr (fun j hj => h m j (by omega) hj)]

theorem cnt2_mono {g g' : Nat → Nat → Nat} {n m : Nat}
    (h : ∀ i j, i < m → j < n → g i j ≤ g' i j) : cnt2 g n m ≤ cnt2 g' n m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    show cnt2 g n m + cnt (g m) n ≤ cnt2 g' n m + cnt (g' m) n
    exact Nat.add_le_add (ih (fun i j hi hj => h i j (by omega) hj))
      (cnt_mono (fun j hj => h m j (by omega) hj))

theorem cnt2_bump {g g' : Nat → Nat → Nat} {x y n m : Nat}
    (h : ∀ i j, g' i j = g i j + (if i = x ∧ j = y then 1 else 0))
    (hx : x < m) (hy : y < n) : cnt2 g' n m = cnt2 g n m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    show cnt2 g' n m + cnt (g' m) n = (cnt2 g n m + cnt (g m) n) + 1
    rcases Nat.lt_or_ge x m with h1 | h1
    · have e : cnt (g' m) n = cnt (g m) n :=
        cnt_congr (fun j hj => by
          rw [h m j, if_neg (fun hh => by have := hh.1; omega), Nat.add_zero])
      rw [ih h1, e]
      omega
    · have e : x = m := by omega
      subst e
      have e1 : cnt2 g' n x = cnt2 g n x :=
        cnt2_congr (fun i j hi hj => by
          rw [h i j, if_neg (fun hh => by have := hh.1; omega), Nat.add_zero])
      have e2 : cnt (g' x) n = cnt (g x) n + 1 :=
        cnt_bump (t := y) (fun j => by
          by_cases hj : j = y
          · rw [h x j, if_pos ⟨rfl, hj⟩, if_pos hj]
          · rw [h x j, if_neg (fun hh => hj hh.2), if_neg hj]) hy
      rw [e1, e2]
      omega

theorem ind_le {a b : Bool} (h : a = true → b = true) : ind a ≤ ind b := by
  revert h
  cases a <;> cases b <;> decide

theorem and_not_true {a b : Bool} (h : (a && !b) = true) : a = true ∧ b = false := by
  revert h
  cases a <;> cases b <;> decide

theorem bool_eq_of {a b : Bool} (h1 : a = true → b = true) (h2 : (b && !a) = false) :
    a = b := by
  revert h1 h2
  cases a <;> cases b <;> decide

/-! ## Third seed: additions of terms and of new assertions -/

/-- A third-seed state: term predicate, assertion predicate, two names. -/
structure St where
  T : Nat → Bool
  A : Nat → Nat → Bool
  a : Nat
  b : Nat

theorem St.ext {s g : St} (h1 : s.T = g.T) (h2 : s.A = g.A) (h3 : s.a = g.a) (h4 : s.b = g.b) :
    s = g := by
  cases s
  cases g
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- Size: terms below `N` plus assertions between terms below `N`. -/
def size (N : Nat) (s : St) : Nat :=
  cnt (fun i => ind (s.T i)) N + cnt2 (fun i j => ind (s.A i j)) N N

def St.addTerm (s : St) (t : Nat) : St :=
  { s with T := fun i => if i = t then true else s.T i }

def St.addAssertion (s : St) (x y : Nat) : St :=
  { s with A := fun i j => if i = x ∧ j = y then true else s.A i j }

/-- Containment: terms, assertions and names. -/
def Contains (s g : St) : Prop :=
  (∀ i, s.T i = true → g.T i = true) ∧ (∀ x y, s.A x y = true → g.A x y = true) ∧
    s.a = g.a ∧ s.b = g.b

/-- No assertion of a term to itself. -/
def Legal (g : St) : Prop := ∀ x, g.A x x = false

/-- Bounded support and assertions between present terms. -/
def Wf (N : Nat) (g : St) : Prop :=
  (∀ i, g.T i = true → i < N) ∧ (∀ x y, g.A x y = true → g.T x = true ∧ g.T y = true)

/-- Assertions between present terms only. -/
def Closed (s : St) : Prop := ∀ x y, s.A x y = true → s.T x = true ∧ s.T y = true

/-- One additions-only step inside the bound `N`. -/
inductive Step (N : Nat) : St → St → Prop where
  | addTerm (s : St) (t : Nat) (ht : t < N) (hn : s.T t = false) : Step N s (s.addTerm t)
  | addAssertion (s : St) (x y : Nat) (hx : x < N) (hy : y < N) (hxt : s.T x = true)
      (hyt : s.T y = true) (hxy : x ≠ y) (hn : s.A x y = false) :
      Step N s (s.addAssertion x y)

abbrev Reach (N : Nat) : St → St → Nat → Prop := Chain (Step N)

/-- Each step raises size by exactly one. -/
theorem step_size {N : Nat} {s t : St} (h : Step N s t) : size N t = size N s + 1 := by
  cases h with
  | addTerm t ht hn =>
    have e : cnt (fun i => ind ((s.addTerm t).T i)) N = cnt (fun i => ind (s.T i)) N + 1 :=
      cnt_bump (t := t) (fun i => by
        by_cases hi : i = t
        · subst hi
          show ind (if i = i then true else s.T i) = ind (s.T i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl, hn]
          rfl
        · show ind (if i = t then true else s.T i) = ind (s.T i) + (if i = t then 1 else 0)
          rw [if_neg hi, if_neg hi]
          rfl) ht
    unfold size
    rw [e]
    show _ + cnt2 (fun i j => ind (s.A i j)) N N = _
    omega
  | addAssertion x y hx hy hxt hyt hxy hn =>
    have e : cnt2 (fun i j => ind ((s.addAssertion x y).A i j)) N N
        = cnt2 (fun i j => ind (s.A i j)) N N + 1 :=
      cnt2_bump (x := x) (y := y) (fun i j => by
        by_cases hij : i = x ∧ j = y
        · obtain ⟨h1, h2⟩ := hij
          subst h1
          subst h2
          show ind (if i = i ∧ j = j then true else s.A i j)
            = ind (s.A i j) + (if i = i ∧ j = j then 1 else 0)
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, hn]
          rfl
        · show ind (if i = x ∧ j = y then true else s.A i j)
            = ind (s.A i j) + (if i = x ∧ j = y then 1 else 0)
          rw [if_neg hij, if_neg hij]
          rfl) hx hy
    unfold size
    rw [e]
    show cnt (fun i => ind (s.T i)) N + _ = _
    omega

theorem reach_size {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) :
    size N t = size N s + n :=
  chain_measure (size N) (fun _ _ st => step_size st) h

/-- Any two step sequences between the same two states have the same length. -/
theorem reach_length_unique {N : Nat} {s t : St} {n m : Nat} (h1 : Reach N s t n)
    (h2 : Reach N s t m) : n = m :=
  chain_length_unique (size N) (fun _ _ st => step_size st) h1 h2

/-- Reachability both ways forces zero steps and equality. -/
theorem reach_antisymm {N : Nat} {s t : St} {n m : Nat} (h1 : Reach N s t n)
    (h2 : Reach N t s m) : n = 0 ∧ m = 0 ∧ s = t :=
  chain_antisymm (size N) (fun _ _ st => step_size st) h1 h2

/-- No return: a state once left by a nonempty sequence is not reached again. -/
theorem reach_no_return {N : Nat} {s t : St} {n m : Nat} (h1 : Reach N s t n) (hn : 0 < n)
    (h2 : Reach N t s m) : False :=
  chain_no_return (size N) (fun _ _ st => step_size st) h1 hn h2

theorem contains_refl (s : St) : Contains s s := ⟨fun _ h => h, fun _ _ h => h, rfl, rfl⟩

theorem contains_trans {s t u : St} (h1 : Contains s t) (h2 : Contains t u) : Contains s u :=
  ⟨fun i h => h2.1 i (h1.1 i h), fun x y h => h2.2.1 x y (h1.2.1 x y h),
    h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem step_contains {N : Nat} {s t : St} (h : Step N s t) : Contains s t := by
  cases h with
  | addTerm t ht hn =>
    refine ⟨fun i hi => ?_, fun _ _ h => h, rfl, rfl⟩
    show (if i = t then true else s.T i) = true
    by_cases e : i = t
    · rw [if_pos e]
    · rw [if_neg e]
      exact hi
  | addAssertion x y hx hy hxt hyt hxy hn =>
    refine ⟨fun _ h => h, fun i j hij => ?_, rfl, rfl⟩
    show (if i = x ∧ j = y then true else s.A i j) = true
    by_cases e : i = x ∧ j = y
    · rw [if_pos e]
    · rw [if_neg e]
      exact hij

/-- Whatever is reached contains the start. -/
theorem reach_contains {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) : Contains s t := by
  induction h with
  | refl => exact contains_refl _
  | step _ st ih => exact contains_trans ih (step_contains st)

theorem step_legal {N : Nat} {s t : St} (h : Step N s t) (hs : Legal s) : Legal t := by
  cases h with
  | addTerm t ht hn => exact hs
  | addAssertion x y hx hy hxt hyt hxy hn =>
    intro z
    show (if z = x ∧ z = y then true else s.A z z) = false
    by_cases e : z = x ∧ z = y
    · exact absurd (e.1.symm.trans e.2) hxy
    · rw [if_neg e]
      exact hs z

theorem step_closed {N : Nat} {s t : St} (h : Step N s t) (hs : Closed s) : Closed t := by
  cases h with
  | addTerm t ht hn =>
    intro x y hxy
    obtain ⟨h1, h2⟩ := hs x y hxy
    refine ⟨?_, ?_⟩
    · show (if x = t then true else s.T x) = true
      by_cases e : x = t
      · rw [if_pos e]
      · rw [if_neg e]
        exact h1
    · show (if y = t then true else s.T y) = true
      by_cases e : y = t
      · rw [if_pos e]
      · rw [if_neg e]
        exact h2
  | addAssertion x y hx hy hxt hyt hxy hn =>
    intro i j hij
    show s.T i = true ∧ s.T j = true
    by_cases e : i = x ∧ j = y
    · obtain ⟨e1, e2⟩ := e
      subst e1
      subst e2
      exact ⟨hxt, hyt⟩
    · have h' : s.A i j = true := by
        have h2 : (if i = x ∧ j = y then true else s.A i j) = true := hij
        rw [if_neg e] at h2
        exact h2
      exact hs i j h'

theorem reach_legal {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) (hs : Legal s) :
    Legal t := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact step_legal st ih

theorem reach_closed {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n) (hs : Closed s) :
    Closed t := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact step_closed st ih

theorem contains_size_le {N : Nat} {s g : St} (h : Contains s g) : size N s ≤ size N g :=
  Nat.add_le_add (cnt_mono (fun i _ => ind_le (h.1 i)))
    (cnt2_mono (fun i j _ _ => ind_le (h.2.1 i j)))

/-- From a contained state either the two are equal or one more step stays inside `g`. -/
theorem progress {N : Nat} {s g : St} (hc : Contains s g) (hl : Legal g) (hw : Wf N g) :
    s = g ∨ ∃ s', Step N s s' ∧ Contains s' g := by
  cases hm : anyLt (fun i => g.T i && !s.T i) N with
  | true =>
    obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hm
    obtain ⟨hgi, hsi⟩ := and_not_true hf
    refine Or.inr ⟨s.addTerm i, Step.addTerm s i hi hsi, ?_, fun x y h => hc.2.1 x y h,
      hc.2.2.1, hc.2.2.2⟩
    intro j hj
    have hj' : (if j = i then true else s.T j) = true := hj
    by_cases e : j = i
    · rw [e]
      exact hgi
    · rw [if_neg e] at hj'
      exact hc.1 j hj'
  | false =>
    have hT : s.T = g.T := by
      funext i
      rcases Nat.lt_or_ge i N with hi | hi
      · exact bool_eq_of (hc.1 i) (anyLt_false hm hi)
      · have h1 : s.T i = false := by
          cases e : s.T i with
          | false => rfl
          | true => exact absurd (hw.1 i (hc.1 i e)) (by omega)
        have h2 : g.T i = false := by
          cases e : g.T i with
          | false => rfl
          | true => exact absurd (hw.1 i e) (by omega)
        rw [h1, h2]
    cases hm2 : anyLt (fun x => anyLt (fun y => g.A x y && !s.A x y) N) N with
    | true =>
      obtain ⟨x, hx, hfx⟩ := anyLt_eq_true.1 hm2
      obtain ⟨y, hy, hfy⟩ := anyLt_eq_true.1 hfx
      obtain ⟨hgxy, hsxy⟩ := and_not_true hfy
      have hcl := hw.2 x y hgxy
      have hxy : x ≠ y := by
        intro e
        subst e
        have := hl x
        rw [this] at hgxy
        cases hgxy
      refine Or.inr ⟨s.addAssertion x y,
        Step.addAssertion s x y hx hy (by rw [hT]; exact hcl.1) (by rw [hT]; exact hcl.2)
          hxy hsxy, ⟨fun i h => ?_, fun i j h => ?_, hc.2.2.1, hc.2.2.2⟩⟩
      · exact hc.1 i h
      · have h' : (if i = x ∧ j = y then true else s.A i j) = true := h
        by_cases e : i = x ∧ j = y
        · obtain ⟨e1, e2⟩ := e
          subst e1
          subst e2
          exact hgxy
        · rw [if_neg e] at h'
          exact hc.2.1 i j h'
    | false =>
      have hA : s.A = g.A := by
        funext x y
        rcases Nat.lt_or_ge x N with hx | hx
        · rcases Nat.lt_or_ge y N with hy | hy
          · have h1 := anyLt_false (anyLt_false hm2 hx) hy
            exact bool_eq_of (hc.2.1 x y) h1
          · have h1 : s.A x y = false := by
              cases e : s.A x y with
              | false => rfl
              | true => exact absurd (hw.1 y (hw.2 x y (hc.2.1 x y e)).2) (by omega)
            have h2 : g.A x y = false := by
              cases e : g.A x y with
              | false => rfl
              | true => exact absurd (hw.1 y (hw.2 x y e).2) (by omega)
            rw [h1, h2]
        · have h1 : s.A x y = false := by
            cases e : s.A x y with
            | false => rfl
            | true => exact absurd (hw.1 x (hw.2 x y (hc.2.1 x y e)).1) (by omega)
          have h2 : g.A x y = false := by
            cases e : g.A x y with
            | false => rfl
            | true => exact absurd (hw.1 x (hw.2 x y e).1) (by omega)
          rw [h1, h2]
      exact Or.inl (St.ext hT hA hc.2.2.1 hc.2.2.2)

theorem reach_of_contains_aux {N : Nat} {g : St} (hl : Legal g) (hw : Wf N g) :
    ∀ d s, Contains s g → size N g ≤ size N s + d → ∃ n, Reach N s g n := by
  intro d
  induction d with
  | zero =>
    intro s hc hs
    rcases progress hc hl hw with h | ⟨s', hst, hc'⟩
    · rw [h]
      exact ⟨0, Chain.refl g⟩
    · exfalso
      have h1 := step_size hst
      have h2 := contains_size_le (N := N) hc'
      omega
  | succ d ih =>
    intro s hc hs
    rcases progress hc hl hw with h | ⟨s', hst, hc'⟩
    · rw [h]
      exact ⟨0, Chain.refl g⟩
    · have h1 := step_size hst
      obtain ⟨n, hn⟩ := ih s' hc' (by omega)
      exact ⟨1 + n, Chain.trans (Chain.step (Chain.refl s) hst) hn⟩

/-- A legal state with bounded support and closed assertions that contains `s` is reachable. -/
theorem reach_of_contains {N : Nat} {s g : St} (hc : Contains s g) (hl : Legal g)
    (hw : Wf N g) : ∃ n, Reach N s g n :=
  reach_of_contains_aux hl hw (size N g) s hc (Nat.le_add_left _ _)

/-- Reachability is containment, both directions. -/
theorem reach_iff_contains {N : Nat} {s g : St} (hl : Legal g) (hw : Wf N g) :
    (∃ n, Reach N s g n) ↔ Contains s g :=
  ⟨fun ⟨_, h⟩ => reach_contains h, fun h => reach_of_contains h hl hw⟩

/-- The number of steps is the size difference: a sequence of `n` steps exists iff `g`
contains `s` and `n` is the size difference. -/
theorem reach_iff_contains_size {N : Nat} {s g : St} {n : Nat} (hl : Legal g) (hw : Wf N g) :
    Reach N s g n ↔ Contains s g ∧ size N g = size N s + n := by
  constructor
  · intro h
    exact ⟨reach_contains h, reach_size h⟩
  · rintro ⟨hc, hs⟩
    obtain ⟨m, hm⟩ := reach_of_contains hc hl hw
    have e := reach_size hm
    have : m = n := by omega
    subst this
    exact hm

/-- Exact cost: reaching `g` from `s` takes one fixed number of steps, attained, and every
additions-only sequence has it. -/
theorem exact_length {N : Nat} {s g : St} (hc : Contains s g) (hl : Legal g) (hw : Wf N g) :
    ∃ n, Reach N s g n ∧ n + size N s = size N g ∧ ∀ m, Reach N s g m → m = n := by
  obtain ⟨n, hn⟩ := reach_of_contains hc hl hw
  have e := reach_size hn
  exact ⟨n, hn, by omega, fun m hm => reach_length_unique hm hn⟩

/-! ## Fourth seed: counted assertions -/

/-- A counted state: terms, multiplicities of ordered pairs, two names. -/
structure MSt where
  T : Nat → Bool
  M : Nat → Nat → Nat
  a : Nat
  b : Nat

theorem MSt.ext {s g : MSt} (h1 : s.T = g.T) (h2 : s.M = g.M) (h3 : s.a = g.a)
    (h4 : s.b = g.b) : s = g := by
  cases s
  cases g
  cases h1
  cases h2
  cases h3
  cases h4
  rfl

/-- Size: terms below `N` plus multiplicity mass on pairs below `N`. -/
def size4 (N : Nat) (s : MSt) : Nat :=
  cnt (fun i => ind (s.T i)) N + cnt2 s.M N N

def MSt.addTerm (s : MSt) (t : Nat) : MSt :=
  { s with T := fun i => if i = t then true else s.T i }

def MSt.raise (s : MSt) (x y : Nat) : MSt :=
  { s with M := fun i j => if i = x ∧ j = y then s.M i j + 1 else s.M i j }

/-- Counted containment: terms, multiplicities pointwise, names. -/
def Contains4 (s g : MSt) : Prop :=
  (∀ i, s.T i = true → g.T i = true) ∧ (∀ x y, s.M x y ≤ g.M x y) ∧ s.a = g.a ∧ s.b = g.b

def Legal4 (g : MSt) : Prop := ∀ x, g.M x x = 0

def Wf4 (N : Nat) (g : MSt) : Prop :=
  (∀ i, g.T i = true → i < N) ∧ (∀ x y, g.M x y ≠ 0 → g.T x = true ∧ g.T y = true)

def Closed4 (s : MSt) : Prop := ∀ x y, s.M x y ≠ 0 → s.T x = true ∧ s.T y = true

/-- One counted step inside the bound: a new term, or one more copy of an assertion between
two present distinct terms (a copy may repeat an assertion already present). -/
inductive Step4 (N : Nat) : MSt → MSt → Prop where
  | addTerm (s : MSt) (t : Nat) (ht : t < N) (hn : s.T t = false) : Step4 N s (s.addTerm t)
  | raise (s : MSt) (x y : Nat) (hx : x < N) (hy : y < N) (hxt : s.T x = true)
      (hyt : s.T y = true) (hxy : x ≠ y) : Step4 N s (s.raise x y)

abbrev Reach4 (N : Nat) : MSt → MSt → Nat → Prop := Chain (Step4 N)

theorem step4_size {N : Nat} {s t : MSt} (h : Step4 N s t) : size4 N t = size4 N s + 1 := by
  cases h with
  | addTerm t ht hn =>
    have e : cnt (fun i => ind ((s.addTerm t).T i)) N = cnt (fun i => ind (s.T i)) N + 1 :=
      cnt_bump (t := t) (fun i => by
        by_cases hi : i = t
        · subst hi
          show ind (if i = i then true else s.T i) = ind (s.T i) + (if i = i then 1 else 0)
          rw [if_pos rfl, if_pos rfl, hn]
          rfl
        · show ind (if i = t then true else s.T i) = ind (s.T i) + (if i = t then 1 else 0)
          rw [if_neg hi, if_neg hi]
          rfl) ht
    unfold size4
    rw [e]
    show _ + cnt2 s.M N N = _
    omega
  | raise x y hx hy hxt hyt hxy =>
    have e : cnt2 (s.raise x y).M N N = cnt2 s.M N N + 1 :=
      cnt2_bump (x := x) (y := y) (fun i j => by
        by_cases hij : i = x ∧ j = y
        · show (if i = x ∧ j = y then s.M i j + 1 else s.M i j)
            = s.M i j + (if i = x ∧ j = y then 1 else 0)
          rw [if_pos hij, if_pos hij]
        · show (if i = x ∧ j = y then s.M i j + 1 else s.M i j)
            = s.M i j + (if i = x ∧ j = y then 1 else 0)
          rw [if_neg hij, if_neg hij]
          rfl) hx hy
    unfold size4
    rw [e]
    show cnt (fun i => ind (s.T i)) N + _ = _
    omega

theorem reach4_size {N : Nat} {s t : MSt} {n : Nat} (h : Reach4 N s t n) :
    size4 N t = size4 N s + n :=
  chain_measure (size4 N) (fun _ _ st => step4_size st) h

theorem reach4_length_unique {N : Nat} {s t : MSt} {n m : Nat} (h1 : Reach4 N s t n)
    (h2 : Reach4 N s t m) : n = m :=
  chain_length_unique (size4 N) (fun _ _ st => step4_size st) h1 h2

theorem reach4_antisymm {N : Nat} {s t : MSt} {n m : Nat} (h1 : Reach4 N s t n)
    (h2 : Reach4 N t s m) : n = 0 ∧ m = 0 ∧ s = t :=
  chain_antisymm (size4 N) (fun _ _ st => step4_size st) h1 h2

theorem reach4_no_return {N : Nat} {s t : MSt} {n m : Nat} (h1 : Reach4 N s t n)
    (hn : 0 < n) (h2 : Reach4 N t s m) : False :=
  chain_no_return (size4 N) (fun _ _ st => step4_size st) h1 hn h2

theorem contains4_refl (s : MSt) : Contains4 s s :=
  ⟨fun _ h => h, fun _ _ => Nat.le_refl _, rfl, rfl⟩

theorem contains4_trans {s t u : MSt} (h1 : Contains4 s t) (h2 : Contains4 t u) :
    Contains4 s u :=
  ⟨fun i h => h2.1 i (h1.1 i h), fun x y => Nat.le_trans (h1.2.1 x y) (h2.2.1 x y),
    h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

theorem step4_contains {N : Nat} {s t : MSt} (h : Step4 N s t) : Contains4 s t := by
  cases h with
  | addTerm t ht hn =>
    refine ⟨fun i hi => ?_, fun _ _ => Nat.le_refl _, rfl, rfl⟩
    show (if i = t then true else s.T i) = true
    by_cases e : i = t
    · rw [if_pos e]
    · rw [if_neg e]
      exact hi
  | raise x y hx hy hxt hyt hxy =>
    refine ⟨fun _ h => h, fun i j => ?_, rfl, rfl⟩
    show s.M i j ≤ if i = x ∧ j = y then s.M i j + 1 else s.M i j
    by_cases e : i = x ∧ j = y
    · rw [if_pos e]
      omega
    · rw [if_neg e]
      exact Nat.le_refl _

/-- Whatever is reached contains the start: terms, names and multiplicities never fall. -/
theorem reach4_contains {N : Nat} {s t : MSt} {n : Nat} (h : Reach4 N s t n) :
    Contains4 s t := by
  induction h with
  | refl => exact contains4_refl _
  | step _ st ih => exact contains4_trans ih (step4_contains st)

/-- Multiplicities never fall along a sequence of counted steps. -/
theorem reach4_mult_le {N : Nat} {s t : MSt} {n : Nat} (h : Reach4 N s t n) (x y : Nat) :
    s.M x y ≤ t.M x y :=
  (reach4_contains h).2.1 x y

theorem step4_legal {N : Nat} {s t : MSt} (h : Step4 N s t) (hs : Legal4 s) : Legal4 t := by
  cases h with
  | addTerm t ht hn => exact hs
  | raise x y hx hy hxt hyt hxy =>
    intro z
    show (if z = x ∧ z = y then s.M z z + 1 else s.M z z) = 0
    by_cases e : z = x ∧ z = y
    · exact absurd (e.1.symm.trans e.2) hxy
    · rw [if_neg e]
      exact hs z

theorem step4_closed {N : Nat} {s t : MSt} (h : Step4 N s t) (hs : Closed4 s) : Closed4 t := by
  cases h with
  | addTerm t ht hn =>
    intro x y hxy
    obtain ⟨h1, h2⟩ := hs x y hxy
    refine ⟨?_, ?_⟩
    · show (if x = t then true else s.T x) = true
      by_cases e : x = t
      · rw [if_pos e]
      · rw [if_neg e]
        exact h1
    · show (if y = t then true else s.T y) = true
      by_cases e : y = t
      · rw [if_pos e]
      · rw [if_neg e]
        exact h2
  | raise x y hx hy hxt hyt hxy =>
    intro i j hij
    show s.T i = true ∧ s.T j = true
    by_cases e : i = x ∧ j = y
    · obtain ⟨e1, e2⟩ := e
      subst e1
      subst e2
      exact ⟨hxt, hyt⟩
    · apply hs i j
      have h2 : (if i = x ∧ j = y then s.M i j + 1 else s.M i j) ≠ 0 := hij
      rw [if_neg e] at h2
      exact h2

theorem reach4_legal {N : Nat} {s t : MSt} {n : Nat} (h : Reach4 N s t n) (hs : Legal4 s) :
    Legal4 t := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact step4_legal st ih

theorem reach4_closed {N : Nat} {s t : MSt} {n : Nat} (h : Reach4 N s t n)
    (hs : Closed4 s) : Closed4 t := by
  induction h with
  | refl => exact hs
  | step _ st ih => exact step4_closed st ih

theorem contains4_size_le {N : Nat} {s g : MSt} (h : Contains4 s g) :
    size4 N s ≤ size4 N g :=
  Nat.add_le_add (cnt_mono (fun i _ => ind_le (h.1 i))) (cnt2_mono (fun i j _ _ => h.2.1 i j))

theorem progress4 {N : Nat} {s g : MSt} (hc : Contains4 s g) (hl : Legal4 g) (hw : Wf4 N g) :
    s = g ∨ ∃ s', Step4 N s s' ∧ Contains4 s' g := by
  cases hm : anyLt (fun i => g.T i && !s.T i) N with
  | true =>
    obtain ⟨i, hi, hf⟩ := anyLt_eq_true.1 hm
    obtain ⟨hgi, hsi⟩ := and_not_true hf
    refine Or.inr ⟨s.addTerm i, Step4.addTerm s i hi hsi, ?_, fun x y => hc.2.1 x y,
      hc.2.2.1, hc.2.2.2⟩
    intro j hj
    have hj' : (if j = i then true else s.T j) = true := hj
    by_cases e : j = i
    · rw [e]
      exact hgi
    · rw [if_neg e] at hj'
      exact hc.1 j hj'
  | false =>
    have hT : s.T = g.T := by
      funext i
      rcases Nat.lt_or_ge i N with hi | hi
      · exact bool_eq_of (hc.1 i) (anyLt_false hm hi)
      · have h1 : s.T i = false := by
          cases e : s.T i with
          | false => rfl
          | true => exact absurd (hw.1 i (hc.1 i e)) (by omega)
        have h2 : g.T i = false := by
          cases e : g.T i with
          | false => rfl
          | true => exact absurd (hw.1 i e) (by omega)
        rw [h1, h2]
    cases hm2 : anyLt (fun x => anyLt (fun y => decide (s.M x y < g.M x y)) N) N with
    | true =>
      obtain ⟨x, hx, hfx⟩ := anyLt_eq_true.1 hm2
      obtain ⟨y, hy, hfy⟩ := anyLt_eq_true.1 hfx
      have hlt : s.M x y < g.M x y := of_decide_eq_true hfy
      have hne : g.M x y ≠ 0 := by omega
      have hcl := hw.2 x y hne
      have hxy : x ≠ y := by
        intro e
        subst e
        have := hl x
        omega
      refine Or.inr ⟨s.raise x y,
        Step4.raise s x y hx hy (by rw [hT]; exact hcl.1) (by rw [hT]; exact hcl.2) hxy,
        ⟨fun i h => hc.1 i h, fun i j => ?_, hc.2.2.1, hc.2.2.2⟩⟩
      show (if i = x ∧ j = y then s.M i j + 1 else s.M i j) ≤ g.M i j
      by_cases e : i = x ∧ j = y
      · obtain ⟨e1, e2⟩ := e
        subst e1
        subst e2
        rw [if_pos ⟨rfl, rfl⟩]
        omega
      · rw [if_neg e]
        exact hc.2.1 i j
    | false =>
      have hM : s.M = g.M := by
        funext x y
        rcases Nat.lt_or_ge x N with hx | hx
        · rcases Nat.lt_or_ge y N with hy | hy
          · have h1 := anyLt_false (anyLt_false hm2 hx) hy
            have h2 : ¬ (s.M x y < g.M x y) := of_decide_eq_false h1
            have h3 := hc.2.1 x y
            omega
          · have h2 : g.M x y = 0 := by
              apply Decidable.byContradiction
              intro hne
              exact absurd (hw.1 y (hw.2 x y hne).2) (by omega)
            have h3 := hc.2.1 x y
            omega
        · have h2 : g.M x y = 0 := by
            apply Decidable.byContradiction
            intro hne
            exact absurd (hw.1 x (hw.2 x y hne).1) (by omega)
          have h3 := hc.2.1 x y
          omega
      exact Or.inl (MSt.ext hT hM hc.2.2.1 hc.2.2.2)

theorem reach4_of_contains_aux {N : Nat} {g : MSt} (hl : Legal4 g) (hw : Wf4 N g) :
    ∀ d s, Contains4 s g → size4 N g ≤ size4 N s + d → ∃ n, Reach4 N s g n := by
  intro d
  induction d with
  | zero =>
    intro s hc hs
    rcases progress4 hc hl hw with h | ⟨s', hst, hc'⟩
    · rw [h]
      exact ⟨0, Chain.refl g⟩
    · exfalso
      have h1 := step4_size hst
      have h2 := contains4_size_le (N := N) hc'
      omega
  | succ d ih =>
    intro s hc hs
    rcases progress4 hc hl hw with h | ⟨s', hst, hc'⟩
    · rw [h]
      exact ⟨0, Chain.refl g⟩
    · have h1 := step4_size hst
      obtain ⟨n, hn⟩ := ih s' hc' (by omega)
      exact ⟨1 + n, Chain.trans (Chain.step (Chain.refl s) hst) hn⟩

theorem reach4_of_contains {N : Nat} {s g : MSt} (hc : Contains4 s g) (hl : Legal4 g)
    (hw : Wf4 N g) : ∃ n, Reach4 N s g n :=
  reach4_of_contains_aux hl hw (size4 N g) s hc (Nat.le_add_left _ _)

/-- Counted reachability is counted containment, both directions. -/
theorem reach4_iff_contains {N : Nat} {s g : MSt} (hl : Legal4 g) (hw : Wf4 N g) :
    (∃ n, Reach4 N s g n) ↔ Contains4 s g :=
  ⟨fun ⟨_, h⟩ => reach4_contains h, fun h => reach4_of_contains h hl hw⟩

theorem reach4_iff_contains_size {N : Nat} {s g : MSt} {n : Nat} (hl : Legal4 g)
    (hw : Wf4 N g) : Reach4 N s g n ↔ Contains4 s g ∧ size4 N g = size4 N s + n := by
  constructor
  · intro h
    exact ⟨reach4_contains h, reach4_size h⟩
  · rintro ⟨hc, hs⟩
    obtain ⟨m, hm⟩ := reach4_of_contains hc hl hw
    have e := reach4_size hm
    have : m = n := by omega
    subst this
    exact hm

/-- Exact cost of the counted seed: a fixed number of steps, attained, and every sequence
has it. -/
theorem exact_length4 {N : Nat} {s g : MSt} (hc : Contains4 s g) (hl : Legal4 g)
    (hw : Wf4 N g) :
    ∃ n, Reach4 N s g n ∧ n + size4 N s = size4 N g ∧ ∀ m, Reach4 N s g m → m = n := by
  obtain ⟨n, hn⟩ := reach4_of_contains hc hl hw
  have e := reach4_size hn
  exact ⟨n, hn, by omega, fun m hm => reach4_length_unique hm hn⟩

/-! ## Comparison on simple states -/

/-- Support of a counted state: the assertion is present iff its multiplicity is positive. -/
def supp (s : MSt) : St := ⟨s.T, fun x y => decide (0 < s.M x y), s.a, s.b⟩

/-- No assertion counted twice. -/
def Simple (s : MSt) : Prop := ∀ x y, s.M x y ≤ 1

/-- On a simple source, counted containment is containment of the supports. -/
theorem contains4_iff_contains {s t : MSt} (hs : Simple s) :
    Contains4 s t ↔ Contains (supp s) (supp t) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun x y h => ?_, h3, h4⟩
    have h' : 0 < s.M x y := of_decide_eq_true h
    exact decide_eq_true (Nat.lt_of_lt_of_le h' (h2 x y))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun x y => ?_, h3, h4⟩
    rcases Nat.eq_zero_or_pos (s.M x y) with h | h
    · omega
    · have h' := of_decide_eq_true (h2 x y (decide_eq_true h))
      have := hs x y
      omega

theorem size_supp {N : Nat} {t : MSt} (ht : Simple t) : size N (supp t) = size4 N t := by
  unfold size size4
  have e : cnt2 (fun i j => ind ((supp t).A i j)) N N = cnt2 t.M N N :=
    cnt2_congr (fun i j _ _ => by
      show cond (decide (0 < t.M i j)) 1 0 = t.M i j
      rcases Nat.eq_zero_or_pos (t.M i j) with h | h
      · rw [h]
        rfl
      · have e1 : t.M i j = 1 := by
          have := ht i j
          omega
        rw [e1]
        rfl)
  rw [e]
  rfl

theorem supp_legal {t : MSt} (h : Legal4 t) : Legal (supp t) := by
  intro x
  show decide (0 < t.M x x) = false
  rw [h x]
  rfl

theorem supp_wf {N : Nat} {t : MSt} (h : Wf4 N t) : Wf N (supp t) :=
  ⟨h.1, fun x y hxy => h.2 x y (by
    have h' : 0 < t.M x y := of_decide_eq_true hxy
    omega)⟩

/-- On simple legal closed targets, counted reachability equals third-seed reachability of the
supports, in the same number of steps. -/
theorem reach4_iff_reach {N : Nat} {s t : MSt} (hs : Simple s) (ht : Simple t)
    (hl : Legal4 t) (hw : Wf4 N t) (n : Nat) :
    Reach4 N s t n ↔ Reach N (supp s) (supp t) n := by
  rw [reach4_iff_contains_size hl hw,
    reach_iff_contains_size (supp_legal hl) (supp_wf hw), contains4_iff_contains hs,
    size_supp ht, size_supp hs]

/-! ## Fixtures -/

/-- Third-seed source of the example: term 0 below the bound 3, no assertions. -/
def s0 : St := ⟨fun i => decide (i < 1), fun _ _ => false, 0, 1⟩

/-- Third-seed target: terms 0 and 1 and the assertion (0, 1). -/
def g0 : St := ⟨fun i => decide (i < 2), fun x y => decide (x = 0 ∧ y = 1), 0, 1⟩

theorem s0_g0_contains : Contains s0 g0 :=
  ⟨fun i h => decide_eq_true (by have := of_decide_eq_true h; omega),
    (fun _ _ h => by cases h), rfl, rfl⟩

theorem g0_legal : Legal g0 := fun x => decide_eq_false (fun h => by omega)

theorem g0_wf : Wf 3 g0 :=
  ⟨fun i h => by have := of_decide_eq_true h; omega,
    fun x y h => by
      obtain ⟨h1, h2⟩ := of_decide_eq_true h
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩⟩

/-- The main theorems apply to a concrete pair: two steps, one more is not available. -/
theorem third_example : Reach 3 s0 g0 2 ∧ ¬ Reach 3 s0 g0 3 ∧ size 3 s0 = 1 ∧ size 3 g0 = 3 := by
  have hs : size 3 s0 = 1 := by decide
  have hg : size 3 g0 = 3 := by decide
  obtain ⟨n, hn, hsz, huniq⟩ := exact_length s0_g0_contains g0_legal g0_wf
  have hn2 : n = 2 := by omega
  subst hn2
  refine ⟨hn, fun h => ?_, hs, hg⟩
  have := huniq 3 h
  omega

/-- Counted source: terms 0 and 1, no multiplicity. -/
def m0 : MSt := ⟨fun i => decide (i < 2), fun _ _ => 0, 0, 1⟩

/-- Counted target: the pair (0, 1) counted twice. -/
def m1 : MSt := ⟨fun i => decide (i < 2), fun x y => if x = 0 ∧ y = 1 then 2 else 0, 0, 1⟩

theorem m0_m1_contains : Contains4 m0 m1 :=
  ⟨fun _ h => h, fun _ _ => Nat.zero_le _, rfl, rfl⟩

theorem m1_legal : Legal4 m1 := fun x => by
  show (if x = 0 ∧ x = 1 then 2 else 0) = 0
  rw [if_neg (fun h => by omega)]

theorem m1_wf : Wf4 3 m1 :=
  ⟨fun i h => by have := of_decide_eq_true h; omega,
    fun x y h => by
      have h' : (if x = 0 ∧ y = 1 then 2 else 0) ≠ 0 := h
      by_cases e : x = 0 ∧ y = 1
      · obtain ⟨h1, h2⟩ := e
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
      · rw [if_neg e] at h'
        exact absurd rfl h'⟩

/-- The counted main theorem applies to a concrete pair: the doubled pair takes two steps. -/
theorem counted_example :
    Reach4 3 m0 m1 2 ∧ ¬ Reach4 3 m0 m1 1 ∧ size4 3 m0 = 2 ∧ size4 3 m1 = 4 := by
  have hs : size4 3 m0 = 2 := by decide
  have hg : size4 3 m1 = 4 := by decide
  obtain ⟨n, hn, hsz, huniq⟩ := exact_length4 m0_m1_contains m1_legal m1_wf
  have hn2 : n = 2 := by omega
  subst hn2
  refine ⟨hn, fun h => ?_, hs, hg⟩
  have := huniq 1 h
  omega

/-- A doubled multiplicity: counted length two, while the supports are reached in one step by
the third seed. So simplicity of the target cannot be dropped from `reach4_iff_reach`. -/
theorem not_simple_length_differs :
    Reach4 3 m0 m1 2 ∧ ¬ Simple m1 ∧ Reach 3 (supp m0) (supp m1) 1 ∧
      ¬ Reach 3 (supp m0) (supp m1) 2 := by
  have hs0 : Simple m0 := fun _ _ => Nat.zero_le _
  refine ⟨counted_example.1, fun h => ?_, ?_, fun h => ?_⟩
  · have := h 0 1
    revert this
    decide
  · have e1 : size 3 (supp m1) = 3 := by decide
    have e2 : size 3 (supp m0) = 2 := by decide
    exact (reach_iff_contains_size (supp_legal m1_legal) (supp_wf m1_wf)).2
      ⟨(contains4_iff_contains hs0).1 m0_m1_contains, by omega⟩
  · have e := reach_size h
    have e1 : size 3 (supp m1) = 3 := by decide
    have e2 : size 3 (supp m0) = 2 := by decide
    omega

/-- A target with a loop assertion: it contains the source, is closed, is not legal, and is
not reachable. Legality cannot be dropped from `reach_iff_contains`. -/
def gLoop : St := ⟨fun i => decide (i < 2), fun x y => decide (x = 0 ∧ y = 0), 0, 1⟩

theorem loop_unreachable :
    Contains s0 gLoop ∧ Wf 3 gLoop ∧ ¬ Legal gLoop ∧ ¬ ∃ n, Reach 3 s0 gLoop n := by
  refine ⟨⟨fun i h => decide_eq_true (by have := of_decide_eq_true h; omega),
      (fun _ _ h => by cases h), rfl, rfl⟩,
    ⟨fun i h => by have := of_decide_eq_true h; omega,
      fun x y h => by
        obtain ⟨h1, h2⟩ := of_decide_eq_true h
        exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩⟩,
    fun h => by
      have := h 0
      revert this
      decide,
    fun ⟨n, hn⟩ => ?_⟩
  have hl : Legal s0 := fun _ => rfl
  have := reach_legal hn hl 0
  revert this
  decide

/-- A target with a dangling assertion: it contains the source and is legal, is not closed,
and is not reachable. Closure of assertions cannot be dropped from `reach_iff_contains`. -/
def gDangling : St := ⟨fun i => decide (i < 1), fun x y => decide (x = 0 ∧ y = 1), 0, 1⟩

theorem dangling_unreachable :
    Contains s0 gDangling ∧ Legal gDangling ∧ ¬ Closed gDangling ∧
      ¬ ∃ n, Reach 3 s0 gDangling n := by
  refine ⟨⟨fun i h => h, (fun _ _ h => by cases h), rfl, rfl⟩,
    fun x => decide_eq_false (fun h => by omega),
    fun h => by
      have := (h 0 1 rfl).2
      revert this
      decide,
    fun ⟨n, hn⟩ => ?_⟩
  have hc : Closed s0 := fun _ _ h => by cases h
  have := reach_closed hn hc 0 1 rfl
  have h2 := this.2
  revert h2
  decide

/-- Counted source for the negative fixtures: term 0, no multiplicity. -/
def n0 : MSt := ⟨fun i => decide (i < 1), fun _ _ => 0, 0, 1⟩

/-- Counted target with a loop. -/
def mLoop : MSt :=
  ⟨fun i => decide (i < 2), fun x y => if x = 0 ∧ y = 0 then 1 else 0, 0, 1⟩

theorem loop_unreachable4 :
    Contains4 n0 mLoop ∧ Wf4 3 mLoop ∧ ¬ Legal4 mLoop ∧ ¬ ∃ n, Reach4 3 n0 mLoop n := by
  refine ⟨⟨fun i h => decide_eq_true (by have := of_decide_eq_true h; omega),
      fun _ _ => Nat.zero_le _, rfl, rfl⟩,
    ⟨fun i h => by have := of_decide_eq_true h; omega,
      fun x y h => by
        have h' : (if x = 0 ∧ y = 0 then 1 else 0) ≠ 0 := h
        by_cases e : x = 0 ∧ y = 0
        · obtain ⟨h1, h2⟩ := e
          exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
        · rw [if_neg e] at h'
          exact absurd rfl h'⟩,
    fun h => by
      have := h 0
      revert this
      decide,
    fun ⟨n, hn⟩ => ?_⟩
  have hl : Legal4 n0 := fun _ => rfl
  have := reach4_legal hn hl 0
  revert this
  decide

/-- Counted target with a dangling assertion. -/
def mDangling : MSt :=
  ⟨fun i => decide (i < 1), fun x y => if x = 0 ∧ y = 1 then 1 else 0, 0, 1⟩

theorem dangling_unreachable4 :
    Contains4 n0 mDangling ∧ Legal4 mDangling ∧ ¬ Closed4 mDangling ∧
      ¬ ∃ n, Reach4 3 n0 mDangling n := by
  refine ⟨⟨fun i h => h, fun _ _ => Nat.zero_le _, rfl, rfl⟩,
    fun x => by
      show (if x = 0 ∧ x = 1 then 1 else 0) = 0
      rw [if_neg (fun h => by omega)],
    fun h => by
      have := (h 0 1 (by decide)).2
      revert this
      decide,
    fun ⟨n, hn⟩ => ?_⟩
  have hc : Closed4 n0 := fun _ _ h => absurd rfl h
  have := (reach4_closed hn hc 0 1 (by decide)).2
  revert this
  decide

/-- Source simple is needed: `ss` counts a pair twice, `tt` once; the supports are equal
(zero steps), but `ss` is not `tt`, so counted reachability in zero steps fails. -/
def ss : MSt := ⟨fun i => decide (i < 2), fun x y => if x = 0 ∧ y = 1 then 2 else 0, 0, 1⟩

def tt : MSt := ⟨fun i => decide (i < 2), fun x y => if x = 0 ∧ y = 1 then 1 else 0, 0, 1⟩

theorem source_simple_needed :
    Simple tt ∧ Legal4 tt ∧ Wf4 3 tt ∧ ¬ Simple ss ∧
      Reach 3 (supp ss) (supp tt) 0 ∧ ¬ Reach4 3 ss tt 0 := by
  have hsupp : supp ss = supp tt := by
    refine St.ext rfl ?_ rfl rfl
    funext x y
    show decide (0 < ss.M x y) = decide (0 < tt.M x y)
    by_cases e : x = 0 ∧ y = 1
    · have h1 : ss.M x y = 2 := if_pos e
      have h2 : tt.M x y = 1 := if_pos e
      rw [h1, h2]
      rfl
    · have h1 : ss.M x y = 0 := if_neg e
      have h2 : tt.M x y = 0 := if_neg e
      rw [h1, h2]
  refine ⟨fun x y => ?_, fun x => ?_, ⟨fun i h => ?_, fun x y h => ?_⟩, fun h => ?_, ?_,
    fun h => ?_⟩
  · show (if x = 0 ∧ y = 1 then 1 else 0) ≤ 1
    by_cases e : x = 0 ∧ y = 1
    · rw [if_pos e]
      exact Nat.le_refl _
    · rw [if_neg e]
      exact Nat.zero_le _
  · show (if x = 0 ∧ x = 1 then 1 else 0) = 0
    rw [if_neg (fun h => by omega)]
  · have := of_decide_eq_true h
    show i < 3
    omega
  · have h' : (if x = 0 ∧ y = 1 then 1 else 0) ≠ 0 := h
    by_cases e : x = 0 ∧ y = 1
    · obtain ⟨h1, h2⟩ := e
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
    · rw [if_neg e] at h'
      exact absurd rfl h'
  · have := h 0 1
    revert this
    decide
  · rw [hsupp]
    exact Chain.refl _
  · have e := h.eq_of_zero
    have := congrFun (congrFun (congrArg MSt.M e) 0) 1
    revert this
    decide

/-- Bound clause of `Wf` is needed: a term above the bound is contained, the target is legal
and closed, and it is not reachable. -/
def gBig : St := ⟨fun i => decide (i = 0 ∨ i = 5), fun _ _ => false, 0, 1⟩

theorem reach_bound {N : Nat} {s t : St} {n : Nat} (h : Reach N s t n)
    (hs : ∀ i, s.T i = true → i < N) : ∀ i, t.T i = true → i < N := by
  induction h with
  | refl => exact hs
  | step _ st ih =>
    cases st with
    | addTerm t ht hn =>
      intro i hi
      have hi' : (if i = t then true else _) = true := hi
      by_cases e : i = t
      · rw [e]
        exact ht
      · rw [if_neg e] at hi'
        exact ih i hi'
    | addAssertion x y hx hy hxt hyt hxy hn => exact ih

theorem big_term_unreachable :
    Contains s0 gBig ∧ Legal gBig ∧ Closed gBig ∧ ¬ Wf 3 gBig ∧
      ¬ ∃ n, Reach 3 s0 gBig n := by
  refine ⟨⟨fun i h => ?_, (fun _ _ h => by cases h), rfl, rfl⟩, fun _ => rfl,
    (fun _ _ h => by cases h), fun h => ?_, fun ⟨n, hn⟩ => ?_⟩
  · have := of_decide_eq_true h
    exact decide_eq_true (Or.inl (by omega))
  · have := h.1 5 (by decide)
    omega
  · have hb : ∀ i, s0.T i = true → i < 3 := fun i h => by
      have := of_decide_eq_true h
      omega
    have := reach_bound hn hb 5 (by decide)
    omega

/-- The legacy-style size, counting multiplicity only between present terms. -/
def restrictedSize (N : Nat) (s : MSt) : Nat :=
  cnt (fun i => ind (s.T i)) N +
    cnt2 (fun x y => if s.T x = true ∧ s.T y = true then s.M x y else 0) N N

/-- A state with off-term mass: adding the second term raises the restricted size by two, not
one. This is why the legacy statements of one-step size growth need well-formedness of the
source, and why the bounded-grid size used here needs none. -/
theorem restricted_size_jump :
    let s : MSt := ⟨fun i => decide (i < 1), fun x y => if x = 0 ∧ y = 1 then 1 else 0, 0, 1⟩
    restrictedSize 2 (s.addTerm 1) = restrictedSize 2 s + 2 := by
  decide

end WitnessedDifference.AdditiveReachContainment
