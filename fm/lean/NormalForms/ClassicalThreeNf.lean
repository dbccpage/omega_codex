import RelationalDecompositions

/-!
# ClassicalThreeNf — Constructive Codd/Zaniolo 3NF, EKNF Subsumption & `R(S,C,I)` Witness

AuthorityEffect: None. `certified_implies_authorized: false`.

Discharges canonical obligations:
- `obl.3nf.zaniolo_membership`: `codd_iff_zaniolo_3nf`, `codd_literal_iff_zaniolo_3nf`,
  and `codd_literal_iff_zaniolo_3nf_semantic` (plus `twoNF_implies_1nf`, `threeNF_implies_2nf`).
- `obl.eknf.subsumption_of_3nf`: `bcnf_implies_eknf`, `eknf_implies_3nf`, and
  `bcnf_implies_3nf_schema` via constructive FD left-hand-side minimization
  (`prune`, `prune_subset`, `prune_entails`, `prune_minimal_aux`, `minimize_fd_exists`).
- Strict 3NF-not-BCNF separation witness: `SciAttr` (`R(Student, Course, Instructor)` with
  `{(S, C) → I, I → C}` and candidate keys `{[S, C], [S, I]}`): `sci_is_3nf_zaniolo`,
  `sci_is_3nf_codd`, `sci_not_bcnf`.

Reuses list-set primitives and relational semantics from
`NormalForms.RelationalDecompositions` (`import RelationalDecompositions`, `import Init` only).
No Mathlib, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.ClassicalThreeNf

open NormalForms.RelationalDecompositions

/-! ## 1. Constructive List & Decidable Helpers -/

def anyB {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs =>
    match p x with
    | true => true
    | false => anyB p xs

theorem anyB_eq_true_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, anyB p xs = true ↔ ∃ x, memP x xs ∧ p x = true
  | [] => ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => False.elim h⟩
  | x :: xs => by
    unfold anyB
    cases hx : p x with
    | true =>
      exact ⟨fun _ => ⟨x, Or.inl rfl, hx⟩, fun _ => rfl⟩
    | false =>
      constructor
      · intro h
        match (anyB_eq_true_iff p xs).mp h with
        | ⟨y, hy, hpy⟩ => exact ⟨y, Or.inr hy, hpy⟩
      · intro ⟨y, hy, hpy⟩
        cases hy with
        | inl heq =>
          rw [heq, hx] at hpy
          exact Bool.noConfusion hpy
        | inr hmem =>
          exact (anyB_eq_true_iff p xs).mpr ⟨y, hmem, hpy⟩

def properSubsetP {α : Type} (xs ys : List α) : Prop :=
  subsetP xs ys ∧ ¬ subsetP ys xs

def properSubsetB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  match subsetB xs ys with
  | true =>
    match subsetB ys xs with
    | true => false
    | false => true
  | false => false

theorem properSubsetB_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    properSubsetB xs ys = true ↔ properSubsetP xs ys := by
  unfold properSubsetB properSubsetP
  cases h1 : subsetB xs ys with
  | false =>
    constructor
    · intro h; exact Bool.noConfusion h
    · intro ⟨hsub, _⟩
      have ht := (subsetB_eq_true_iff xs ys).mpr hsub
      rw [h1] at ht
      exact Bool.noConfusion ht
  | true =>
    cases h2 : subsetB ys xs with
    | true =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro ⟨_, hns⟩
        exact False.elim (hns ((subsetB_eq_true_iff ys xs).mp h2))
    | false =>
      constructor
      · intro _
        refine ⟨(subsetB_eq_true_iff xs ys).mp h1, fun hsub => ?_⟩
        have ht := (subsetB_eq_true_iff ys xs).mpr hsub
        rw [h2] at ht
        exact Bool.noConfusion ht
      · intro _; rfl

theorem exists_not_mem_of_not_subsetP {α : Type} [DecidableEq α] :
    ∀ (ys zs : List α), ¬ subsetP ys zs → ∃ y, memP y ys ∧ ¬ memP y zs
  | [], _, h => False.elim (h (fun _ ha => False.elim ha))
  | y :: ys, zs, h =>
    match hmem : memB y zs with
    | true =>
      have hy : memP y zs := (memB_eq_true_iff y zs).mp hmem
      have hrest : ¬ subsetP ys zs := fun hsub =>
        h (fun a ha =>
          match ha with
          | Or.inl heq => heq ▸ hy
          | Or.inr hmem' => hsub a hmem')
      match exists_not_mem_of_not_subsetP ys zs hrest with
      | ⟨w, hw1, hw2⟩ => ⟨w, Or.inr hw1, hw2⟩
    | false =>
      ⟨y, Or.inl rfl, fun hy =>
        Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff y zs).mpr hy))⟩

def removeElem {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys =>
    match decEq x y with
    | isTrue _ => removeElem x ys
    | isFalse _ => y :: removeElem x ys

theorem memP_removeElem {α : Type} [DecidableEq α] (a x : α) :
    ∀ xs : List α, memP a (removeElem x xs) ↔ memP a xs ∧ a ≠ x
  | [] => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | y :: ys => by
    unfold removeElem
    cases decEq x y with
    | isTrue hxy =>
      constructor
      · intro h
        match (memP_removeElem a x ys).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hay =>
          rw [hxy] at h2
          exact False.elim (h2 hay)
        | inr hmem => exact (memP_removeElem a x ys).mpr ⟨hmem, h2⟩
    | isFalse hxy =>
      constructor
      · intro h
        cases h with
        | inl hay =>
          exact ⟨Or.inl hay, fun hax => hxy (hax.symm.trans hay)⟩
        | inr hmem =>
          match (memP_removeElem a x ys).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl hay => exact Or.inl hay
        | inr hmem => exact Or.inr ((memP_removeElem a x ys).mpr ⟨hmem, h2⟩)

theorem removeElem_subset {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    subsetP (removeElem x xs) xs :=
  fun a ha => ((memP_removeElem a x xs).mp ha).1

theorem removeElem_mono {α : Type} [DecidableEq α] (x : α) {xs ys : List α}
    (hsub : subsetP xs ys) : subsetP (removeElem x xs) (removeElem x ys) := by
  intro a ha
  match (memP_removeElem a x xs).mp ha with
  | ⟨hax, hne⟩ => exact (memP_removeElem a x ys).mpr ⟨hsub a hax, hne⟩

theorem mono_false {Attr : Type} (p : List Attr → Bool)
    (hmono : ∀ u v, subsetP u v → p u = true → p v = true)
    {u v : List Attr} (hsub : subsetP u v) (hf : p v = false) : p u = false := by
  cases hu : p u with
  | false => rfl
  | true =>
    have hv := hmono u v hsub hu
    rw [hf] at hv
    exact Bool.noConfusion hv

/-! ## 2. Relvar Schema, Entailment, Keys & Closure -/

inductive DomainKind where
  | scalar
  | composite
  | relationValued
  deriving DecidableEq, Repr

structure DomainDecl (Val : Type) where
  kind : DomainKind
  admits : Val → Prop

structure RelvarSchema (Attr Val : Type) where
  heading : List Attr
  domainOf : Attr → DomainDecl Val
  candidateKeys : List (List Attr)
  fds : List (FD Attr)
  mvds : List (MVD Attr)
  jds : List (JD Attr)
  extraConstraints : List (Relation Attr Val → Prop)

def satisfiesDomains {Attr Val : Type} (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  ∀ t, memP t r → ∀ a, memP a S.heading → (S.domainOf a).admits (t a)

def satisfiesKeys {Attr Val : Type} (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  ∀ K, memP K S.candidateKeys → satisfiesFD r K S.heading

def isLegalInstance {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (r : Relation Attr Val) : Prop :=
  satisfiesDomains S r ∧
  satisfiesKeys S r ∧
  (∀ fd, memP fd S.fds → satisfiesFD r fd.lhs fd.rhs) ∧
  (∀ mvd, memP mvd S.mvds → satisfiesMVD S.heading r mvd.lhs mvd.rhs) ∧
  (∀ jd, memP jd S.jds → satisfiesJD S.heading r jd.comps) ∧
  (∀ c, memP c S.extraConstraints → c r)

def entailsSet {Attr : Type} (entails : List Attr → Attr → Prop)
    (X Y : List Attr) : Prop :=
  ∀ a, memP a Y → entails X a

def semanticEntails {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (X : List Attr) (A : Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesFD r X [A]

theorem semanticEntails_trans {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) {X Y : List Attr} {A : Attr}
    (hXY : entailsSet (semanticEntails S) X Y)
    (hYA : semanticEntails S Y A) :
    semanticEntails S X A := by
  intro r hr t1 t2 ht1 ht2 hX
  have hY : agreeOn Y t1 t2 := by
    intro b hb
    exact (hXY b hb r hr t1 t2 ht1 ht2 hX) b (Or.inl rfl)
  exact hYA r hr t1 t2 ht1 ht2 hY

def isSuperkey {Attr : Type} (keys : List (List Attr)) (X : List Attr) : Prop :=
  ∃ K, memP K keys ∧ subsetP K X

def isSuperkeyB {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (X : List Attr) : Bool :=
  anyB (fun K => subsetB K X) keys

theorem isSuperkeyB_eq_true_iff {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (X : List Attr) :
    isSuperkeyB keys X = true ↔ isSuperkey keys X := by
  unfold isSuperkeyB isSuperkey
  constructor
  · intro h
    match (anyB_eq_true_iff (fun K => subsetB K X) keys).mp h with
    | ⟨K, hK, hsub⟩ => exact ⟨K, hK, (subsetB_eq_true_iff K X).mp hsub⟩
  · intro ⟨K, hK, hsub⟩
    exact (anyB_eq_true_iff (fun K => subsetB K X) keys).mpr
      ⟨K, hK, (subsetB_eq_true_iff K X).mpr hsub⟩

def isPrime {Attr : Type} (keys : List (List Attr)) (A : Attr) : Prop :=
  ∃ K, memP K keys ∧ memP A K

def isPrimeB {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (A : Attr) : Bool :=
  anyB (fun K => memB A K) keys

theorem isPrimeB_eq_true_iff {Attr : Type} [DecidableEq Attr]
    (keys : List (List Attr)) (A : Attr) :
    isPrimeB keys A = true ↔ isPrime keys A := by
  unfold isPrimeB isPrime
  constructor
  · intro h
    match (anyB_eq_true_iff (fun K => memB A K) keys).mp h with
    | ⟨K, hK, hmem⟩ => exact ⟨K, hK, (memB_eq_true_iff A K).mp hmem⟩
  · intro ⟨K, hK, hmem⟩
    exact (anyB_eq_true_iff (fun K => memB A K) keys).mpr
      ⟨K, hK, (memB_eq_true_iff A K).mpr hmem⟩

def CandidateKeysValid {Attr : Type} (H : List Attr) (keys : List (List Attr)) : Prop :=
  (∃ K, memP K keys) ∧
  (∀ K, memP K keys → subsetP K H) ∧
  (∀ K1 K2, memP K1 keys → memP K2 keys → ¬ properSubsetP K1 K2)

def fdClosureStep {Attr : Type} [DecidableEq Attr] : List (FD Attr) → List Attr → List Attr
  | [], acc => acc
  | fd :: rest, acc =>
    let next :=
      match subsetB fd.lhs acc with
      | true => acc ++ fd.rhs
      | false => acc
    fdClosureStep rest next

theorem fdClosureStep_mono {Attr : Type} [DecidableEq Attr] :
    ∀ (fds : List (FD Attr)) (acc1 acc2 : List Attr),
      subsetP acc1 acc2 → subsetP (fdClosureStep fds acc1) (fdClosureStep fds acc2)
  | [], _, _, hsub => hsub
  | fd :: rest, acc1, acc2, hsub => by
    unfold fdClosureStep
    cases h1 : subsetB fd.lhs acc1 with
    | true =>
      have hsub1 : subsetP fd.lhs acc1 := (subsetB_eq_true_iff fd.lhs acc1).mp h1
      have hsub2 : subsetP fd.lhs acc2 := subsetP_trans hsub1 hsub
      have h2 : subsetB fd.lhs acc2 = true := (subsetB_eq_true_iff fd.lhs acc2).mpr hsub2
      rw [h2]
      apply fdClosureStep_mono rest
      intro a ha
      cases (memP_append a acc1 fd.rhs).mp ha with
      | inl h => exact (memP_append a acc2 fd.rhs).mpr (Or.inl (hsub a h))
      | inr h => exact (memP_append a acc2 fd.rhs).mpr (Or.inr h)
    | false =>
      cases subsetB fd.lhs acc2 with
      | true =>
        apply fdClosureStep_mono rest
        intro a ha
        exact (memP_append a acc2 fd.rhs).mpr (Or.inl (hsub a ha))
      | false =>
        exact fdClosureStep_mono rest acc1 acc2 hsub

def fdClosureFuel {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) : Nat → List Attr → List Attr
  | 0, acc => acc
  | n + 1, acc => fdClosureFuel fds n (fdClosureStep fds acc)

theorem fdClosureFuel_mono {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) :
    ∀ (n : Nat) (acc1 acc2 : List Attr),
      subsetP acc1 acc2 → subsetP (fdClosureFuel fds n acc1) (fdClosureFuel fds n acc2)
  | 0, _, _, hsub => hsub
  | n + 1, acc1, acc2, hsub =>
    fdClosureFuel_mono fds n _ _ (fdClosureStep_mono fds acc1 acc2 hsub)

def fdClosure {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) : List Attr :=
  fdClosureFuel fds fds.length X

def fdEntailsAttrB {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Bool :=
  memB A (fdClosure fds X)

def fdEntailsAttrP {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Prop :=
  fdEntailsAttrB fds X A = true

def fdEntailsSetP {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X Y : List Attr) : Prop :=
  subsetP Y (fdClosure fds X)

theorem fdEntailsAttrB_mono {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (A : Attr) {X1 X2 : List Attr}
    (hsub : subsetP X1 X2) (h1 : fdEntailsAttrB fds X1 A = true) :
    fdEntailsAttrB fds X2 A = true := by
  unfold fdEntailsAttrB fdClosure at *
  have hm := (memB_eq_true_iff A _).mp h1
  have hmono := fdClosureFuel_mono fds fds.length X1 X2 hsub
  exact (memB_eq_true_iff A _).mpr (hmono A hm)

/-! ## 3. Constructive FD Determinant Minimization -/

def prune {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    List Attr → List Attr → List Attr
  | [], cur => cur
  | x :: rest, cur =>
    match entailsB (removeElem x cur) A with
    | true => prune entailsB A rest (removeElem x cur)
    | false => prune entailsB A rest cur

theorem prune_subset {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    ∀ (cs cur : List Attr), subsetP (prune entailsB A cs cur) cur
  | [], cur => subsetP_refl cur
  | x :: rest, cur => by
    unfold prune
    cases entailsB (removeElem x cur) A with
    | true =>
      exact subsetP_trans (prune_subset entailsB A rest (removeElem x cur))
        (removeElem_subset x cur)
    | false =>
      exact prune_subset entailsB A rest cur

theorem prune_entails {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr) :
    ∀ (cs cur : List Attr),
      entailsB cur A = true → entailsB (prune entailsB A cs cur) A = true
  | [], _, h => h
  | x :: rest, cur, h => by
    unfold prune
    cases hd : entailsB (removeElem x cur) A with
    | true => exact prune_entails entailsB A rest (removeElem x cur) hd
    | false => exact prune_entails entailsB A rest cur h

theorem prune_minimal_aux {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr)
    (hmono : ∀ u v, subsetP u v → entailsB u A = true → entailsB v A = true) :
    ∀ (cs cur : List Attr),
      (∀ y, memP y cur → ¬ memP y cs → entailsB (removeElem y cur) A = false) →
      ∀ y, memP y (prune entailsB A cs cur) →
        entailsB (removeElem y (prune entailsB A cs cur)) A = false
  | [], cur, hinv, y, hy => hinv y hy (fun h => False.elim h)
  | x :: rest, cur, hinv, y, hy => by
    unfold prune at hy ⊢
    cases hd : entailsB (removeElem x cur) A with
    | true =>
      rw [hd] at hy
      apply prune_minimal_aux entailsB A hmono rest (removeElem x cur) _ y hy
      intro z hz hnr
      match (memP_removeElem z x cur).mp hz with
      | ⟨hzcur, hzx⟩ =>
        have hnc : ¬ memP z (x :: rest) := fun hm => hm.elim hzx hnr
        have hf : entailsB (removeElem z cur) A = false := hinv z hzcur hnc
        exact mono_false (fun u => entailsB u A) hmono
          (removeElem_mono z (removeElem_subset x cur)) hf
    | false =>
      rw [hd] at hy
      apply prune_minimal_aux entailsB A hmono rest cur _ y hy
      intro z hzcur hnr
      cases decEq z x with
      | isTrue hzx => rw [hzx]; exact hd
      | isFalse hzx => exact hinv z hzcur (fun hm => hm.elim hzx hnr)

theorem minimize_fd_exists {Attr : Type} [DecidableEq Attr]
    (entailsB : List Attr → Attr → Bool) (A : Attr)
    (hmono : ∀ u v, subsetP u v → entailsB u A = true → entailsB v A = true)
    (X : List Attr) (hX : entailsB X A = true) :
    ∃ Y : List Attr,
      subsetP Y X ∧
      entailsB Y A = true ∧
      ∀ Z : List Attr, properSubsetP Z Y → ¬ (entailsB Z A = true) := by
  let Y := prune entailsB A X X
  refine ⟨Y, prune_subset entailsB A X X, prune_entails entailsB A X X hX, ?_⟩
  intro Z ⟨hZY, hnYZ⟩ hZ
  match exists_not_mem_of_not_subsetP Y Z hnYZ with
  | ⟨y, hyY, hnyZ⟩ =>
    have hZsub : subsetP Z (removeElem y Y) := by
      intro a haZ
      refine (memP_removeElem a y Y).mpr ⟨hZY a haZ, ?_⟩
      intro hay
      rw [hay] at haZ
      exact hnyZ haZ
    have hrem_true : entailsB (removeElem y Y) A = true := hmono Z _ hZsub hZ
    have hrem_false : entailsB (removeElem y Y) A = false :=
      prune_minimal_aux entailsB A hmono X X (fun _ h1 h2 => False.elim (h2 h1)) y hyY
    rw [hrem_false] at hrem_true
    exact Bool.noConfusion hrem_true

/-! ## 4. Classical 1NF, 2NF, Codd/Zaniolo 3NF, EKNF & BCNF -/

structure Is1NF {Attr Val : Type} (S : RelvarSchema Attr Val) : Prop where
  allScalar : ∀ a, memP a S.heading → (S.domainOf a).kind = DomainKind.scalar
  keysValid : CandidateKeysValid S.heading S.candidateKeys

structure Is2NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  noPartialDep :
    ∀ K K' : List Attr, ∀ A : Attr,
      memP K S.candidateKeys →
      properSubsetP K' K →
      memP A S.heading →
      ¬ isPrime S.candidateKeys A →
      ¬ fdEntailsAttrP S.fds K' A

theorem twoNF_implies_1nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is2NF S) : Is1NF S :=
  h.base1NF

/-- Codd 3NF formulated with explicit non-superkey exclusion (`¬ isSuperkey`). -/
structure Is3NF_Codd {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base2NF : Is2NF S
  noTransitiveDep :
    ∀ K X : List Attr, ∀ A : Attr,
      memP K S.candidateKeys →
      subsetP X S.heading →
      memP A S.heading →
      fdEntailsSetP S.fds K X →
      fdEntailsAttrP S.fds X A →
      ¬ isSuperkey S.candidateKeys X →
      ¬ memP A K →
      ¬ memP A X →
      isPrime S.candidateKeys A

/-- Literal Codd 3NF parameterized over an arbitrary entailment relation `entails`:
    no non-prime attribute is transitively dependent on any candidate key `K`
    via a set `X` that does not determine `K` (`¬ entailsSet entails X K`). -/
structure Is3NF_CoddLiteral {Attr Val : Type}
    (S : RelvarSchema Attr Val) (entails : List Attr → Attr → Prop) : Prop where
  base1NF : Is1NF S
  noTransitiveDep :
    ∀ K X : List Attr, ∀ A : Attr,
      memP K S.candidateKeys →
      subsetP X S.heading →
      memP A S.heading →
      entailsSet entails K X →
      entails X A →
      ¬ entailsSet entails X K →
      ¬ memP A K →
      ¬ memP A X →
      isPrime S.candidateKeys A

/-- Zaniolo 3NF (1982) over an arbitrary entailment relation `entails`. -/
structure Is3NF_ZanioloRel {Attr Val : Type}
    (S : RelvarSchema Attr Val) (entails : List Attr → Attr → Prop) : Prop where
  base1NF : Is1NF S
  superkeyOrPrime :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      entails X A →
      isSuperkey S.candidateKeys X ∨ isPrime S.candidateKeys A

/-- Zaniolo 3NF (1982) instantiated at decidable FD closure `fdEntailsAttrP S.fds`. -/
structure Is3NF_Zaniolo {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  superkeyOrPrime :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X ∨ isPrime S.candidateKeys A

theorem threeNF_implies_2nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is3NF_Zaniolo S) : Is2NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro K K' A hK hprop hAH hnp hdep
  have hKH : subsetP K S.heading := h.base1NF.keysValid.2.1 K hK
  have hK'H : subsetP K' S.heading := subsetP_trans hprop.1 hKH
  have hAnK' : ¬ memP A K' := fun hmem => hnp ⟨K, hK, hprop.1 A hmem⟩
  cases h.superkeyOrPrime K' A hK'H hAH hAnK' hdep with
  | inr hp => exact hnp hp
  | inl hsk =>
    match hsk with
    | ⟨K2, hK2, hK2K'⟩ =>
      have hK2K : properSubsetP K2 K := by
        refine ⟨subsetP_trans hK2K' hprop.1, fun hKK2 => ?_⟩
        exact hprop.2 (subsetP_trans hKK2 hK2K')
      exact h.base1NF.keysValid.2.2 K2 K hK2 hK hK2K

/-- Equivalence of `Is3NF_Codd` and `Is3NF_Zaniolo` under key determination
    (discharging the syntactic form of `obl.3nf.zaniolo_membership`). -/
theorem codd_iff_zaniolo_3nf {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val)
    (hKeyDet : ∀ K, memP K S.candidateKeys → fdEntailsSetP S.fds K S.heading) :
    Is3NF_Codd S ↔ Is3NF_Zaniolo S := by
  constructor
  · intro hCodd
    refine ⟨hCodd.base2NF.base1NF, ?_⟩
    intro X A hXH hAH hAnX hdep
    cases hsk : isSuperkeyB S.candidateKeys X with
    | true => exact Or.inl ((isSuperkeyB_eq_true_iff S.candidateKeys X).mp hsk)
    | false =>
      have hnsk : ¬ isSuperkey S.candidateKeys X := fun h =>
        Bool.noConfusion (hsk.symm.trans ((isSuperkeyB_eq_true_iff S.candidateKeys X).mpr h))
      cases hpr : isPrimeB S.candidateKeys A with
      | true => exact Or.inr ((isPrimeB_eq_true_iff S.candidateKeys A).mp hpr)
      | false =>
        have hnp : ¬ isPrime S.candidateKeys A := fun h =>
          Bool.noConfusion (hpr.symm.trans ((isPrimeB_eq_true_iff S.candidateKeys A).mpr h))
        match hCodd.base2NF.base1NF.keysValid.1 with
        | ⟨K, hK⟩ =>
          have hKX : fdEntailsSetP S.fds K X := subsetP_trans hXH (hKeyDet K hK)
          have hAnK : ¬ memP A K := fun hmem => hnp ⟨K, hK, hmem⟩
          exact Or.inr (hCodd.noTransitiveDep K X A hK hXH hAH hKX hdep hnsk hAnK hAnX)
  · intro hZan
    refine ⟨threeNF_implies_2nf hZan, ?_⟩
    intro K X A _ hXH hAH _ hdep hnsk _ hAnX
    cases hZan.superkeyOrPrime X A hXH hAH hAnX hdep with
    | inl hsk => exact False.elim (hnsk hsk)
    | inr hp => exact hp

/-- Equivalence of literal Codd 3NF (`¬ entailsSet entails X K`) and Zaniolo 3NF
    for any entailment relation with key determination and complete candidate-key
    characterization (discharging `obl.3nf.zaniolo_membership`). -/
theorem codd_literal_iff_zaniolo_3nf {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val)
    (entails : List Attr → Attr → Prop)
    (hKeyDet : ∀ K, memP K S.candidateKeys → entailsSet entails K S.heading)
    (hSKComplete :
      ∀ X, subsetP X S.heading →
        (∃ K, memP K S.candidateKeys ∧ entailsSet entails X K) →
        isSuperkey S.candidateKeys X)
    (hSupDet :
      ∀ X K, isSuperkey S.candidateKeys X →
        memP K S.candidateKeys →
        entailsSet entails X K) :
    Is3NF_CoddLiteral S entails ↔ Is3NF_ZanioloRel S entails := by
  constructor
  · intro hCodd
    refine ⟨hCodd.base1NF, ?_⟩
    intro X A hXH hAH hAnX hdep
    cases hsk : isSuperkeyB S.candidateKeys X with
    | true => exact Or.inl ((isSuperkeyB_eq_true_iff S.candidateKeys X).mp hsk)
    | false =>
      have hnsk : ¬ isSuperkey S.candidateKeys X := fun h =>
        Bool.noConfusion (hsk.symm.trans ((isSuperkeyB_eq_true_iff S.candidateKeys X).mpr h))
      cases hpr : isPrimeB S.candidateKeys A with
      | true => exact Or.inr ((isPrimeB_eq_true_iff S.candidateKeys A).mp hpr)
      | false =>
        have hnp : ¬ isPrime S.candidateKeys A := fun h =>
          Bool.noConfusion (hpr.symm.trans ((isPrimeB_eq_true_iff S.candidateKeys A).mpr h))
        match hCodd.base1NF.keysValid.1 with
        | ⟨K, hK⟩ =>
          have hKX : entailsSet entails K X := fun b hb => hKeyDet K hK b (hXH b hb)
          have hnotXK : ¬ entailsSet entails X K := fun hXK =>
            hnsk (hSKComplete X hXH ⟨K, hK, hXK⟩)
          have hAnK : ¬ memP A K := fun hmem => hnp ⟨K, hK, hmem⟩
          exact Or.inr (hCodd.noTransitiveDep K X A hK hXH hAH hKX hdep hnotXK hAnK hAnX)
  · intro hZan
    refine ⟨hZan.base1NF, ?_⟩
    intro K X A hK hXH hAH _ hdep hnotXK _ hAnX
    cases hZan.superkeyOrPrime X A hXH hAH hAnX hdep with
    | inl hsk => exact False.elim (hnotXK (hSupDet X K hsk hK))
    | inr hp => exact hp

/-- Semantic instantiation of `codd_literal_iff_zaniolo_3nf` over all legal
    instances `r` satisfying `isLegalInstance S r`. -/
theorem codd_literal_iff_zaniolo_3nf_semantic {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val)
    (hKeysInH : ∀ K, memP K S.candidateKeys → subsetP K S.heading)
    (hSKComplete :
      ∀ X, subsetP X S.heading →
        (∃ K, memP K S.candidateKeys ∧ entailsSet (semanticEntails S) X K) →
        isSuperkey S.candidateKeys X) :
    Is3NF_CoddLiteral S (semanticEntails S) ↔ Is3NF_ZanioloRel S (semanticEntails S) := by
  refine codd_literal_iff_zaniolo_3nf S (semanticEntails S) ?_ hSKComplete ?_
  · intro K hK a haH r hr t1 t2 ht1 ht2 hEqK b hb
    cases hb with
    | inl heq =>
      rw [heq]
      exact hr.2.1 K hK t1 t2 ht1 ht2 hEqK a haH
    | inr hnil => exact False.elim hnil
  · intro X K ⟨K2, hK2, hK2X⟩ hK a haK r hr t1 t2 ht1 ht2 hEqX b hb
    cases hb with
    | inl heq =>
      rw [heq]
      have hEqK2 : agreeOn K2 t1 t2 := fun c hc => hEqX c (hK2X c hc)
      exact hr.2.1 K2 hK2 t1 t2 ht1 ht2 hEqK2 a (hKeysInH K hK a haK)
    | inr hnil => exact False.elim hnil

/-! ## 5. EKNF & BCNF Subsumption -/

def IsElementaryFD {Attr : Type} [DecidableEq Attr]
    (fds : List (FD Attr)) (X : List Attr) (A : Attr) : Prop :=
  ¬ memP A X ∧
  fdEntailsAttrP fds X A ∧
  ∀ Y : List Attr, properSubsetP Y X → ¬ fdEntailsAttrP fds Y A

def IsElementaryKey {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (K : List Attr) : Prop :=
  memP K S.candidateKeys ∧ ∃ A : Attr, memP A S.heading ∧ IsElementaryFD S.fds K A

def IsElementaryKeyAttr {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (A : Attr) : Prop :=
  ∃ K : List Attr, IsElementaryKey S K ∧ memP A K

structure IsEKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  eknfCond :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      IsElementaryFD S.fds X A →
      isSuperkey S.candidateKeys X ∨ IsElementaryKeyAttr S A

structure IsBCNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfCond :
    ∀ X : List Attr, ∀ A : Attr,
      subsetP X S.heading →
      memP A S.heading →
      ¬ memP A X →
      fdEntailsAttrP S.fds X A →
      isSuperkey S.candidateKeys X

theorem bcnf_implies_eknf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsBCNF S) : IsEKNF S := by
  refine ⟨h.base1NF, ?_⟩
  intro X A hXH hAH ⟨hAnX, hdep, _⟩
  exact Or.inl (h.bcnfCond X A hXH hAH hAnX hdep)

/-- EKNF implies Zaniolo 3NF via constructive FD minimization
    (discharging `obl.eknf.subsumption_of_3nf`). -/
theorem eknf_implies_3nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsEKNF S) : Is3NF_Zaniolo S := by
  refine ⟨h.base1NF, ?_⟩
  intro X A hXH hAH hAnX hdep
  have hmono :
      ∀ u v, subsetP u v → fdEntailsAttrB S.fds u A = true → fdEntailsAttrB S.fds v A = true :=
    fun _ _ hsub hu => fdEntailsAttrB_mono S.fds A hsub hu
  match minimize_fd_exists (fdEntailsAttrB S.fds) A hmono X hdep with
  | ⟨Y, hYX, hYdep, hYmin⟩ =>
    have hAnY : ¬ memP A Y := fun hmem => hAnX (hYX A hmem)
    have hYH : subsetP Y S.heading := subsetP_trans hYX hXH
    have hElem : IsElementaryFD S.fds Y A := ⟨hAnY, hYdep, hYmin⟩
    cases h.eknfCond Y A hYH hAH hElem with
    | inl hsk =>
      match hsk with
      | ⟨K, hK, hKY⟩ => exact Or.inl ⟨K, hK, subsetP_trans hKY hYX⟩
    | inr hek =>
      match hek with
      | ⟨K, ⟨hK, _⟩, hAK⟩ => exact Or.inr ⟨K, hK, hAK⟩

theorem bcnf_implies_3nf_schema {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsBCNF S) : Is3NF_Zaniolo S :=
  eknf_implies_3nf (bcnf_implies_eknf h)

/-! ## 6. Concrete Strict Separation Witness: `R(Student, Course, Instructor)` -/

inductive SciAttr where
  | student
  | course
  | instructor
  deriving DecidableEq, Repr

def sciSchema : RelvarSchema SciAttr Unit where
  heading := [.student, .course, .instructor]
  domainOf := fun _ => { kind := .scalar, admits := fun _ => True }
  candidateKeys := [[.student, .course], [.student, .instructor]]
  fds := [
    { lhs := [.student, .course], rhs := [.instructor] },
    { lhs := [.instructor], rhs := [.course] }
  ]
  mvds := []
  jds := []
  extraConstraints := []

theorem sci_is1nf : Is1NF sciSchema := by
  refine ⟨fun _ _ => rfl, ?_⟩
  refine ⟨⟨[.student, .course], Or.inl rfl⟩, ?_, ?_⟩
  · intro K hK a ha
    cases hK with
    | inl h1 =>
      rw [h1] at ha
      cases ha with
      | inl hs => rw [hs]; exact Or.inl rfl
      | inr hrest =>
        cases hrest with
        | inl hc => rw [hc]; exact Or.inr (Or.inl rfl)
        | inr hnil => exact False.elim hnil
    | inr h2 =>
      cases h2 with
      | inl h2' =>
        rw [h2'] at ha
        cases ha with
        | inl hs => rw [hs]; exact Or.inl rfl
        | inr hrest =>
          cases hrest with
          | inl hi => rw [hi]; exact Or.inr (Or.inr (Or.inl rfl))
          | inr hnil => exact False.elim hnil
      | inr hnil => exact False.elim hnil
  · intro K1 K2 hK1 hK2 ⟨hsub, hns⟩
    cases hK1 with
    | inl h1 =>
      rw [h1] at hsub hns
      cases hK2 with
      | inl h2 => rw [h2] at hns; exact hns (subsetP_refl _)
      | inr h2 =>
        cases h2 with
        | inl h2' =>
          rw [h2'] at hsub
          have hc := hsub .course (Or.inr (Or.inl rfl))
          cases hc with
          | inl h => exact SciAttr.noConfusion h
          | inr hr =>
            cases hr with
            | inl h => exact SciAttr.noConfusion h
            | inr hn => exact False.elim hn
        | inr hn => exact False.elim hn
    | inr h1 =>
      cases h1 with
      | inl h1' =>
        rw [h1'] at hsub hns
        cases hK2 with
        | inl h2 =>
          rw [h2] at hsub
          have hi := hsub .instructor (Or.inr (Or.inl rfl))
          cases hi with
          | inl h => exact SciAttr.noConfusion h
          | inr hr =>
            cases hr with
            | inl h => exact SciAttr.noConfusion h
            | inr hn => exact False.elim hn
        | inr h2 =>
          cases h2 with
          | inl h2' => rw [h2'] at hns; exact hns (subsetP_refl _)
          | inr hn => exact False.elim hn
      | inr hn => exact False.elim hn

private theorem sci_all_keys_cover_heading :
    ∀ K, memP K sciSchema.candidateKeys → fdEntailsSetP sciSchema.fds K sciSchema.heading := by
  intro K hK a ha
  cases hK with
  | inl h1 =>
    rw [h1]
    exact (memB_eq_true_iff a _).mp (by
      cases ha with
      | inl h => rw [h]; decide
      | inr hr =>
        cases hr with
        | inl h => rw [h]; decide
        | inr hr2 =>
          cases hr2 with
          | inl h => rw [h]; decide
          | inr hn => exact False.elim hn)
  | inr h2 =>
    cases h2 with
    | inl h2' =>
      rw [h2']
      exact (memB_eq_true_iff a _).mp (by
        cases ha with
        | inl h => rw [h]; decide
        | inr hr =>
          cases hr with
          | inl h => rw [h]; decide
          | inr hr2 =>
            cases hr2 with
            | inl h => rw [h]; decide
            | inr hn => exact False.elim hn)
    | inr hn => exact False.elim hn

theorem sci_is_3nf_zaniolo : Is3NF_Zaniolo sciSchema := by
  refine ⟨sci_is1nf, ?_⟩
  intro X A _ _ hAnX hdep
  cases A with
  | student =>
    have hstep1 : ∀ acc,
        memP SciAttr.student (match subsetB [SciAttr.instructor] acc with
          | true => acc ++ [SciAttr.course]
          | false => acc) → memP SciAttr.student acc := by
      intro acc hm
      cases hsub : subsetB [SciAttr.instructor] acc with
      | false =>
        rw [hsub] at hm
        exact hm
      | true =>
        rw [hsub] at hm
        cases (memP_append SciAttr.student acc [SciAttr.course]).mp hm with
        | inl h => exact h
        | inr hc =>
          cases hc with
          | inl heq => exact SciAttr.noConfusion heq
          | inr hnil => exact False.elim hnil
    have hnot : ∀ acc, memP SciAttr.student (fdClosureStep sciSchema.fds acc) → memP SciAttr.student acc := by
      intro acc hm
      change memP SciAttr.student (match subsetB [SciAttr.instructor]
        (match subsetB [SciAttr.student, SciAttr.course] acc with
          | true => acc ++ [SciAttr.instructor]
          | false => acc) with
        | true => (match subsetB [SciAttr.student, SciAttr.course] acc with
          | true => acc ++ [SciAttr.instructor]
          | false => acc) ++ [SciAttr.course]
        | false => match subsetB [SciAttr.student, SciAttr.course] acc with
          | true => acc ++ [SciAttr.instructor]
          | false => acc) at hm
      have hm1 := hstep1 _ hm
      cases hsub : subsetB [SciAttr.student, SciAttr.course] acc with
      | false =>
        rw [hsub] at hm1
        exact hm1
      | true =>
        rw [hsub] at hm1
        cases (memP_append SciAttr.student acc [SciAttr.instructor]).mp hm1 with
        | inl h => exact h
        | inr hi =>
          cases hi with
          | inl heq => exact SciAttr.noConfusion heq
          | inr hnil => exact False.elim hnil
    have hnot2 : memP SciAttr.student (fdClosure sciSchema.fds X) → memP SciAttr.student X := by
      intro hm
      change memP SciAttr.student (fdClosureStep sciSchema.fds (fdClosureStep sciSchema.fds X)) at hm
      exact hnot X (hnot _ hm)
    exact False.elim (hAnX (hnot2 ((memB_eq_true_iff SciAttr.student _).mp hdep)))
  | course =>
    exact Or.inr ⟨[.student, .course], Or.inl rfl, Or.inr (Or.inl rfl)⟩
  | instructor =>
    exact Or.inr ⟨[.student, .instructor], Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩

theorem sci_is_3nf_codd : Is3NF_Codd sciSchema :=
  (codd_iff_zaniolo_3nf sciSchema sci_all_keys_cover_heading).mpr sci_is_3nf_zaniolo

theorem sci_not_bcnf : ¬ IsBCNF sciSchema := by
  intro hb
  have hXH : subsetP [.instructor] sciSchema.heading := by
    intro a ha
    cases ha with
    | inl h => rw [h]; exact Or.inr (Or.inr (Or.inl rfl))
    | inr hn => exact False.elim hn
  have hAH : memP .course sciSchema.heading := Or.inr (Or.inl rfl)
  have hAnX : ¬ memP SciAttr.course [SciAttr.instructor] := by
    intro hm
    cases hm with
    | inl h => exact SciAttr.noConfusion h
    | inr hn => exact False.elim hn
  have hdep : fdEntailsAttrP sciSchema.fds [SciAttr.instructor] SciAttr.course := rfl
  have hsk : isSuperkey sciSchema.candidateKeys [.instructor] :=
    hb.bcnfCond [.instructor] .course hXH hAH hAnX hdep
  match hsk with
  | ⟨K, hK, hKsub⟩ =>
    have hs : memP SciAttr.student [SciAttr.instructor] := by
      cases hK with
      | inl h1 => rw [h1] at hKsub; exact hKsub .student (Or.inl rfl)
      | inr h2 =>
        cases h2 with
        | inl h2' => rw [h2'] at hKsub; exact hKsub .student (Or.inl rfl)
        | inr hn => exact False.elim hn
    cases hs with
    | inl h => exact SciAttr.noConfusion h
    | inr hn => exact False.elim hn

#print axioms anyB_eq_true_iff
#print axioms properSubsetB_eq_true_iff
#print axioms exists_not_mem_of_not_subsetP
#print axioms memP_removeElem
#print axioms removeElem_subset
#print axioms removeElem_mono
#print axioms mono_false
#print axioms semanticEntails_trans
#print axioms isSuperkeyB_eq_true_iff
#print axioms isPrimeB_eq_true_iff
#print axioms fdClosureStep_mono
#print axioms fdClosureFuel_mono
#print axioms fdEntailsAttrB_mono
#print axioms prune_subset
#print axioms prune_entails
#print axioms prune_minimal_aux
#print axioms minimize_fd_exists
#print axioms twoNF_implies_1nf
#print axioms threeNF_implies_2nf
#print axioms codd_iff_zaniolo_3nf
#print axioms codd_literal_iff_zaniolo_3nf
#print axioms codd_literal_iff_zaniolo_3nf_semantic
#print axioms bcnf_implies_eknf
#print axioms eknf_implies_3nf
#print axioms bcnf_implies_3nf_schema
#print axioms sci_is1nf
#print axioms sci_is_3nf_zaniolo
#print axioms sci_is_3nf_codd
#print axioms sci_not_bcnf

end NormalForms.ClassicalThreeNf
