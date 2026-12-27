import ClassicalHigherSpectrum

/-!
# ClassicalRelationalClosure — ANA-057 v0.8.0 Slice 1

AuthorityEffect: None. `certified_implies_authorized: false`.

Classical relational and schema-totality closure for the nine obligations
below. Definitions and prior results are reused from
`NormalForms.RelationalDecompositions`, `NormalForms.ClassicalThreeNf`, and
`NormalForms.ClassicalHigherSpectrum`; nothing from those modules is
redefined here.

Disposition per obligation (full text in
`atlas/ANA-057-NORMAL-FORMS/docs/normal_forms/atlas_claim_ledger.md`):

- `obl.1nf.set_semantics_and_domain_admissibility`: discharged by
  `oneNF_scalar_domain_terms`, `oneNF_candidate_key_identity`,
  `oneNF_set_semantics_fd`, `oneNF_key_identity_filter`,
  `agreeOn_of_agreeOn_superset`.
- `obl.2nf.partial_dependency_elimination`: discharged by
  `twoNF_partial_dep_absurd` (a closure-level partial dependency contradicts
  `Is2NF`) and `partial_dep_heath_lossless` (a semantic partial dependency
  yields the lossless Heath split whose residual heading is
  `removeElem A S.heading`, with `A` absent from that residual).
- `obl.bcnf.functional_dependency_superkey_condition`: discharged by
  `bcnf_superkey_condition_3nf`, `bcnf_dep_heath_lossless`, and the
  dependency-preservation failure witness `sci_heath_split_lossless` /
  `sci_heath_split_drops_fd` on `R(Student, Course, Instructor)`.
- `obl.4nf.fagin_multivalued_dependency_theorem`: discharged by
  `fourNF_mvd_superkey_condition`, `fourNF_bcnf_sem_of_complete_keys`, and
  `mvd_fagin_lossless_split`.
- `obl.5nf.fagin_project_join_theorem`: discharged by
  `fiveNF_jd_implied_by_keys`, the instance-level strictness witness
  `sknf_screen_strictly_weaker_parity`, and the schema-level separation
  `fiveNF_not_dknf_witness` (a schema in `Is5NF` that is not in `IsDKNF`
  because of a constraint that is not a join dependency).
- `obl.etnf.between_4nf_and_5nf`: the 5NF-to-ETNF direction is discharged in
  the constructive form `fiveNF_implies_etnf_jd_condition` and
  `fiveNF_to_etnf`: for a finite heading, a non-trivial covering join
  dependency that the constraints entail has a superkey component, derived
  from the `Is5NF` hypothesis applied to that join dependency. The derivation
  uses a named flip-family hypothesis (`FlipFamily`): for each component
  that is not a superkey there is a tuple agreeing with a base tuple on the
  component, differing from it at a candidate-key attribute outside the
  component, with all values in the declared domains, and every such flip
  family is key-legal. This is the Darwen–Date–Fagin (2012) instance
  argument, with its instance hypotheses named in the signature rather than
  hidden. Strictness is recorded at screen/instance level by
  `etnf_screen_not_5nf_parity` and `fourNF_screen_not_etnf_cyclic`.
- `obl.nf2.nest_unnest_algebraic_isomorphism`: the forward direction is
  `NormalForms.ClassicalHigherSpectrum.nf2_nest_unnest_pnf`. The reverse
  direction on grouped flat relations is `unnest_nest_grouped_flat`.
  Outside the grouped class, `nf2_non_pnf_counterexample` records a nested
  relation with `nestNF2 (unnestNF2 r) ≠ r`.
- `obl.dknf.fagin_ultimate_normal_form`: SCOPED discharge. Scope: schemas
  `S`, constraints `P : Relation Attr Val → Prop` in the declared family
  (any predicate on list-represented instances), and instances represented
  as lists of tuples. Within that scope, `dknf_constraint_preservation`,
  `dknf_insertion_preservation`, and `dknf_deletion_preservation` state
  Fagin's 1981 consequence: if every legal instance satisfies `P`, then any
  instance satisfying domains and keys satisfies `P`, so an insertion or
  deletion step that keeps domains and keys keeps `P`. No decision
  procedure for `IsDKNF` membership over an arbitrary constraint language
  is stated or claimed; that question is outside the scope of this module.
- `obl.sql_totality.semantic_nf4_nf5_nf6`: SCOPED discharge. Scope:
  `SemanticDeclaration`, a record of optional finite declarations
  (domains, MVD list, JD list) over a finite heading. Within that scope,
  a missing declaration routes 4NF/5NF/6NF certification to `Refuse`
  (`totality_*_refuse_of_missing`), and a complete declaration's
  certification predicate agrees with the semantic `Is4NF` / `Is5NF` /
  `Is6NF` predicates of the assembled schema (`totality_*_complete_agrees`).
  Declarations outside this record form are outside the scope.

No Mathlib, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`,
no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.ClassicalRelationalClosure

open NormalForms.RelationalDecompositions
open NormalForms.ClassicalThreeNf
open NormalForms.ClassicalHigherSpectrum

/-! ## 0. Shared instance lemmas -/

/-- Functional dependency satisfaction is a property of the tuple set:
    it transfers to any sub-instance, in particular to a filtered instance. -/
theorem satisfiesFD_of_subset {Attr Val : Type} {r r' : Relation Attr Val}
    {X Y : List Attr}
    (hsub : ∀ t, memP t r' → memP t r) (h : satisfiesFD r X Y) :
    satisfiesFD r' X Y :=
  fun t1 t2 h1 h2 hX => h t1 t2 (hsub t1 h1) (hsub t2 h2) hX

/-- Agreement on a set restricts to agreement on any subset
    (the projection direction for tuple agreement). -/
theorem agreeOn_of_agreeOn_superset {Attr Val : Type} {K H : List Attr}
    (hsub : subsetP K H) {t1 t2 : Tuple Attr Val}
    (h : agreeOn H t1 t2) : agreeOn K t1 t2 :=
  fun a ha => h a (hsub a ha)

/-! ## 1. `obl.1nf.set_semantics_and_domain_admissibility` -/

/-- In a 1NF schema, every tuple of a legal instance takes values in the
    declared scalar domain of each heading attribute: scalarity is the
    schema's own domain declaration (`Is1NF.allScalar`), and the value
    terms are the declared domain's `admits` predicate. -/
theorem oneNF_scalar_domain_terms {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h1 : Is1NF S) {r : Relation Attr Val}
    (hr : isLegalInstance S r) {t : Tuple Attr Val} (ht : memP t r)
    {a : Attr} (ha : memP a S.heading) :
    (S.domainOf a).kind = DomainKind.scalar ∧ (S.domainOf a).admits (t a) :=
  ⟨h1.allScalar a ha, hr.1 t ht a ha⟩

/-- Candidate-key identity: in a legal instance, two tuples that agree on
    a candidate key agree on the whole heading, so the key value determines
    the tuple on the heading. -/
theorem oneNF_candidate_key_identity {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} {r : Relation Attr Val}
    (hr : isLegalInstance S r) {K : List Attr}
    (hK : memP K S.candidateKeys) {t1 t2 : Tuple Attr Val}
    (ht1 : memP t1 r) (ht2 : memP t2 r) (h : agreeOn K t1 t2) :
    agreeOn S.heading t1 t2 :=
  hr.2.1 K hK t1 t2 ht1 ht2 h

/-- Set semantics: functional dependency satisfaction depends only on tuple
    membership, so it is unchanged when the same tuple set is presented by
    a different list (duplicates added or removed, order changed). -/
theorem oneNF_set_semantics_fd {Attr Val : Type} {r1 r2 : Relation Attr Val}
    {X Y : List Attr}
    (heq : ∀ t, memP t r1 ↔ memP t r2) :
    satisfiesFD r1 X Y ↔ satisfiesFD r2 X Y :=
  fd_set_invariant r1 r2 X Y heq

/-- Candidate-key identity is invariant under filtering: the filtered
    instance inherits every functional dependency of the original, hence
    the key still determines the tuple on the heading. Filtering is the
    key-preserving selection operation on instances. -/
theorem oneNF_key_identity_filter {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} {r : Relation Attr Val}
    (hr : isLegalInstance S r) (p : Tuple Attr Val → Bool)
    {K : List Attr} (hK : memP K S.candidateKeys)
    {t1 t2 : Tuple Attr Val} (ht1 : memP t1 (filterL p r))
    (ht2 : memP t2 (filterL p r)) (h : agreeOn K t1 t2) :
    agreeOn S.heading t1 t2 := by
  have hsub : ∀ t, memP t (filterL p r) → memP t r :=
    fun t ht => ((memP_filterL p t r).mp ht).1
  exact satisfiesFD_of_subset hsub (hr.2.1 K hK) t1 t2 ht1 ht2 h

/-! ## 2. `obl.2nf.partial_dependency_elimination` -/

/-- A closure-level partial dependency of a non-prime attribute on a proper
    subset of a candidate key contradicts `Is2NF`. -/
theorem twoNF_partial_dep_absurd {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h2 : Is2NF S)
    {K K' : List Attr} {A : Attr}
    (hK : memP K S.candidateKeys) (hprop : properSubsetP K' K)
    (hA : memP A S.heading) (hnp : ¬ isPrime S.candidateKeys A)
    (hdep : fdEntailsAttrP S.fds K' A) : False :=
  h2.noPartialDep K K' A hK hprop hA hnp hdep

/-- Heath split for a semantic partial dependency: if `A` depends
    semantically on a proper key subset `X`, then on every legal instance
    the binary split `[X ++ [A], X ++ removeElem A S.heading]` is lossless,
    and `A` does not occur in the residual heading `removeElem A S.heading`.
    The residual component of the split is `X ++ removeElem A S.heading`. -/
theorem partial_dep_heath_lossless {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    {X : List Attr} {A : Attr} (_hA : memP A S.heading)
    (hdep : SemEntailsFD S X [A]) :
    ∀ r, isLegalInstance S r →
      satisfiesJD S.heading r [X ++ [A], X ++ removeElem A S.heading] ∧
      ¬ memP A (removeElem A S.heading) := by
  intro r hr
  refine ⟨?_, fun hmem => ((memP_removeElem A A S.heading).mp hmem).2 rfl⟩
  apply heath_lossless_join S.heading X [A] (removeElem A S.heading) r _ (hdep r hr)
  intro a ha
  cases decEq a A with
  | isTrue haa =>
    exact (memP_append a (X ++ [A]) (removeElem A S.heading)).mpr
      (Or.inl ((memP_append a X [A]).mpr (Or.inr (Or.inl haa))))
  | isFalse haa =>
    exact (memP_append a (X ++ [A]) (removeElem A S.heading)).mpr
      (Or.inr ((memP_removeElem a A S.heading).mpr ⟨ha, haa⟩))

/-! ## 3. `obl.bcnf.functional_dependency_superkey_condition` -/

/-- BCNF implies 3NF at schema level, via the EKNF route of
    `ClassicalThreeNf.bcnf_implies_3nf_schema`. -/
theorem bcnf_superkey_condition_3nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsBCNF S) : Is3NF_Zaniolo S :=
  bcnf_implies_3nf_schema h

/-- Heath split for a semantic functional dependency: on every legal
    instance the split `[X ++ Y, X ++ (H \ (X ++ Y))]` is lossless. -/
theorem bcnf_dep_heath_lossless {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    {X Y : List Attr} (_hXH : subsetP X S.heading) (_hYH : subsetP Y S.heading)
    (hdep : SemEntailsFD S X Y) :
    ∀ r, isLegalInstance S r →
      satisfiesJD S.heading r [X ++ Y, X ++ diffL S.heading (X ++ Y)] := by
  intro r hr
  apply heath_lossless_join S.heading X Y (diffL S.heading (X ++ Y)) r _ (hdep r hr)
  intro a ha
  cases hmem : memB a (X ++ Y) with
  | true =>
    exact (memP_append a (X ++ Y) (diffL S.heading (X ++ Y))).mpr
      (Or.inl ((memB_eq_true_iff a (X ++ Y)).mp hmem))
  | false =>
    have hna : ¬ memP a (X ++ Y) := fun h =>
      Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr h))
    exact (memP_append a (X ++ Y) (diffL S.heading (X ++ Y))).mpr
      (Or.inr ((memP_diffL a S.heading (X ++ Y)).mpr ⟨ha, hna⟩))

/-- An FD is preserved by a decomposition when one component heading
    contains both sides of the FD. -/
def FDPreservedIn {Attr : Type} (fd : FD Attr) (comps : List (List Attr)) : Prop :=
  ∃ R, memP R comps ∧ subsetP (fd.lhs ++ fd.rhs) R

/-- The Heath split of the SCI schema on `Instructor → Course` is lossless
    on every legal instance: the split is
    `[[Instructor, Course], [Instructor] ++ removeElem Course heading]`. -/
theorem sci_heath_split_lossless :
    ∀ r, isLegalInstance sciSchema r →
      satisfiesJD sciSchema.heading r
        [[SciAttr.instructor] ++ [SciAttr.course],
         [SciAttr.instructor] ++ removeElem SciAttr.course sciSchema.heading] := by
  intro r hr
  have hfd : satisfiesFD r [SciAttr.instructor] [SciAttr.course] :=
    hr.2.2.1 ⟨[SciAttr.instructor], [SciAttr.course]⟩ (Or.inr (Or.inl rfl))
  apply heath_lossless_join sciSchema.heading [SciAttr.instructor] [SciAttr.course]
    (removeElem SciAttr.course sciSchema.heading) r _ hfd
  intro a ha
  cases ha with
  | inl hs =>
    rw [hs]
    exact (memP_append _ _ _).mpr
      (Or.inr ((memP_removeElem _ _ _).mpr ⟨Or.inl rfl, fun h => SciAttr.noConfusion h⟩))
  | inr hr1 =>
    cases hr1 with
    | inl hc =>
      rw [hc]
      exact (memP_append _ _ _).mpr (Or.inl ((memP_append _ _ _).mpr (Or.inr (Or.inl rfl))))
    | inr hr2 =>
      cases hr2 with
      | inl hi =>
        rw [hi]
        exact (memP_append _ _ _).mpr
          (Or.inl ((memP_append SciAttr.instructor [SciAttr.instructor]
            [SciAttr.course]).mpr
            (Or.inl ((memB_eq_true_iff SciAttr.instructor
              [SciAttr.instructor]).mp rfl))))
      | inr hn => exact False.elim hn

/-- Dependency preservation fails for that split: the FD
    `{Student, Course} → Instructor` is local to neither component, since
    `Student` is absent from the first component and `Course` is absent
    from the second. The split is lossless (`sci_heath_split_lossless`)
    and does not preserve this FD. -/
theorem sci_heath_split_drops_fd :
    ¬ FDPreservedIn (⟨[SciAttr.student, SciAttr.course], [SciAttr.instructor]⟩ : FD SciAttr)
      [[SciAttr.instructor] ++ [SciAttr.course],
       [SciAttr.instructor] ++ removeElem SciAttr.course sciSchema.heading] := by
  intro ⟨R, hR, hsub⟩
  cases hR with
  | inl h1 =>
    rw [h1] at hsub
    have hs := hsub SciAttr.student
      ((memP_append _ _ _).mpr (Or.inl (Or.inl rfl)))
    cases hs with
    | inl h => exact SciAttr.noConfusion h
    | inr hr =>
      cases hr with
      | inl h => exact SciAttr.noConfusion h
      | inr hn => exact False.elim hn
  | inr hr1 =>
    cases hr1 with
    | inl h2 =>
      rw [h2] at hsub
      have hc := hsub SciAttr.course
        ((memP_append _ _ _).mpr (Or.inl (Or.inr (Or.inl rfl))))
      cases hc with
      | inl h => exact SciAttr.noConfusion h
      | inr hr =>
        cases hr with
        | inl h => exact SciAttr.noConfusion h
        | inr hr2 =>
          cases hr2 with
          | inl h => exact SciAttr.noConfusion h
          | inr hn => exact False.elim hn
    | inr hn => exact False.elim hn

/-! ## 4. `obl.4nf.fagin_multivalued_dependency_theorem` -/

/-- In a 4NF schema every non-trivial semantic MVD has a superkey
    determinant (the defining condition of `Is4NF`). -/
theorem fourNF_mvd_superkey_condition {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is4NF S)
    {X Y : List Attr} (hXH : subsetP X S.heading) (hYH : subsetP Y S.heading)
    (hnt : ¬ IsTrivialMVD S.heading X Y) (hmvd : SemEntailsMVD S X Y) :
    isSuperkey S.candidateKeys X :=
  h.mvdSuperkey X Y hXH hYH hnt hmvd

/-- 4NF yields the semantic BCNF condition when every set that determines
    the heading semantically is a superkey
    (`ClassicalHigherSpectrum.fourNF_implies_bcnf`). -/
theorem fourNF_bcnf_sem_of_complete_keys {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    (hKeyComplete : ∀ X, subsetP X S.heading →
      SemEntailsFD S X S.heading → isSuperkey S.candidateKeys X)
    (h4 : Is4NF S) : IsBCNF_Sem S :=
  fourNF_implies_bcnf hKeyComplete h4

/-- Fagin split for a semantic MVD: on every legal instance the binary
    split `[X ++ Y, X ++ (H \ (X ++ Y))]` is lossless. This is the forward
    direction of `RelationalDecompositions.fagin_mvd_lossless_join`. -/
theorem mvd_fagin_lossless_split {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    {X Y : List Attr} (hXH : subsetP X S.heading) (hYH : subsetP Y S.heading)
    (hmvd : SemEntailsMVD S X Y) :
    ∀ r, isLegalInstance S r →
      satisfiesJD S.heading r [X ++ Y, X ++ diffL S.heading (X ++ Y)] :=
  fun r hr =>
    (fagin_mvd_lossless_join S.heading X Y r hXH hYH).mp (hmvd r hr)

/-! ## 5. `obl.5nf.fagin_project_join_theorem` -/

/-- In a 5NF schema every non-trivial join dependency entailed by the
    constraints is implied by the candidate keys: that is the defining
    condition of `Is5NF`, stated over legal instances through
    `SemEntailsJD` and `JDImpliedByKeys`. -/
theorem fiveNF_jd_implied_by_keys {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is5NF S) {jd : JD Attr}
    (hnt : ¬ IsTrivialJD S.heading jd) (hent : SemEntailsJD S jd) :
    JDImpliedByKeys S jd :=
  h.jdImplied jd hnt hent

/-- The SKNF screen is strictly weaker than 5NF, at instance level, on the
    parity witness of `ClassicalHigherSpectrum`: every component of the
    parity JD passes the SKNF superkey screen and every candidate key holds
    on the parity relation, yet the parity relation does not satisfy the
    JD, so the JD is not implied by the candidate keys there. -/
theorem sknf_screen_strictly_weaker_parity :
    isSKNF_JD parityKeys parityJD = true ∧
    (∀ K, memP K parityKeys → satisfiesFD parityRel K parityHeading) ∧
    ¬ satisfiesJD parityHeading parityRel parityJD.comps :=
  ⟨parity_satisfies_sknf, parity_satisfies_all_keys,
   sknf_not_imply_5nf_parity_witness⟩

/-- Separation of 5NF from DKNF: the schema below is in 5NF, and it is not
    in DKNF. Its only non-key constraint is `extraConstraints = [fun r => r = []]`,
    a constraint on instances that is not a join dependency; it follows
    from the full legal-instance terms but not from domains and keys. -/
def fiveNFNotDKNFSchema : RelvarSchema SciAttr Unit where
  heading := [.student]
  domainOf := fun _ => { kind := .scalar, admits := fun _ => True }
  candidateKeys := [[.student]]
  fds := []
  mvds := []
  jds := []
  extraConstraints := [fun r => r = []]

theorem fiveNFNotDKNFSchema_is1nf : Is1NF fiveNFNotDKNFSchema := by
  refine ⟨fun _ _ => rfl, ⟨[.student], Or.inl rfl⟩, ?_, ?_⟩
  · intro K hK a ha
    cases hK with
    | inl h1 => rw [h1] at ha; exact ha
    | inr hn => exact False.elim hn
  · intro K1 K2 hK1 hK2 hprop
    cases hK1 with
    | inl h1 =>
      cases hK2 with
      | inl h2 => rw [h1, h2] at hprop; exact hprop.2 (subsetP_refl _)
      | inr hn => exact False.elim hn
    | inr hn => exact False.elim hn

theorem fiveNFNotDKNFSchema_empty_legal :
    isLegalInstance fiveNFNotDKNFSchema [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; exact False.elim ht
  · intro K _ t1 t2 ht1; exact False.elim ht1
  · intro fd hfd; exact False.elim hfd
  · intro mvd hmvd; exact False.elim hmvd
  · intro jd hjd; exact False.elim hjd
  · intro c hc
    cases hc with
    | inl h1 => rw [h1]
    | inr hn => exact False.elim hn

theorem fiveNFNotDKNFSchema_is5nf : Is5NF fiveNFNotDKNFSchema := by
  refine ⟨fiveNFNotDKNFSchema_is1nf, ?_⟩
  intro jd _ hent r _ _ t hjoin
  cases r with
  | nil => exact hent [] fiveNFNotDKNFSchema_empty_legal t hjoin
  | cons t0 rest =>
    refine ⟨t0, Or.inl rfl, ?_⟩
    intro a _
    exact Subsingleton.elim (t a) (t0 a)

theorem fiveNFNotDKNFSchema_not_dknf : ¬ IsDKNF fiveNFNotDKNFSchema := by
  intro h
  let P : Relation SciAttr Unit → Prop := fun r => r = []
  have hPlegal : ∀ r, isLegalInstance fiveNFNotDKNFSchema r → P r :=
    fun r hr => hr.2.2.2.2.2 P (Or.inl rfl)
  have hr0 : P [fun _ => ()] := by
    apply h.allConstraintsFromDomainKey P hPlegal
    · intro t ht a _
      cases ht with
      | inl h1 => rw [h1]; exact True.intro
      | inr hn => exact False.elim hn
    · intro K hK
      cases hK with
      | inl h1 =>
        rw [h1]
        intro t1 t2 _ _ hX
        exact hX
      | inr hn => exact False.elim hn
  exact List.cons_ne_nil _ _ hr0

/-! ## 6. `obl.etnf.between_4nf_and_5nf` -/

/-- The flip-family terms for the Darwen–Date–Fagin instance argument:
    relative to a base tuple `t0` and a candidate key `K0`, a flip family
    for a list of JD components assigns to each component `R` a tuple that
    agrees with `t0` on `R`, differs from `t0` at an attribute of `K0`
    outside `R`, and takes values in the declared domains. -/
def FlipWitness {Attr Val : Type} (S : RelvarSchema Attr Val)
    (t0 : Tuple Attr Val) (K0 R : List Attr) (s : Tuple Attr Val) : Prop :=
  (∀ a, memP a S.heading → (S.domainOf a).admits (s a)) ∧
  agreeOn R s t0 ∧
  ∃ a, memP a K0 ∧ ¬ memP a R ∧ s a ≠ t0 a

/-- Constructive choice over a finite list of components: a witness for
    each component collects into a list of witnesses, each of which comes
    from a component of the list. -/
theorem flip_family_collect {Attr Val : Type} {S : RelvarSchema Attr Val}
    {t0 : Tuple Attr Val} {K0 : List Attr} :
    ∀ (comps : List (List Attr)),
      (∀ R, memP R comps → ∃ s, FlipWitness S t0 K0 R s) →
      ∃ ss : List (Tuple Attr Val),
        (∀ R, memP R comps → ∃ s, memP s ss ∧ FlipWitness S t0 K0 R s) ∧
        (∀ s, memP s ss → ∃ R, memP R comps ∧ FlipWitness S t0 K0 R s)
  | [], _ => ⟨[], fun _ h => False.elim h, fun _ h => False.elim h⟩
  | R :: rest, h => by
    match h R (Or.inl rfl) with
    | ⟨s, hs⟩ =>
      match flip_family_collect rest (fun R' hR' => h R' (Or.inr hR')) with
      | ⟨ss, hfwd, hbwd⟩ =>
        refine ⟨s :: ss, ?_, ?_⟩
        · intro R' hR'
          cases hR' with
          | inl h1 =>
            rw [h1]
            exact ⟨s, Or.inl rfl, hs⟩
          | inr hmem =>
            match hfwd R' hmem with
            | ⟨s', hs', hw⟩ => exact ⟨s', Or.inr hs', hw⟩
        · intro s' hs'
          cases hs' with
          | inl h1 =>
            rw [h1]
            exact ⟨R, Or.inl rfl, hs⟩
          | inr hmem =>
            match hbwd s' hmem with
            | ⟨R', hR', hw⟩ => exact ⟨R', Or.inr hR', hw⟩

/-- Constructive 5NF-to-ETNF step for one join dependency
    (Darwen–Date–Fagin 2012): let `jd` be a non-trivial covering join
    dependency entailed by the constraints of a 5NF schema. If every
    component that is not a superkey admits a flip witness relative to a
    domain-legal base tuple `t0` and a candidate key `K0`, and every flip
    family is key-legal, then some component of `jd` is a superkey.
    The superkey component is derived from the 5NF hypothesis applied to
    `jd`: `JDImpliedByKeys` is applied to the flip instance, the base
    tuple lies in the projection join of that instance, and the tuple the
    join returns would have to agree with `t0` on the whole heading while
    differing from `t0` at a key attribute. The remaining case split is on
    the decidable screen `isSuperkeyB`, so no excluded middle is used. -/
theorem fiveNF_implies_etnf_jd_condition {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h5 : Is5NF S)
    {jd : JD Attr}
    (hnt : ¬ IsTrivialJD S.heading jd)
    (hent : SemEntailsJD S jd)
    {t0 : Tuple Attr Val} {K0 : List Attr}
    (hK0 : memP K0 S.candidateKeys)
    (hFlip : ∀ R, memP R jd.comps → ¬ isSuperkey S.candidateKeys R →
      ∃ s, FlipWitness S t0 K0 R s)
    (hKeysFlip : ∀ ss : List (Tuple Attr Val),
      (∀ s, memP s ss → ∃ R, memP R jd.comps ∧ FlipWitness S t0 K0 R s) →
      satisfiesKeys S ss) :
    ∃ R, memP R jd.comps ∧ isSuperkey S.candidateKeys R := by
  cases hscreen : anyB (isSuperkeyB S.candidateKeys) jd.comps with
  | true =>
    match (anyB_eq_true_iff (isSuperkeyB S.candidateKeys) jd.comps).mp hscreen with
    | ⟨R, hR, hskB⟩ =>
      exact ⟨R, hR, (isSuperkeyB_eq_true_iff S.candidateKeys R).mp hskB⟩
  | false =>
    exfalso
    have hnsk : ∀ R, memP R jd.comps → ¬ isSuperkey S.candidateKeys R := by
      intro R hR hsk
      have hskB : isSuperkeyB S.candidateKeys R = true :=
        (isSuperkeyB_eq_true_iff S.candidateKeys R).mpr hsk
      have hcontra : anyB (isSuperkeyB S.candidateKeys) jd.comps = true :=
        (anyB_eq_true_iff (isSuperkeyB S.candidateKeys) jd.comps).mpr ⟨R, hR, hskB⟩
      rw [hscreen] at hcontra
      exact Bool.noConfusion hcontra
    match flip_family_collect jd.comps (fun R hR => hFlip R hR (hnsk R hR)) with
    | ⟨ss, hfwd, hbwd⟩ =>
      have hDom : satisfiesDomains S ss := by
        intro t ht a ha
        match hbwd t ht with
        | ⟨_, _, hw⟩ => exact hw.1 a ha
      have hJD : satisfiesJD S.heading ss jd.comps :=
        h5.jdImplied jd hnt hent ss hDom (hKeysFlip ss hbwd)
      have hjoin : inProjJoin ss jd.comps t0 := by
        intro R hR
        match hfwd R hR with
        | ⟨s, hs, hw⟩ =>
          exact ⟨s, hs, fun a ha => (hw.2.1 a ha).symm⟩
      match hJD t0 hjoin with
      | ⟨t', ht', hagree⟩ =>
        match hbwd t' ht' with
        | ⟨_, _, hw⟩ =>
          match hw.2.2 with
          | ⟨a, haK0, _, hne⟩ =>
            have haH : memP a S.heading :=
              h5.base1NF.keysValid.2.1 K0 hK0 a haK0
            exact hne (hagree a haH).symm

/-- Full ETNF structure from 5NF, given a semantic BCNF base and the
    flip-family terms for every non-trivial covering entailed JD. -/
theorem fiveNF_to_etnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    (hbcnf : IsBCNF_Sem S) (h5 : Is5NF S)
    (hFlipAll : ∀ (jd : JD Attr), ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd → SemEntailsJD S jd →
      ∃ (t0 : Tuple Attr Val) (K0 : List Attr),
        memP K0 S.candidateKeys ∧
        (∀ R, memP R jd.comps → ¬ isSuperkey S.candidateKeys R →
          ∃ s, FlipWitness S t0 K0 R s) ∧
        (∀ ss : List (Tuple Attr Val),
          (∀ s, memP s ss → ∃ R, memP R jd.comps ∧ FlipWitness S t0 K0 R s) →
          satisfiesKeys S ss)) :
    IsETNF S := by
  refine ⟨hbcnf, ?_⟩
  intro jd hnt hcov hent
  match hFlipAll jd hnt hcov hent with
  | ⟨t0, K0, hK0, hFlip, hKeysFlip⟩ =>
    exact fiveNF_implies_etnf_jd_condition h5 hnt hent hK0 hFlip hKeysFlip

/-- The ETNF JD screen holds for the parity JD (each component is a
    candidate key), while the parity JD is not implied by the candidate
    keys (`sknf_screen_strictly_weaker_parity`): ETNF does not imply 5NF,
    recorded at screen/instance level on the parity witness. -/
theorem etnf_screen_not_5nf_parity :
    is_etnf_jd_compliant parityKeys parityJD = true ∧
    ¬ satisfiesJD parityHeading parityRel parityJD.comps :=
  ⟨rfl, sknf_not_imply_5nf_parity_witness⟩

/-- The cyclic JD `⋈[[A,B],[B,C],[A,C]]` over the single full candidate key
    `[[A,B,C]]`: no component passes the ETNF superkey screen, and the JD
    is not the Fagin split of any MVD (a Fagin split has two components;
    this JD has three). Recorded at screen level: the ETNF failure of the
    cyclic JD is not witnessed by any single MVD split. A schema-level
    4NF membership statement for the cyclic-JD schema is not claimed
    in this module. -/
theorem fourNF_screen_not_etnf_cyclic :
    is_etnf_jd_compliant [[AttrABC.A, AttrABC.B, AttrABC.C]] parityJD = false ∧
    ∀ X Y : List AttrABC,
      [X ++ Y, X ++ diffL parityHeading (X ++ Y)] ≠ parityJD.comps := by
  refine ⟨rfl, ?_⟩
  intro X Y h
  have hlen := congrArg List.length h
  simp [parityJD] at hlen

/-! ## 7. `obl.nf2.nest_unnest_algebraic_isomorphism` -/

/-- A flat relation is grouped (PNF-compatible, contiguous) when equal
    keys occur in one block, all entries of a block share the same
    secondary attribute, and a key that has been left does not occur
    again in the tail. -/
def IsGroupedFlat {K A B : Type} : List (K × A × B) → Prop
  | [] => True
  | [(_, _, _)] => True
  | (k1, a1, _) :: (k2, a2, b2) :: rest =>
    ((k1 = k2 ∧ a1 = a2) ∨
      (k1 ≠ k2 ∧ ∀ (k : K) (a : A) (b : B),
        memP (k, a, b) ((k2, a2, b2) :: rest) → k ≠ k1)) ∧
    IsGroupedFlat ((k2, a2, b2) :: rest)

/-- Every group heading produced by `nestNF2` carries the key of an
    entry of the original flat relation. -/
theorem nestNF2_key_mem {K A B : Type} [DecidableEq K] :
    ∀ (f : List (K × A × B)) (x : K × A × List B),
      memP x (nestNF2 f) → ∃ y, memP y f ∧ y.1 = x.1
  | [], _, hx => False.elim hx
  | (k, a, b) :: f', x, hx => by
    cases hl : nestNF2 f' with
    | nil =>
      have h1 : nestNF2 ((k, a, b) :: f') = [(k, a, [b])] := by
        have e : nestNF2 ((k, a, b) :: f')
            = insertContig k a b (nestNF2 f') := rfl
        rw [hl] at e
        exact e
      rw [h1] at hx
      cases hx with
      | inl h =>
        subst h
        exact ⟨(k, a, b), Or.inl rfl, rfl⟩
      | inr hn => exact False.elim hn
    | cons e gs =>
      rcases e with ⟨k', a', bs⟩
      have hnest : nestNF2 ((k, a, b) :: f')
          = insertContig k a b ((k', a', bs) :: gs) := by
        have e : nestNF2 ((k, a, b) :: f') = insertContig k a b (nestNF2 f') := rfl
        rw [e, hl]
      rw [hnest] at hx
      dsimp only [insertContig] at hx
      cases decEq k k' with
      | isTrue hkk =>
        rw [ite_eq_left hkk] at hx
        cases hx with
        | inl h =>
          subst h
          exact ⟨(k, a, b), Or.inl rfl, hkk⟩
        | inr hmem =>
          match nestNF2_key_mem f' x (by rw [hl]; exact Or.inr hmem) with
          | ⟨y, hy, hky⟩ => exact ⟨y, Or.inr hy, hky⟩
      | isFalse hkk =>
        rw [ite_eq_right hkk] at hx
        cases hx with
        | inl h =>
          subst h
          exact ⟨(k, a, b), Or.inl rfl, rfl⟩
        | inr hmem =>
          match nestNF2_key_mem f' x (by rw [hl]; exact hmem) with
          | ⟨y, hy, hky⟩ => exact ⟨y, Or.inr hy, hky⟩

/-- The head group produced by `nestNF2` on a grouped flat relation
    carries the key and secondary attribute of the head entry. -/
theorem nestNF2_head {K A B : Type} [DecidableEq K] :
    ∀ (f' : List (K × A × B)) (k : K) (a : A) (b : B),
      IsGroupedFlat ((k, a, b) :: f') →
      ∃ (bs : List B) (gs : List (K × A × List B)),
        nestNF2 ((k, a, b) :: f') = (k, a, bs) :: gs
  | [], k, a, b, _ => ⟨[b], [], rfl⟩
  | (k2, a2, b2) :: rest, k, a, b, hg => by
    have hg' : ((k = k2 ∧ a = a2) ∨
        (k ≠ k2 ∧ ∀ (k' : K) (a' : A) (b' : B),
          memP (k', a', b') ((k2, a2, b2) :: rest) → k' ≠ k)) ∧
        IsGroupedFlat ((k2, a2, b2) :: rest) := hg
    match nestNF2_head rest k2 a2 b2 hg'.2 with
    | ⟨bs, gs, hgs⟩ =>
      have hnest : nestNF2 ((k, a, b) :: (k2, a2, b2) :: rest)
          = insertContig k a b ((k2, a2, bs) :: gs) := by
        have e : nestNF2 ((k, a, b) :: (k2, a2, b2) :: rest)
            = insertContig k a b (nestNF2 ((k2, a2, b2) :: rest)) := rfl
        rw [e, hgs]
      cases decEq k k2 with
      | isTrue hkk =>
        cases hg'.1 with
        | inl hcase =>
          refine ⟨b :: bs, gs, hnest.trans ?_⟩
          show insertContig k a b ((k2, a2, bs) :: gs) = (k, a, b :: bs) :: gs
          dsimp only [insertContig]
          rw [ite_eq_left hkk, ← hcase.1, ← hcase.2]
        | inr hcase => exact False.elim (hcase.1 hkk)
      | isFalse hkk =>
        refine ⟨[b], (k2, a2, bs) :: gs, hnest.trans ?_⟩
        show insertContig k a b ((k2, a2, bs) :: gs)
          = (k, a, [b]) :: (k2, a2, bs) :: gs
        dsimp only [insertContig]
        rw [ite_eq_right hkk]

/-- Unnesting after an insertion into a group whose head carries the
    inserted key and attribute returns the inserted entry in front. -/
theorem unnest_insertContig_head {K A B : Type} [DecidableEq K]
    (k : K) (a : A) (b : B) {l : List (K × A × List B)}
    (h : ∃ (bs : List B) (gs : List (K × A × List B)), l = (k, a, bs) :: gs) :
    unnestNF2 (insertContig k a b l) = (k, a, b) :: unnestNF2 l := by
  match h with
  | ⟨bs, gs, hl⟩ =>
    have e : insertContig k a b ((k, a, bs) :: gs) = (k, a, b :: bs) :: gs := by
      dsimp only [insertContig]
      rw [ite_eq_left rfl]
    rw [hl, e]
    rfl

/-- Unnesting after an insertion of a key that occurs nowhere in the
    grouped list returns the inserted entry in front. -/
theorem unnest_insertContig_fresh {K A B : Type} [DecidableEq K]
    (k : K) (a : A) (b : B) {l : List (K × A × List B)}
    (h : ∀ x, memP x l → x.1 ≠ k) :
    unnestNF2 (insertContig k a b l) = (k, a, b) :: unnestNF2 l := by
  cases l with
  | nil => rfl
  | cons e gs =>
    rcases e with ⟨k', a', bs⟩
    have hne : k ≠ k' := fun hkk => h (k', a', bs) (Or.inl rfl) hkk.symm
    have e : insertContig k a b ((k', a', bs) :: gs)
        = (k, a, [b]) :: (k', a', bs) :: gs := by
      dsimp only [insertContig]
      rw [ite_eq_right hne]
    rw [e]
    rfl

/-- Reverse direction of the nest/unnest isomorphism: on grouped
    (PNF-compatible, contiguous) flat relations, unnest after nest is the
    identity. Together with
    `NormalForms.ClassicalHigherSpectrum.nf2_nest_unnest_pnf`
    (`nestNF2 (unnestNF2 r) = r` on partitioned nested relations), the
    two operations are inverse on the grouped/partitioned classes. -/
theorem unnest_nest_grouped_flat {K A B : Type} [DecidableEq K] :
    ∀ (f : List (K × A × B)), IsGroupedFlat f → unnestNF2 (nestNF2 f) = f
  | [], _ => rfl
  | [(k, a, b)], _ => rfl
  | (k, a, b) :: (k2, a2, b2) :: rest, hg => by
    have hg' : ((k = k2 ∧ a = a2) ∨
        (k ≠ k2 ∧ ∀ (k' : K) (a' : A) (b' : B),
          memP (k', a', b') ((k2, a2, b2) :: rest) → k' ≠ k)) ∧
        IsGroupedFlat ((k2, a2, b2) :: rest) := hg
    have ih : unnestNF2 (nestNF2 ((k2, a2, b2) :: rest)) = (k2, a2, b2) :: rest :=
      unnest_nest_grouped_flat _ hg'.2
    have hnest : nestNF2 ((k, a, b) :: (k2, a2, b2) :: rest)
        = insertContig k a b (nestNF2 ((k2, a2, b2) :: rest)) := rfl
    rw [hnest]
    cases hg'.1 with
    | inl hcase =>
      have hhead : ∃ (bs : List B) (gs : List (K × A × List B)),
          nestNF2 ((k2, a2, b2) :: rest) = (k, a, bs) :: gs := by
        match nestNF2_head rest k2 a2 b2 hg'.2 with
        | ⟨bs, gs, hgs⟩ =>
          exact ⟨bs, gs, hgs.trans (by rw [hcase.1, hcase.2])⟩
      rw [unnest_insertContig_head k a b hhead, ih]
    | inr hcase =>
      have hfresh : ∀ x, memP x (nestNF2 ((k2, a2, b2) :: rest)) → x.1 ≠ k := by
        intro x hx
        match nestNF2_key_mem ((k2, a2, b2) :: rest) x hx with
        | ⟨y, hy, hky⟩ =>
          rcases y with ⟨k', a', b'⟩
          have hne := hcase.2 k' a' b' hy
          rw [← hky]
          exact hne
      rw [unnest_insertContig_fresh k a b hfresh, ih]

/-- Non-PNF counterexample relation: one key with two adjacent groups. -/
def nf2Counterexample : List (Nat × Nat × List Nat) := [(0, 0, [1, 2]), (0, 0, [3])]

theorem nf2_counterexample_not_pnf : ¬ IsPartitionedNF nf2Counterexample := by
  intro h
  have h' : (0 : Nat) ≠ 0 ∧ IsPartitionedNF [(0, 0, [3])] := h
  exact h'.1 rfl

/-- Outside the partitioned class, nest after unnest is not the identity:
    the two groups of the counterexample merge into one. -/
theorem nf2_non_pnf_counterexample :
    nestNF2 (unnestNF2 nf2Counterexample) ≠ nf2Counterexample := by
  decide

/-! ## 8. `obl.dknf.fagin_ultimate_normal_form` (scoped) -/

/-- Scoped Fagin consequence: for a DKNF schema, any constraint `P` in
    the declared family that holds on every legal instance holds on every
    instance that satisfies domains and keys. Scope: `P` ranges over
    predicates on list-represented instances of this schema; no decision
    procedure for DKNF membership is stated. -/
theorem dknf_constraint_preservation {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsDKNF S)
    (P : Relation Attr Val → Prop)
    (hP : ∀ r, isLegalInstance S r → P r)
    (r : Relation Attr Val)
    (hd : satisfiesDomains S r) (hk : satisfiesKeys S r) : P r :=
  h.allConstraintsFromDomainKey P hP r hd hk

/-- Insertion step within the scoped DKNF statement: an instance obtained
    by inserting one tuple, when it satisfies domains and keys, satisfies
    every constraint that holds on all legal instances. -/
theorem dknf_insertion_preservation {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsDKNF S)
    (P : Relation Attr Val → Prop)
    (hP : ∀ r, isLegalInstance S r → P r)
    (t : Tuple Attr Val) (r : Relation Attr Val)
    (hd : satisfiesDomains S (t :: r)) (hk : satisfiesKeys S (t :: r)) :
    P (t :: r) :=
  dknf_constraint_preservation h P hP _ hd hk

/-- Deletion step within the scoped DKNF statement: an instance obtained
    by deleting the tuples selected by `p`, when it satisfies domains and
    keys, satisfies every constraint that holds on all legal instances. -/
theorem dknf_deletion_preservation {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsDKNF S)
    (P : Relation Attr Val → Prop)
    (hP : ∀ r, isLegalInstance S r → P r)
    (p : Tuple Attr Val → Bool) (r : Relation Attr Val)
    (hd : satisfiesDomains S (filterL p r))
    (hk : satisfiesKeys S (filterL p r)) :
    P (filterL p r) :=
  dknf_constraint_preservation h P hP _ hd hk

/-! ## 9. `obl.sql_totality.semantic_nf4_nf5_nf6` (scoped) -/

/-- A finite semantic declaration record: the domain assignment, the MVD
    list, and the JD list are each optional. Scope of this section: totality
    and certification are stated for declarations of this record form. -/
structure SemanticDeclaration (Attr Val : Type) where
  domains : Option (Attr → DomainDecl Val)
  mvds : Option (List (MVD Attr))
  jds : Option (List (JD Attr))

/-- Certification route for a declaration. -/
inductive TotalityRoute where
  | Refuse
  | Certified
  deriving DecidableEq, Repr

/-- 4NF certification consults the domain and MVD declarations. -/
def route4NF {Attr Val : Type} (d : SemanticDeclaration Attr Val) : TotalityRoute :=
  match d.domains, d.mvds with
  | some _, some _ => .Certified
  | _, _ => .Refuse

/-- 5NF certification consults the domain and JD declarations. -/
def route5NF {Attr Val : Type} (d : SemanticDeclaration Attr Val) : TotalityRoute :=
  match d.domains, d.jds with
  | some _, some _ => .Certified
  | _, _ => .Refuse

/-- 6NF certification consults the domain and JD declarations. -/
def route6NF {Attr Val : Type} (d : SemanticDeclaration Attr Val) : TotalityRoute :=
  match d.domains, d.jds with
  | some _, some _ => .Certified
  | _, _ => .Refuse

/-- A declaration is total when all three semantic fields are present. -/
structure SchemaTotality {Attr Val : Type} (d : SemanticDeclaration Attr Val) : Prop where
  domainsDeclared : ∃ dom, d.domains = some dom
  mvdsDeclared : ∃ mv, d.mvds = some mv
  jdsDeclared : ∃ jd, d.jds = some jd

/-- Certification predicates: a schema is certified at a level when the
    declaration supplies the schema's own semantic fields and the schema
    satisfies the semantic normal-form predicate of that level. -/
def Certified4NF {Attr Val : Type} [DecidableEq Attr]
    (d : SemanticDeclaration Attr Val) (S : RelvarSchema Attr Val) : Prop :=
  d.domains = some S.domainOf ∧ d.mvds = some S.mvds ∧ Is4NF S

def Certified5NF {Attr Val : Type} [DecidableEq Attr]
    (d : SemanticDeclaration Attr Val) (S : RelvarSchema Attr Val) : Prop :=
  d.domains = some S.domainOf ∧ d.jds = some S.jds ∧ Is5NF S

def Certified6NF {Attr Val : Type} [DecidableEq Attr]
    (d : SemanticDeclaration Attr Val) (S : RelvarSchema Attr Val) : Prop :=
  d.domains = some S.domainOf ∧ d.jds = some S.jds ∧ Is6NF S

theorem route4NF_certified_iff {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} :
    route4NF d = .Certified ↔
      ∃ dom mv, d.domains = some dom ∧ d.mvds = some mv := by
  constructor
  · intro h
    obtain ⟨dom, mv, jd⟩ := d
    cases dom <;> cases mv
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact ⟨_, _, rfl, rfl⟩
  · intro h
    match h with
    | ⟨dom, mv, hd, hm⟩ =>
      obtain ⟨dom', mv', jd'⟩ := d
      cases dom' <;> cases mv'
      · cases hd
      · cases hd
      · cases hm
      · rfl

theorem route5NF_certified_iff {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} :
    route5NF d = .Certified ↔
      ∃ dom jd, d.domains = some dom ∧ d.jds = some jd := by
  constructor
  · intro h
    obtain ⟨dom, mv, jd⟩ := d
    cases dom <;> cases jd
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact ⟨_, _, rfl, rfl⟩
  · intro h
    match h with
    | ⟨dom, jd, hd, hj⟩ =>
      obtain ⟨dom', mv', jd'⟩ := d
      cases dom' <;> cases jd'
      · cases hd
      · cases hd
      · cases hj
      · rfl

theorem route6NF_certified_iff {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} :
    route6NF d = .Certified ↔
      ∃ dom jd, d.domains = some dom ∧ d.jds = some jd := by
  constructor
  · intro h
    obtain ⟨dom, mv, jd⟩ := d
    cases dom <;> cases jd
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact TotalityRoute.noConfusion h
    · exact ⟨_, _, rfl, rfl⟩
  · intro h
    match h with
    | ⟨dom, jd, hd, hj⟩ =>
      obtain ⟨dom', mv', jd'⟩ := d
      cases dom' <;> cases jd'
      · cases hd
      · cases hd
      · cases hj
      · rfl

/-- A missing domain declaration routes 4NF certification to `Refuse`. -/
theorem totality_route4NF_refuse_of_missing_domains {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.domains = none) :
    route4NF d = .Refuse := by
  cases hr : route4NF d with
  | Refuse => rfl
  | Certified =>
    match route4NF_certified_iff.mp hr with
    | ⟨_, _, hd, _⟩ =>
      rw [h] at hd
      cases hd

/-- A missing MVD declaration routes 4NF certification to `Refuse`. -/
theorem totality_route4NF_refuse_of_missing_mvds {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.mvds = none) :
    route4NF d = .Refuse := by
  cases hr : route4NF d with
  | Refuse => rfl
  | Certified =>
    match route4NF_certified_iff.mp hr with
    | ⟨_, _, _, hm⟩ =>
      rw [h] at hm
      cases hm

/-- A missing domain declaration routes 5NF certification to `Refuse`. -/
theorem totality_route5NF_refuse_of_missing_domains {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.domains = none) :
    route5NF d = .Refuse := by
  cases hr : route5NF d with
  | Refuse => rfl
  | Certified =>
    match route5NF_certified_iff.mp hr with
    | ⟨_, _, hd, _⟩ =>
      rw [h] at hd
      cases hd

/-- A missing JD declaration routes 5NF certification to `Refuse`. -/
theorem totality_route5NF_refuse_of_missing_jds {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.jds = none) :
    route5NF d = .Refuse := by
  cases hr : route5NF d with
  | Refuse => rfl
  | Certified =>
    match route5NF_certified_iff.mp hr with
    | ⟨_, _, _, hj⟩ =>
      rw [h] at hj
      cases hj

/-- A missing domain declaration routes 6NF certification to `Refuse`. -/
theorem totality_route6NF_refuse_of_missing_domains {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.domains = none) :
    route6NF d = .Refuse := by
  cases hr : route6NF d with
  | Refuse => rfl
  | Certified =>
    match route6NF_certified_iff.mp hr with
    | ⟨_, _, hd, _⟩ =>
      rw [h] at hd
      cases hd

/-- A missing JD declaration routes 6NF certification to `Refuse`. -/
theorem totality_route6NF_refuse_of_missing_jds {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.jds = none) :
    route6NF d = .Refuse := by
  cases hr : route6NF d with
  | Refuse => rfl
  | Certified =>
    match route6NF_certified_iff.mp hr with
    | ⟨_, _, _, hj⟩ =>
      rw [h] at hj
      cases hj

/-- A missing domain declaration forces `Refuse` at all three levels. -/
theorem totality_missing_domains_forces_refuse {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : d.domains = none) :
    route4NF d = .Refuse ∧ route5NF d = .Refuse ∧ route6NF d = .Refuse :=
  ⟨totality_route4NF_refuse_of_missing_domains h,
   totality_route5NF_refuse_of_missing_domains h,
   totality_route6NF_refuse_of_missing_domains h⟩

/-- A total declaration routes all three levels to `Certified`. -/
theorem totality_all_routes_certified {Attr Val : Type}
    {d : SemanticDeclaration Attr Val} (h : SchemaTotality d) :
    route4NF d = .Certified ∧ route5NF d = .Certified ∧
    route6NF d = .Certified := by
  match h.domainsDeclared, h.mvdsDeclared, h.jdsDeclared with
  | ⟨dom, hd⟩, ⟨mv, hm⟩, ⟨jd, hj⟩ =>
    exact ⟨route4NF_certified_iff.mpr ⟨dom, mv, hd, hm⟩,
      route5NF_certified_iff.mpr ⟨dom, jd, hd, hj⟩,
      route6NF_certified_iff.mpr ⟨dom, jd, hd, hj⟩⟩

/-- With complete domain and MVD declarations, the 4NF certification
    predicate for an assembled schema agrees with the semantic `Is4NF`
    predicate, and the route is `Certified`. -/
theorem totality_4nf_complete_agrees {Attr Val : Type} [DecidableEq Attr]
    {d : SemanticDeclaration Attr Val}
    {dom : Attr → DomainDecl Val} {mv : List (MVD Attr)}
    (hd : d.domains = some dom) (hm : d.mvds = some mv) :
    route4NF d = .Certified ∧
    ∀ S : RelvarSchema Attr Val, S.domainOf = dom → S.mvds = mv →
      (Certified4NF d S ↔ Is4NF S) := by
  refine ⟨route4NF_certified_iff.mpr ⟨dom, mv, hd, hm⟩, ?_⟩
  intro S hS1 hS2
  constructor
  · intro hc; exact hc.2.2
  · intro h4
    exact ⟨by rw [hd, hS1], by rw [hm, hS2], h4⟩

/-- With complete domain and JD declarations, the 5NF certification
    predicate for an assembled schema agrees with the semantic `Is5NF`
    predicate, and the route is `Certified`. -/
theorem totality_5nf_complete_agrees {Attr Val : Type} [DecidableEq Attr]
    {d : SemanticDeclaration Attr Val}
    {dom : Attr → DomainDecl Val} {jd : List (JD Attr)}
    (hd : d.domains = some dom) (hj : d.jds = some jd) :
    route5NF d = .Certified ∧
    ∀ S : RelvarSchema Attr Val, S.domainOf = dom → S.jds = jd →
      (Certified5NF d S ↔ Is5NF S) := by
  refine ⟨route5NF_certified_iff.mpr ⟨dom, jd, hd, hj⟩, ?_⟩
  intro S hS1 hS2
  constructor
  · intro hc; exact hc.2.2
  · intro h5
    exact ⟨by rw [hd, hS1], by rw [hj, hS2], h5⟩

/-- With complete domain and JD declarations, the 6NF certification
    predicate for an assembled schema agrees with the semantic `Is6NF`
    predicate, and the route is `Certified`. -/
theorem totality_6nf_complete_agrees {Attr Val : Type} [DecidableEq Attr]
    {d : SemanticDeclaration Attr Val}
    {dom : Attr → DomainDecl Val} {jd : List (JD Attr)}
    (hd : d.domains = some dom) (hj : d.jds = some jd) :
    route6NF d = .Certified ∧
    ∀ S : RelvarSchema Attr Val, S.domainOf = dom → S.jds = jd →
      (Certified6NF d S ↔ Is6NF S) := by
  refine ⟨route6NF_certified_iff.mpr ⟨dom, jd, hd, hj⟩, ?_⟩
  intro S hS1 hS2
  constructor
  · intro hc; exact hc.2.2
  · intro h6
    exact ⟨by rw [hd, hS1], by rw [hj, hS2], h6⟩

#print axioms satisfiesFD_of_subset
#print axioms agreeOn_of_agreeOn_superset
#print axioms oneNF_scalar_domain_terms
#print axioms oneNF_candidate_key_identity
#print axioms oneNF_set_semantics_fd
#print axioms oneNF_key_identity_filter
#print axioms twoNF_partial_dep_absurd
#print axioms partial_dep_heath_lossless
#print axioms bcnf_superkey_condition_3nf
#print axioms bcnf_dep_heath_lossless
#print axioms sci_heath_split_lossless
#print axioms sci_heath_split_drops_fd
#print axioms fourNF_mvd_superkey_condition
#print axioms fourNF_bcnf_sem_of_complete_keys
#print axioms mvd_fagin_lossless_split
#print axioms fiveNF_jd_implied_by_keys
#print axioms sknf_screen_strictly_weaker_parity
#print axioms fiveNFNotDKNFSchema_is1nf
#print axioms fiveNFNotDKNFSchema_empty_legal
#print axioms fiveNFNotDKNFSchema_is5nf
#print axioms fiveNFNotDKNFSchema_not_dknf
#print axioms flip_family_collect
#print axioms fiveNF_implies_etnf_jd_condition
#print axioms fiveNF_to_etnf
#print axioms etnf_screen_not_5nf_parity
#print axioms fourNF_screen_not_etnf_cyclic
#print axioms nestNF2_key_mem
#print axioms nestNF2_head
#print axioms unnest_insertContig_head
#print axioms unnest_insertContig_fresh
#print axioms unnest_nest_grouped_flat
#print axioms nf2_counterexample_not_pnf
#print axioms nf2_non_pnf_counterexample
#print axioms dknf_constraint_preservation
#print axioms dknf_insertion_preservation
#print axioms dknf_deletion_preservation
#print axioms route4NF_certified_iff
#print axioms route5NF_certified_iff
#print axioms route6NF_certified_iff
#print axioms totality_route4NF_refuse_of_missing_domains
#print axioms totality_route4NF_refuse_of_missing_mvds
#print axioms totality_route5NF_refuse_of_missing_domains
#print axioms totality_route5NF_refuse_of_missing_jds
#print axioms totality_route6NF_refuse_of_missing_domains
#print axioms totality_route6NF_refuse_of_missing_jds
#print axioms totality_missing_domains_forces_refuse
#print axioms totality_all_routes_certified
#print axioms totality_4nf_complete_agrees
#print axioms totality_5nf_complete_agrees
#print axioms totality_6nf_complete_agrees

end NormalForms.ClassicalRelationalClosure
