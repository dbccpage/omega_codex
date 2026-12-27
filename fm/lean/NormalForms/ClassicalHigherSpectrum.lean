import ClassicalThreeNf

/-!
# ClassicalHigherSpectrum — 4NF, ETNF, RFNF, SKNF, 5NF, 6NF, DKNF & NF2 PNF Inversion

AuthorityEffect: None. `certified_implies_authorized: false`.

Promotes Sections 6 & 7 of staged `atlas/ANA-057-NORMAL-FORMS/lean4/NormalForms.lean`,
reusing list-set and relational schema primitives from `RelationalDecompositions`
and `ClassicalThreeNf` with zero duplication. Discharges:
- `obl.etnf.between_4nf_and_5nf`: `sknf_implies_rfnf`, `rfnf_implies_etnf`,
  `etnf_implies_4nf`, `fourNF_implies_bcnf`, `sixNF_implies_fiveNF`,
  `dknf_implies_fiveNF`, `dknf_fd_fragment_iff`.
- Concrete separation witnesses: `sjt_is_3nf`, `sjt_not_bcnf`,
  `parity_satisfies_sknf`, `parity_satisfies_all_keys`,
  `sknf_not_imply_5nf_parity_witness`.
- `obl.nf2.nest_unnest_algebraic_isomorphism`: `nf2_nest_unnest_pnf`.

No Mathlib, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.ClassicalHigherSpectrum

open NormalForms.RelationalDecompositions
open NormalForms.ClassicalThreeNf

/-! ## 1. List Helpers (`filterL`, `unionAll`) -/

def filterL {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    match p x with
    | true => x :: filterL p xs
    | false => filterL p xs

theorem memP_filterL {α : Type} (p : α → Bool) (a : α) :
    ∀ xs : List α, memP a (filterL p xs) ↔ memP a xs ∧ p a = true
  | [] => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | x :: xs => by
    unfold filterL
    cases hpx : p x with
    | true =>
      constructor
      · intro h
        cases h with
        | inl heq => rw [heq]; exact ⟨Or.inl rfl, hpx⟩
        | inr hmem =>
          match (memP_filterL p a xs).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_filterL p a xs).mpr ⟨hmem, h2⟩)
    | false =>
      constructor
      · intro h
        match (memP_filterL p a xs).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq =>
          rw [heq, hpx] at h2
          exact Bool.noConfusion h2
        | inr hmem => exact (memP_filterL p a xs).mpr ⟨hmem, h2⟩

def unionAll {α : Type} : List (List α) → List α
  | [] => []
  | xs :: rest => xs ++ unionAll rest

theorem memP_unionAll {α : Type} (a : α) :
    ∀ xss : List (List α), memP a (unionAll xss) ↔ ∃ xs, memP xs xss ∧ memP a xs
  | [] => ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => False.elim h⟩
  | xs :: rest => by
    unfold unionAll
    constructor
    · intro h
      cases (memP_append a xs (unionAll rest)).mp h with
      | inl hxs => exact ⟨xs, Or.inl rfl, hxs⟩
      | inr hrest =>
        match (memP_unionAll a rest).mp hrest with
        | ⟨ys, hys, hay⟩ => exact ⟨ys, Or.inr hys, hay⟩
    · intro ⟨ys, hys, hay⟩
      cases hys with
      | inl heq =>
        rw [heq] at hay
        exact (memP_append a xs (unionAll rest)).mpr (Or.inl hay)
      | inr hmem =>
        exact (memP_append a xs (unionAll rest)).mpr
          (Or.inr ((memP_unionAll a rest).mpr ⟨ys, hmem, hay⟩))

/-! ## 2. Higher Classical Spectrum (4NF, ETNF, RFNF, SKNF, 5NF, 6NF, DKNF) -/

def is_1nf_compliant {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) : Bool :=
  let scalarOk := allB (fun a => match (S.domainOf a).kind with | .scalar => true | _ => false) S.heading
  let nonEmptyKeys := match S.candidateKeys with | [] => false | _ :: _ => true
  let keysInHeading := allB (fun K => subsetB K S.heading) S.candidateKeys
  let keysMinimal := allB (fun K1 => allB (fun K2 => !(properSubsetB K1 K2)) S.candidateKeys) S.candidateKeys
  scalarOk && nonEmptyKeys && keysInHeading && keysMinimal

def is_3nf_compliant_fds {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd =>
    match isSuperkeyB candidateKeys fd.lhs with
    | true => true
    | false => allB (fun a => isPrimeB candidateKeys a) fd.rhs) nonTrivialFDs

def is_bcnf_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (nonTrivialFDs : List (FD Attr)) : Bool :=
  allB (fun fd => isSuperkeyB candidateKeys fd.lhs) nonTrivialFDs

def SemEntailsFD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (X Y : List Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesFD r X Y

def SemEntailsMVD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (X Y : List Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesMVD S.heading r X Y

def SemEntailsJD {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (jd : JD Attr) : Prop :=
  ∀ r, isLegalInstance S r → satisfiesJD S.heading r jd.comps

def IsTrivialMVD {Attr : Type} (H X Y : List Attr) : Prop :=
  subsetP Y X ∨ subsetP H (X ++ Y)

def IsTrivialJD {Attr : Type} (H : List Attr) (jd : JD Attr) : Prop :=
  ∃ R, memP R jd.comps ∧ subsetP H R

def IsCoveringJD {Attr : Type} (H : List Attr) (jd : JD Attr) : Prop :=
  subsetP H (unionAll jd.comps)

def JDImpliedByKeys {Attr Val : Type}
    (S : RelvarSchema Attr Val) (jd : JD Attr) : Prop :=
  ∀ r, satisfiesDomains S r → satisfiesKeys S r → satisfiesJD S.heading r jd.comps

structure IsBCNF_Sem {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  bcnfSemCond :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ subsetP Y X →
      SemEntailsFD S X Y →
      isSuperkey S.candidateKeys X

structure Is4NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  mvdSuperkey :
    ∀ X Y : List Attr,
      subsetP X S.heading →
      subsetP Y S.heading →
      ¬ IsTrivialMVD S.heading X Y →
      SemEntailsMVD S X Y →
      isSuperkey S.candidateKeys X

structure IsETNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  etnfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      ∃ R, memP R jd.comps ∧ isSuperkey S.candidateKeys R

def is_etnf_jd_compliant {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  anyB (isSuperkeyB candidateKeys) jd.comps

structure IsRFNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  rfnfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      subsetP S.heading (unionAll (filterL (isSuperkeyB S.candidateKeys) jd.comps))

def is_rfnf_jd_compliant {Attr : Type} [DecidableEq Attr]
    (heading : List Attr) (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  subsetB heading (unionAll (filterL (isSuperkeyB candidateKeys) jd.comps))

structure IsSKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  baseBCNF : IsBCNF_Sem S
  sknfCond :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      IsCoveringJD S.heading jd →
      SemEntailsJD S jd →
      ∀ R, memP R jd.comps → isSuperkey S.candidateKeys R

def isSKNF_JD {Attr : Type} [DecidableEq Attr]
    (candidateKeys : List (List Attr)) (jd : JD Attr) : Bool :=
  allB (fun R => isSuperkeyB candidateKeys R) jd.comps

structure Is5NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  jdImplied :
    ∀ jd : JD Attr,
      ¬ IsTrivialJD S.heading jd →
      SemEntailsJD S jd →
      JDImpliedByKeys S jd

structure Is6NF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  onlyTrivialJD :
    ∀ jd : JD Attr, SemEntailsJD S jd → IsTrivialJD S.heading jd

structure IsDKNF {Attr Val : Type} [DecidableEq Attr] (S : RelvarSchema Attr Val) : Prop where
  base1NF : Is1NF S
  allConstraintsFromDomainKey :
    ∀ P : Relation Attr Val → Prop,
      (∀ r, isLegalInstance S r → P r) →
      (∀ r, satisfiesDomains S r → satisfiesKeys S r → P r)

def is_dknf_fd_fragment_compliant {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (nonTrivialFDs : List (FD Attr)) : Bool :=
  is_1nf_compliant S && is_bcnf_compliant S.candidateKeys nonTrivialFDs

theorem dknf_fd_fragment_iff {Attr Val : Type} [DecidableEq Attr]
    (S : RelvarSchema Attr Val) (nonTrivialFDs : List (FD Attr)) :
    is_dknf_fd_fragment_compliant S nonTrivialFDs = true ↔
      is_1nf_compliant S = true ∧ is_bcnf_compliant S.candidateKeys nonTrivialFDs = true := by
  unfold is_dknf_fd_fragment_compliant
  cases is_1nf_compliant S <;> cases is_bcnf_compliant S.candidateKeys nonTrivialFDs <;> simp

theorem sknf_implies_rfnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsSKNF S) : IsRFNF S := by
  refine ⟨h.baseBCNF, ?_⟩
  intro jd hnt hcov hent a haH
  match (memP_unionAll a jd.comps).mp (hcov a haH) with
  | ⟨R, hR, haR⟩ =>
    have hsk : isSuperkey S.candidateKeys R := h.sknfCond jd hnt hcov hent R hR
    have hskB : isSuperkeyB S.candidateKeys R = true := (isSuperkeyB_eq_true_iff _ _).mpr hsk
    exact (memP_unionAll a _).mpr ⟨R, (memP_filterL _ R jd.comps).mpr ⟨hR, hskB⟩, haR⟩

theorem rfnf_implies_etnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (hNonEmpty : ∃ a, memP a S.heading)
    (h : IsRFNF S) : IsETNF S := by
  refine ⟨h.baseBCNF, ?_⟩
  intro jd hnt hcov hent
  match hNonEmpty with
  | ⟨a, haH⟩ =>
    have haU := h.rfnfCond jd hnt hcov hent a haH
    match (memP_unionAll a _).mp haU with
    | ⟨R, hRf, _⟩ =>
      match (memP_filterL _ R jd.comps).mp hRf with
      | ⟨hR, hskB⟩ => exact ⟨R, hR, (isSuperkeyB_eq_true_iff _ _).mp hskB⟩

theorem etnf_implies_4nf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsETNF S) : Is4NF S := by
  refine ⟨h.baseBCNF.base1NF, ?_⟩
  intro X Y hXH hYH hntMVD hmvd
  have hNotYX : ¬ subsetP Y X := fun hsub => hntMVD (Or.inl hsub)
  have hNotHXY : ¬ subsetP S.heading (X ++ Y) := fun hsub => hntMVD (Or.inr hsub)
  let Z := diffL S.heading (X ++ Y)
  have hZH : subsetP Z S.heading := fun a ha => ((memP_diffL a S.heading (X ++ Y)).mp ha).1
  let jd : JD Attr := ⟨[X ++ Y, X ++ Z]⟩
  have hJDent : SemEntailsJD S jd := fun r hr =>
    (fagin_mvd_lossless_join S.heading X Y r hXH hYH).mp (hmvd r hr)
  have hJDcov : IsCoveringJD S.heading jd := by
    intro a haH
    cases hm : memB a (X ++ Y) with
    | true =>
      exact (memP_unionAll a jd.comps).mpr
        ⟨X ++ Y, Or.inl rfl, (memB_eq_true_iff a (X ++ Y)).mp hm⟩
    | false =>
      have hna : ¬ memP a (X ++ Y) := fun hp =>
        Bool.noConfusion (hm.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr hp))
      have haZ : memP a Z := (memP_diffL a S.heading (X ++ Y)).mpr ⟨haH, hna⟩
      exact (memP_unionAll a jd.comps).mpr
        ⟨X ++ Z, Or.inr (Or.inl rfl), (memP_append a X Z).mpr (Or.inr haZ)⟩
  have hJDnt : ¬ IsTrivialJD S.heading jd := by
    intro ⟨R, hR, hHR⟩
    cases hR with
    | inl hR1 => rw [hR1] at hHR; exact hNotHXY hHR
    | inr hRrest =>
      cases hRrest with
      | inl hR2 =>
        rw [hR2] at hHR
        match exists_not_mem_of_not_subsetP Y X hNotYX with
        | ⟨y, hyY, hnyX⟩ =>
          cases (memP_append y X Z).mp (hHR y (hYH y hyY)) with
          | inl hyX => exact hnyX hyX
          | inr hyZ =>
            exact ((memP_diffL y S.heading (X ++ Y)).mp hyZ).2
              ((memP_append y X Y).mpr (Or.inr hyY))
      | inr hnil => exact False.elim hnil
  match h.etnfCond jd hJDnt hJDcov hJDent with
  | ⟨R, hR, ⟨K, hK, hKR⟩⟩ =>
    cases hR with
    | inl hR1 =>
      rw [hR1] at hKR
      have hNotZX : ¬ subsetP Z X := by
        intro hZX
        match exists_not_mem_of_not_subsetP S.heading (X ++ Y) hNotHXY with
        | ⟨z, hzH, hnzXY⟩ =>
          have hzZ : memP z Z := (memP_diffL z S.heading (X ++ Y)).mpr ⟨hzH, hnzXY⟩
          exact hnzXY ((memP_append z X Y).mpr (Or.inl (hZX z hzZ)))
      have hSemXZ : SemEntailsFD S X Z := by
        intro r hr t1 t2 ht1 ht2 hAgX
        match hmvd r hr t1 t2 ht1 ht2 hAgX with
        | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
          have hAgK : agreeOn K t3 t1 := by
            intro a haK
            cases (memP_append a X Y).mp (hKR a haK) with
            | inl haX => exact h3X a haX
            | inr haY => exact h3Y a haY
          have hAgH : agreeOn S.heading t3 t1 := hr.2.1 K hK t3 t1 ht3 ht1 hAgK
          intro a haZ
          exact (hAgH a (hZH a haZ)).symm.trans (h3Z a haZ)
      exact h.baseBCNF.bcnfSemCond X Z hXH hZH hNotZX hSemXZ
    | inr hRrest =>
      cases hRrest with
      | inl hR2 =>
        rw [hR2] at hKR
        have hSemXY : SemEntailsFD S X Y := by
          intro r hr t1 t2 ht1 ht2 hAgX
          match hmvd r hr t1 t2 ht1 ht2 hAgX with
          | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
            have hAgK : agreeOn K t3 t2 := by
              intro a haK
              cases (memP_append a X Z).mp (hKR a haK) with
              | inl haX => exact (h3X a haX).trans (hAgX a haX)
              | inr haZ => exact h3Z a haZ
            have hAgH : agreeOn S.heading t3 t2 := hr.2.1 K hK t3 t2 ht3 ht2 hAgK
            intro a haY
            exact (h3Y a haY).symm.trans (hAgH a (hYH a haY))
        exact h.baseBCNF.bcnfSemCond X Y hXH hYH hNotYX hSemXY
      | inr hnil => exact False.elim hnil

theorem sixNF_implies_fiveNF {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : Is6NF S) : Is5NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro jd hnt hent
  exact False.elim (hnt (h.onlyTrivialJD jd hent))

theorem dknf_implies_fiveNF {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val} (h : IsDKNF S) : Is5NF S := by
  refine ⟨h.base1NF, ?_⟩
  intro jd _ hent
  exact h.allConstraintsFromDomainKey (fun r => satisfiesJD S.heading r jd.comps) hent

theorem fourNF_implies_bcnf {Attr Val : Type} [DecidableEq Attr]
    {S : RelvarSchema Attr Val}
    (hKeyComplete : ∀ X, subsetP X S.heading → SemEntailsFD S X S.heading → isSuperkey S.candidateKeys X)
    (h4 : Is4NF S) : IsBCNF_Sem S := by
  refine ⟨h4.base1NF, ?_⟩
  intro X Y hXH hYH hNotYX hfd
  cases hcov : subsetB S.heading (X ++ Y) with
  | true =>
    have hHXY : subsetP S.heading (X ++ Y) := (subsetB_eq_true_iff S.heading (X ++ Y)).mp hcov
    apply hKeyComplete X hXH
    intro r hr t1 t2 ht1 ht2 hAgX a haH
    cases (memP_append a X Y).mp (hHXY a haH) with
    | inl haX => exact hAgX a haX
    | inr haY => exact hfd r hr t1 t2 ht1 ht2 hAgX a haY
  | false =>
    have hNotHXY : ¬ subsetP S.heading (X ++ Y) := fun h =>
      Bool.noConfusion (hcov.symm.trans ((subsetB_eq_true_iff S.heading (X ++ Y)).mpr h))
    have hntMVD : ¬ IsTrivialMVD S.heading X Y := fun h => h.elim hNotYX hNotHXY
    have hmvd : SemEntailsMVD S X Y := fun r hr => fd_implies_mvd S.heading r X Y (hfd r hr)
    exact h4.mvdSuperkey X Y hXH hYH hntMVD hmvd

inductive AttrSJT where | S | J | T deriving DecidableEq, Repr
def sjtKeys : List (List AttrSJT) := [[.S, .J], [.S, .T]]
def sjtFDs : List (FD AttrSJT) := [⟨[.S, .J], [.T]⟩, ⟨[.T], [.J]⟩]
theorem sjt_is_3nf : is_3nf_compliant_fds sjtKeys sjtFDs = true := rfl
theorem sjt_not_bcnf : is_bcnf_compliant sjtKeys sjtFDs = false := rfl

inductive AttrABC where | A | B | C deriving DecidableEq, Repr
def parityHeading : List AttrABC := [.A, .B, .C]
def parityKeys : List (List AttrABC) := [[.A, .B], [.B, .C], [.A, .C]]
def parityJD : JD AttrABC := ⟨[[.A, .B], [.B, .C], [.A, .C]]⟩

def mkTuple3 (a b c : Bool) : Tuple AttrABC Bool
  | .A => a | .B => b | .C => c

def parityRel : Relation AttrABC Bool :=
  [ mkTuple3 false false false, mkTuple3 false true true
  , mkTuple3 true false true,   mkTuple3 true true false ]

def spuriousTuple : Tuple AttrABC Bool := mkTuple3 false false true

theorem parity_satisfies_sknf : isSKNF_JD parityKeys parityJD = true := rfl

theorem parity_satisfies_all_keys :
    ∀ K, memP K parityKeys → satisfiesFD parityRel K parityHeading := by
  intro K hK
  cases hK with
  | inl hAB => rw [hAB]; exact satisfiesFDB_sound parityRel [.A, .B] parityHeading rfl
  | inr hr1 =>
    cases hr1 with
    | inl hBC => rw [hBC]; exact satisfiesFDB_sound parityRel [.B, .C] parityHeading rfl
    | inr hr2 =>
      cases hr2 with
      | inl hAC => rw [hAC]; exact satisfiesFDB_sound parityRel [.A, .C] parityHeading rfl
      | inr hnil => exact False.elim hnil

theorem sknf_not_imply_5nf_parity_witness :
    ¬ satisfiesJD parityHeading parityRel parityJD.comps := by
  have hjoin : inProjJoin parityRel parityJD.comps spuriousTuple := by
    intro R hR
    cases hR with
    | inl hAB =>
      rw [hAB]; exact ⟨mkTuple3 false false false, Or.inl rfl,
        (agreeOnB_eq_true_iff [.A, .B] spuriousTuple (mkTuple3 false false false)).mp rfl⟩
    | inr hr1 =>
      cases hr1 with
      | inl hBC =>
        rw [hBC]; exact ⟨mkTuple3 true false true, Or.inr (Or.inr (Or.inl rfl)),
          (agreeOnB_eq_true_iff [.B, .C] spuriousTuple (mkTuple3 true false true)).mp rfl⟩
      | inr hr2 =>
        cases hr2 with
        | inl hAC =>
          rw [hAC]; exact ⟨mkTuple3 false true true, Or.inr (Or.inl rfl),
            (agreeOnB_eq_true_iff [.A, .C] spuriousTuple (mkTuple3 false true true)).mp rfl⟩
        | inr hnil => exact False.elim hnil
  intro hjd
  match hjd spuriousTuple hjoin with
  | ⟨t', ht', hag⟩ =>
    cases ht' with
    | inl h1 => rw [h1] at hag; exact Bool.noConfusion (hag .C (Or.inr (Or.inr (Or.inl rfl))))
    | inr hr1 =>
      cases hr1 with
      | inl h2 => rw [h2] at hag; exact Bool.noConfusion (hag .B (Or.inr (Or.inl rfl)))
      | inr hr2 =>
        cases hr2 with
        | inl h3 => rw [h3] at hag; exact Bool.noConfusion (hag .A (Or.inl rfl))
        | inr hr3 =>
          cases hr3 with
          | inl h4 => rw [h4] at hag; exact Bool.noConfusion (hag .A (Or.inl rfl))
          | inr hnil => exact False.elim hnil

/-! ## 3. NF2 Nested Relation Algebra (`obl.nf2.nest_unnest_algebraic_isomorphism`) -/

def unnestOne {K A B : Type} (k : K) (a : A) : List B → List (K × A × B)
  | [] => []
  | b :: bs => (k, a, b) :: unnestOne k a bs

def unnestNF2 {K A B : Type} : List (K × A × List B) → List (K × A × B)
  | [] => []
  | (k, a, bs) :: rest => unnestOne k a bs ++ unnestNF2 rest

def insertContig {K A B : Type} [DecidableEq K] (k : K) (a : A) (b : B) :
    List (K × A × List B) → List (K × A × List B)
  | [] => [(k, a, [b])]
  | (k', a', bs) :: rest =>
    if k = k' then (k', a', b :: bs) :: rest
    else (k, a, [b]) :: (k', a', bs) :: rest

def nestNF2 {K A B : Type} [DecidableEq K] : List (K × A × B) → List (K × A × List B)
  | [] => []
  | (k, a, b) :: rest => insertContig k a b (nestNF2 rest)

def IsPartitionedNF {K A B : Type} : List (K × A × List B) → Prop
  | [] => True
  | (_, _, []) :: _ => False
  | [(_, _, _ :: _)] => True
  | (k1, _, _ :: _) :: (k2, a2, bs2) :: rest =>
    k1 ≠ k2 ∧ IsPartitionedNF ((k2, a2, bs2) :: rest)

private theorem nestNF2_unnestOne_eq {K A B : Type} [DecidableEq K]
    (k : K) (a : A) (tail : List (K × A × List B))
    (hinv : nestNF2 (unnestNF2 tail) = tail)
    (htail : ∀ k' a' bs' rest', tail = (k', a', bs') :: rest' → k ≠ k') :
    ∀ (b : B) (bs : List B),
      nestNF2 (unnestOne k a (b :: bs) ++ unnestNF2 tail) = (k, a, b :: bs) :: tail
  | b, [] => by
    change insertContig k a b (nestNF2 (unnestNF2 tail)) = (k, a, [b]) :: tail
    rw [hinv]
    cases tail with
    | nil => rfl
    | cons entry rest =>
      rcases entry with ⟨k', a', bs'⟩
      have hne : k ≠ k' := htail k' a' bs' rest rfl
      dsimp only [insertContig]
      rw [ite_eq_right hne]
  | b1, b2 :: bs => by
    have ih := nestNF2_unnestOne_eq k a tail hinv htail b2 bs
    change insertContig k a b1 (nestNF2 (unnestOne k a (b2 :: bs) ++ unnestNF2 tail)) =
           (k, a, b1 :: b2 :: bs) :: tail
    rw [ih]
    dsimp only [insertContig]
    rw [ite_eq_left rfl]

/-- Schek & Scholl (1986) PNF inversion theorem (`obl.nf2.nest_unnest_algebraic_isomorphism`). -/
theorem nf2_nest_unnest_pnf {K A B : Type} [DecidableEq K] :
    ∀ r : List (K × A × List B), IsPartitionedNF r → nestNF2 (unnestNF2 r) = r
  | [], _ => rfl
  | (_, _, []) :: _, hpnf => False.elim hpnf
  | [(k, a, b :: bs)], _ =>
    nestNF2_unnestOne_eq k a [] rfl (fun _ _ _ _ h => by cases h) b bs
  | (k1, a1, b1 :: bs1) :: (k2, a2, bs2) :: rest, ⟨hne, hrest⟩ =>
    let tail := (k2, a2, bs2) :: rest
    have ih : nestNF2 (unnestNF2 tail) = tail := nf2_nest_unnest_pnf tail hrest
    nestNF2_unnestOne_eq k1 a1 tail ih
      (fun k' a' bs' rest' heq => by
        change (k2, a2, bs2) :: rest = (k', a', bs') :: rest' at heq
        injection heq with hhd _
        injection hhd with hk _
        subst hk
        exact hne) b1 bs1

#print axioms memP_filterL
#print axioms memP_unionAll
#print axioms dknf_fd_fragment_iff
#print axioms sknf_implies_rfnf
#print axioms rfnf_implies_etnf
#print axioms etnf_implies_4nf
#print axioms sixNF_implies_fiveNF
#print axioms dknf_implies_fiveNF
#print axioms fourNF_implies_bcnf
#print axioms sjt_is_3nf
#print axioms sjt_not_bcnf
#print axioms parity_satisfies_sknf
#print axioms parity_satisfies_all_keys
#print axioms sknf_not_imply_5nf_parity_witness
#print axioms nf2_nest_unnest_pnf

end NormalForms.ClassicalHigherSpectrum
