import Init

/-!
# RelationalDecompositions — Constructive 0NF, Heath (1971), and Fagin (1977)

AuthorityEffect: None. `certified_implies_authorized: false`.
Promoted from staged `atlas/ANA-057-NORMAL-FORMS/lean4/NormalForms.lean`
(Sections 1, 3, and 4) for `ANA-057-NORMAL-FORMS` claim `NF-07`.

Core Lean 4 only (`import Init`): no Mathlib, no `sorry`, no `admit`,
no custom `axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.RelationalDecompositions

/-! ## 1. Constructive List-Set Helpers -/

def memP {α : Type} (a : α) : List α → Prop
  | [] => False
  | x :: xs => a = x ∨ memP a xs

def memB {α : Type} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs =>
    match decEq a x with
    | isTrue _ => true
    | isFalse _ => memB a xs

theorem memB_eq_true_iff {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, memB a xs = true ↔ memP a xs
  | [] => ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  | x :: xs => by
    unfold memB memP
    cases decEq a x with
    | isTrue h =>
      exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
    | isFalse h =>
      constructor
      · intro hm
        exact Or.inr ((memB_eq_true_iff a xs).mp hm)
      · intro hp
        cases hp with
        | inl heq => exact False.elim (h heq)
        | inr hmem => exact (memB_eq_true_iff a xs).mpr hmem

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    match p x with
    | true => allB p xs
    | false => false

theorem allB_eq_true_iff {α : Type} (p : α → Bool) :
    ∀ xs : List α, allB p xs = true ↔ ∀ x, memP x xs → p x = true
  | [] => ⟨fun _ _ h => False.elim h, fun _ => rfl⟩
  | x :: xs => by
    unfold allB
    cases hx : p x with
    | true =>
      constructor
      · intro hall y hy
        cases hy with
        | inl heq => rw [heq]; exact hx
        | inr hmem => exact (allB_eq_true_iff p xs).mp hall y hmem
      · intro hall
        exact (allB_eq_true_iff p xs).mpr (fun y hy => hall y (Or.inr hy))
    | false =>
      constructor
      · intro h; exact Bool.noConfusion h
      · intro hall
        have hxt : p x = true := hall x (Or.inl rfl)
        rw [hx] at hxt
        exact Bool.noConfusion hxt

def subsetP {α : Type} (xs ys : List α) : Prop :=
  ∀ a, memP a xs → memP a ys

def subsetB {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  allB (fun a => memB a ys) xs

theorem subsetB_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    subsetB xs ys = true ↔ subsetP xs ys := by
  unfold subsetB subsetP
  constructor
  · intro h a ha
    exact (memB_eq_true_iff a ys).mp ((allB_eq_true_iff (fun x => memB x ys) xs).mp h a ha)
  · intro h
    exact (allB_eq_true_iff (fun x => memB x ys) xs).mpr
      (fun a ha => (memB_eq_true_iff a ys).mpr (h a ha))

theorem subsetP_refl {α : Type} (xs : List α) : subsetP xs xs :=
  fun _ h => h

theorem subsetP_trans {α : Type} {xs ys zs : List α}
    (h1 : subsetP xs ys) (h2 : subsetP ys zs) : subsetP xs zs :=
  fun a ha => h2 a (h1 a ha)

theorem memP_append {α : Type} (a : α) :
    ∀ (xs ys : List α), memP a (xs ++ ys) ↔ memP a xs ∨ memP a ys
  | [], ys => ⟨fun h => Or.inr h, fun h => h.elim False.elim id⟩
  | x :: xs, ys => by
    constructor
    · intro h
      cases h with
      | inl heq => exact Or.inl (Or.inl heq)
      | inr hmem =>
        cases (memP_append a xs ys).mp hmem with
        | inl h1 => exact Or.inl (Or.inr h1)
        | inr h2 => exact Or.inr h2
    · intro h
      cases h with
      | inl h1 =>
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_append a xs ys).mpr (Or.inl hmem))
      | inr h2 =>
        exact Or.inr ((memP_append a xs ys).mpr (Or.inr h2))

def diffL {α : Type} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | x :: xs, ys =>
    match memB x ys with
    | true => diffL xs ys
    | false => x :: diffL xs ys

theorem memP_diffL {α : Type} [DecidableEq α] (a : α) :
    ∀ (xs ys : List α), memP a (diffL xs ys) ↔ memP a xs ∧ ¬ memP a ys
  | [], _ => ⟨fun h => False.elim h, fun ⟨h, _⟩ => False.elim h⟩
  | x :: xs, ys => by
    unfold diffL
    cases hxy : memB x ys with
    | true =>
      have hx : memP x ys := (memB_eq_true_iff x ys).mp hxy
      constructor
      · intro h
        match (memP_diffL a xs ys).mp h with
        | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq =>
          rw [heq] at h2
          exact False.elim (h2 hx)
        | inr hmem => exact (memP_diffL a xs ys).mpr ⟨hmem, h2⟩
    | false =>
      have hnx : ¬ memP x ys := fun h =>
        Bool.noConfusion (hxy.symm.trans ((memB_eq_true_iff x ys).mpr h))
      constructor
      · intro h
        cases h with
        | inl heq =>
          rw [heq]
          exact ⟨Or.inl rfl, hnx⟩
        | inr hmem =>
          match (memP_diffL a xs ys).mp hmem with
          | ⟨h1, h2⟩ => exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr hmem => exact Or.inr ((memP_diffL a xs ys).mpr ⟨hmem, h2⟩)

/-! ## 2. Classical 0NF (`nf.classical.0nf`) -/

inductive Route0NF where
  | AcceptRawCarrier
  | RejectUnparseableCarrier
  | RequireRelationalDeclaration
  deriving DecidableEq, Repr

structure ParseRule (Carrier Val : Type) where
  parse : Carrier → Option (List Val)

def Is0NF {Carrier Val : Type} (rule : ParseRule Carrier Val) (raw : Carrier) : Prop :=
  ∃ vals : List Val, rule.parse raw = some vals

def is_0nf_compliant {Carrier Val : Type} (rule : ParseRule Carrier Val) (raw : Carrier) : Bool :=
  match rule.parse raw with
  | some _ => true
  | none => false

def route0NF {Carrier Val : Type}
    (rule : ParseRule Carrier Val) (raw : Carrier) (claimsRelation : Bool) : Route0NF :=
  match claimsRelation with
  | true => .RequireRelationalDeclaration
  | false =>
    match rule.parse raw with
    | some _ => .AcceptRawCarrier
    | none => .RejectUnparseableCarrier

theorem route0NF_sound {Carrier Val : Type}
    (rule : ParseRule Carrier Val) (raw : Carrier) :
    route0NF rule raw false = .AcceptRawCarrier ↔ Is0NF rule raw := by
  unfold route0NF Is0NF
  cases rule.parse raw with
  | none =>
    constructor
    · intro h; exact Route0NF.noConfusion h
    · intro ⟨_, h⟩; cases h
  | some vals =>
    exact ⟨fun _ => ⟨vals, rfl⟩, fun _ => rfl⟩

/-! ## 3. Relational Semantics, Heath (1971), and Fagin (1977) -/

abbrev Tuple (Attr Val : Type) := Attr → Val
abbrev Relation (Attr Val : Type) := List (Tuple Attr Val)

def agreeOn {Attr Val : Type} (xs : List Attr) (t1 t2 : Tuple Attr Val) : Prop :=
  ∀ a, memP a xs → t1 a = t2 a

def agreeOnB {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) : Bool :=
  allB (fun a => match decEq (t1 a) (t2 a) with | isTrue _ => true | isFalse _ => false) xs

theorem agreeOnB_eq_true_iff {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) :
    agreeOnB xs t1 t2 = true ↔ agreeOn xs t1 t2 := by
  unfold agreeOnB agreeOn
  constructor
  · intro h a ha
    have h1 := (allB_eq_true_iff _ xs).mp h a ha
    cases hdec : decEq (t1 a) (t2 a) with
    | isTrue heq => exact heq
    | isFalse _ => rw [hdec] at h1; exact Bool.noConfusion h1
  · intro h
    apply (allB_eq_true_iff _ xs).mpr
    intro a ha
    cases decEq (t1 a) (t2 a) with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne (h a ha))

def glue {Attr Val : Type} [DecidableEq Attr]
    (xs : List Attr) (t1 t2 : Tuple Attr Val) : Tuple Attr Val :=
  fun a =>
    match memB a xs with
    | true => t1 a
    | false => t2 a

structure FD (Attr : Type) where
  lhs : List Attr
  rhs : List Attr
  deriving DecidableEq, Repr

structure MVD (Attr : Type) where
  lhs : List Attr
  rhs : List Attr
  deriving DecidableEq, Repr

structure JD (Attr : Type) where
  comps : List (List Attr)
  deriving DecidableEq, Repr

def satisfiesFD {Attr Val : Type} (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 → agreeOn Y t1 t2

def satisfiesFDB {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (r : Relation Attr Val) (X Y : List Attr) : Bool :=
  allB (fun t1 => allB (fun t2 =>
    match agreeOnB X t1 t2 with
    | true => agreeOnB Y t1 t2
    | false => true) r) r

theorem satisfiesFDB_sound {Attr Val : Type} [DecidableEq Attr] [DecidableEq Val]
    (r : Relation Attr Val) (X Y : List Attr) :
    satisfiesFDB r X Y = true → satisfiesFD r X Y := by
  intro h t1 t2 ht1 ht2 hX
  have h1 := (allB_eq_true_iff _ r).mp h t1 ht1
  have h2 := (allB_eq_true_iff _ r).mp h1 t2 ht2
  have hXb : agreeOnB X t1 t2 = true := (agreeOnB_eq_true_iff X t1 t2).mpr hX
  rw [hXb] at h2
  exact (agreeOnB_eq_true_iff Y t1 t2).mp h2

theorem fd_set_invariant {Attr Val : Type} (r1 r2 : Relation Attr Val) (X Y : List Attr)
    (heq : ∀ t, memP t r1 ↔ memP t r2) :
    satisfiesFD r1 X Y ↔ satisfiesFD r2 X Y := by
  constructor
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mpr ht1) ((heq t2).mpr ht2) hX
  · intro h t1 t2 ht1 ht2 hX
    exact h t1 t2 ((heq t1).mp ht1) ((heq t2).mp ht2) hX

def satisfiesMVD {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr) : Prop :=
  ∀ t1 t2, memP t1 r → memP t2 r → agreeOn X t1 t2 →
    ∃ t3, memP t3 r ∧
      agreeOn X t3 t1 ∧
      agreeOn Y t3 t1 ∧
      agreeOn (diffL H (X ++ Y)) t3 t2

def inProjJoin {Attr Val : Type}
    (r : Relation Attr Val) (comps : List (List Attr)) (t : Tuple Attr Val) : Prop :=
  ∀ R, memP R comps → ∃ t', memP t' r ∧ agreeOn R t t'

def satisfiesJD {Attr Val : Type}
    (H : List Attr) (r : Relation Attr Val) (comps : List (List Attr)) : Prop :=
  ∀ t : Tuple Attr Val, inProjJoin r comps t → ∃ t', memP t' r ∧ agreeOn H t t'

theorem fd_implies_mvd {Attr Val : Type} [DecidableEq Attr]
    (H : List Attr) (r : Relation Attr Val) (X Y : List Attr)
    (hfd : satisfiesFD r X Y) : satisfiesMVD H r X Y := by
  intro t1 t2 ht1 ht2 hX
  have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
  refine ⟨t2, ht2, ?_, ?_, fun _ _ => rfl⟩
  · intro a ha; exact (hX a ha).symm
  · intro a ha; exact (hY a ha).symm

/-- Heath's Theorem (1971): a functional dependency `X → Y` on a relation whose
    heading is covered by `X ++ Y ++ Z` yields a lossless binary join over
    `[X ++ Y, X ++ Z]`. -/
theorem heath_lossless_join {Attr Val : Type}
    (H X Y Z : List Attr) (r : Relation Attr Val)
    (hcover : subsetP H (X ++ Y ++ Z))
    (hfd : satisfiesFD r X Y) :
    satisfiesJD H r [X ++ Y, X ++ Z] := by
  intro t hjoin
  match hjoin (X ++ Y) (Or.inl rfl), hjoin (X ++ Z) (Or.inr (Or.inl rfl)) with
  | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
    have hX : agreeOn X t1 t2 := by
      intro a ha
      have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
      have h2 := hag2 a ((memP_append a X Z).mpr (Or.inl ha))
      exact h1.symm.trans h2
    have hY : agreeOn Y t1 t2 := hfd t1 t2 ht1 ht2 hX
    refine ⟨t2, ht2, ?_⟩
    intro a haH
    have hcov := hcover a haH
    cases (memP_append a (X ++ Y) Z).mp hcov with
    | inl hXY =>
      cases (memP_append a X Y).mp hXY with
      | inl haX => exact hag2 a ((memP_append a X Z).mpr (Or.inl haX))
      | inr haY => exact (hag1 a ((memP_append a X Y).mpr (Or.inr haY))).trans (hY a haY)
    | inr haZ => exact hag2 a ((memP_append a X Z).mpr (Or.inr haZ))

/-- Fagin's Theorem (1977): for `X, Y ⊆ H`, a multivalued dependency `X ↠ Y`
    holds iff the binary decomposition `[X ++ Y, X ++ (H \ (X ++ Y))]` is
    lossless on `r`. -/
theorem fagin_mvd_lossless_join {Attr Val : Type} [DecidableEq Attr]
    (H X Y : List Attr) (r : Relation Attr Val)
    (hXH : subsetP X H) (hYH : subsetP Y H) :
    satisfiesMVD H r X Y ↔ satisfiesJD H r [X ++ Y, X ++ diffL H (X ++ Y)] := by
  constructor
  · intro hmvd t hjoin
    match hjoin (X ++ Y) (Or.inl rfl),
          hjoin (X ++ diffL H (X ++ Y)) (Or.inr (Or.inl rfl)) with
    | ⟨t1, ht1, hag1⟩, ⟨t2, ht2, hag2⟩ =>
      have hX : agreeOn X t1 t2 := by
        intro a ha
        have h1 := hag1 a ((memP_append a X Y).mpr (Or.inl ha))
        have h2 := hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inl ha))
        exact h1.symm.trans h2
      match hmvd t1 t2 ht1 ht2 hX with
      | ⟨t3, ht3, h3X, h3Y, h3Z⟩ =>
        refine ⟨t3, ht3, ?_⟩
        intro a haH
        cases hmem : memB a (X ++ Y) with
        | true =>
          have haXY : memP a (X ++ Y) := (memB_eq_true_iff a (X ++ Y)).mp hmem
          cases (memP_append a X Y).mp haXY with
          | inl haX => exact (hag1 a haXY).trans (h3X a haX).symm
          | inr haY => exact (hag1 a haXY).trans (h3Y a haY).symm
        | false =>
          have hnaXY : ¬ memP a (X ++ Y) := fun h =>
            Bool.noConfusion (hmem.symm.trans ((memB_eq_true_iff a (X ++ Y)).mpr h))
          have haZ : memP a (diffL H (X ++ Y)) := (memP_diffL a H (X ++ Y)).mpr ⟨haH, hnaXY⟩
          exact (hag2 a ((memP_append a X (diffL H (X ++ Y))).mpr (Or.inr haZ))).trans
            (h3Z a haZ).symm
  · intro hjd t1 t2 ht1 ht2 hX
    let t := glue (X ++ Y) t1 t2
    have hjoin : inProjJoin r [X ++ Y, X ++ diffL H (X ++ Y)] t := by
      intro R hR
      cases hR with
      | inl hR1 =>
        rw [hR1]
        refine ⟨t1, ht1, ?_⟩
        intro a ha
        unfold t glue
        have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr ha
        rw [hm]
      | inr hRrest =>
        cases hRrest with
        | inl hR2 =>
          rw [hR2]
          refine ⟨t2, ht2, ?_⟩
          intro a ha
          unfold t glue
          cases (memP_append a X (diffL H (X ++ Y))).mp ha with
          | inl haX =>
            have haXY : memP a (X ++ Y) := (memP_append a X Y).mpr (Or.inl haX)
            have hm : memB a (X ++ Y) = true := (memB_eq_true_iff a (X ++ Y)).mpr haXY
            rw [hm]
            exact hX a haX
          | inr haZ =>
            have hnaXY : ¬ memP a (X ++ Y) := ((memP_diffL a H (X ++ Y)).mp haZ).2
            cases hm : memB a (X ++ Y) with
            | false => rfl
            | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))
        | inr hnil => exact False.elim hnil
    match hjd t hjoin with
    | ⟨t3, ht3, hagH⟩ =>
      refine ⟨t3, ht3, ?_, ?_, ?_⟩
      · intro a haX
        have h1 := (hagH a (hXH a haX)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inl haX))
        rw [hm] at h1
        exact h1
      · intro a haY
        have h1 := (hagH a (hYH a haY)).symm
        unfold t glue at h1
        have hm : memB a (X ++ Y) = true :=
          (memB_eq_true_iff a (X ++ Y)).mpr ((memP_append a X Y).mpr (Or.inr haY))
        rw [hm] at h1
        exact h1
      · intro a haZ
        match (memP_diffL a H (X ++ Y)).mp haZ with
        | ⟨haH, hnaXY⟩ =>
          have h1 := (hagH a haH).symm
          unfold t glue at h1
          cases hm : memB a (X ++ Y) with
          | false => rw [hm] at h1; exact h1
          | true => exact False.elim (hnaXY ((memB_eq_true_iff a (X ++ Y)).mp hm))

#print axioms route0NF_sound
#print axioms agreeOnB_eq_true_iff
#print axioms satisfiesFDB_sound
#print axioms fd_set_invariant
#print axioms fd_implies_mvd
#print axioms heath_lossless_join
#print axioms fagin_mvd_lossless_join

end NormalForms.RelationalDecompositions

