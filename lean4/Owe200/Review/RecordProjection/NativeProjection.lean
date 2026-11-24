import RecordEnvironment

namespace Owe200.PackedTranslation.Native

open Lean Lean4Lean

abbrev typeExpr : Expr := .const ``Owe200.Packed []
abbrev smallExpr : Expr := .sort (.succ .zero)
abbrev mkExpr (a x : Expr) : Expr := .app (.app (.const ``Owe200.Packed.mk []) a) x
abbrev fstExpr (p : Expr) : Expr := .proj ``Owe200.Packed 0 p
abbrev sndExpr (p : Expr) : Expr := .proj ``Owe200.Packed 1 p

/-- Extend the translator for inputs from the surrounding calculus. Primitive
    projections of this record accept exactly its two field indices. -/
def lower (external : Expr → Option VExpr) : Expr → Option VExpr
  | .const ``Owe200.Packed [] => some box
  | .sort (.succ .zero) => some small
  | .app (.app (.const ``Owe200.Packed.mk []) a) x => do
    return pack (← lower external a) (← lower external x)
  | .proj ``Owe200.Packed 0 p => (lower external p).map carrier
  | .proj ``Owe200.Packed 1 p => (lower external p).map element
  | .proj ``Owe200.Packed _ _ => none
  | other => external other

/-- A source derivation on native expression forms. Its leaves are supplied
    judgments for other rules in the same context. -/
inductive Derivation (leaf : Expr → Expr → Expr → Prop) : Expr → Expr → Expr → Prop where
  | input : leaf t u A → Derivation leaf t u A
  | symm : Derivation leaf t u A → Derivation leaf u t A
  | trans : Derivation leaf t u A → Derivation leaf u v A → Derivation leaf t v A
  | convert : Derivation leaf A B smallExpr → Derivation leaf t u A → Derivation leaf t u B
  | mk : Derivation leaf A B smallExpr → Derivation leaf x y A →
    Derivation leaf (mkExpr A x) (mkExpr B y) typeExpr
  | fst : Derivation leaf p q typeExpr → Derivation leaf (fstExpr p) (fstExpr q) smallExpr
  | snd : Derivation leaf p q typeExpr → Derivation leaf (sndExpr p) (sndExpr q) (fstExpr p)
  | fstBeta : Derivation leaf A A smallExpr → Derivation leaf x x A →
    Derivation leaf (fstExpr (mkExpr A x)) A smallExpr
  | sndBeta : Derivation leaf A A smallExpr → Derivation leaf x x A →
    Derivation leaf (sndExpr (mkExpr A x)) x A
  | eta : Derivation leaf p p typeExpr → Derivation leaf (mkExpr (fstExpr p) (sndExpr p)) p typeExpr

def Covered (external : Expr → Option VExpr) (U : Nat) (Γ : List VExpr) (t u A : Expr) : Prop :=
  ∃ t' u' A', lower external t = some t' ∧ lower external u = some u' ∧
    lower external A = some A' ∧ recordEnv.IsDefEq U Γ t' u' A'

/-- Every derivation in the record fragment translates, provided its open
    inputs translate. All three translated expressions are produced by lower. -/
theorem forward {external : Expr → Option VExpr} {leaf : Expr → Expr → Expr → Prop}
    {U : Nat} {Γ : List VExpr} (wf : OnCtx Γ (recordEnv.IsType U))
    (inputs : ∀ {t u A}, leaf t u A → Covered external U Γ t u A)
    {t u A : Expr} (d : Derivation leaf t u A) : Covered external U Γ t u A := by
  induction d with
  | input h => exact inputs h
  | symm _ ih =>
    obtain ⟨t, u, A, ht, hu, hA, h⟩ := ih
    exact ⟨u, t, A, hu, ht, hA, h.symm⟩
  | trans _ _ h₁ h₂ =>
    obtain ⟨t, u, A, ht, hu, hA, h⟩ := h₁
    obtain ⟨_, v, _, hu', hv, hA', k⟩ := h₂
    cases Option.some.inj (hu'.symm.trans hu)
    cases Option.some.inj (hA'.symm.trans hA)
    exact ⟨_, _, _, ht, hv, hA, h.trans k⟩
  | convert _ _ h₁ h₂ =>
    obtain ⟨A, B, _, hA, hB, hsort, h⟩ := h₁
    obtain ⟨t, u, _, ht, hu, hA', k⟩ := h₂
    cases hsort
    cases Option.some.inj (hA'.symm.trans hA)
    exact ⟨_, _, _, ht, hu, hB, .defeqDF h k⟩
  | mk _ _ h₁ h₂ =>
    obtain ⟨A, B, _, hA, hB, hsort, h⟩ := h₁
    obtain ⟨x, y, _, hx, hy, hA', k⟩ := h₂
    cases hsort
    cases Option.some.inj (hA'.symm.trans hA)
    exact ⟨_, _, _, by simp [mkExpr, lower, hA, hx], by simp [mkExpr, lower, hB, hy], rfl,
      pack_congr recordEnv_signature.toConstructors h k⟩
  | fst _ ih =>
    obtain ⟨p, q, _, hp, hq, hbox, h⟩ := ih
    cases hbox
    exact ⟨_, _, _, by simp [fstExpr, lower, hp], by simp [fstExpr, lower, hq], rfl,
      record_carrier_congr h⟩
  | snd _ ih =>
    obtain ⟨p, q, _, hp, hq, hbox, h⟩ := ih
    cases hbox
    exact ⟨_, _, _, by simp [sndExpr, lower, hp], by simp [sndExpr, lower, hq],
      by simp [fstExpr, lower, hp], record_element_congr wf h⟩
  | fstBeta _ _ h₁ h₂ | sndBeta _ _ h₁ h₂ =>
    obtain ⟨A, _, _, hA, hA', hsort, h⟩ := h₁
    obtain ⟨x, _, _, hx, hx', hTy, k⟩ := h₂
    cases hsort
    cases Option.some.inj (hA'.symm.trans hA)
    cases Option.some.inj (hx'.symm.trans hx)
    cases Option.some.inj (hTy.symm.trans hA)
    have both := record_constructor_conversion wf h k
    first
    | exact ⟨_, _, _, by simp [fstExpr, mkExpr, lower, hA, hx], hA, rfl, both.1⟩
    | exact ⟨_, _, _, by simp [sndExpr, mkExpr, lower, hA, hx], hx, hA, both.2⟩
  | eta _ ih =>
    obtain ⟨p, _, _, hp, hp', hbox, h⟩ := ih
    cases hbox
    cases Option.some.inj (hp'.symm.trans hp)
    exact ⟨_, _, _, by simp [mkExpr, fstExpr, sndExpr, lower, hp], hp, rfl, record_neutral_eta wf h⟩

#print axioms forward

end Owe200.PackedTranslation.Native
