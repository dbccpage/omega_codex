import NativeProjection
import Owe200.ForkPackedRecord

namespace Owe200.PackedTranslation.Semantics

open Lean Native
universe u v w z

/-- A small code C decodes to El C. A record contains a code and an element.
    The tags distinguish a record from an element viewed at its particular code. -/
inductive Value {C : Type u} (El : C → Type v)
  | smallUniverse
  | recordType
  | code (c : C)
  | record (p : Sigma El)
  | data (p : Sigma El)

inductive At {C : Type u} {El : C → Type v} : Value El → Value El → Prop where
  | type (c) : At (.code c) .smallUniverse
  | packed (p) : At (.record p) .recordType
  | element (c) (x : El c) : At (.data ⟨c, x⟩) (.code c)

def externalForm : Expr → Bool
  | .const ``Owe200.Packed [] | .sort (.succ .zero)
  | .app (.app (.const ``Owe200.Packed.mk []) _) _ | .proj ``Owe200.Packed _ _ => false
  | _ => true

/-- Relational evaluation checks the dependent constructor argument at the
    supplied code without a decision procedure for equality of codes. -/
inductive Denotes {C : Type u} {El : C → Type v} (env : Expr → Option (Value El)) :
    Expr → Value El → Prop where
  | input : externalForm e = true → env e = some d → Denotes env e d
  | smallUniverse : Denotes env smallExpr .smallUniverse
  | recordType : Denotes env typeExpr .recordType
  | mk : Denotes env A (.code c) → Denotes env x (.data ⟨c, a⟩) →
    Denotes env (mkExpr A x) (.record ⟨c, a⟩)
  | fst : Denotes env p (.record r) → Denotes env (fstExpr p) (.code r.1)
  | snd : Denotes env p (.record r) → Denotes env (sndExpr p) (.data r)

variable {C : Type u} {El : C → Type v} {env : Expr → Option (Value El)}

theorem Denotes.unique {e : Expr} {d d' : Value El} (h : Denotes env e d) (k : Denotes env e d') : d = d' := by
  induction h generalizing d' with
  | input off value =>
    cases k with
    | input _ value' => exact Option.some.inj (value.symm.trans value')
    | _ => contradiction
  | smallUniverse | recordType =>
    cases k <;> first | rfl | contradiction
  | mk _ _ _ ih =>
    cases k with
    | input off => contradiction
    | mk _ hx =>
      obtain ⟨⟩ := Value.data.inj (ih hx)
      rfl
  | fst _ ih =>
    cases k with
    | input off => contradiction
    | fst hp => exact congrArg (fun r => Value.code r.1) (Value.record.inj (ih hp))
  | snd _ ih =>
    cases k with
    | input off => contradiction
    | snd hp => exact congrArg Value.data (Value.record.inj (ih hp))

/-- The assigned type must denote; both endpoints must denote one element of that type. -/
def Valid (env : Expr → Option (Value El)) (t u A : Expr) : Prop :=
  ∃ d T, Denotes env t d ∧ Denotes env u d ∧ Denotes env A T ∧ At d T

private theorem asRecord {p q} (h : Valid env p q typeExpr) :
    ∃ r, Denotes env p (.record r) ∧ Denotes env q (.record r) := by
  obtain ⟨d, T, hp, hq, ht, atType⟩ := h
  cases ht.unique .recordType
  cases atType
  exact ⟨_, hp, hq⟩

private theorem asCode {A B} (h : Valid env A B smallExpr) :
    ∃ c, Denotes env A (.code c) ∧ Denotes env B (.code c) := by
  obtain ⟨d, T, hA, hB, ht, atType⟩ := h
  cases ht.unique .smallUniverse
  cases atType
  exact ⟨_, hA, hB⟩

private theorem asElement {A x y c} (h : Valid env x y A) (hA : Denotes env A (.code c)) :
    ∃ a : El c, Denotes env x (.data ⟨c, a⟩) ∧ Denotes env y (.data ⟨c, a⟩) := by
  obtain ⟨d, T, hx, hy, ht, atType⟩ := h
  cases ht.unique hA
  cases atType
  exact ⟨_, hx, hy⟩

theorem sound {leaf : Expr → Expr → Expr → Prop}
    (inputs : ∀ {t u A}, leaf t u A → Valid env t u A) {t u A}
    (d : Derivation leaf t u A) : Valid env t u A := by
  induction d with
  | input h => exact inputs h
  | symm _ ih =>
    obtain ⟨v, T, ht, hu, hA, hv⟩ := ih
    exact ⟨v, T, hu, ht, hA, hv⟩
  | trans _ _ first second =>
    obtain ⟨v, T, ht, hu, hA, hv⟩ := first
    obtain ⟨_, _, hu', hEnd, _, _⟩ := second
    cases hu.unique hu'
    exact ⟨v, T, ht, hEnd, hA, hv⟩
  | convert _ _ types terms =>
    obtain ⟨_, hA, hB⟩ := asCode types
    obtain ⟨_, ht, hu⟩ := asElement terms hA
    exact ⟨_, _, ht, hu, hB, .element _ _⟩
  | mk _ _ types terms =>
    obtain ⟨_, hA, hB⟩ := asCode types
    obtain ⟨_, hx, hy⟩ := asElement terms hA
    exact ⟨_, _, .mk hA hx, .mk hB hy, .recordType, .packed _⟩
  | fst _ ih =>
    obtain ⟨_, hp, hq⟩ := asRecord ih
    exact ⟨_, _, .fst hp, .fst hq, .smallUniverse, .type _⟩
  | snd _ ih =>
    obtain ⟨_, hp, hq⟩ := asRecord ih
    exact ⟨_, _, .snd hp, .snd hq, .fst hp, .element _ _⟩
  | fstBeta _ _ types terms =>
    obtain ⟨_, hA, _⟩ := asCode types
    obtain ⟨_, hx, _⟩ := asElement terms hA
    exact ⟨_, _, .fst (.mk hA hx), hA, .smallUniverse, .type _⟩
  | sndBeta _ _ types terms =>
    obtain ⟨_, hA, _⟩ := asCode types
    obtain ⟨_, hx, _⟩ := asElement terms hA
    exact ⟨_, _, .snd (.mk hA hx), hx, hA, .element _ _⟩
  | eta _ ih =>
    obtain ⟨_, hp, _⟩ := asRecord ih
    exact ⟨_, _, .mk (.fst hp) (.snd hp), hp, .recordType, .packed _⟩

variable {C' : Type w} {El' : C' → Type z}

def Value.reindex (f : C → C') (g : (c : C) → El c → El' (f c)) : Value El → Value El'
  | .smallUniverse => .smallUniverse
  | .recordType => .recordType
  | .code c => .code (f c)
  | .record ⟨c, x⟩ => .record ⟨f c, g c x⟩
  | .data ⟨c, x⟩ => .data ⟨f c, g c x⟩

theorem Denotes.reindex {env' : Expr → Option (Value El')} (f : C → C')
    (g : (c : C) → El c → El' (f c))
    (inputs : ∀ {e d}, externalForm e = true → env e = some d → env' e = some (d.reindex f g))
    {e d} (h : Denotes env e d) : Denotes env' e (d.reindex f g) := by
  induction h with
  | input off value => exact .input off (inputs off value)
  | smallUniverse => exact .smallUniverse
  | recordType => exact .recordType
  | mk _ _ iA ix => exact .mk iA ix
  | fst _ ip => exact .fst ip
  | snd _ ip => exact .snd ip

theorem Valid.reindex {env' : Expr → Option (Value El')} (f : C → C')
    (g : (c : C) → El c → El' (f c))
    (inputs : ∀ {e d}, externalForm e = true → env e = some d → env' e = some (d.reindex f g))
    {t u A} (h : Valid env t u A) : Valid env' t u A := by
  obtain ⟨d, T, ht, hu, hA, hT⟩ := h
  refine ⟨_, _, ht.reindex f g inputs, hu.reindex f g inputs, hA.reindex f g inputs, ?_⟩
  cases hT <;> constructor

open ForkPi ForkPi.Codes

/-- At any fork context, the codes and their elements are natural sections. -/
abbrev ForkValue (Γ : Ctx.{u}) := Value (fun A : Code.{u,v} Γ => Tm (decode A))

theorem fork_sound {Γ : Ctx.{u}} {env : Expr → Option (ForkValue.{u,v} Γ)}
    {leaf : Expr → Expr → Expr → Prop} (inputs : ∀ {t u A}, leaf t u A → Valid env t u A)
    {t u A} (d : Derivation leaf t u A) : Valid env t u A := sound inputs d

theorem fork_valid_reindex {Γ : Ctx.{u}} {Δ : Ctx.{w}} (σ : Sub Δ Γ)
    {env : Expr → Option (ForkValue.{u,v} Γ)} {env' : Expr → Option (ForkValue.{w,v} Δ)}
    (inputs : ∀ {e d}, externalForm e = true → env e = some d →
      env' e = some (d.reindex (comp σ) (fun A x => ForkPackedRecord.pullPoint σ (A := A) x)))
    {t u A} (h : Valid env t u A) : Valid env' t u A := h.reindex _ _ inputs

/-- Give the neutral variable a particular record at an arbitrary fork context. -/
private inductive Local : Expr → Expr → Expr → Prop where
  | major : Local (.bvar 0) (.bvar 0) typeExpr

def valuation {Γ : Ctx.{u}} (p : ForkPackedRecord.Record.{u,v} Γ) : Expr → Option (ForkValue.{u,v} Γ)
  | .bvar 0 => some (.record ⟨ForkPackedRecord.carrier p, ForkPackedRecord.element p⟩)
  | _ => none

theorem nested_field_valid {Γ : Ctx} (p : ForkPackedRecord.Record Γ) :
    Valid (valuation p) (sndExpr (mkExpr (fstExpr (.bvar 0)) (sndExpr (.bvar 0))))
      (sndExpr (.bvar 0)) (fstExpr (.bvar 0)) := by
  apply fork_sound (leaf := Local) _ (.sndBeta (.fst (.input .major)) (.snd (.input .major)))
  intro t u A h
  cases h
  exact ⟨_, _, .input rfl rfl, .input rfl rfl, .recordType, .packed _⟩

#print axioms Denotes.unique
#print axioms sound
#print axioms Denotes.reindex
#print axioms fork_sound
#print axioms fork_valid_reindex
#print axioms nested_field_valid

end Owe200.PackedTranslation.Semantics
