import ForkRecursorRules
import SourceConversions

namespace Owe200.ForkSets.Logic

open Lean Lean4Lean ConLeche Owe200.DeclarationBridge Owe200.CoreModel Owe200.CoreModel.Source

/-- The six arguments in de Bruijn order are the witness, right branch,
    left branch, motive, right proposition and left proposition. -/
def ruleTerms {T : Type} (ap : T → T → T) (sym : Name → T) (b : Bool) (a : Nat → T) : T × T × T :=
  let ctor := sym (if b then ``Or.inr else ``Or.inl)
  let major := ap (ap (ap ctor (a 5)) (a 4)) (a 0)
  let elim := ap (ap (ap (ap (ap (sym ``Or.rec) (a 5)) (a 4)) (a 3)) (a 2)) (a 1)
  (ap elim major, ap (a (if b then 1 else 2)) (a 0), ap (a 3) major)

def nativeTerms := ruleTerms Expr.app (fun n => Expr.const n [])
def referenceTerms := ruleTerms VExpr.app (fun n => VExpr.const n [])

private theorem lower_terms (b : Bool) {ps locals} {a : Nat → Expr} {σ : VExpr.Subst}
    (arguments : ∀ i, i < 6 → lowerIn ps locals 0 (a i) = some (σ i)) :
    let (t, s, A) := nativeTerms b a
    let (l, r, T) := referenceTerms b σ
    lowerIn ps locals 0 t = some l ∧ lowerIn ps locals 0 s = some r ∧ lowerIn ps locals 0 A = some T := by
  cases b <;> simp [nativeTerms, referenceTerms, ruleTerms, lowerIn,
    arguments 0 (by decide), arguments 1 (by decide), arguments 2 (by decide),
    arguments 3 (by decide), arguments 4 (by decide), arguments 5 (by decide)]

private theorem agrees_with_header (b : Bool) (σ : VExpr.Subst) :
    let d := (openIota b).2
    referenceTerms b σ = ((d.lhs.instL []).subst σ, (d.rhs.instL []).subst σ, (d.type.instL []).subst σ) := by
  cases b <;> rfl

/-- Forward translation of the two corrected Or.rec constructor rules.
    The premises concern the translations and types of the six arguments.
    The conclusion translates the redex, the branch and their dependent
    type, and supplies their reference derivation. -/
theorem native_iota_forward (b : Bool) {F : VEnv} (ord : F.Ordered) (inc : withOr ≤ F)
    (ps : List Name) (locals : Locals) {Γ} (wf : OnCtx Γ (F.IsType ps.length))
    (a : Nat → Expr) (σ : VExpr.Subst)
    (lowered : ∀ i, i < 6 → lowerIn ps locals 0 (a i) = some (σ i))
    (typed : VEnv.Ctx.SubstEq F ps.length Γ σ σ ((openIota b).1.map (VExpr.instL []))) :
    let (t, s, A) := nativeTerms b a
    ∃ l r T, lowerIn ps locals 0 t = some l ∧ lowerIn ps locals 0 s = some r ∧
      lowerIn ps locals 0 A = some T ∧ F.IsDefEq ps.length Γ l r T := by
  obtain ⟨l, r, T⟩ := lower_terms b lowered
  refine ⟨_, _, _, l, r, T, ?_⟩
  change F.IsDefEq _ _ (referenceTerms b σ).1 (referenceTerms b σ).2.1 (referenceTerms b σ).2.2
  rw [agrees_with_header]
  exact substituted_iota b ord inc wf typed

/-- Every accepted partial translation of an open corrected source
    judgment has equal, typed denotations in the realized fork. -/
theorem certificate_sound {V : Type u} [SetTheory V] {E : VEnv} (ord : E.Ordered)
    {C : Symbols (Value V)} (model : Satisfies operations C E) {defs : Definitions E}
    {ps bs t s A steps q} (ok : certificate defs ps bs t s A steps = some q)
    (vs : List Nat) (ρ : Values (Value V)) (fits : Fits operations C vs q.context ρ) :
    Valid operations C vs ρ q.lhs q.rhs q.type := by
  obtain ⟨wf, h⟩ := certificate_judgment ok
  exact ForkSets.typed_equality_sound ord model wf h vs fits

theorem no_closed_certificate (V : Type u) [SetTheory V] {F ds} (extension : Stream replayed ds F)
    (weak : Bool) {defs : Definitions F} {ps bs t s A steps q}
    (ok : certificate defs ps bs t s A steps = some q) (closed : q.context = []) :
    q.type ≠ .const (name weak) [] := by
  intro target
  have typed := (certificate_judgment ok).2.hasType.1
  rw [closed, target] at typed
  exact no_proof_with_recursors V extension weak ps.length ⟨q.lhs, typed⟩

#print axioms native_iota_forward
#print axioms certificate_sound
#print axioms no_closed_certificate

end Owe200.ForkSets.Logic
