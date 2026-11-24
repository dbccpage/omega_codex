import ProjectionTyping
import SourceConversions

namespace Owe200.ForkSets.Primitives.Projection

open Lean Lean4Lean Owe200.CoreModel.Source Owe200.DeclarationBridge

def iffAt (p q : VExpr) := VExpr.app (.app (.const ``Iff []) p) q
def fieldType (reverse : Bool) (p q : VExpr) :=
  if reverse then VExpr.forallE q p.lift else VExpr.forallE p q.lift

/-- Eliminate the biconditional into the requested implication. Both
    fields are instantiated, in the constructor's native order. -/
def select (reverse : Bool) (p q h : VExpr) : VExpr :=
  let motive := VExpr.lam (iffAt p q) (fieldType reverse p q).lift
  let branch := VExpr.lam (fieldType false p q) (.lam (fieldType true p q).lift (.bvar (if reverse then 0 else 1)))
  [p,q,motive,branch,h].foldl VExpr.app (.const ``Iff.rec [.zero])

def ctx : List VExpr := [iffAt (.bvar 1) (.bvar 0), .sort .zero, .sort .zero]
def selected (s : Bool) := select s (.bvar 2) (.bvar 1) (.bvar 0)
def selectedType (s : Bool) := fieldType s (.bvar 2) (.bvar 1)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem field_typed (s : Bool) : rulesEnv.HasType 0 ctx (selected s) (selectedType s) := by
  cases s <;> exact ((checkProjection _ _ _ _ _ 12).get (by decide)).down

def replacement (p q h : VExpr) : VExpr.Subst
  | 0 => h
  | 1 => q
  | 2 => p
  | i+3 => .bvar i

def decode (s : Bool) (p q h : VExpr) := (selected s).subst (replacement p q h)

theorem decode_typed {F : VEnv} (ord : F.Ordered) (inc : rulesEnv ≤ F) {U Γ p q h}
    (wf : OnCtx Γ (F.IsType U)) (hp : F.HasType U Γ p (.sort .zero)) (hq : F.HasType U Γ q (.sort .zero))
    (hh : F.HasType U Γ h (iffAt p q)) (s : Bool) : F.HasType U Γ (decode s p q h) (fieldType s p q) := by
  have prop : ∀ Δ : List VExpr, F.HasType U Δ (.sort .zero) (.sort (.succ .zero)) := fun _ => .sortDF trivial trivial rfl
  have formed : F.HasType U [.sort .zero,.sort .zero] (iffAt (.bvar 1) (.bvar 0)) (.sort .zero) :=
    (inferred_hasType (E := rulesEnv) (by rfl)).mono inc
  have args : VEnv.Ctx.SubstEq F U Γ (replacement p q h) (replacement p q h) ctx :=
    .cons (.cons (.cons .nil (prop []) hp) (prop _) hq) formed hh
  have result := (((field_typed s).instL (ls := []) (U' := U) (by simp)).mono inc).subst ord args wf
  cases s <;> exact result

/-- A projection is decoded only at the supplied major type Iff p q.
    The caller's typing premise for that major appears in forward below. -/
def lowerIff (ps : List Name) (locals : Locals) (majorType source : Expr) : Option VExpr := do
  let .app (.app (.const n []) p) q := majorType | none
  let .proj structureName index h := source | none
  guard (n == ``Iff && structureName == ``Iff && index < 2)
  return decode (index == 1) (← lowerIn ps locals 0 p) (← lowerIn ps locals 0 q) (← lowerIn ps locals 0 h)

theorem forward {F : VEnv} (ord : F.Ordered) (inc : rulesEnv ≤ F) (ps : List Name) (locals : Locals)
    {Γ p q h P Q H} (wf : OnCtx Γ (F.IsType ps.length)) (lp : lowerIn ps locals 0 p = some P)
    (lq : lowerIn ps locals 0 q = some Q) (lh : lowerIn ps locals 0 h = some H)
    (hp : F.HasType ps.length Γ P (.sort .zero)) (hq : F.HasType ps.length Γ Q (.sort .zero))
    (hh : F.HasType ps.length Γ H (iffAt P Q)) (s : Bool) :
    ∃ t, lowerIff ps locals (mkApp2 (mkConst ``Iff) p q) (.proj ``Iff (if s then 1 else 0) h) = some t ∧
      F.HasType ps.length Γ t (fieldType s P Q) := by
  refine ⟨_, ?_, decode_typed ord inc wf hp hq hh s⟩
  cases s <;> dsimp only [lowerIff, mkApp2, mkConst] <;> rw [lp, lq, lh] <;> rfl

private def ctor := [VExpr.bvar 3,.bvar 2,.bvar 1,.bvar 0].foldl VExpr.app (.const ``Iff.intro [])

/-- The appropriate field is recovered on a constructed biconditional. -/
theorem field_beta (s : Bool) : rulesEnv.IsDefEq 0 (OpenTerm.telescope 4 [] introH.type).1
    (decode s (.bvar 3) (.bvar 2) ctor) (.bvar (if s then 0 else 1)) (fieldType s (.bvar 3) (.bvar 2)) := by
  cases s <;> exact .proofIrrel (inferred_hasType rfl) ((checkProjection _ _ _ _ _ 12).get (by decide)).down (inferred_hasType rfl)

/-- Rebuild an arbitrary proof from its two decoded projections. -/
theorem structure_eta : rulesEnv.IsDefEq 0 ctx
    ([VExpr.bvar 2,.bvar 1,decode false (.bvar 2) (.bvar 1) (.bvar 0),
      decode true (.bvar 2) (.bvar 1) (.bvar 0)].foldl VExpr.app (.const ``Iff.intro []))
    (.bvar 0) (iffAt (.bvar 2) (.bvar 1)) := by
  let P := VExpr.bvar 2
  let Q := VExpr.bvar 1
  have introHead : rulesEnv.HasType 0 ctx (.app (.app (.const ``Iff.intro []) P) Q)
      (.forallE (fieldType false P Q) (.forallE (fieldType true P Q).lift (iffAt P Q).lift.lift)) := inferred_hasType rfl
  have make := VEnv.IsDefEq.appDF (VEnv.IsDefEq.appDF introHead (field_typed false)) (field_typed true)
  exact .proofIrrel (inferred_hasType rfl) make (inferred_hasType rfl)

#print axioms field_typed
#print axioms decode_typed
#print axioms forward
#print axioms field_beta
#print axioms structure_eta

end Owe200.ForkSets.Primitives.Projection
