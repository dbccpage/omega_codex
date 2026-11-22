import LevelAlignment
import ConstructorDispatch
import SourceConversions

namespace Owe200.ConstructorRules
open Lean Lean4Lean VEnv Owe200.DeclarationBridge Owe200.CoreModel.Source

/-- Reuse the closed RHS from the table and open exactly its runtime arity
    on the independent redex and its type. -/
private def peel (u : Nat) (rhs : VExpr) (ctx : List VExpr) : Nat → VExpr → VExpr → Option Schema
  | 0, l, T => some ⟨u, ctx, l, rhs, T⟩
  | n+1, .lam A l, .forallE B T => if A = B then peel u rhs (A::ctx) n l T else none
  | _, _, _ => none

def readSchema (info : RecursorVal) (rule : RecursorRule) (redexParams : List Name) (redex type : Expr) :
    Option Schema := do
  guard (redexParams.length == info.levelParams.length)
  let left ← lower redexParams redex
  let result ← lower redexParams type
  let branch ← lower info.levelParams rule.rhs
  let s ← peel info.levelParams.length branch [] (info.getFirstIndexIdx + rule.nfields) left result
  guard (s.equation.lhs = left ∧ s.equation.type = result)
  return s

theorem lower_apps (params : List Name) (locals : Locals) (xs : List Expr) (f : Expr)
    {vs : List VExpr} {F : VExpr} (hf : lowerIn params locals 0 f = some F)
    (hv : xs.mapM (m := Option) (lowerIn params locals 0) = some vs) :
    lowerIn params locals 0 (Native.apps f xs) = some (vApps F vs) := by
  induction xs generalizing f F vs with
  | nil => cases hv; exact hf
  | cons x xs ih =>
    cases ha : lowerIn params locals 0 x with
    | none => simp [List.mapM_cons,ha] at hv
    | some a =>
      cases hys : xs.mapM (m := Option) (lowerIn params locals 0) with
      | none => simp [List.mapM_cons,ha,hys] at hv
      | some ys =>
        simp [List.mapM_cons,ha,hys] at hv
        subst vs
        exact ih (.app f x) (F := .app F a) (by simp [lowerIn,hf,ha]) hys

private def observed {α : Type} (x : Option α) : Option {v // x = some v} :=
  match x with
  | some v => some ⟨v,rfl⟩
  | none => none

/-- A reading records the translation of the original source expression,
    the exact, unnormalized rule-table output and the supplied native result type. -/
def Reading (E : VEnv) (ps : List Name) (locals : Locals) (Γ : List VExpr)
    (source reduct type : Expr) := ∃ l r T, lowerIn ps locals 0 source = some l ∧
      lowerIn ps locals 0 reduct = some r ∧ lowerIn ps locals 0 type = some T ∧ E.IsDefEq ps.length Γ l r T

structure License (E : VEnv) (s : Schema) : Prop where
  entry : E.defeqs s.equation
  context : OnCtx s.context (E.IsType s.uvars)
  left : E.HasType s.uvars s.context s.redex s.result

/-- Check the syntax against one licensed generic equation. The typed
    simultaneous substitution and the typed trailing spine are inputs. No
    source-to-result conversion or normalized branch term is an input. -/
def checkCall {E F : VEnv} (ord : E.Ordered) (target : F.Ordered) (inc : E ≤ F)
    (s : Schema) (licensed : License E s) (p : Native.Selection)
    (ps : List Name) (locals : Locals) (Γ : List VExpr) (wf : OnCtx Γ (F.IsType ps.length))
    (source nativeType : Expr) (ls : List VLevel) (scope : ∀ l ∈ ls, l.WF ps.length)
    (σ τ : VExpr.Subst) (inputs : Ctx.SubstEq F ps.length Γ σ τ (s.context.map (VExpr.instL ls)))
    (xs : List VExpr) (T : VExpr) (trailing : Spine F ps.length Γ ((s.result.instL ls).subst σ) xs xs T) :
    Option (PLift (Reading F ps locals Γ source p.raw nativeType)) := do
  guard (p.info.getFirstIndexIdx + p.rule.nfields = s.context.length ∧
    p.info.levelParams.length = s.uvars ∧ p.levels.length = s.uvars)
  guard (lower p.info.levelParams p.rule.rhs = some s.branch)
  guard (p.levels.mapM (VLevel.ofLevel ps) = some ls)
  if present : p.info.getMajorIdx < p.recArgs.size then
    let sat := Native.apps (.const p.info.name p.levels) (p.recArgs.toList.take (p.info.getMajorIdx+1))
    guard (source == Native.apps sat p.extra)
    let ⟨l,_⟩ ← observed (lowerIn ps locals 0 sat)
    let ⟨b,hBase⟩ ← observed (lowerIn ps locals 0 p.base)
    let ⟨vs,hArgs⟩ ← observed (p.branchArgs.mapM (lowerIn ps locals 0))
    let ⟨src,hSource⟩ ← observed (lowerIn ps locals 0 source)
    let la ← align ps.length ((s.redex.instL ls).subst σ) l
    let ra ← align ps.length (vApps (s.branch.instL ls) (arguments τ s.context.length)) (vApps b vs)
    let entire ← align ps.length (vApps l xs) src
    if extra : p.extra.mapM (lowerIn ps locals 0) = some xs then
      if type : lowerIn ps locals 0 nativeType = some T then
        let h := instantiate s ord target inc licensed.entry licensed.context licensed.left ls scope wf inputs
        let lhs := (h.symm.eqUpToLevels target wf la.down).symm
        let eqn := trailing.apply (lhs.eqUpToLevels target wf ra.down)
        let full := (eqn.symm.eqUpToLevels target wf entire.down).symm
        have hb := lower_apps ps locals p.branchArgs p.base hBase hArgs
        have hr := lower_apps ps locals p.extra _ hb extra
        return ⟨_, _, _, hSource, (p.raw_eq present) ▸ hr, type, full⟩
      else none
    else none
  else none

#print axioms lower_apps
#print axioms checkCall

end Owe200.ConstructorRules
