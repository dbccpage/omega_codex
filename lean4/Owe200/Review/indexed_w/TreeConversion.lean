import TreeRuleData
import Lean4Lean.Theory.Typing.Strong

namespace Owe200.IndexedRule

open Lean4Lean Owe200.DeclarationBridge

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem signature_ordered : signatureEnv.Ordered := by
  let withTree := (addHeader ∅ treeHeader).getD ∅
  let withSup := (addHeader withTree supHeader).getD ∅
  have ht : withTree.Ordered := addHeader_ordered .empty (ci := treeHeader) rfl
  have hs : withSup.Ordered := addHeader_ordered ht (ci := supHeader) rfl
  exact addHeader_ordered hs (ci := recHeader) rfl

theorem rule_wellTyped : iota.WF signatureEnv :=
  ⟨inferred_hasType rfl, inferred_hasType rfl⟩

def treeEnv : VEnv := signatureEnv.addDefEq iota

theorem environment_ordered : treeEnv.Ordered := .defeq signature_ordered rule_wellTyped

private def checkContext (E : VEnv) (U : Nat) : (Γ : List VExpr) → Option (PLift (OnCtx Γ (E.IsType U)))
  | [] => some ⟨trivial⟩
  | A :: Γ => do
    let tail ← checkContext E U Γ
    let ⟨.sort l, h⟩ ← infer E U Γ A | none
    return ⟨tail.down, l, h⟩

theorem telescope_wellFormed : OnCtx body.ctx (treeEnv.IsType 2) :=
  ((checkContext treeEnv 2 body.ctx).get (by decide)).down

/-- Peel a closed typed lambda equation in telescope order. In the extended
    context its application to the newest variable reduces to the open bodies. -/
private theorem openEquation {E : VEnv} {U : Nat} (ord : E.Ordered) (Δ : List VExpr)
    {l r T : VExpr} (wf : OnCtx Δ (E.IsType U)) (hl : E.HasType U Δ l T) (hr : E.HasType U Δ r T)
    (eqn : E.IsDefEq U [] (Δ.foldl (fun t A => .lam A t) l) (Δ.foldl (fun t A => .lam A t) r)
      (Δ.foldl (fun t A => .forallE A t) T)) : E.IsDefEq U Δ l r T := by
  induction Δ generalizing l r T with
  | nil => exact eqn
  | cons A Γ ih =>
    obtain ⟨_, hA⟩ := wf.2
    have h := ih wf.1 (.lamDF hA hl) (.lamDF hA hr) eqn
    have x : E.HasType U (A :: Γ) (.bvar 0) A.lift := .bvar .zero
    have left := VEnv.IsDefEq.beta (hl.weakN ord (.succ (.one (A := A)))) x
    have right := VEnv.IsDefEq.beta (hr.weakN ord (.succ (.one (A := A)))) x
    have app := VEnv.IsDefEq.appDF (h.weak (B := A) ord) x
    simpa only [VExpr.inst_liftN_bvar] using left.symm.trans (app.trans right)

theorem nine_binders : body.ctx.length = 9 := rfl

/-- One installed equation gives constructor reduction under its nine native
    binders, with both sides at the dependent motive applied to the node. -/
theorem open_iota : treeEnv.IsDefEq 2 body.ctx body.lhs body.rhs body.type := by
  have raw := VEnv.IsDefEq.extra (env := treeEnv) (df := iota) (Γ := []) (uvars := 2)
    (ls := [.param 0, .param 1]) (Or.inl rfl) (by decide) rfl
  exact openEquation environment_ordered body.ctx telescope_wellFormed
    (inferred_hasType rfl) (inferred_hasType rfl) raw

/-- Instantiate the motive and data levels independently and substitute two
    definitionally equal argument spines in any ordered extension of the rule. -/
theorem substituted_iota {E : VEnv} (ord : E.Ordered) (inc : treeEnv ≤ E)
    {U : Nat} {Γ : List VExpr} (motive data : VLevel) (hm : motive.WF U) (hd : data.WF U)
    (wf : OnCtx Γ (E.IsType U)) {σ τ : VExpr.Subst}
    (args : VEnv.Ctx.SubstEq E U Γ σ τ (body.ctx.map (VExpr.instL [motive, data]))) :
    E.IsDefEq U Γ ((body.lhs.instL [motive, data]).subst σ)
      ((body.rhs.instL [motive, data]).subst τ) ((body.type.instL [motive, data]).subst σ) := by
  have levels : ∀ v ∈ [motive, data], v.WF U := by simpa using And.intro hm hd
  exact ((open_iota.instL levels).mono inc).substDF ord args.wf wf args

#print axioms signature_ordered
#print axioms rule_wellTyped
#print axioms environment_ordered
#print axioms telescope_wellFormed
#print axioms nine_binders
#print axioms open_iota
#print axioms substituted_iota

end Owe200.IndexedRule
