import QuotientOpenRules
import PrimitiveForward

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean Owe200.CoreModel.Source Primitives

inductive Computation | lift | induction

namespace Computation

def binders : Computation → Nat | .lift => 6 | .induction => 5
def rule : Computation → VDefEq | .lift => liftRule | .induction => indRule
private def apps (n : Name) (us : List Nat) (xs : List Pattern) := xs.foldl Pattern.app (.const n us)

def endpoints : Computation → RuleKind.Endpoints
  | .lift =>
    let A := Pattern.arg 5
    let R := Pattern.arg 4
    let B := Pattern.arg 3
    let f := Pattern.arg 2
    let h := Pattern.arg 1
    let a := Pattern.arg 0
    let q := apps ``Quot.mk [0] [A,R,a]
    ⟨apps ``Quot.lift [0,1] [A,R,B,f,h,q], .app f a, B⟩
  | .induction =>
    let A := Pattern.arg 4
    let R := Pattern.arg 3
    let P := Pattern.arg 2
    let d := Pattern.arg 1
    let a := Pattern.arg 0
    let q := apps ``Quot.mk [0] [A,R,a]
    ⟨apps ``Quot.ind [0] [A,R,P,d,q], .app d a, .app P q⟩

theorem exact_shapes (k : Computation) :
    k.endpoints.lhs.expr = unlam k.binders k.rule.lhs ∧ k.endpoints.rhs.expr = unlam k.binders k.rule.rhs ∧
    k.endpoints.type.expr = resultType k.binders k.rule := by cases k <;> exact ⟨rfl,rfl,rfl⟩

private theorem inScope (k : Computation) :
    k.endpoints.lhs.Scoped k.binders k.rule.uvars ∧ k.endpoints.rhs.Scoped k.binders k.rule.uvars ∧
      k.endpoints.type.Scoped k.binders k.rule.uvars := by
  cases k <;> simp [endpoints, binders, rule, liftRule, indRule, apps, Pattern.Scoped]

theorem open_rule (k : Computation) : OpenJudgment computationEnv k.binders k.rule := by
  cases k
  · exact lift_iota
  · exact ind_iota

/-- Translate native redex, branch and dependent result under arbitrary
    typed translations of the universes and the two argument spines. -/
theorem forward (k : Computation) {F : VEnv} (ord : F.Ordered) (inc : computationEnv ≤ F)
    (ps : List Name) (locals : Locals) {Γ σ τ} (wf : OnCtx Γ (F.IsType ps.length))
    (nativeLevels : Nat → Level) (ls : List VLevel) (_arity : ls.length = k.rule.uvars)
    (us : ∀ i, i < k.rule.uvars → VLevel.ofLevel ps (nativeLevels i) = some ((VLevel.param i).inst ls))
    (sc : ∀ l ∈ ls, l.WF ps.length) (a z : Nat → Expr)
    (la : ∀ i, i < k.binders → lowerIn ps locals 0 (a i) = some (σ i))
    (lz : ∀ i, i < k.binders → lowerIn ps locals 0 (z i) = some (τ i))
    (args : VEnv.Ctx.SubstEq F ps.length Γ σ τ ((domains k.binders k.rule).map (VExpr.instL ls))) :
    ∃ l r T, lowerIn ps locals 0 (k.endpoints.lhs.native nativeLevels a) = some l ∧
      lowerIn ps locals 0 (k.endpoints.rhs.native nativeLevels z) = some r ∧
      lowerIn ps locals 0 (k.endpoints.type.native nativeLevels a) = some T ∧ F.IsDefEq ps.length Γ l r T := by
  obtain ⟨l,r,T⟩ := inScope k
  refine ⟨_,_,_, Pattern.lower_native _ l la us, Pattern.lower_native _ r lz us, Pattern.lower_native _ T la us, ?_⟩
  obtain ⟨hl, hr, hT⟩ := exact_shapes k
  rw [hl,hr,hT]
  exact k.open_rule.substitute ord inc ls sc wf args

#print axioms exact_shapes
#print axioms forward

end Computation
end Owe200.ForkSets.Quotients
