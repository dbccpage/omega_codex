import ListEquations
import PrimitiveForward

namespace Owe200.ForkSets.Lists

open Lean Lean4Lean Owe200.CoreModel.Source Primitives

inductive Computation | nil | cons

namespace Computation

def binders : Computation → Nat | .nil => 4 | .cons => 6
def rule : Computation → VDefEq | .nil => nilRule | .cons => consRule

private def apps (n : Name) (us : List Nat) (xs : List Pattern) := xs.foldl Pattern.app (.const n us)

def endpoints (k : Computation) : RuleKind.Endpoints :=
  let offset := k.binders - 4
  let A := Pattern.arg (offset + 3)
  let m := Pattern.arg (offset + 2)
  let z := Pattern.arg (offset + 1)
  let s := Pattern.arg offset
  let recAt := fun q => apps ``List.rec [0,1] [A,m,z,s,q]
  match k with
  | .nil =>
    let q := apps ``List.nil [1] [A]
    ⟨recAt q, z, .app m q⟩
  | .cons =>
    let x := Pattern.arg 1
    let t := Pattern.arg 0
    let q := apps ``List.cons [1] [A,x,t]
    ⟨recAt q, .app (.app (.app s x) t) (recAt t), .app m q⟩

theorem exact_shapes (k : Computation) :
    k.endpoints.lhs.expr = unlam k.binders k.rule.lhs ∧ k.endpoints.rhs.expr = unlam k.binders k.rule.rhs ∧
    k.endpoints.type.expr = resultType k.binders k.rule := by cases k <;> exact ⟨rfl,rfl,rfl⟩

private theorem inScope (k : Computation) :
    k.endpoints.lhs.Scoped k.binders k.rule.uvars ∧ k.endpoints.rhs.Scoped k.binders k.rule.uvars ∧
      k.endpoints.type.Scoped k.binders k.rule.uvars := by
  cases k <;> simp [endpoints, binders, rule, nilRule, consRule, apps, Pattern.Scoped]

theorem open_rule (k : Computation) : OpenJudgment library k.binders k.rule := by
  cases k
  · exact nil_iota
  · exact cons_iota

/-- Translate native redex, branch and dependent result under arbitrary
    typed translations of the universes and the two argument spines. -/
theorem forward (k : Computation) {F : VEnv} (ord : F.Ordered) (inc : library ≤ F)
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

/-- A neutral major that is definitionally equal to a constructor can use
    the constructor computation. The result moves to the motive at the original major. -/
theorem convertible_major {F : VEnv} {U Γ f A B x y r} (ord : F.Ordered) (wf : OnCtx Γ (F.IsType U))
    (recursor : F.HasType U Γ f (.forallE A B)) (major : F.IsDefEq U Γ x y A)
    (constructorCase : F.IsDefEq U Γ (.app f y) r (B.inst y)) :
    F.IsDefEq U Γ (.app f x) r (B.inst x) := by
  obtain ⟨v,codomain⟩ := ((recursor.isType ord wf).forallE_inv ord).2
  have transport : F.IsDefEq U Γ (B.inst y) (B.inst x) (.sort v) :=
    VEnv.IsDefEq.instDF ord wf codomain major.symm
  exact (recursor.appDF major).trans (.defeqDF transport constructorCase)

#print axioms exact_shapes
#print axioms forward
#print axioms convertible_major

end Computation
end Owe200.ForkSets.Lists
