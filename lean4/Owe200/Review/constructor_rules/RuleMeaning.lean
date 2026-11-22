import RuleReadings
import ReferenceDispatch
import ForkSoundness

namespace Owe200.ConstructorRules
open Lean Lean4Lean Owe200.CoreModel Owe200.CoreModel.Source

/-- Couple a typed row reader to the actual output of the pinned Lean4Lean
    reduction function. Its normalizer, inference and equality callbacks may
    be any pure functions. Success includes a proof of the executable step. -/
def checkedStep {E : VEnv} {ps : List Name} {locals : Locals} {Γ : List VExpr}
    (env : Kernel.Environment) (source type : Expr) (whnf infer : Expr → Expr) (cmp : Expr → Expr → Bool)
    (read : (p : Native.Selection) → Option (PLift (Reading E ps locals Γ source p.raw type))) :
    Option (PLift (∃ r, Lean4Lean.inductiveReduceRec (m := Id) env source whnf infer cmp = some r ∧
      Reading E ps locals Γ source r type)) := do
  match head : source.getAppFn with
  | .const c ls =>
    match found : env.find? c with
    | some (.recInfo info) =>
      match present : source.getAppArgs[info.getMajorIdx]? with
      | some major =>
        match selected : Native.select info ls source.getAppArgs (Native.prepare env info major whnf infer cmp) with
        | some p =>
          let cert ← read p
          have h := Native.reference_step env source whnf infer cmp head found present
          return ⟨p.raw,by simpa only [selected,Option.map_some] using h,cert.down⟩
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Both translated endpoints are equal members of the supplied native
    result type at every valuation of a realized two-leaf fork environment. -/
theorem Reading.fork {E : VEnv} {ps locals Γ source reduct type} (rd : Reading E ps locals Γ source reduct type)
    {V : Type u} [ConLeche.SetTheory V] {C : Symbols (ForkSets.Value V)}
    (ord : E.Ordered) (model : Satisfies ForkSets.operations C E) (wf : OnCtx Γ (E.IsType ps.length)) :
    ∃ l r T, lowerIn ps locals 0 source = some l ∧ lowerIn ps locals 0 reduct = some r ∧
      lowerIn ps locals 0 type = some T ∧ ∀ vs ρ, Fits ForkSets.operations C vs Γ ρ →
      Valid ForkSets.operations C vs ρ l r T := by
  obtain ⟨l,r,T,hl,hr,hT,typed⟩ := rd
  exact ⟨l,r,T,hl,hr,hT,fun vs _ fits => ForkSets.typed_equality_sound ord model wf typed vs fits⟩

#print axioms checkedStep
#print axioms Reading.fork

end Owe200.ConstructorRules
