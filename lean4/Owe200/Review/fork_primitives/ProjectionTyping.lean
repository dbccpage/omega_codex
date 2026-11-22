import OpenPrimitiveRules

namespace Owe200.ForkSets.Primitives

open Lean Lean4Lean Owe200.DeclarationBridge

/-- A type-level β step carries its universe and a reference equality. -/
private def contractType (E : VEnv) (U : Nat) (Γ : List VExpr) (t : VExpr) :
    Option ((T : VExpr) × {l : VLevel // E.IsDefEq U Γ t T (.sort l)}) := do
  match shape : t with
  | .app (.lam A B) a =>
    let ⟨.sort l, body⟩ ← infer E U (A::Γ) B | none
    let ⟨D, arg⟩ ← infer E U Γ a
    if eq : D = A then return ⟨B.inst a, ⟨l, shape.symm ▸ VEnv.IsDefEq.beta body (eq ▸ arg)⟩⟩ else none
  | _ => none

/-- Check the argument at the expected dependent type. A lambda is checked
    under its expected binder and a type-level β conversion can be used on
    either side. Every successful branch constructs the reference judgment. -/
private def argument (E : VEnv) (U : Nat) (Γ : List VExpr) (t T : VExpr) :
    Nat → Option (PLift (E.HasType U Γ t T))
  | 0 => none
  | fuel+1 => Id.run do
    if let some ⟨D, raw⟩ := infer E U Γ t then
      if same : D = T then return some ⟨same ▸ raw⟩
      if let some ⟨normal, ⟨_, cv⟩⟩ := contractType E U Γ D then
        if same : normal = T then return some ⟨same ▸ VEnv.IsDefEq.defeqDF cv raw⟩
    if let some ⟨normal, ⟨_, cv⟩⟩ := contractType E U Γ T then
      if let some body := argument E U Γ t normal fuel then return some ⟨.defeqDF cv.symm body.down⟩
    match shape : t, target : T with
    | .lam D x, .forallE A B =>
      if same : D = A then
        if let some ⟨.sort _, ty⟩ := infer E U Γ D then
          if let some body := argument E U (D::Γ) x B fuel then
            have checked := VEnv.IsDefEq.lamDF ty body.down
            have casts := congrArg (fun z => E.HasType U Γ (.lam D x) (.forallE z B)) same
            return some ⟨shape.symm ▸ target.symm ▸ casts.mp checked⟩
      return none
    | _, _ => return none

/-- Keep the existing inference result when available. The additional case
    types an application whose argument needs expected-type checking. -/
private def synth (E : VEnv) (U : Nat) (Γ : List VExpr) (t : VExpr) :
    Nat → Option {T : VExpr // E.HasType U Γ t T}
  | 0 => infer E U Γ t
  | fuel+1 => Id.run do
    if let some result := infer E U Γ t then return some result
    match shape : t with
    | .app f a =>
      let some ⟨.forallE A B, hf⟩ := synth E U Γ f fuel | return none
      let some ha := argument E U Γ a A (fuel+1) | return none
      return some ⟨B.inst a, shape.symm ▸ VEnv.IsDefEq.appDF hf ha.down⟩
    | _ => return none

def checkProjection (E : VEnv) (U : Nat) (Γ : List VExpr) (t T : VExpr) (fuel : Nat) :
    Option (PLift (E.HasType U Γ t T)) := do
  let ⟨D, raw⟩ ← synth E U Γ t fuel
  if same : D = T then return ⟨same ▸ raw⟩
  let ⟨normal, ⟨_, cv⟩⟩ ← contractType E U Γ D
  if same : normal = T then return ⟨same ▸ VEnv.IsDefEq.defeqDF cv raw⟩ else none

#print axioms checkProjection

end Owe200.ForkSets.Primitives
