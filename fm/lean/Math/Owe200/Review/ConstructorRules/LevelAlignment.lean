import RuleTelescopes

namespace Owe200.ConstructorRules
open Lean4Lean VEnv

private def maxNode (a b : VLevel) := if a = .zero then b else if b = .zero ∨ a = b then a else .max a b
private def imaxNode (a b : VLevel) : VLevel :=
  if b = .zero then .zero else if a = .zero ∨ a = b then b else
  match b with
  | .succ _ => maxNode a b
  | _ => .imax a b

private theorem max_value (a b : VLevel) : (.max a b : VLevel) ≈ maxNode a b := by
  unfold maxNode
  split
  · next h => subst a; exact VLevel.equiv_def.mpr (fun _ => Nat.zero_max _)
  split
  · next h => rcases h with rfl | rfl
              · exact VLevel.equiv_def.mpr (fun _ => Nat.max_zero _)
              · exact VLevel.max_self
  · rfl

private theorem imax_value (a b : VLevel) : (.imax a b : VLevel) ≈ imaxNode a b := by
  unfold imaxNode
  split
  · next h => subst b; exact VLevel.imax_zero
  split
  · next h => rcases h with rfl | rfl
              · exact VLevel.zero_imax
              · exact VLevel.imax_self
  · cases b with
    | succ x =>
      have nz : (VLevel.succ x).IsNeverZero := fun _ => Nat.succ_ne_zero _
      exact (nz.imax_eq_max).trans (max_value ..)
    | zero | max | imax | param => rfl

def simpleLevel : VLevel → VLevel
  | .zero => .zero
  | .param n => .param n
  | .succ a => .succ (simpleLevel a)
  | .max a b => maxNode (simpleLevel a) (simpleLevel b)
  | .imax a b => imaxNode (simpleLevel a) (simpleLevel b)

theorem simpleLevel_sound (a : VLevel) : a ≈ simpleLevel a := by
  induction a with
  | zero | param => rfl
  | succ _ ih => exact VLevel.succ_congr ih
  | max _ _ a b => exact (VLevel.max_congr a b).trans (max_value ..)
  | imax _ _ a b => exact (VLevel.imax_congr a b).trans (imax_value ..)

private def sameLevels : (xs ys : List VLevel) → Option (PLift (List.Forall₂ (· ≈ ·) xs ys))
  | [],[] => some ⟨.nil⟩
  | x::xs,y::ys => do
    if eq : simpleLevel x = simpleLevel y then
      let tail ← sameLevels xs ys
      return ⟨.cons ((simpleLevel_sound x).trans (eq ▸ (simpleLevel_sound y).symm)) tail.down⟩
    else none
  | _,_ => none

/-- This checker only changes level annotations. Application, binding, local
    indices and every global name must still occupy the same syntax node. -/
def align (U : Nat) : (t s : VExpr) → Option (PLift (EqUpToLevels U t s))
  | .bvar i,.bvar j => if same : i = j then some ⟨same ▸ .bvar⟩ else none
  | .sort u,.sort v =>
    if hu : u.WF U then if hv : v.WF U then if eq : simpleLevel u = simpleLevel v then
      some ⟨.sort hu hv ((simpleLevel_sound u).trans (eq ▸ (simpleLevel_sound v).symm))⟩ else none else none else none
  | .const n us,.const m vs => do
    if name : n = m then
      if hu : ∀ l ∈ us, l.WF U then
        if hv : ∀ l ∈ vs, l.WF U then
          let levels ← sameLevels us vs
          return ⟨name ▸ .const hu hv levels.down⟩
        else none
      else none
    else none
  | .app f a,.app g b => do return ⟨.app (← align U f g).down (← align U a b).down⟩
  | .lam A t,.lam B s => do return ⟨.lam (← align U A B).down (← align U t s).down⟩
  | .forallE A t,.forallE B s => do return ⟨.forallE (← align U A B).down (← align U t s).down⟩
  | _,_ => none

#print axioms simpleLevel_sound
#print axioms align

end Owe200.ConstructorRules
