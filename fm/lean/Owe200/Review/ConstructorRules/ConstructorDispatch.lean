import Lean4Lean.Inductive.Reduce
import Batteries.Tactic.OpenPrivate

namespace Owe200.ConstructorRules.Native
open Lean

def apps (f : Expr) (xs : List Expr) := xs.foldl Expr.app f

open private mkAppRangeAux from Lean.Expr

/-- An in-bounds application range appends precisely the middle list. This
    follows the recursion of Lean.Expr.mkAppRangeAux on the corrected toolchain. -/
private theorem range_parts {a : Array Expr} {before middle after : List Expr} {i j : Nat} {f : Expr}
    (parts : a.toList = before ++ middle ++ after) (lo : before.length = i) (hi : (before ++ middle).length = j) :
    mkAppRange f i j a = apps f middle := loop parts lo hi where
  loop {n i f pre mid} (parts : a.toList = pre ++ mid ++ after)
      (lo : pre.length = i) (hi : (pre ++ mid).length = n) : mkAppRangeAux n a i f = apps f mid := by
    rw [mkAppRangeAux.eq_def]; split
    · simp [Array.getElem!_eq_getD, ← Array.getElem?_toList, parts]
      obtain _ | ⟨x,xs⟩ := mid
      · simp_all
      rw [List.getElem?_append_right (by simp [lo])]
      simp [lo]
      change mkAppRangeAux n a (i+1) (.app f x) = apps (.app f x) xs
      apply loop (pre := pre ++ [x]) (mid := xs) <;> simp [parts,lo,hi]
    · simp at hi
      have : mid.length = 0 := by omega
      simp_all [apps]

def window (a : Array Expr) (i j : Nat) := (a.toList.drop i).take (j-i)

theorem range_eq {a : Array Expr} {i j : Nat} (f : Expr) (ij : i ≤ j) (bound : j ≤ a.size) :
    mkAppRange f i j a = apps f (window a i j) := by
  apply range_parts (before := a.toList.take i) (after := (a.toList.drop i).drop (j-i))
  · unfold window
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · simp; omega
  · simp [window]; omega

structure Selection where
  info : RecursorVal
  rule : RecursorRule
  levels : List Level
  recArgs : Array Expr
  ctorArgs : Array Expr

def Selection.base (s : Selection) := s.rule.rhs.instantiateLevelParams s.info.levelParams s.levels
def Selection.front (s : Selection) := window s.recArgs 0 s.info.getFirstIndexIdx
def Selection.fields (s : Selection) := window s.ctorArgs (s.ctorArgs.size-s.rule.nfields) s.ctorArgs.size
def Selection.extra (s : Selection) := window s.recArgs (s.info.getMajorIdx+1) s.recArgs.size
def Selection.branchArgs (s : Selection) := s.front ++ s.fields

/-- Skipping the recursor's parameters loses a genuine field whenever its
    parameter count exceeds the constructor's and at least one field exists. -/
theorem Selection.lost_field (s : Selection) (fits : s.rule.nfields ≤ s.ctorArgs.size)
    (positive : 0 < s.rule.nfields) (more : s.ctorArgs.size - s.rule.nfields < s.info.numParams) :
    s.fields ≠ s.ctorArgs.toList.drop s.info.numParams := by
  intro same
  have lengths := congrArg List.length same
  simp [Selection.fields,window] at lengths
  omega

def Selection.raw (s : Selection) := Id.run do
  let front := mkAppRange s.base 0 s.info.getFirstIndexIdx s.recArgs
  let body := mkAppRange front (s.ctorArgs.size-s.rule.nfields) s.ctorArgs.size s.ctorArgs
  if s.info.getMajorIdx+1 < s.recArgs.size then return mkAppRange body (s.info.getMajorIdx+1) s.recArgs.size s.recArgs
  return body

theorem Selection.raw_eq (s : Selection) (present : s.info.getMajorIdx < s.recArgs.size) :
    s.raw = apps (apps s.base s.branchArgs) s.extra := by
  have prefixBound : s.info.getFirstIndexIdx ≤ s.recArgs.size := by
    have h : s.info.getFirstIndexIdx ≤ s.info.getMajorIdx := by
      simp [RecursorVal.getMajorIdx,RecursorVal.getFirstIndexIdx]
    omega
  unfold Selection.raw
  simp only [Id.run,pure]
  rw [range_eq _ (Nat.zero_le _) prefixBound,range_eq _ (Nat.sub_le ..) (Nat.le_refl _)]
  split
  · rw [range_eq _ (by omega) (Nat.le_refl _)]
    simp [Selection.branchArgs,Selection.front,Selection.fields,Selection.extra,apps]
  · have e : s.info.getMajorIdx+1 = s.recArgs.size := by omega
    simp [Selection.branchArgs,Selection.front,Selection.fields,Selection.extra,window,e,apps]

/-- The major is supplied after constructor exposure. Constructor parameters
    are whatever precedes the last nfields arguments, including for nested types. -/
def select (info : RecursorVal) (ls : List Level) (spine : Array Expr) (exposed : Expr) : Option Selection := do
  let rule ← Lean4Lean.getRecRuleFor info exposed
  if rule.nfields > exposed.getAppArgs.size then return ← none
  if ls.length != info.levelParams.length then return ← none
  return ⟨info,rule,ls,spine,exposed.getAppArgs⟩

/-- This factorization uses the pinned Lean4Lean implementation of the steps
    preceding table lookup. The comparison with corrected C++ starts at lookup. -/
def prepare (env : Kernel.Environment) (info : RecursorVal) (original : Expr)
    (whnf infer : Expr → Expr) (compare : Expr → Expr → Bool) : Expr := Id.run do
  let initial := if info.k then Lean4Lean.toCtorWhenK (m := Id) env whnf infer compare info original else original
  match whnf initial with
  | .lit (.natVal n) => return .natLitToConstructor n
  | .lit (.strVal s) => return whnf (.strLitToConstructor s)
  | other => return Lean4Lean.toCtorWhenStruct (m := Id) env whnf infer info.getMajorInduct other

def dispatch (env : Kernel.Environment) (e : Expr) (whnf infer : Expr → Expr) (compare : Expr → Expr → Bool) :
    Option Selection := do
  let .const name ls := e.getAppFn | none
  let .recInfo info ← env.find? name | none
  let major ← e.getAppArgs[info.getMajorIdx]?
  select info ls e.getAppArgs (prepare env info major whnf infer compare)

#print axioms range_eq
#print axioms Selection.raw_eq
#print axioms Selection.lost_field

end Owe200.ConstructorRules.Native
