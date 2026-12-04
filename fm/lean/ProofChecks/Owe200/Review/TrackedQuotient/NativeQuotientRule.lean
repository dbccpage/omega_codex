import QuotientJudgment
import FivePrinciples

namespace Owe200.TrackedQuotientJudgment

open Lean Lean4Lean Owe200.DeclarationBridge Owe200.TargetEnvironment Owe200.CorrectedHost

universe u v

def atClass (A : Sort u) (r : A → A → Prop) (B : Sort v) (f : A → B)
    (h : ∀ a b, r a b → f a = f b) (a : A) : B := Quot.lift f h (Quot.mk r a)

def atInput (A : Sort u) (r : A → A → Prop) (B : Sort v) (f : A → B)
    (_h : ∀ a b, r a b → f a = f b) (a : A) : B := f a

theorem native_beta (A : Sort u) (r : A → A → Prop) (B : Sort v) (f : A → B)
    (h : ∀ a b, r a b → f a = f b) (a : A) :
    atClass A r B f h a = atInput A r B f h a := rfl

private def matchesConst (env : Kernel.Environment) (n : Name) (entry : VConstant) : Bool := Id.run do
  let some info := env.find? n | return false
  return info.levelParams.length == entry.uvars && decide (lower info.levelParams info.type = some entry.type)

run_cmd do
  unless correctVersion do throwError "Expected corrected Lean 4.33.1"
  let l ← getConstInfoDefn ``atClass
  let r ← getConstInfoDefn ``atInput
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.header.trustLevel == 0 && seed.constants.toList.isEmpty && !seed.quotInit do
    throwError "Expected the empty trust-zero kernel"
  let ds := [sourceDecl% Eq, Declaration.quotDecl, sourceDecl% Quot.sound, .defnDecl l, .defnDecl r]
  let some kernel := replay seed ds | throwError "Quotient declarations did not install"
  for (n, c) in [(``Eq, eqConst), (``Quot, quotConst), (``Quot.mk, quotMkConst),
      (``Quot.lift, quotLiftConst), (``Quot.ind, quotIndConst)] do
    unless matchesConst kernel n c do throwError "Virtual signature differs at {n}"
  unless l.levelParams == [`u, `v] && r.levelParams == l.levelParams do
    throwError "Unexpected universe parameters in the two endpoint terms"
  let levels := l.levelParams
  unless lower levels l.value = some quotDefEq.lhs && lower levels r.value = some quotDefEq.rhs &&
      lower levels l.type = some quotDefEq.type && lower levels r.type = some quotDefEq.type do
    throwError "The translated native quotient equation differs from the installed rule"
  unless observes (.ofKernelEnv kernel) levels [] l.value r.value l.type do
    throwError "Corrected kernel rejected the typed quotient equation"
  logInfo "Trust-zero corrected kernel installed Eq, the quotient primitives, Quot.sound and both terms"
  logInfo "Five native signatures and both endpoints at their common type match Lean4Lean's quotient rule"
  logInfo "Corrected kernel accepted the typed quotient computation"

#print axioms native_beta

end Owe200.TrackedQuotientJudgment
