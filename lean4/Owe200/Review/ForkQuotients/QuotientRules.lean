import ForkQuotientLift
import OpenPrimitiveRules

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u v

def liftRedex (A : Sort u) (R : A → A → Prop) (B : Sort v) (f : A → B)
    (h : ∀ a b, R a b → f a = f b) (a : A) : B := @Quot.lift A R B f h (Quot.mk R a)
def liftBranch (A : Sort u) (R : A → A → Prop) (B : Sort v) (f : A → B)
    (_ : ∀ a b, R a b → f a = f b) (a : A) : B := f a

-- Keep these two expressions transparent for the comparison under binders.
set_option linter.defProp false in
def indRedex (A : Sort u) (R : A → A → Prop) (P : Quot R → Prop) (d : ∀ a, P (Quot.mk R a)) (a : A) :
    P (Quot.mk R a) := @Quot.ind A R P d (Quot.mk R a)
set_option linter.defProp false in
def indBranch (A : Sort u) (R : A → A → Prop) (P : Quot R → Prop) (d : ∀ a, P (Quot.mk R a)) (a : A) :
    P (Quot.mk R a) := d a

def liftRule : VDefEq := primitiveRule% liftRedex liftBranch [u,v]
def indRule : VDefEq := primitiveRule% indRedex indBranch [u]
set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

theorem lift_rule_typed : liftRule.WF liftEnv := ⟨inferred_hasType rfl, inferred_hasType rfl⟩
def computationEnv := liftEnv.addDefEq liftRule
theorem computation_ordered : computationEnv.Ordered := .defeq lift_ordered lift_rule_typed

#print axioms lift_rule_typed
#print axioms computation_ordered

end Owe200.ForkSets.Quotients
