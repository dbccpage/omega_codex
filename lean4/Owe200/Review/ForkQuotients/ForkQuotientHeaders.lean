import ForkQuotientDescent
import PrimitiveIndependence

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

def quotientH : VConstVal := primitiveHeader% Quot
def classH : VConstVal := primitiveHeader% Quot.mk
def indH : VConstVal := primitiveHeader% Quot.ind
def liftH : VConstVal := primitiveHeader% Quot.lift
def soundH : VConstVal := primitiveHeader% Quot.sound

/-- A polymorphic semantic operation can depend on the actual universe
    assignment, in particular on whether its carrier is proof-valued. -/
theorem install_poly {E F : VEnv} {C : Symbols (Value V)} (ord : E.Ordered) (model : Satisfies operations C E)
    {h : VConstVal} (added : addHeader E h = some F) (n : Nat) (t : List Nat → OpenTerm V)
    (typed : ∀ vs : List Nat, vs.length = h.uvars → let δ := OpenTerm.telescope n [] h.type
      OpenTerm.Typed C vs δ.1 (t vs) δ.2) :
    Satisfies operations (replace C h (fun vs => value C h n (t vs) vs)) F := by
  apply install_value ord model added
  intro vs size
  exact (OpenTerm.close_typed ord model (t vs) n (Γ := []) trivial (header_facts added).1 (typed vs size)).root _ trivial

def level (vs : List Nat) : Nat := (VLevel.param 0).eval vs

def quotientBody (vs : List Nat) : OpenTerm V where
  root ρ := carrier (level vs) (ρ 1) (ρ 0)
  leaf _ τ := quotSet (level vs) (τ 1) (τ 0)
  restrict i _ := by cases i <;> rfl

def classBody (vs : List Nat) : OpenTerm V where
  root ρ := make (level vs) (ρ 2) (ρ 1) (ρ 0)
  leaf _ τ := quotClass (level vs) (τ 2) (τ 1) (τ 0)
  restrict i _ := by cases i <;> rfl

def quotientValue (C : Symbols (Value V)) (vs : List Nat) := value C quotientH 2 (quotientBody vs) vs
def classValue (C : Symbols (Value V)) (vs : List Nat) := value C classH 3 (classBody vs) vs

def quotientEnv := insertH rulesEnv quotientH
def classEnv := insertH quotientEnv classH
def withQuot (V : Type u) [SetTheory V] := replace (withRecs V) quotientH (quotientValue (withRecs V))
def withClass (V : Type u) [SetTheory V] := replace (withQuot V) classH (classValue (withQuot V))
theorem quotient_ordered : quotientEnv.Ordered := addHeader_ordered (ci := quotientH) rules_ordered rfl
theorem class_ordered : classEnv.Ordered := addHeader_ordered (ci := classH) quotient_ordered rfl

theorem quotient_model (V : Type u) [SetTheory V] : Satisfies operations (withQuot V) quotientEnv := by
  apply install_poly rules_ordered (rules_model V) (h := quotientH) (by rfl)
  intro vs _
  constructor
  · intro ρ fits; exact carrier_small (R := ρ 0) (n := level vs) (A := ρ 1) fits.1.2
  · intro i τ fits; exact quotSet_mem_univ (R := τ 0) (u := level vs) (A := τ 1) fits.1.2

def relationType (A : Value V) := arrow A (arrow A (sort 0))
def leafRelationType (A : V) := piV A fun _ => piV A fun _ => univ 0

theorem quotient_apply (C : Symbols (Value V)) {n A R} (small : Member A (sort n)) (rel : Member R (relationType A)) :
    applyFn (applyFn (quotientValue C [n]) A) R = carrier n A R :=
  value_beta (C := C) (h := quotientH) (vs := [n]) (xs := [A,R]) (quotientBody [n]) (.cons small (.cons rel .nil))

theorem quotient_leaf (C : Symbols (Value V)) (i : Bool) {n A R} (small : A ∈ˢ univ n) (rel : R ∈ˢ leafRelationType A) :
    app (app ((quotientValue C [n]).leaf i) A) R = quotSet n A R :=
  value_leaf_beta (C := C) (h := quotientH) (vs := [n]) (xs := [A,R]) (quotientBody [n]) (.cons small (.cons rel .nil))

theorem class_model (V : Type u) [SetTheory V] : Satisfies operations (withClass V) classEnv := by
  apply install_poly quotient_ordered (quotient_model V) (h := classH) (by rfl)
  intro vs _
  constructor
  · intro ρ fits
    let n := level vs
    have small : Member (ρ 2) (sort n) := fits.1.1.2
    have rel : Member (ρ 1) (relationType (ρ 2)) := fits.1.2
    change Member (make n _ _ _) (applyFn (applyFn (quotientValue _ [n]) (ρ 2)) (ρ 1))
    rw [quotient_apply _ small rel]; exact make_mem fits.2
  · intro i τ fits
    let n := level vs
    have small : τ 2 ∈ˢ univ n := fits.1.1.2
    have rel : τ 1 ∈ˢ leafRelationType (τ 2) := fits.1.2
    change quotClass n _ _ _ ∈ˢ app (app ((quotientValue _ [n]).leaf i) (τ 2)) (τ 1)
    rw [quotient_leaf _ i small rel]; exact quotClass_mem fits.2

theorem class_apply (C : Symbols (Value V)) {n A R a} (small : Member A (sort n)) (rel : Member R (relationType A))
    (ha : Member a A) : applyFn (applyFn (applyFn (classValue C [n]) A) R) a = make n A R a :=
  value_beta (C := C) (h := classH) (vs := [n]) (xs := [A,R,a]) (classBody [n]) (.cons small (.cons rel (.cons ha .nil)))

theorem class_leaf (C : Symbols (Value V)) (i : Bool) {n A R a} (small : A ∈ˢ univ n) (rel : R ∈ˢ leafRelationType A)
    (ha : a ∈ˢ A) : app (app (app ((classValue C [n]).leaf i) A) R) a = quotClass n A R a :=
  value_leaf_beta (C := C) (h := classH) (vs := [n]) (xs := [A,R,a]) (classBody [n]) (.cons small (.cons rel (.cons ha .nil)))

#print axioms quotient_model
#print axioms class_model
#print axioms quotient_apply
#print axioms class_apply

end
end Owe200.ForkSets.Quotients
