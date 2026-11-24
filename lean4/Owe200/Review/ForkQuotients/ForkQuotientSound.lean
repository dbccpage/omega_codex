import ForkQuotientHeaders

namespace Owe200.ForkSets.Quotients

open Lean Lean4Lean ConLeche ConLeche.SetTheory ConLeche.SetModel Owe200.CoreModel Owe200.DeclarationBridge
open Primitives
universe u
variable {V : Type u} [SetTheory V]
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

def soundEnv := insertH classEnv soundH
def withSound (V : Type u) [SetTheory V] := replace (withClass V) soundH (fun _ => point)
theorem sound_ordered : soundEnv.Ordered := addHeader_ordered (ci := soundH) class_ordered rfl

/-- The native object axiom identifies related representatives at their
    common quotient type, including the class of the full root value. -/
theorem sound_model (V : Type u) [SetTheory V] : Satisfies operations (withSound V) soundEnv := by
  apply install_value class_ordered (class_model V) (h := soundH) (by rfl)
  intro vs _
  suffices h : PointAt (withClass V) vs [] soundH.type from h.root _ trivial
  iterate 5 apply checked_forall class_ordered (class_model V) 1 rfl rfl
  constructor
  · intro ρ fits
    let n := level vs
    let A := ρ 4
    let R := ρ 3
    let a := ρ 2
    let b := ρ 1
    have small : Member A (sort n) := fits.1.1.1.1.2
    have rel : Member R (relationType A) := fits.1.1.1.2
    have ha : Member a A := fits.1.1.2
    have hb : Member b A := fits.1.2
    have hp : Member (ρ 0) (applyFn (applyFn R a) b) := fits.2
    let q := applyFn (applyFn (quotientValue (withRecs V) [n]) A) R
    let mk := applyFn (applyFn (classValue (withQuot V) [n]) A) R
    change Member point (applyFn (applyFn (applyFn (eqValue _ [n]) q) (applyFn mk a)) (applyFn mk b))
    dsimp only [q,mk]
    rw [quotient_apply _ small rel, class_apply _ small rel ha, class_apply _ small rel hb,
      eq_apply _ (carrier_small small) (make_mem ha) (make_mem hb)]
    exact (identity_forced _ _).mpr (make_sound ha hb hp)
  · intro i τ fits
    let n := level vs
    let A := τ 4
    let R := τ 3
    let a := τ 2
    let b := τ 1
    have small : A ∈ˢ univ n := fits.1.1.1.1.2
    have rel : R ∈ˢ leafRelationType A := fits.1.1.1.2
    have ha : a ∈ˢ A := fits.1.1.2
    have hb : b ∈ˢ A := fits.1.2
    have hp : τ 0 ∈ˢ app (app R a) b := fits.2
    let q := app (app ((quotientValue (withRecs V) [n]).leaf i) A) R
    let mk := app (app ((classValue (withQuot V) [n]).leaf i) A) R
    change pt ∈ˢ app (app (app ((eqValue _ [n]).leaf i) q) (app mk a)) (app mk b)
    dsimp only [q,mk]
    rw [quotient_leaf _ i small rel, class_leaf _ i small rel ha, class_leaf _ i small rel hb,
      eq_leaf_apply _ i (quotSet_mem_univ small) (quotClass_mem ha) (quotClass_mem hb)]
    exact pt_mem_truthVal (quotSound ha hb hp)

def afterBinders : Nat → VExpr → VExpr
  | n+1, .forallE _ b => afterBinders n b
  | _, T => T

def domain : VExpr → VExpr
  | .forallE a _ => a
  | t => t

theorem consume {C : Symbols (Value V)} {vs ρ xs T f} (hf : Member f (eval operations C vs ρ T))
    (args : Arguments C vs ρ xs T) :
    Member (xs.foldl applyFn f) (eval operations C vs (fill ρ xs) (afterBinders xs.length T)) := by
  induction args generalizing f with
  | nil => exact hf
  | @cons x ρ A xs B hx _ ih =>
    apply ih
    rw [← body_value C vs ρ B x]
    exact apply_member (B := body C vs ρ B) hf hx

theorem consume_leaf {C : Symbols (Value V)} {vs i τ xs T f}
    (hf : f ∈ˢ eval ClassicalSets.operations (leafSymbols i C) vs τ T)
    (args : LeafArguments C vs i τ xs T) :
    xs.foldl app f ∈ˢ eval ClassicalSets.operations (leafSymbols i C) vs (fill τ xs) (afterBinders xs.length T) := by
  induction args generalizing f with
  | nil => exact hf
  | @cons x τ A xs B hx _ ih =>
    exact ih (app_mem_piV (B := fun x => eval ClassicalSets.operations (leafSymbols i C) vs (push x τ) B) hf hx)

#print axioms sound_model
#print axioms consume
#print axioms consume_leaf

end
end Owe200.ForkSets.Quotients
