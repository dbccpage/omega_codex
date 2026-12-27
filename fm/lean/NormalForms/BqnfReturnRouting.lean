import Init

/-!
# BqnfReturnRouting — Unique Constructive BQNF Return-Routing Theorems

AuthorityEffect: None. `certified_implies_authorized: false`.

Promotes the 7 unique constructive theorems from staged
`atlas/ANA-057-NORMAL-FORMS/lean4/SimplexNf/ExternalBqnf.lean` that were not
already owned by `SnfRetirement.ExternalBqnf` (`NF-09`).

Core Lean 4 only (`import Init`): no Mathlib, no `sorry`, no `admit`,
no custom `axiom`, no `native_decide`, no `Classical.choice`.
-/

set_option autoImplicit false

namespace NormalForms.BqnfReturnRouting

/-- A witnessed distinction `R x y` under an irreflexive relation separates endpoints. -/
theorem distinct_of_witnessed_difference {α : Type} (R : α → α → Prop)
    (h_irref : ∀ z, ¬ R z z) {x y : α} (w : R x y) : x ≠ y := by
  intro h_eq
  subst h_eq
  exact h_irref x w

structure Edge (V : Type) where
  src : V
  tgt : V
  deriving DecidableEq

def d0 {V : Type} (f : V → Int) (e : Edge V) : Int :=
  f e.tgt - f e.src

def repairOp {V : Type} (α : V → Int) (ω : Edge V → Int) (e : Edge V) : Int :=
  ω e - d0 α e

/-- An exact coboundary defect `d0 α` vanishes identically under repair by `α`. -/
theorem exact_repair_vanishes {V : Type} (α : V → Int) (e : Edge V) :
    repairOp α (d0 α) e = 0 := by
  unfold repairOp
  omega

structure MeanRatio where
  num : Int
  den : Nat
  den_pos : den > 0

def MeanRatio.eqv (a b : MeanRatio) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def meanHistAUpdated : MeanRatio := ⟨15, 3, by decide⟩
def meanHistBUpdated : MeanRatio := ⟨18, 4, by decide⟩

/-- The updated post-insertion means `15/3` and `18/4` are distinct ratios. -/
theorem updated_means_distinct : ¬ MeanRatio.eqv meanHistAUpdated meanHistBUpdated := by
  intro h_eq
  unfold MeanRatio.eqv meanHistAUpdated meanHistBUpdated at h_eq
  dsimp at h_eq
  omega

inductive Cycle3Vertex where
  | n0
  | n1
  | n2
  deriving DecidableEq

inductive BQNFReturnRoute where
  | Preserve : BQNFReturnRoute
  | RepairExact (alpha : Cycle3Vertex → Int) : BQNFReturnRoute
  | RetainRemainder (circ : Int) : BQNFReturnRoute
  | ExtendedRegime : BQNFReturnRoute
  | UnresolvedResidual : BQNFReturnRoute

def routeTransition (hasDefect : Bool) (circ : Int) (hasExtension : Bool) : BQNFReturnRoute :=
  if !hasDefect then
    BQNFReturnRoute.Preserve
  else if circ = 0 then
    BQNFReturnRoute.UnresolvedResidual
  else if hasExtension then
    BQNFReturnRoute.ExtendedRegime
  else
    BQNFReturnRoute.RetainRemainder circ

theorem zero_defect_preserves :
    routeTransition false 0 false = BQNFReturnRoute.Preserve := rfl

theorem exact_zero_circulation_is_not_the_zero_potential :
    routeTransition true 0 false = BQNFReturnRoute.UnresolvedResidual := rfl

theorem obstruction_routes_to_extension (circ : Int) (h : circ ≠ 0) :
    routeTransition true circ true = BQNFReturnRoute.ExtendedRegime := by
  dsimp [routeTransition]
  rw [ite_eq_right h]

theorem unextended_obstruction_retains_remainder (circ : Int) (h : circ ≠ 0) :
    routeTransition true circ false = BQNFReturnRoute.RetainRemainder circ := by
  dsimp [routeTransition]
  rw [ite_eq_right h]

#print axioms distinct_of_witnessed_difference
#print axioms exact_repair_vanishes
#print axioms updated_means_distinct
#print axioms zero_defect_preserves
#print axioms exact_zero_circulation_is_not_the_zero_potential
#print axioms obstruction_routes_to_extension
#print axioms unextended_obstruction_retains_remainder

end NormalForms.BqnfReturnRouting
