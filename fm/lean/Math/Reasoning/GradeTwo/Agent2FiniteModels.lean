import Reasoning.SideFreeExamples

namespace Reasoning.GradeTwo.Agent2FiniteModels

section SideFree
open Reasoning.SideFreeExamples

inductive CapabilitySetting where
  | base | extraMark | keepLabels | withdrawMarkPermutations
  deriving DecidableEq

def capabilityCost : CapabilitySetting → Nat
  | .base => 0
  | _ => 1

def carrier : CapabilitySetting → Regime
  | .extraMark => retainedPlus
  | _ => retained

def keptLabels : CapabilitySetting → Bool
  | .keepLabels => true
  | _ => false

def permittedRenaming (candidate : CapabilitySetting) (permutation : List Nat) : Prop :=
  if candidate = .withdrawMarkPermutations then permutation = identity2
  else permutation.Perm (List.range (carrier candidate).marks.length)

def separatesMarks (candidate : CapabilitySetting) : Prop :=
  ∀ permutation, permittedRenaming candidate permutation →
    freeKey (keptLabels candidate) (freeRename permutation (carrier candidate)) =
      freeKey (keptLabels candidate) (carrier candidate) → moves permutation 0 1 = false

theorem only_withdrawal_separates (candidate : CapabilitySetting) :
    separatesMarks candidate ↔ candidate = .withdrawMarkPermutations := by
  cases candidate with
  | base =>
    refine ⟨fun h => ?_, fun h => CapabilitySetting.noConfusion h⟩
    have exchangeAllowed : permittedRenaming .base exchange := List.Perm.swap 0 1 []
    have blocked := h exchange exchangeAllowed base_exchange_is_an_automorphism
    rw [exchange_moves_zero_to_one] at blocked
    cases blocked
  | extraMark =>
    refine ⟨fun h => ?_, fun h => CapabilitySetting.noConfusion h⟩
    have exchangeAllowed : permittedRenaming .extraMark exchange3 := List.Perm.swap 0 1 [2]
    have blocked := h exchange3 exchangeAllowed extra_mark_exchange_is_an_automorphism
    have movesPair : moves exchange3 0 1 = true := rfl
    rw [movesPair] at blocked
    cases blocked
  | keepLabels =>
    refine ⟨fun h => ?_, fun h => CapabilitySetting.noConfusion h⟩
    have exchangeAllowed : permittedRenaming .keepLabels exchange := List.Perm.swap 0 1 []
    have blocked := h exchange exchangeAllowed keep_labels_exchange_is_an_automorphism
    rw [exchange_moves_zero_to_one] at blocked
    cases blocked
  | withdrawMarkPermutations =>
    refine ⟨fun _ => rfl, fun _ permutation permitted _ => ?_⟩
    change permutation = identity2 at permitted
    subst permutation
    rfl

theorem four_candidate_minimum :
    separatesMarks .withdrawMarkPermutations ∧ capabilityCost .withdrawMarkPermutations = 1 ∧
      (∀ candidate, separatesMarks candidate → 1 ≤ capabilityCost candidate) ∧
      (∀ candidate, separatesMarks candidate → capabilityCost candidate = 1 →
        candidate = .withdrawMarkPermutations) := by
  refine ⟨(only_withdrawal_separates _).mpr rfl, rfl, ?_, ?_⟩
  · intro candidate feasible
    rw [(only_withdrawal_separates candidate).mp feasible]
    exact Nat.le_refl 1
  · intro candidate feasible _
    exact (only_withdrawal_separates candidate).mp feasible

end SideFree

section Thinghood

inductive PairLaw where
  | none | irreflexive | asymmetric | symmetric | transitive | irreflexiveTransitive
  deriving DecidableEq

def irreflexive {X : Type} (r : X → X → Prop) : Prop := ∀ x, ¬ r x x
def asymmetric {X : Type} (r : X → X → Prop) : Prop := ∀ x y, r x y → ¬ r y x
def transitive {X : Type} (r : X → X → Prop) : Prop := ∀ x y z, r x y → r y z → r x z

def holds {X : Type} (r : X → X → Prop) : PairLaw → Prop
  | .none => True
  | .irreflexive => irreflexive r
  | .asymmetric => asymmetric r
  | .symmetric => ∀ x y, r x y → r y x
  | .transitive => transitive r
  | .irreflexiveTransitive => irreflexive r ∧ transitive r

def datum {X : Type} (asserted : Option (X × X)) : Prop := ∃ pair, asserted = some pair

def difference {X : Type} (r : X → X → Prop) (law : PairLaw) (asserted : Option (X × X)) : Prop :=
  datum asserted ∧ law = .irreflexive ∧ holds r law

def push {X : Type} (collapse : X → X) (r : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, r a b ∧ collapse a = x ∧ collapse b = y

def thing {X : Type} (r : X → X → Prop) (law : PairLaw) (asserted : Option (X × X)) : Prop :=
  ∃ a b, asserted = some (a, b) ∧ a ≠ b ∧
    ∃ collapse : X → X, collapse a = collapse b ∧ ¬ holds (push collapse r) law

theorem thinghood_implications {X : Type} (r : X → X → Prop) (law : PairLaw)
    (asserted : Option (X × X)) (assertedEdge : ∀ a b, asserted = some (a,b) → r a b) :
    (difference r law asserted → datum asserted) ∧
    (difference r law asserted → thing r law asserted) ∧
    (thing r law asserted → datum asserted) := by
  refine ⟨fun h => h.1, ?_, ?_⟩
  · rintro ⟨⟨⟨a, b⟩, hp⟩, rfl, lawHolds⟩
    have edge := assertedEdge a b hp
    refine ⟨a, b, hp, ?_, fun _ => a, rfl, ?_⟩
    · intro eq
      subst b
      exact lawHolds a edge
    · intro collapseHolds
      exact collapseHolds a ⟨a, b, edge, rfl, rfl⟩
  · rintro ⟨a, b, hp, _⟩
    exact ⟨(a,b), hp⟩

theorem bare_asserted_pair :
    datum (some ((), ())) ∧ ¬ thing (fun (_ _ : Unit) => True) .none (some ((), ())) := by
  refine ⟨⟨((), ()), rfl⟩, ?_⟩
  rintro ⟨a, b, _, _, f, _, fails⟩
  exact fails trivial

def oneArrow (a b : Bool) : Prop := a = false ∧ b = true

theorem asymmetric_law_is_distinct :
    holds oneArrow .asymmetric ∧ thing oneArrow .asymmetric (some (false,true)) ∧
      ¬ difference oneArrow .asymmetric (some (false,true)) := by
  refine ⟨?_, ?_, fun h => PairLaw.noConfusion h.2.1⟩
  · rintro a b ⟨rfl, rfl⟩ ⟨h, _⟩
    cases h
  · refine ⟨false, true, rfl, Bool.false_ne_true, fun _ => false, rfl, ?_⟩
    intro h
    have loop : push (fun _ => false) oneArrow false false := ⟨false, true, ⟨rfl,rfl⟩, rfl, rfl⟩
    exact h false false loop loop

theorem asymmetric_implies_irreflexive {X : Type} (r : X → X → Prop) (h : asymmetric r) :
    irreflexive r := fun x self => h x x self self

theorem irreflexive_two_cycle :
    irreflexive (fun a b : Bool => a ≠ b) ∧ ¬ asymmetric (fun a b : Bool => a ≠ b) := by
  exact ⟨fun _ inequality => inequality rfl, fun asymmetric =>
    asymmetric false true Bool.false_ne_true (Ne.symm Bool.false_ne_true)⟩

end Thinghood

section Square

abbrev Occupied := Nat × Nat

def squareEdges : List (Nat × Nat) := [(0,1), (0,2), (1,3), (2,3)]

def squareHop (before after : Occupied) (changesOrder : Bool) : Prop :=
  ∃ src dst staying, ((src,dst) ∈ squareEdges ∨ (dst,src) ∈ squareEdges) ∧
    src ≠ staying ∧ dst ≠ staying ∧ before = (min src staying, max src staying) ∧
    after = (min dst staying, max dst staying) ∧
    changesOrder = (decide (src < staying) != decide (dst < staying))

theorem square_exchange_hops :
    squareHop (0,1) (1,2) true ∧ squareHop (1,2) (0,2) false ∧
      squareHop (0,2) (0,3) false ∧ squareHop (0,3) (0,1) false := by
  refine ⟨⟨0,2,1, ?_⟩, ⟨1,0,2, ?_⟩, ⟨2,3,0, ?_⟩, ⟨3,1,0, ?_⟩⟩ <;> decide

theorem square_exchange_has_no_section
    (sectionAt : Occupied → Bool)
    (respects : ∀ a b swap, squareHop a b swap → sectionAt b =
      if swap then !(sectionAt a) else sectionAt a) : False := by
  obtain ⟨ab, bc, cd, da⟩ := square_exchange_hops
  have e₁ := respects _ _ _ ab
  have e₂ := respects _ _ _ bc
  have e₃ := respects _ _ _ cd
  have e₄ := respects _ _ _ da
  have eq : sectionAt (0,1) = !(sectionAt (0,1)) := e₄.trans (e₃.trans (e₂.trans e₁))
  generalize sectionAt (0,1) = label at eq
  cases label <;> cases eq

theorem signed_exchange_totals (twist : Bool → Int) :
    1 * twist true + (-1) * twist true = 1 + (-1) := by
  simp only [Int.one_mul, Int.neg_mul, Int.add_right_neg]

end Square

end Reasoning.GradeTwo.Agent2FiniteModels
