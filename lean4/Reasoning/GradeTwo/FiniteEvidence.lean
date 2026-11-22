import WitnessedDifference.FiniteHermitianization

namespace Reasoning.GradeTwo.FiniteEvidence
open WitnessedDifference.FiniteHermitianization

/-- Face and edge order of the rational chain-retraction fixture. -/
def surfaceBoundary (v : Fin 4 → Q) : Fin 6 → Q
  | 0 => v 0 + v 1
  | 1 => -v 0 + v 2
  | 2 => -v 1 - v 2
  | 3 => v 0 + v 3
  | 4 => v 1 - v 3
  | 5 => v 2 + v 3

def solidBoundary (q : Q) : Fin 4 → Q
  | 0 => -q
  | 1 => q
  | 2 => -q
  | 3 => q

theorem fundamental_cycle :
    (∀ i, surfaceBoundary (solidBoundary 1) i = 0) ∧ solidBoundary 1 0 ≠ 0 := by
  decide +kernel

/-- A retraction on degree two must fix every surface face. Commuting with the
solid degree-three boundary would send the boundary of the 3-simplex to zero. -/
theorem no_tetrahedral_retraction (r : (Fin 4 → Q) → (Fin 4 → Q))
    (fixes : ∀ v, r v = v) : ¬ (∀ q i, r (solidBoundary q) i = 0) := by
  intro chain
  have h := chain 1 0
  rw [fixes] at h
  exact fundamental_cycle.2 h

/-- The checked product-table identities are measured in the same order as
the GAP regular actions in the input receipt. -/
def printed : List (Nat × Nat) := [(18,4),(32,21),(32,45),(64,182)]
def identified : List (Nat × Nat) := [(18,3),(32,3),(32,21),(64,55)]

theorem catalog_discrepancies :
    printed.length = 4 ∧ identified.length = 4 ∧
    (printed.zip identified).all (fun (p,q) => p.1 == q.1 && p.2 != q.2) = true ∧
    printed[1]? = identified[2]? := by decide

structure Edge where
  index : Nat
  source : Nat
  target : Nat
  cost : Int

structure Square where
  leftFirst : Edge
  leftLast : Edge
  rightFirst : Edge
  rightLast : Edge

def isWitness (s : Square) : Bool :=
  let a := s.leftFirst
  let b := s.leftLast
  let c := s.rightFirst
  let d := s.rightLast
  a.target == b.source && c.target == d.source && a.source == c.source &&
  b.target == d.target && a.target != c.target &&
  [a,b,c,d].all (fun e => e.source != e.target) &&
  a.cost + b.cost - c.cost - d.cost != 0

/-- Restrictions of the four source cochains to pure squares, ordered as in the input receipt. -/
def costWitnesses : List Square := [
  ⟨⟨9,3,9,0⟩, ⟨52,9,49,3⟩, ⟨12,3,13,2⟩, ⟨89,13,49,0⟩⟩,
  ⟨⟨0,0,2,0⟩, ⟨7,2,9,3⟩, ⟨1,0,3,2⟩, ⟨9,3,9,0⟩⟩,
  ⟨⟨9,3,9,1⟩, ⟨52,9,49,0⟩, ⟨12,3,13,0⟩, ⟨89,13,49,0⟩⟩,
  ⟨⟨9,3,9,0⟩, ⟨53,9,50,2⟩, ⟨13,3,14,1⟩, ⟨94,14,50,0⟩⟩]

theorem target7_four_witnesses :
    costWitnesses.length = 4 ∧ costWitnesses.all isWitness = true := by decide

def mu1 : List (List Nat) := [
  [1, 2, 1],
  [1, 2, 1],
  [1, 2, 2],
  [1, 2, 2],
  [1, 2, 2],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1],
  [1],
  [1]]

def mu2 : List (List Nat) := [
  [1, 2, 1],
  [1, 2, 1],
  [1, 2, 2],
  [1, 2, 2],
  [1, 2, 2],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1, 1, 1],
  [1],
  [1],
  [1]]

def hasCensus (costs : List (List Nat)) : Prop :=
  costs.length = 19 ∧ costs.all (fun row => row.min? == some 1) = true ∧
  costs.flatten.count 1 = 43 ∧ costs.flatten.count 2 = 8 ∧ costs.flatten.length = 51

theorem both_cost_censuses : hasCensus mu1 ∧ hasCensus mu2 := by
  unfold hasCensus
  decide

end Reasoning.GradeTwo.FiniteEvidence
