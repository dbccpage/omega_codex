import Lean
import Reasoning.FiniteProductObligations

open AtpuC5Circuit WitnessedDifference.EditableChordSquare

namespace Reasoning.GradeOne.CircuitCensus

inductive Mutation where
  | dropLeft | dropRight | changeEdge
  deriving DecidableEq

def mutated (m : Mutation) (h : EdgeBits) (u : Labels) : List Bool :=
  let r := residualSpec h u
  let first := if m = .changeEdge then h.e13 ^^ (u.u0 ^^ u.u1) else r.e01
  let left := (first ^^ (if m = .dropLeft then first else r.e13)) ^^ r.e03
  let right := (r.e32 ^^ (if m = .dropRight then r.e32 else r.e20)) ^^ r.e03
  [first,r.e13,r.e32,r.e20,r.e03,left,right,left ^^ right]

-- OWE-4254
theorem three_wiring_mutations :
    mutated .dropLeft (edgeWord 0) (labelWord 1) ≠ bits (network (edgeWord 0) (labelWord 1)) ∧
    mutated .dropRight (edgeWord 0) (labelWord 1) ≠ bits (network (edgeWord 0) (labelWord 1)) ∧
    mutated .changeEdge (edgeWord 1) (labelWord 0) ≠ bits (network (edgeWord 1) (labelWord 0)) := by decide

open Lean Elab Term in
elab "circuitDependencies%" : term => do
  let names := [`AtpuC5Circuit.faces_eq, `AtpuC5Circuit.faces_independent,
    `AtpuC5Circuit.flat_iff_assembles, `AtpuC5Circuit.flat_iff_some_labels,
    `AtpuC5Circuit.outer_eq, `AtpuC5Circuit.residuals_eq, `AtpuC5Circuit.supplied_labels_iff,
    `Reasoning.FiniteProductObligations.netlist_matches]
  let mut result : List (List String) := []
  for n in names do
    let env ← getEnv
    unless (env.find? n).any (fun ci => ci matches .thmInfo _) do
      throwError "Expected a checked circuit theorem at {n}"
    let axes ← collectAxioms n
    result := (axes.toList.map toString |>.mergeSort) :: result
  return toExpr result.reverse

-- OWE-4260
theorem checked_circuit_dependencies : circuitDependencies% =
    ([[],[],["propext"],["Quot.sound","propext"],[],[],[],[]] : List (List String)) := rfl

end Reasoning.GradeOne.CircuitCensus
