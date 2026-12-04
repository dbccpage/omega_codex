import Handoffs.LggrForest.ForestAcyclicity

namespace Reasoning.ForestObstructions

-- OWE-3257
theorem unordered_path_is_acyclic_not_peel : type_of% @LggrForestAcyclicity.unordered_path_is_acyclic_not_peel :=
  @LggrForestAcyclicity.unordered_path_is_acyclic_not_peel

-- OWE-3258
theorem roots_eq_iff_connected : type_of% @LggrForestAcyclicity.roots_eq_iff_connected :=
  @LggrForestAcyclicity.roots_eq_iff_connected

-- The finite definitions and five claims from LggrVIII used by OWE-3271 through OWE-3275.
def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

def cycleD1 (h1 h2 h3 : Int) : Int :=
  h1 + h2 - h3

def forwardCycleD1 (h1 h2 h3 : Int) : Int := h1 + h2 + h3

def cycleL1Residual (h1 h2 h3 x0 x1 x2 : Int) : Int :=
  absInt (h1 - (x1 - x0)) + absInt (h2 - (x2 - x1)) + absInt (h3 - (x0 - x2))

def dyadicWitness1 : Int := -1

def dyadicWitness2 : Int := 1

def dyadicWitness3 : Int := -3

def dyadicWitness4 : Int := 5

def projQ0 (x1 _x2 : Int) : Int := x1

def gramH0 (x1 _x2 : Int) : Int × Int := (x1, 0)

def signCubeSum1 (g1 g2 : Int) : Int :=
  (-1) * ((-1) * g1 + (-1) * g2) +
  (-1) * ((-1) * g1 + 1 * g2) +
  1 * (1 * g1 + (-1) * g2) +
  1 * (1 * g1 + 1 * g2)

def signCubeSum2 (g1 g2 : Int) : Int :=
  (-1) * ((-1) * g1 + (-1) * g2) +
  1 * ((-1) * g1 + 1 * g2) +
  (-1) * (1 * g1 + (-1) * g2) +
  1 * (1 * g1 + 1 * g2)

theorem derived_limit_projective_tower_lifting_obstruction :
    (let x1 : Int := 1; let x2 : Int := 1; let x3 : Int := 5;
     (3 * x1 + 1) % 2 = 0 ∧
     (3 * x2 + 1) % 4 = 0 ∧
     (3 * x3 + 1) % 8 = 0 ∧
     (x2 - x1) % 2 = 0 ∧
     (x3 - x2) % 4 = 0) ∧
    (∀ x : Int, 3 * x + 1 ≠ 0) ∧
    (let l_prod := (1 : Int);
     let e_global := (0 : Int);
     e_global - l_prod = -1) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨?_, by decide⟩⟩
  intro x hx
  omega

theorem incremental_cycle_closure_obstruction (h1 h2 h3 : Int)
    (h_inconsistent : h1 + h2 + h3 ≠ 0) :
    forwardCycleD1 h1 h2 h3 ≠ 0 ∧
    (∀ x0 x1 x2 : Int, (x1 - x0) + (x2 - x1) + (x0 - x2) = 0) ∧
    (∀ x0 x1 x2 : Int, cycleL1Residual h1 h2 h3 x0 x1 x2 ≥ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact h_inconsistent
  · intro x0 x1 x2; omega
  · intro x0 x1 x2
    dsimp [cycleL1Residual, absInt]
    omega

theorem streaming_closed_nonexact_cohomology :
    (∀ x0 x1 x2 : Int, cycleD1 (x1 - x0) (x2 - x1) (x2 - x0) = 0) ∧
    cycleD1 0 0 0 = 0 ∧
    (¬ ∃ x0 x1 x2 x3 : Int,
      x1 - x0 = (0 : Int) ∧
      x2 - x1 = (0 : Int) ∧
      x2 - x0 = (0 : Int) ∧
      x3 - x2 = (1 : Int) ∧
      x3 - x0 = (0 : Int)) := by
  refine ⟨?_, rfl, ?_⟩
  · intro x0 x1 x2
    dsimp [cycleD1]
    omega
  · rintro ⟨x0, x1, x2, x3, h01, h12, h02, h23, h03⟩
    omega

theorem completion_relative_obstruction_on_carrier_extension :
    ((3 * dyadicWitness1 + 1) % 2 = 0 ∧
     (3 * dyadicWitness2 + 1) % 4 = 0 ∧
     (3 * dyadicWitness3 + 1) % 8 = 0 ∧
     (3 * dyadicWitness4 + 1) % 16 = 0) ∧
    ((dyadicWitness2 - dyadicWitness1) % 2 = 0 ∧
     (dyadicWitness3 - dyadicWitness2) % 4 = 0 ∧
     (dyadicWitness4 - dyadicWitness3) % 8 = 0) ∧
    (∀ x : Int, 3 * x + 1 ≠ 0) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, ?_⟩
  intro x
  omega

theorem centered_gram_kernel_nullspace_obstruction {V : Type}
    (A : Int → V) (x1 x2 t g1 g2 : Int) :
    (gramH0 x1 x2 = (0, 0) ↔ projQ0 x1 x2 = 0) ∧
    (projQ0 0 t = 0 ∧ gramH0 0 t = (0, 0)) ∧
    (A (projQ0 0 t) = A (projQ0 0 0)) ∧
    (signCubeSum1 g1 g2 = 4 * g1 ∧ signCubeSum2 g1 g2 = 4 * g2) := by
  dsimp [projQ0, gramH0, signCubeSum1, signCubeSum2]
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, ⟨by omega, by omega⟩⟩
  constructor
  · intro h
    injection h with h1 _
  · intro h
    rw [h]

end Reasoning.ForestObstructions
