import Mathlib

noncomputable section
namespace QuaternionForms.Walls
open scoped Quaternion

variable {n : ℕ}

def cycleTrace (ρ : Equiv.Perm (Fin n)) (a : Fin n → ℍ) : ℝ :=
  ∏ j with ∀ k, ρ.SameCycle j k → j ≤ k, ((List.iterate ρ j (Function.minimalPeriod ρ j)).map a).prod.re

def moore (A : Fin n → Matrix (Fin n) (Fin n) ℍ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), (ρ.sign : ℤ) * cycleTrace ρ fun j => A j (σ j) (σ (ρ j))

end QuaternionForms.Walls
