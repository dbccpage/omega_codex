import ExactRat.Basic

namespace Reasoning.FlatProjection

open ExactRat

abbrev Matrix3 := Fin 3 → Fin 3 → QN
abbrev Vector3 := Fin 3 → QN

def projection (i j : Fin 3) : QN :=
  if i.val < 2 ∧ j.val < 2 then QN.ofPair 1 2 else if i = 2 ∧ j = 2 then 1 else 0

def basis (j : Fin 3) : Vector3 := fun i => if i = j then 1 else 0

def applyMatrix (a : Matrix3) (v : Vector3) (i : Fin 3) : QN :=
  a i 0 * v 0 + a i 1 * v 1 + a i 2 * v 2

def multiply (a b : Matrix3) (i j : Fin 3) : QN := applyMatrix a (fun k => b k j) i

-- OWE-3425

theorem protected_difference : basis 0 0 - basis 1 0 = 1 := by decide

theorem collapsed_difference : applyMatrix projection (basis 0) = applyMatrix projection (basis 1) := by
  funext i
  exact (by decide : ∀ k : Fin 3, applyMatrix projection (basis 0) k = applyMatrix projection (basis 1) k) i

-- OWE-3426

theorem projection_idempotent : multiply projection projection = projection := by
  funext i j
  exact (by decide : ∀ a b : Fin 3, multiply projection projection a b = projection a b) i j

end Reasoning.FlatProjection
