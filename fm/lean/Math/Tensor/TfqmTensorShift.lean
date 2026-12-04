import Init.Data.Fin.Lemmas

/-!
Finite-index part of TensorReachability.shift and controlledShift_seed
from TFQM f80d98a507de34edfb3e77527ffd59ffc73ae73b.
The transported coefficients use a supplied zero and no scalar operations.
-/

namespace TfqmTensorShift

/-- Controlled modular addition on the second index. -/
def shift {n m : Nat} [NeZero m] (hnm : n ≤ m) (p : Fin n × Fin m) :
    Fin n × Fin m :=
  (p.1, p.2 + Fin.castLE hnm p.1)

def unshift {n m : Nat} [NeZero m] (hnm : n ≤ m) (p : Fin n × Fin m) :
    Fin n × Fin m :=
  (p.1, p.2 - Fin.castLE hnm p.1)

theorem unshift_shift {n m : Nat} [NeZero m] (hnm : n ≤ m) (p : Fin n × Fin m) :
    unshift hnm (shift hnm p) = p := by
  refine Prod.ext rfl ?_
  apply Fin.ext
  let control := Fin.castLE hnm p.1
  have bound := control.isLt
  change ((p.2 + control) - control).val = p.2.val
  rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod]
  rw [show m - control.val + (p.2.val + control.val) = p.2.val + m by omega]
  exact (Nat.add_mod_right ..).trans (Nat.mod_eq_of_lt p.2.isLt)

theorem shift_unshift {n m : Nat} [NeZero m] (hnm : n ≤ m) (p : Fin n × Fin m) :
    shift hnm (unshift hnm p) = p := by
  refine Prod.ext rfl ?_
  apply Fin.ext
  let control := Fin.castLE hnm p.1
  have bound := control.isLt
  change ((p.2 - control) + control).val = p.2.val
  rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod]
  rw [show m - control.val + p.2.val + control.val = p.2.val + m by omega]
  exact (Nat.add_mod_right ..).trans (Nat.mod_eq_of_lt p.2.isLt)

/-- Read an output coordinate by pulling it back along the inverse permutation. -/
def shiftCoefficients {n m : Nat} [NeZero m] {α : Type u}
    (hnm : n ≤ m) (coefficients : Fin n × Fin m → α) (output : Fin n × Fin m) : α :=
  coefficients (unshift hnm output)

/-- A seed supported at target index zero moves to the embedded diagonal. -/
theorem shift_seed {n m : Nat} [NeZero m] {α : Type u}
    (hnm : n ≤ m) (zero : α) (seed : Fin n → α) (a : Fin n) (b : Fin m) :
    shiftCoefficients hnm (fun p => if p.2 = 0 then seed p.1 else zero) (a, b) =
      if b = Fin.castLE hnm a then seed a else zero := by
  have target_zero : b - Fin.castLE hnm a = 0 ↔ b = Fin.castLE hnm a := by
    constructor
    · intro h
      have inverse := congrArg Prod.snd (shift_unshift hnm (a, b))
      change b - Fin.castLE hnm a + Fin.castLE hnm a = b at inverse
      rw [h, Fin.zero_add] at inverse
      exact inverse.symm
    · intro h
      rw [h, Fin.sub_self]
  simp [shiftCoefficients, unshift, target_zero]

end TfqmTensorShift
