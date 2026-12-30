import Mathlib

namespace ShtukaTheory.Speed
open Polynomial

def IsRat {R : Type*} [Ring R] (x : R) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ m * x = n

variable (R : Type) [CommRing R] {O : Type} [Ring O] [Algebra R O]

noncomputable def biTrace (b b' : O) : R := LinearMap.trace R O (LinearMap.mulLeft R b * LinearMap.mulRight R b')

structure Ordinary (C q : ℕ) (F F' : O) (t : ℕ) : Prop where
  prime : q.Prime
  mul : F * F' = q
  mul' : F' * F = q
  semisimple : ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧ aeval F p = 0
  rational (m n : ℕ) : IsRat (biTrace R (F ^ m) (F ^ n))
  type_le : 2 * t ≤ Module.finrank R O
  poly : ∃ h : ℤ[X], h.Monic ∧ h.natDegree ≤ C ∧ (∀ k, |h.coeff k| ≤ q ^ C) ∧ ¬ (q : ℤ) ∣ h.coeff 0 ∧
    aeval (F + F') h = 0 ∧ ∃ n : ℤ, n ≡ t * h.coeff 0 ^ 2 [ZMOD q] ∧
      biTrace R (F' * aeval (F + F') h.divX) (F * aeval (F + F') h.divX) = n ∧
      biTrace R (F * aeval (F + F') h.divX) (F' * aeval (F + F') h.divX) = n

end ShtukaTheory.Speed
