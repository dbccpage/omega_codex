import Mathlib

open Polynomial

namespace GrothendieckKatz

noncomputable def higherMatrix {k : Type} [Field k] {n : ℕ} (q : k[X])
    (A : Matrix (Fin n) (Fin n) k[X]) : ℕ → Matrix (Fin n) (Fin n) k[X]
  | 0 => 1
  | m + 1 => q • (higherMatrix q A m).map derivative -
      ((m : k[X]) * derivative q) • higherMatrix q A m + higherMatrix q A m * A

def GrothendieckOnLine : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (q : k[X]) (A : Matrix (Fin n) (Fin n) k[X]), q ≠ 0 →
    (∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧
      ∀ p ≥ p₀, p.Prime → ∀ i j m, ∃ r ∈ R, (higherMatrix q A p i j).coeff m = p * r) →
    ∀ (K : Type) [Field K] [Algebra k K] (a : K) (y : Fin n → PowerSeries K),
      let expand (f : k[X]) : PowerSeries K := (taylor a (f.map (algebraMap k K)) : K[X])
      (∀ i, expand q * PowerSeries.derivative (R := K) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic K[X] (y i)

end GrothendieckKatz
