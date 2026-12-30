import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Motives
open Sheaf Places MeasureTheory Filter
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L]

def loads (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) : Measure (PrimePlace L) :=
  ∑ p ∈ w.support, (w p).toNNReal • (placesOver D p).map (Prod.mk p)

def markOrder (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (ω : PrimePlace L) : ℝ := s * w ω.1 * D.ord ω.1 ω.2

def rampSheaf (V : L.Div) (T : Finset ℝ) (c : ℝ) (y : L.SubspaceFlag) : L.Sheaf Unit := T.sup fun τ => sheaf (y τ) ⊓ ideal ((c - τ) • V)

def rampLength (D : PrimeDivisors L Nat.Primes) (p : Nat.Primes) (v : L.Place) (Δ : ℝ) (X : L.Sub Unit) : L.SubspaceFlag → ℝ :=
  extendFrom {y | y.Simple} fun y => limUnder atTop fun T : Finset ℝ =>
    let c := ∑ τ ∈ T, |τ|
    c * Δ * rk X - locLen (sheaf X ⊓ rampSheaf (Δ • D.div p) T c y) v / D.ord p v

def markedDeg (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) (X : L.Sub Unit) : ℝ :=
  ∑ p ∈ w.support, (∫ v, rampLength D p v (s * w p) X (m (p, v)) ∂placesOver D p) - ht X

@[irreducible] def average (D : PrimeDivisors L Nat.Primes) (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : L.SubspaceFlag :=
  Classical.epsilon fun Y => ∀ t, Bdl (Y t) ∧ ∀ X, Bdl X → markedDeg D w s m X - s * t * rk X ≤ markedDeg D w s m (Y t) - s * t * rk (Y t)

end GaussianFoundations.Motives
