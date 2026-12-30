import Gln.GaussianModel.Foundations.CostComplexityMeasures.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.Defs

namespace Maass.HardSubspace₂
open GaussianFoundations Equiv
open scoped symmDiff
variable {L : Lin} [Ranked L]

structure Request where
  (level J : ℕ)
  k : Fin J → ℕ
  g (j) : Mat (Bits (k j) × Bits (2 ^ level)) (Bits (k j) × Bits (2 ^ level))

def Request.IsSeparatingSubspace (r : Request) (c : ℝ) (X : L.Sub (Bits (2 ^ r.level))) : Prop :=
  c ≤ moved X (.pull Prod.swap) ∧ ∀ j, c * moved X (r.g j) ≤ (r.J + √(r.k j)) / √(2 ^ r.level)

structure NearCube (P : Class L) (n : ℕ) (C ε : ℝ) where
  κ : Type
  [finite : Finite κ]
  [nonempty : Nonempty κ]
  act : Perm (Bits n) →* Perm κ
  y : Finset (Fin n) → GaussianFoundations.Flag (L.Sub κ)
  mem (I t) : P (y I t)
  bounded (I) : ∃ B, y I (-B) = ⊤ ∧ y I B = ⊥
  side (I J) : |(y I).d2 (y J) ^ 2 / Nat.card κ - (I ∆ J).card| ≤ ε
  tail (I J) : (I ∆ J).card = 1 → ∀ a ≥ (1 : ℝ), ∫ p, max (p.1 - p.2 - a) 0 ∂(y I).joint (y J) ≤ C / a ^ 4 * Nat.card κ
  gate (g I J) : GaussianFoundations.Cost.loc g g * GaussianFoundations.Cost.swap I = GaussianFoundations.Cost.swap J * GaussianFoundations.Cost.loc g g → ∀ t, ∀ x ∈ y I t, x ∘ (act g).symm ∈ y J (t - ε)

class HasScales : Prop where
  out : ∃ c > (0 : ℝ), ∃ (C : ℝ) (j₀ : ℕ), ∀ (K : Type) [Field K] [NumberField K] (R : Finset Request) (n : ℕ), ∀ ε > (0 : ℝ),
    ExistsAdmissibleModel K fun L _ => Nonempty (NearCube (Neutral : Class L) n C ε) ∧ ∀ r ∈ R, j₀ ≤ r.level → ∃ X : L.Sub _, Neutral X ∧ r.IsSeparatingSubspace c X

end Maass.HardSubspace₂
