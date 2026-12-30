import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Eigenform
import Gln.GaussianModel.Ramanujan.Labels.Defs
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Algebraic.Defs

namespace RamanujanBound
open MeasureTheory IsLocalRing
open scoped MatrixGroups

def GenericTempered (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [Field K] [Algebra O K] [IsFractionRing O K] (n : ℕ) : Prop :=
  ∃ Γ : Subgroup SL(n, K), Γ.FG ∧ (∀ γ ∈ Γ, ∀ i j, IsAlgebraic ℤ (γ i j)) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] [MulAction Γ Ω] [IsAdelic Γ Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ Ω μ]
      (α : Fin n → ℂ) (f : Lat O K n → Ω → ℂ), IsEigenform Γ α f → (∃ A, ¬f A =ᵐ[μ] 0) →
        IsGeneric (residues O) α → ‖∏ i, α i‖ = 1 → ∀ i, ‖α i‖ = 1

class LocalLaw : Prop where
  out (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [Field K] [Algebra O K] [IsFractionRing O K] {n : ℕ} :
    3 ≤ n → residues O ≠ p → GenericTempered O K n

end RamanujanBound
