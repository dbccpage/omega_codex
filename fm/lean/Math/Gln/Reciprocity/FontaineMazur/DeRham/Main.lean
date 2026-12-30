import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Main
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Main
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.Main
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.ReductionToIntegrality
import Gln.Reciprocity.FontaineMazur.WeightZeroFiniteImage

namespace FontaineMazurTheory

open DeRham

theorem DeRham.latticesAreIntegral : LatticesAreIntegral := by
  rintro Ω _ _ _ _ ℓ _ n w M cont ⟨first, unramified⟩ hw weights
  obtain ⟨C, moves⟩ := Moving.eventually_moves.exists
  refine Integral.HasLocalTheorem.areSmallIntegers (U := uPlus) (fun {r ρ} hρ unramified rank padding => ?_) cont unramified
  have padded : Kummer.WeightsIn w ρ := fun i j => by
    rcases padding i j with ⟨a, b, e⟩ | e | e <;> simp only [e]
    exacts [weights a b, Kummer.const_mem_weights _, Kummer.const_mem_weights _]
  exact ⟨C, moves uPlus hρ unramified rank hw padded, (Generation.hasCurves C uPlus hρ unramified rank padded).exists_sizesLE⟩

theorem geometricRepresentationsAreArithmetic : GeometricRepresentationsAreArithmetic :=
  latticesAreIntegral.geometric uPlus

theorem effectiveRepresentationsAreArithmetic : EffectiveRepresentationsAreArithmetic :=
  latticesAreIntegral.effective uPlus

end FontaineMazurTheory
