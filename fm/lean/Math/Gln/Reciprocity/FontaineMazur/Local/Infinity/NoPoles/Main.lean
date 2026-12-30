import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.KernelBound
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Main

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

theorem not_hasPole [IsAlgClosed Ω] (twist : Poles.IsTwist V bad) (carries : T.CarriesInfinity)
    (ideals : ∀ 𝒱, Poles.IsBoundedBelowRealPlaces T 𝒱 → ∃ 𝔞 : Poles.Ideals G T.primes, 𝔞.Collapse (T.depth 𝒱))
    (F : ∀ σ, Effective V bad σ) (spans : ∃ᵐ v, T.IsRealPlace v ∧ ∀ σ, (F σ).Spans ((F σ).same.equiv v)) :
    ¬Poles.HasPole V bad := fun pole =>
  have ⟨𝒱, A, band, empty⟩ := exists_isEmpty_largeKernel twist carries F spans
  have ⟨_, collapse⟩ := ideals 𝒱 band
  (twist.nonempty_largeKernel pole band collapse A).elim empty.false

end FontaineMazurTheory.Local.Infinity.NoPoles
