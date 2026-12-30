import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TypeVectorsSpherical
variable [Rank]
theorem ldIso : LiftingSubstatements.IsotypicEqSphericalOffS := by
  intro E _ _ S J L w e σ y hL hK hJ hc hw hcw he hy z hz
  have hc' : cP w ∉ S := fun m => hw ((hc w).1 m)
  have m1 : e z ∈ L.K := hK ▸ SplitPairComponents.mem_loc hJ he hw hc' hz
  rw [hy z m1]
  obtain ⟨J', _, hJ', hχ⟩ := hL.ker
  rw [hχ ⟨e z, m1⟩ (SplitPairComponents.mem_loc hJ' he hw hc' hz)]
  simp
end TypeVectorsSpherical
end AutomorphicCohomology
