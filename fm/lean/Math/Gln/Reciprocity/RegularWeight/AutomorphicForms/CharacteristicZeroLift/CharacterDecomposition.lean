import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Vandermonde
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]

theorem characterDecompositionWeightZero_holds : LiftingSubstatements.CharacterDecompositionWeightZero := by
  intro hPart hloc E _ _ p _ S J ι k r₀ w₀ lam X lam' ρ hJ hw₀ hF hc hlam hρ
  have hwS : w₀ ∈ S := hJ.ov hw₀
  have hcP : cP w₀ ≠ w₀ := (hJ.split w₀ hwS).1
  obtain ⟨r₁, hr₁⟩ := hF.deep
  refine ⟨Fin (p ^ k - 1), inferInstance, fun _ => WeightZeroAndLevelComponent.wt0 E,
    fun i => WeightZeroAndLevelComponent.lev J w₀ lam (CyclotomicBaseChangeEquivariance.psi p k i), fun i => CyclotomicBaseChangeEquivariance.uu p ι k (∀ c : AutomorphicRepresentationsGL.CP E, Fin 1) i,
    ⟨fun i => rfl, fun i => ⟨LocalTypeLevel.isUnitaryLevel_characterLevel hJ hwS lam _ r₁ hr₁, w₀, hwS,
      LocalTypeLevel.typeAt_lev hloc hcP hc lam _ (CyclotomicBaseChangeEquivariance.psi_ne p k i) hF.cusp⟩, ?_, ?_, ?_⟩, fun i => rfl⟩
  · intro i x hx
    show CyclotomicBaseChangeEquivariance.psi p k i (lam (WeightZeroAndLevelComponent.prj J w₀ x)) = 1
    have : WeightZeroAndLevelComponent.prj J w₀ x = 1 := Subtype.ext (hx w₀ hwS)
    rw [this, map_one, map_one]
  · intro i γ x hx v
    have hm : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1) ∈ J w₀ := hx w₀ hwS ▸ (WeightZeroAndLevelComponent.prj J w₀ x).2
    have hl : lam (WeightZeroAndLevelComponent.prj J w₀ x) = lam' γ := by
      rw [hlam γ hm]; exact congrArg lam (Subtype.ext (hx w₀ hwS))
    show CyclotomicBaseChangeEquivariance.uu p ι k _ i (ρ γ v) = ((CyclotomicBaseChangeEquivariance.psi p k i (lam (WeightZeroAndLevelComponent.prj J w₀ x)))⁻¹ : ℂˣ) •
      ((WeightZeroAndLevelComponent.wt0 E).ρ γ.1 *ᵥ CyclotomicBaseChangeEquivariance.uu p ι k _ i v)
    rw [WeightZeroAndLevelComponent.trivialWeight_mulVec, hρ γ v, hl]
    exact CyclotomicBaseChangeEquivariance.uu_root_pow_mul p ι k _ i _ v
  · intro m b
    exact CyclotomicBaseChangeEquivariance.uu_linearIndependent_span_top p ι k _ b

end AutomorphicCohomology
