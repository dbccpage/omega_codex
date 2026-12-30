import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.TraceFieldTower
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriTower.QuadraticSteps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.Statements
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace GoodFieldLocalDegrees
open UnitaryTraceFormula
variable {p : ℕ} [Fact p.Prime]

theorem deg_of {k : Fld} [NumberField k] {m : ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P)
    (hq : p ^ m ≤ GaloisComparison.qq k P) : m ≤ PerfectRingCohomology.deg p k P :=
  (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 (hq.trans (SemistableCompatibility.ResidueCardinalityBound.qqDeg p k P inferInstance hP hp))

theorem good_at (hL : PlaceSplittingProperties) {k E₀ : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) {M m : ℕ} (G : Gd k E₀ M p)
    (hm : m ≤ M) (rq : ∃ (a : ℕ) (x : Qb), ¬ IsSquare a ∧ x ∈ k ∧ x ^ 2 = a) (deg : 2 * m + 8 ≤ Module.finrank ℚ k)
    (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField p 2 k) (hd : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → 2 ≤ PerfectRingCohomology.deg p k P) : NonPolarizableAndCovers.IsGoodField k p ι m := by
  have bl := hL.1 k E₀ m p Fact.out (SphericalAscent.good_mono₂ G hm) rq deg
  obtain ⟨-, ovi, ex, sm, -, pm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict k hB.fd
  refine ⟨⟨E₀, bl⟩, UnitaryTraceFormula.DefiniteSpectralSide.isLargeCMField_mono (Nat.le_succ m) bl.2.1, bl.2.2, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨P, hP⟩ := ex w
    obtain ⟨-, P', hP', hp', ns⟩ := hB.ell P hP.1 ((pm p w P hP).2 hw)
    obtain ⟨w₁, o₁⟩ : ∃ w₁, TameTaylorWilesSystems.Ov w₁ P' := ⟨_, (ovi _ P').2 ⟨hP', rfl⟩⟩
    exact ⟨w₁, (pm p w₁ P' o₁).1 hp', fun e => ns ((sm w w₁ P P' hP o₁).2 (.inl e)),
      fun e => ns ((sm w w₁ P P' hP o₁).2 (.inr e))⟩
  · obtain ⟨P, hP⟩ := ex w
    exact SemistableCompatibility.SphericalLocalComponents.two_of ι ⟨P, hP.1, hP.2.symm⟩ (hd P hP.1 ((pm p w P hP).2 hw))

end GoodFieldLocalDegrees
end NonPolarizableAndCovers
