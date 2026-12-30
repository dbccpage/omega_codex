import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SmoothIrreducible
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.WeilHeights
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.TateTelescoping
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.HeightMachine
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ComplexAutomorphisms
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.HeisenbergStoneVonNeumann
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.LatticeAveraging
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Independence
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaNullValues
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaConstants
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.SymmetricTranslates
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.PolarisedIsometry
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.OrthogonalityRelations
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.TorsionHeights
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.FrobeniusFixedBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.AutomorphismAction
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.FrobeniusFixedPoint
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.FrobeniusFixedFrame
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.BasePointHeight
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.TateModuleEquivariance
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.SmallCanonicalLiftMember
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.CanonicalLiftTransport
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.AdditionConjugation
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ReductionInjective
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.IntegralTranslations
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Slices

namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian

theorem series_holds : LSeries := lSeries lHt (hNull lHt lTele lHeis lAvg)

theorem improve_holds : HImprove := improve_of SiegelFamily.frames_holds
  (SiegelFamily.sEquations SiegelFamily.complexMultiplicationInputs_holds₂ SiegelFamily.sHilb SiegelFamily.points_holds (SiegelFamily.sOpen SiegelFamily.complexMultiplicationInputs_holds₂) (SiegelFamily.sLocal SiegelFamily.complexMultiplicationInputs_holds₂)) sConj sSep sLin sSlices
  (lAct lSym) (lFix lSym complexAutomorphismExtension_holds) (lRigid lTrace complexAutomorphismExtension_holds) (lBase lHt lMachine complexAutomorphismExtension_holds) (lEqui lMoved) (lImprove (lSmall lHt lHeis) lMoved)

theorem lift_holds : SmallHeightCanonicalLiftOfTheta := lift_of improve_holds series_holds lLiftMove

theorem witness_lift (W : VersalFamily.Witness 2 3) {g : ℕ} (hg : 0 < g) :
    ∃ C : ℝ, ∀ (p : ℕ) (P : Polynomial ℤ) (j : Polynomial ℝ) (D : DeligneModule g p P j) v e x f T τ (b : ℝ), IsPrimeOver p v →
      (W.family g).p₀ ≤ p → (W.family g).IsLift D v e x f → IsUnit T → SiegelFamily.HasPeriod (SiegelFamily.chg ((W.family g).period (e ∘ x)) T) τ →
      HasProjectiveHeightLe (fun a : HomologyBasisIndex g → Fin 4 => cst τ fun i => (a i : ℕ) / 4) b →
      ∃ x' f', (W.family g).IsLift D v e x' f' ∧ height x' ≤ C * (2 * b + 2 * g + 1) := by
  have B (g) : Basic' (W.family g) := VersalFamily.basic_holds 2 3 W g (by norm_num) (SiegelFamily.witness_smooth W (by norm_num) g)
  have R : AbelianMotives.ClassicalResults₂.Rigid W.family := AbelianMotives.ClassicalResults₂.lRigid 2 W.family (fun g _ => B g) (VersalFamily.pairing_holds 2 3 W) (VersalFamily.rigid_holds 2 3 W)
  exact lift_holds W g (B g) fun y y' c w e e' h h' => R e e' hg hg h h'

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
