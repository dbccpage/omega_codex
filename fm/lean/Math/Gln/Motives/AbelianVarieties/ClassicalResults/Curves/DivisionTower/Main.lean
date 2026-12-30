import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FiniteLevelZero
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Integrality
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TaylorInjective
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.InvariantsOrbit
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaNoCommonZero
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ComplexPoints
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaCharacteristics
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FreeTranslations
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.GaloisCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ArtinRankBound
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.DerivationExtension
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.BirkhoffGrothendieck
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FieldOfDefinition
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.EisensteinTheorem
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.LeadingCoefficients
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.FiniteModel
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TranslationsPreserveModel
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.SpecialFibreIntegral
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.ThetaQuotients
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.TaylorConvergence
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.NullstellensatzPatch
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.BoundedCoefficients
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.NullstellensatzBase
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Converse
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.CurvesInFamilies
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.WeilPairingGalois
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Rigidity
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Monodromy

namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian

theorem leaves (ℓ : ℕ) [Fact ℓ.Prime] (g : ℕ) : Leaves ℓ g where
  finiteZero _ := by apply lFiniteZero
  integral _ := by apply lIntegral
  injective _ := by apply lInjective
  orbit _ := by apply lOrbit
  noZero _ := by apply lNoZero
  existsPoint _ := by apply lExistsPoint
  translate := by apply lTranslate
  free _ := by apply lFree
  finiteAt _ := by apply lFiniteAt
  rank _ := by apply lRank
  derivation _ := by apply lDerivation
  split _ := by apply lSplit
  field := by apply lField
  eisenstein := by apply lEisenstein
  poles _ := by apply lPoles
  finiteModel _ := by apply lFiniteModel
  deckMem _ := by apply lDeckMem
  connected _ := by apply lConnected
  existsTheta _ := by apply lExistsTheta
  sums _ := by apply lSums
  unit := by apply lUnit
  span := by apply lSpan
  cover := by apply lCover

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {X : Family ℓ g}

theorem hasCurves (B : X.Basic) (h : HasCurves' X) : X.HasCurves := hasCurvesOfShortList_holds ℓ g (leaves ℓ g) X B h

theorem hasCurves_iff (B : X.Basic) : HasCurves' X ↔ X.HasCurves := ⟨hasCurves B, lConverse ℓ g X⟩

theorem moduli (h : ∃ M : Moduli' ℓ, ∀ g, 0 < g → HasCurves' (M.family g)) :
    ∃ M : Moduli ℓ, M.Pairing ∧ M.HasCurves :=
  moduli_of_all_leaves (leaves ℓ) (lGalPairing ℓ) (lRigid ℓ) (lMonodromy ℓ) h

end AbelianMotives.ClassicalResults₂.Curves
