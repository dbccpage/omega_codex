import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CharacterLifting
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
set_option linter.unusedVariables false
namespace RegularReciprocity
theorem HeckeCharacterAttachment.deep : HeckeCharacterAttachment.Deep where
  setup := @PolarisedDeformation.quotientKrullDim.setup
  ht := @PolarisedDeformation.quotientKrullDim.ht_eq
  att := @PolarisedDeformation.quotientKrullDim.attached_of_heckeCharacter
  inf := @TotallyRealModularity.PrescribedInfinityComponent.inf_abs
  sat := fun h => AutomorphicTensorProduct.sat_twAbs SolubleTowers.M.I h
  alg := @TotallyRealModularity.Ch.algebraicCharacter_apply_iE
  abI := @TotallyRealModularity.Ch.abI_iE_eq_norm_sq
  wt := @LocalCoefficients.alg_of_wt
  abs := @PolarisedDeformation.quotientKrullDim.abs_unr
  r1 := @LocalCoefficients.Lift.eq_r1
  I := SolubleTowers.M.I
  lat := DworkFamily.T.lat
  ctx := PadicHodgeComparison.ctx
theorem w0_char (B : Basic) : W0.LChar := HeckeCharacterAttachment.char_of HeckeCharacterAttachment.deep
end RegularReciprocity
