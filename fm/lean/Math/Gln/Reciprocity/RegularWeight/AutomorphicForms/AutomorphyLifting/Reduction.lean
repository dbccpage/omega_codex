import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.SecondLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.TotallyRealSubfield
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.QuadraticStep
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.SphericalMatching
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison

namespace NormFunctor
open C
theorem liftPhiY_of (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hA : SemistableCompatibility.T.CrystallineWeightChangeAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (hB : ChangeOfWeight.T.BcY) (a1 : FramedDeformation.CrystallineBox.AlgBox)
    (a2 : FramedDeformation.T.BoxLaw) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b5 : DeRhamReciprocity.PotentiallyCrystallineLaws) (sl : SemistableSeedAboveL) (su : SeedPureOffS) : LiftPhiY :=
  phi_lifting_of_inputs hP hA l3 hB preFld2M fldUpM grExM autWtN_holds gramU_holds crystallineBoxClosure_holds sl su a1 a2 b2 b3 b5
theorem liftingChangeOfWeightPure_of_seeds (hP : ChangeOfWeight.T.LiftingWithWeightChange) (hD : ChangeOfWeight.T.DegreeShiftingLocalGlobalWeight) (hA : SemistableCompatibility.T.CrystallineWeightChangeAtP) (l3 : RegularReciprocity.St.GaloisRepExistsConjUnramified) (hB : ChangeOfWeight.T.BcY)
    (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b5 : DeRhamReciprocity.PotentiallyCrystallineLaws) (sl : SemistableSeedAboveL) (su : SeedPureOffS) :
    DeRhamReciprocity.LiftingChangeOfWeightPure :=
  lifting_of_phi_lifting (liftPhiY_of hP hA l3 hB a1 a2 b2 b3 b5 sl su) hD levExM endN_holds₂
end NormFunctor
