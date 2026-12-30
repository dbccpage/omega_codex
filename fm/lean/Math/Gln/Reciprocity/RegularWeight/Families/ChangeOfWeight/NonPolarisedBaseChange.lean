import Gln.Reciprocity.RegularWeight.Families.Patching.DominantDoubleCosets
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.BoundedMatrixGroups

namespace ChangeOfWeight

theorem nonPolarized_baseChange_of_galoisReps (gal : RegularReciprocity.W0.GaloisRepOfForms False) : ChangeOfWeight.T.BcY :=
  NonPolarizedBaseChange.bcY_of DeRhamReciprocity.wIn DeRhamReciprocity.F.galoisNotionsComparison_holds DeRhamReciprocity.F.automorphicNotionsComparison_holds gal

end ChangeOfWeight
