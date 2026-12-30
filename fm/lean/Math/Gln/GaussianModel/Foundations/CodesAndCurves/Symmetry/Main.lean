import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.RichCodes
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.ReducedFamily
import Gln.GaussianModel.Foundations.CodesAndCurves.Divisors.Main

namespace GaussianFoundations.Integers.Symmetry

instance [PrimeNumbers] : CodeSymmetries := codeSymmetries
instance : CodesHaveTestExtension := codesHaveTestExtension_holds
instance [PrimeNumbers] : ReducedFamilies := reducedFamilies

end GaussianFoundations.Integers.Symmetry
