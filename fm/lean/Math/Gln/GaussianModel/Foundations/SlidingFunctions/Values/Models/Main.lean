import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Models.Norm
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.Main

namespace GaussianFoundations.SlidingFunctions.Cells
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [HasCurves T] [Averaging L]

theorem hasModels : HasModels T := inferInstance

end GaussianFoundations.SlidingFunctions.Cells
