import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.OsgoodLemma
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.PoincareEquation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.GlobalTrivialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FactorGrowth
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.QuadraticGrowth
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Semicharacter
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AffineFactor
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.NormalForm
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.PrincipalPolarisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.SymplecticBasis
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FourierCoefficients
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.ThetaDimensionBound
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FibreLine
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Pullback
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.TensorProducts
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.MumfordFormula
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Uniformisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.DoublingTrivialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingRiemannForm
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Sections
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.RiemannRoch
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Functoriality
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.LineBundleKernel

namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂

theorem stPull : StPull := pull line
theorem stTensor : StTensor := tensor line
theorem stSections : StSections := sections line unif
theorem stCount : StCount := count symplectic fourier
theorem stFunctor : StFunctor := functor line stPull stTensor unif liouville positive semi

theorem appellHumbert : AppellHumbert :=
  appellHumbert_of line (trivial_ line stPull stTensor unif cube (global osgood local_)) (affine log growth (quad osgood)) normal

theorem weil_riemann : WeilRiemann := weilRiemann line stPull unif liouville

theorem stKernel : StKernel := kernel unif stFunctor weil_riemann
theorem stKernelIs : StKernelIs := kernelIs line stPull unif stFunctor stKernel liouville

theorem polarised : Polarised := polarised_of appellHumbert unif stFunctor stKernel stSections positive principal

theorem thetaAlgebraic : ThetaAlgebraic :=
  thetaAlgebraic_of unif stFunctor stSections (riemannRoch unif) stKernelIs stCount

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
