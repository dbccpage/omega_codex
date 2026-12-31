import Gln.GaussianModel.Foundations.Moduli.Germ.Family
import Gln.GaussianModel.Foundations.Moduli.Germ.Strip.Main
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Main
import Gln.GaussianModel.Foundations.Moduli.Regular.Main

namespace GaussianFoundations.Moduli

instance Germ.converges [Transitive] : Converges := @Stages.converges _ _ fun _ => inferInstance

end GaussianFoundations.Moduli
