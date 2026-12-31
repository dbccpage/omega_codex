import Gln.GaussianModel.MaassForms.Descent.SystemsAndFrames.Main
import Gln.GaussianModel.MaassForms.Descent.Counting.Main
import Gln.GaussianModel.MaassForms.Descent.Ideals.Main
import Gln.GaussianModel.MaassForms.Descent.Conclusion.Families
import Gln.GaussianModel.MaassForms.Descent.Conclusion.Theorem
import Gln.GaussianModel.MaassForms.Descent.Limit.Main
import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.Main
import Gln.GaussianModel.MaassForms.Descent.TameElements.Main

namespace Maass.Descent

instance : TameElements := ⟨exists_tame⟩

instance : Theorem := theorem_of_pieces

instance : ForFamilies := forFamilies_of_theorem

end Maass.Descent
