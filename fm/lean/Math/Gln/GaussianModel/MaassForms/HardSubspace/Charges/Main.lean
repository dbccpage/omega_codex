import Gln.GaussianModel.MaassForms.HardSubspace.Charges.ExactLimit
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.Main

namespace Maass.HardSubspace₂.Charges

instance separatingWorlds [HasScales] : HasSeparatingModel := hasSeparatingModel_of_cubes exists_cubes

end Maass.HardSubspace₂.Charges
