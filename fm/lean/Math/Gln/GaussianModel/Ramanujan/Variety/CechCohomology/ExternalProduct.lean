import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Kunneth
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.ExternalProduct

namespace RamanujanBound.Variety
variable {k : Type} [Field k] {X Y : Variety k}

noncomputable def Mod.isBox (M : X.Mod) (N : Y.Mod) : IsBox M N (M.box N) :=
  ⟨M.boxEquiv N, M.toBox_smul_left N, M.toBox_smul_right N, M.toBox_mem N⟩

end RamanujanBound.Variety
