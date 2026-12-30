import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ChernClass
import Gln.GaussianModel.MaassForms.RichFields.Stack

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass

variable {k : Lin} [Tensor k] [Complete k]

def Surf.trunc (S : Surf k) (α : S.SystemClass₂) (u : ℝ) (Y : (Fun k).Sub Unit) : ℝ := ⨅ X : {X // S.V.Subsheaf X}, dot α (S.poles X.1) + u * dist X.1 Y

end RankTwoForms
