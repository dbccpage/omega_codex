import Gln.PadicHodgeTheory.DeRham.Global.Reduction
import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Main

namespace GlobalDeRham

theorem arithmeticRepresentationsAreDeRham : ArithmeticRepresentationsAreDeRham :=
  arithmeticRepresentationsAreDeRham_of_loc fun ℓ _ => DeRhamLocal.loc ℓ

end GlobalDeRham
