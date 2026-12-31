import Gln.GaussianModel.Foundations.Sites.Main
import Gln.GaussianModel.Foundations.Galois.ConstantFieldAxioms

namespace Maass
open GaussianFoundations GaussianFoundations.Galois

class IsRich (k : Lin) [Sited k] : Prop where
  out : (⊤ : SubField k).Rich

end Maass
