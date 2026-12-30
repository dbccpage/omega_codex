import Gln.GaussianModel.RankTwo.GenericSurface.Bases.FlatBoxes
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.GroundFieldChange
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Products.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.RandomUnit
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity

namespace RankTwoForms
open GaussianFoundations Maass

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω']

theorem GenericSurface.hasBases [Complete Ω] (S : GenericSurface Ω) : S.HasBases := Bases.Spanning.hasBases (V := S.variety) S.spanning

theorem Change.hasBases [Complete Ω'] {S : GenericSurface Ω} {V : Variety Ω' (Fin 2)} (e : Change S.variety V) : V.HasBases fun s => e.sys (S.prod s) :=
  e.spanning_prod ▸ e.spanning.hasBases

theorem GenericSurface.hasProducts (S : GenericSurface Ω) : S.HasProducts :=
  ⟨2 * S.entropy.choose + 10, fun _ _ _ _ _ e _ o _ p => by simpa only [Change.spanning_prod] using Bases.exists_product (fun n => (e n).spanning) o p⟩

end RankTwoForms
