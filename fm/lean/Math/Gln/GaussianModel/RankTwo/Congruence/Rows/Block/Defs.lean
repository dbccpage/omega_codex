import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Convert

noncomputable section
namespace RankTwoForms.Congruence.Rows
open Lattices
open Points (toLine)

@[simp] theorem mk_mul_toLine_inv (p : RayPrime) (g : G) : ((g * (toLine p)⁻¹ : G) : Lattices.Lat) = neighbour p g := by
  rw [← Points.randomPoints_lemma2 p, inv_mul_cancel_right, neighbour]

def residue (p : RayPrime) (g : G) : ℕ := (p.residue (coord (g * (toLine p)⁻¹) 0 1) * (p.residue (coord (g * (toLine p)⁻¹) 1 1))⁻¹).val

end RankTwoForms.Congruence.Rows
