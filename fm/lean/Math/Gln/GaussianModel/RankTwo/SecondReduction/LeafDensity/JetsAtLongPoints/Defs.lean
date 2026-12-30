import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.LatticesOnCover
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Defs

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations Maass Lattices Planes Points
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I]

def longJets (P : F.Chart) (A : F.Pt → F.K.Sub Unit) (e : Qbar) (m : ℕ) (g : G) : F.K.Res.Sub (Fin m) :=
  (P.low.res.affine (Fin m) (e * intEmb (coord g).stretch) 0).preimage (P.jets A m g)

end RankTwoForms.Integers.Dense
