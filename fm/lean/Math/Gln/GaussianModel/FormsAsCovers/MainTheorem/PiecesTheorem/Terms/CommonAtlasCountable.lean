import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.BandOfSlope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.ConvexLimitDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.DoubleTestSpecialFibre
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementOneLevel

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)

abbrev _root_.FormsAsCovers.Summit.Main.Scene.halved {G : Main.Given} (X : Main.Scene G) (𝓣 : X.surface.F.Two) : Filter X.base.counted.Atlas :=
  X.base.counted.models ⊓ 𝓟 {A | AbsorbsPowersOfHalf (W := X.base.counted) (X.holds.restrict le_rfl 𝓣) A}

theorem _root_.FormsAsCovers.Summit.Main.Scene.le_halved {G : Main.Given} (X : Main.Scene G) (𝓣 : X.surface.F.Two) : X.base.counted.aligned ≤ X.halved 𝓣 :=
  le_inf Counted.aligned_le (le_principal_iff.2 (eventually_absorbsPowersOfHalf (W := X.base.counted) (X.holds.restrict le_rfl 𝓣)))

end FormsAsCovers.Summit.Fibres.Finer
