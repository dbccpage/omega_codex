import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Graphs.Defs

namespace GaussianFoundations.Integers

class SameBoxes : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L']
    (R : Realisation N L') [RegularDivisors L'] [MovingDivisors R.curve] [PurePlaces R.curve] [Graphs R.curve] [GraphBoxes R.curve]
    [MovingDivisors R.base] [PurePlaces R.base] [Graphs R.base] [GraphBoxes R.base] {m a b : ℝ} :
    0 ≤ m → 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ R.curve m a b = GraphBoxes.ℓ R.base m a b

end GaussianFoundations.Integers
