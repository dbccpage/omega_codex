import Gln.GaussianModel.RankTwo.LocalFactorComparison
import Gln.Reciprocity.LocalLanglands.Conjugates.Main
import Gln.Reciprocity.LocalLanglands.Conjugates.LocallyConstantIntegrals
import Gln.Reciprocity.LocalLanglands.Conjugates.Epsilon
import Gln.Reciprocity.LocalLanglands.Conjugates.RankinSelbergPairs
import Gln.Reciprocity.LocalLanglands.Conjugates.Henniart
import Gln.Reciprocity.LocalLanglands.Conjugates.ParabolicInduction
import Gln.Reciprocity.LocalLanglands.Conjugates.BernsteinZelevinsky
import Gln.Reciprocity.LocalLanglands.Conjugates.Parameters
import Gln.Reciprocity.LocalLanglands.Conjugates.FixedLine
import Gln.Reciprocity.LocalLanglands.Conjugates.NewVector
import Gln.Reciprocity.LocalLanglands.Conjugates.FinitePart
import Gln.Reciprocity.LocalLanglands.Conjugates.ChosenObjects
import Gln.Reciprocity.LocalLanglands.Conjugates.InfinitePlaces
import Gln.Reciprocity.LocalLanglands.Conjugates.Purity

set_option autoImplicit false

namespace Collection.Top

open LocalLanglandsTheory.ConjugatesUnderAutComplex in
theorem conjugates : LocalLanglandsTheory.ConjugatesUnderAutComplex.Result :=
  have every := all (henniart psi_exists (epsilon integral) (pairs integral)) induction
  have loc := local_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal parameters every line newVector
  ⟨reciprocity.1.1, loc, global_of LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal reciprocity.2.2.2.1 parameters every loc (finitePart line newVector) choices infinity LocalLanglandsTheory.ConjugatesUnderAutComplex.pure⟩

end Collection.Top
