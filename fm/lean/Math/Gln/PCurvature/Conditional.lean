import Gln.PCurvature.EquivalentForms.Converse
import Gln.PCurvature.EquivalentForms.Variants
import Gln.PCurvature.Frobenius.Main
import Gln.PCurvature.Hull.Main
import Gln.PCurvature.Monodromy.Main
import Gln.PCurvature.ReductionToIrreducible.Main

namespace PCurvatureTheory

theorem algebraicMonodromy {ι : Type} [Fintype ι] [DecidableEq ι] {S : Sys ℂ ι} (flat : S.Flat) (irred : S.Irred) : S.AlgebraicMonodromy :=
  Monodromy.algebraic Hull.theoremK flat irred (flat.tame (IsAlgClosed.splits _))

theorem Units.grothendieck (U : Units) : Grothendieck :=
  IrreducibleCase.grothendieck fun _ _ hr flat irred tame =>
    have := Fin.pos_iff_nonempty.1 hr
    (algebraicMonodromy flat irred).algebraic Hull.theoremK U flat irred tame

end PCurvatureTheory
