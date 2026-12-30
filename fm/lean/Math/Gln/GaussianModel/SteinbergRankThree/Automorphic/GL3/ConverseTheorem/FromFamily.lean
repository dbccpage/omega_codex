import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.LargeSieve.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.Main

namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement

theorem overQuadratic {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)
    (families : HasFamilies F) : F.AverageTheorem ∧ F.ConverseTheorem :=
  have dual := hasDualSums P (repels P)
  have average := averageTheorem P (hasMeanSquares P) dual families
  ⟨average, converseTheorem P average (hasSieves P (hasMeanSquares P) dual families)⟩

theorem overRationals {Q : RationalCuspForms} {F : AllForms} (P : Q.RationalCuspFormHypotheses)
    (PF : ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], (F k).ImaginaryQuadraticCuspFormHypotheses)
    (B : ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], Q.BaseChange (F k))
    (families : ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], HasFamilies (F k)) : Q.ConverseTheorem F :=
  rationalTheorem P B fun k _ _ _ => (overQuadratic (PF k) (families k)).2

end AutomorphicGLn.Converse
