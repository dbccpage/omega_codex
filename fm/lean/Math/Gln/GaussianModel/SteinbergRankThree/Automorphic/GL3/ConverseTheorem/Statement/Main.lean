import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.AdelicHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.ConverseTheorem

namespace AutomorphicGLn.Statement

def Forms.SatisfiesClassicalTheorems {k : Type} [Field k] [NumberField k] (F : Forms k) : Prop :=
  Nonempty F.ImaginaryQuadraticCuspFormHypotheses ∧ ∃ V, Adelic.AdelicCuspFormHypotheses F V

def AllSatisfyClassicalTheorems (Q : RationalCuspForms) (F : AllForms) : Prop :=
  Q.RationalCuspFormHypotheses ∧ ∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k], (F k).SatisfiesClassicalTheorems ∧ Q.BaseChange (F k)

def ConverseTheorems : Prop :=
  (∀ (k : Type) [Field k] [NumberField k] [IsImaginaryQuadratic k] (F : Forms k),
    F.SatisfiesClassicalTheorems → F.AverageTheorem ∧ F.ConverseTheorem) ∧
  ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → Q.ConverseTheorem F

end AutomorphicGLn.Statement
