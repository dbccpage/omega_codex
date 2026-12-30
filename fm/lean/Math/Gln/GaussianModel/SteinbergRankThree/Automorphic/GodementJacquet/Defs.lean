import Gln.GaussianModel.SteinbergRankThree.Statement
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Datum
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs

namespace SteinbergRankThree.Analysis

open Filter

variable [Datum]

class HasStandard : Prop where
  central (f : Statement.Eigenform E D) : ∃ ψ : Hecke E, ∀ᶠ v in cofinite, ∏ i, f.α v i = ψ.χ v.asIdeal
  series {f : Statement.Eigenform E D} {S} : f.Steinberg lam → f.S ⊆ S →
    ∃ A : Series S, (∀ v ∉ S, A.α v = f.α v) ∧ ∀ ψ : Hecke E, ψ.Primitive → Differentiable ℂ (A.L ψ)

end SteinbergRankThree.Analysis
