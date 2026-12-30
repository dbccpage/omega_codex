import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter Topology
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R]

def NefGradedModule.Sub.IsFormula {P : NefGradedModule M R} (A : P.Sub) : Prop :=
  ∃ (Q N : NefGradedModule M R) (u : P ⟶ N) (v : Q ⟶ N), Q.Good ∧ N.Good ∧ ∀ a, A.obj a = (LinearMap.range (v.app a)).comap (u.app a)

def NefGradedModule.Sub.hilbert {P : NefGradedModule M R} (A : P.Sub) (a : M.nef) : ℝ := (len (A.obj a)).toReal

def NefGradedModule.hilbert (P : NefGradedModule M R) (a : M.nef) : ℝ := (P.length a).toReal

open Classical in
def central (f : M.nef → ℝ) (o : M.Λ) (μ : Fin 3 → M.Λ) : ℝ :=
  (∑ I : Finset (Fin 3), (-1) ^ (3 - I.card) * if h : o - ∑ i, μ i + 2 • ∑ i ∈ I, μ i ∈ M.nef then f ⟨_, h⟩ else 0) / 8

end SteinbergRankThree.Bundles.Curves
