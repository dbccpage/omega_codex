import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.FlatQuotients
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.HilbertPolynomial

namespace SteinbergRankThree.Bundles.Curves
open NefGradedModule RegularModule
universe u
variable {M : Weights} {R : Type u} [Ring R] [Length R] {P Q : NefGradedModule M R}

theorem NefGradedModule.Flat.prod (h : P.Flat) (k : Q.Flat) : (P.prod Q).Flat := by
  have l {a b : M.nef} {δ} (p : 0 ≤ δ) (e : b - a = M.wt δ) : ((P.prod Q).quot a b).length = ((P.quot a b).prod (Q.quot a b)).length := by
    have o : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt p
    funext c
    rw [length_quot o, gap_prod, ← length_quot o, ← length_quot o, length, length, ← len_prod, Submodule.prod_top]; rfl
  exact ⟨strict_iff.1 (@Regular.prod _ _ _ _ _ (discrete R) h.strict k.strict), fun p e => (h.injective p e).prodMap (k.injective p e),
    fun p e => l p e ▸ ((h.good p e).prod (k.good p e)).finite 0, fun p e c => by rw [Grows, l p e]; exact ((h.good p e).prod (k.good p e)).grows c⟩

end SteinbergRankThree.Bundles.Curves
