import Gln.GaussianModel.Foundations.Zeros.EulerProduct.ClassicalFactors

noncomputable section
namespace GaussianFoundations.Zeros
open Polynomial Module

theorem LFun.trace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (f : End ℂ V) (j : ℕ) :
    (f ^ j).trace ℂ V = (f.charpoly.roots.map (· ^ j)).sum := by
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f j)), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict j (maps z)).symm).trans ?_
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

open scoped Matrix.Norms.L2Operator in
theorem factorAt_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (u : U ∈ Matrix.unitaryGroup ι ℂ) {a : ℝ → ℂ} {p : ℕ} {s : ℂ}
    (hp : p.Prime) (e : ∀ j : ℕ, 0 < j → a (j * Real.log p) = (U ^ j).trace) (l : 0 < s.re) :
    Statement.factorAt a p s = (1 - (p : ℂ) ^ (-s) • U).det⁻¹ := by
  rw [factorAt_roots (A := U.charpoly.roots) hp
    (fun z m => (spectrum.norm_eq_one_of_unitary u (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m))).le)
    (fun j => (e j j.2).trans (by simpa [← Matrix.toLin'_pow] using LFun.trace_pow U.toLin' j)) l]
  have : (p : ℂ) ^ (-s) ≠ 0 := by simp [hp.ne_zero]
  generalize (p : ℂ) ^ (-s) = x at this
  rw [show 1 - x • U = x • (Matrix.scalar ι x⁻¹ - U) by simp [smul_sub, ← Matrix.smul_one_eq_diagonal, this], Matrix.det_smul, ← Matrix.eval_charpoly,
    (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic U.charpoly_monic, ← U.charpoly_natDegree_eq_dim, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
  simp [mul_sub, this, mul_comm]

end GaussianFoundations.Zeros
