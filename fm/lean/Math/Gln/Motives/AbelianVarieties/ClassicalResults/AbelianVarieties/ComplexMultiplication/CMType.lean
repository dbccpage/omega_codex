import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.DoubleCentraliser

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)

theorem aType : CMTypeOfTangentCharpoly := by
  intro g P j L L' τ hP hL hL' hc hτ hj
  have hs : Module.End.IsSemisimple L' := Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hP.squarefree_map ℂ)
    ((aeval_map_algebraMap ℂ L' P).trans hL')
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ μ : ℂ, Module.End.eigenspace L' μ := by rw [hs.iSup_eigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun x => aeval L' (j.map (algebraMap ℝ ℂ)) x = (Complex.I • 1 : Module.End ℂ _) x) hx
    (fun μ x hx => ?_) (by simp only [map_zero]) fun x y hx hy => by simp only [map_add, hx, hy]
  rcases eq_or_ne x 0 with rfl | h0
  · simp only [map_zero]
  have hv : Module.End.HasEigenvector L' μ x := ⟨hx, h0⟩
  have h₁ := (Module.End.hasEigenvalue_iff_isRoot_charpoly L' μ).1 (Module.End.hasEigenvalue_of_hasEigenvector hv)
  rw [← mem_roots L'.charpoly_monic.ne_zero, hc, (IsAlgClosed.splits L.charpoly).roots_map, Multiset.mem_map] at h₁
  obtain ⟨z, hz, rfl⟩ := h₁
  obtain ⟨v, hv'⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly L z).2 (isRoot_of_mem_roots hz)).exists_hasEigenvector
  have e₁ : aeval z P = 0 := by
    have e := Module.End.aeval_apply_of_hasEigenvector (p := P.map (algebraMap ℤ ℂ)) hv'
    rw [aeval_map_algebraMap, hL, eval_map_algebraMap] at e
    exact (smul_eq_zero.1 e.symm).resolve_right hv'.2
  have e₂ : aeval z j = Complex.I := by
    have e := Module.End.aeval_apply_of_hasEigenvector (p := j.map (algebraMap ℝ ℂ)) hv'
    rw [hj, eval_map_algebraMap] at e
    exact smul_left_injective ℂ hv'.2 e.symm
  rw [Module.End.aeval_apply_of_hasEigenvector hv, eval_map_algebraMap, hτ z e₁ e₂]
  rfl

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
