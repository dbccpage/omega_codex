import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LinearAlgebraSteps
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.KroneckerProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MvPolynomial Module

namespace MainClauses.ArithmeticGeometry.FunctorialOperations
namespace Eigen

variable {n m k : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {g : GL (Fin n) ℂ} {α : Fin n → ℂ}

theorem charpoly_ext {M M' : Matrix (Fin n) (Fin n) ℂ} (h : M.charpoly.roots = M'.charpoly.roots) : M.charpoly = M'.charpoly := by
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic M), h, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic M')]

theorem roots_eq {V W ι : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype ι] (f : V →ₗ[ℂ] V) (e : V ≃ₗ[ℂ] W)
    (b : Basis ι ℂ W) {c : ι → ℂ} (h : ∀ i x, e x = b i → e (f x) = c i • b i) : f.charpoly.roots = Finset.univ.val.map c := by
  classical
  rw [← LinearMap.charpoly_toMatrix f (b.map e.symm), ← System.roots_diagonal]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply]
  show b.repr (e (f (e.symm (b j)))) i = _
  rw [h j _ (e.apply_symm_apply _), map_smul, b.repr_self, Finsupp.smul_single, Finsupp.single_apply, diagonal_apply, smul_eq_mul, mul_one]
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem monomial_count (t : Multiset (Fin n)) : monomial t.toFinsupp (1 : ℂ) = (t.map X).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons, ← ih, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]

variable (d : g.val = diagonal α)
include d

theorem symmetric (h : IsSymmetricPower k r) : (r g).val.charpoly.roots = Finset.univ.val.map fun t : Sym (Fin n) k => (t.val.map α).prod := by
  obtain ⟨e, h⟩ := h
  let b := (basisRestrictSupport ℂ {s : Fin n →₀ ℕ | s.degree = k}).reindex (Sym.equivNatSum (Fin n) k).symm
  have hb (t) : (b t).val = (t.val.map X).prod := by
    rw [Basis.reindex_apply, ← monomial_count]
    exact congrArg AddMonoidAlgebra.ofCoeff (Finsupp.supportedEquivFinsupp_symm_single (R := ℂ) _ _ (1 : ℂ))
  rw [← charpoly_mulVecLin]
  refine roots_eq _ (e.trans (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported _ _ k))) b fun t x hx => Subtype.ext ((h g x).trans ?_)
  have z (j) : ∑ i, g.val i j • (X i : MvPolynomial (Fin n) ℂ) = C (α j) * X j := by simp [d, diagonal_apply, smul_eq_C_mul]
  show _ = (t.val.map α).prod • (b t).val
  rw [show (e x).val = _ from (congrArg Subtype.val hx).trans (hb t), hb, map_multiset_prod, smul_eq_C_mul, map_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, aeval_X, z, Multiset.prod_map_mul]

theorem exterior (h : IsExteriorPower k r) : (r g).val.charpoly.roots = (Finset.univ.powersetCard k).val.map fun t => ∏ i ∈ t, α i := by
  obtain ⟨e, h⟩ := h
  let _ := Fintype.ofFinite (Set.powersetCard (Fin n) k)
  have u : Finset.univ.powersetCard k = Finset.univ.map (Function.Embedding.subtype (· ∈ Set.powersetCard (Fin n) k)) := by
    ext t
    simp [Set.powersetCard.mem_iff]
  rw [← charpoly_mulVecLin, u, Finset.map_val, Multiset.map_map]
  refine roots_eq _ e ((Pi.basisFun ℂ (Fin n)).exteriorPower k) fun t x hx => (h g x).trans ?_
  rw [hx, exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  show _ = (∏ i ∈ t.val, α i) • _
  rw [← Finset.map_orderEmbOfFin_univ t.val t.2, Finset.prod_map, ← AlternatingMap.map_smul_univ]
  refine congrArg _ (funext fun i => ?_)
  have (j : Fin n) : g.val.mulVecLin (Pi.basisFun ℂ (Fin n) j) = α j • Pi.basisFun ℂ (Fin n) j := by
    rw [d, Pi.basisFun_apply, mulVecLin_apply, diagonal_mulVec_single, ← Pi.single_smul', smul_eq_mul]
  exact this _

theorem adjoint (ne : ∀ i, α i ≠ 0) (h : IsAdjoint r) (pos : 0 < n) : 1 ::ₘ (r g).val.charpoly.roots = Finset.univ.val.map fun t : Fin n × Fin n => α t.1 / α t.2 := by
  obtain ⟨e, h⟩ := h
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  let E := (LinearMap.toSpanSingleton ℂ _ (1 : Matrix (Fin n) (Fin n) ℂ)).coprod (Submodule.subtype _ ∘ₗ e.toLinearMap)
  have hE (x) : E x = x.1 • 1 + (e x.2).val := rfl
  have bij : Function.Bijective E := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun M => ?_⟩
    · have t := congrArg (traceLinearMap (Fin n) ℂ ℂ) hx
      rw [hE, map_add, (e x.2).2] at t
      have c : x.1 = 0 := by simpa [pos.ne'] using t
      rw [hE, c, zero_smul, zero_add] at hx
      exact Prod.ext c (e.map_eq_zero_iff.1 (Subtype.ext hx))
    · refine ⟨(traceLinearMap (Fin n) ℂ ℂ M / n, e.symm ⟨M - (traceLinearMap (Fin n) ℂ ℂ M / n) • 1, by simp [n0]⟩), ?_⟩
      rw [hE, e.apply_symm_apply]
      exact add_sub_cancel _ _
  refine .trans ?_ (roots_eq (LinearMap.prodMap 1 (r g).val.mulVecLin) (.ofBijective E bij) (stdBasis ℂ _ _) fun ⟨i, j⟩ x hx => ?_)
  · rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_one, finrank_self, pow_one, charpoly_mulVecLin, ← Polynomial.C_1,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (charpoly_monic _).ne_zero), Polynomial.roots_X_sub_C, Multiset.singleton_add]
  · have : x.1 • 1 + (e ((r g).val *ᵥ x.2)).val = g.val * E x * g⁻¹.val := by
      rw [h, hE, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, Units.mul_inv]
    refine this.trans ?_
    rw [show E x = _ from hx, Units.mul_inv_eq_iff_eq_mul, d, stdBasis_eq_single]
    ext p q
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, single_apply, smul_eq_mul]
    split_ifs with c
    · rw [← c.1, ← c.2, mul_one, mul_one, div_mul_cancel₀ _ (ne j)]
    · simp

end Eigen

theorem eigenvalues (al : St_alg) (ex : Examples) : Eigenvalues := fun n m k r g α h => by
  have ne : ∏ i, α i ≠ 0 := by
    have := GeneralLinearGroup.det_ne_zero g
    rwa [det_eq_prod_roots_charpoly, h] at this
  let g₀ := GeneralLinearGroup.mkOfDetNeZero (diagonal α) (det_diagonal.trans_ne ne)
  have e (a : IsAlgebraic r) : (r g).val.charpoly = (r g₀).val.charpoly := al.charpoly n m r g g₀ a (Eigen.charpoly_ext (h.trans (System.roots_diagonal α).symm))
  refine ⟨fun a => ?_, fun a => ?_, fun a p => ?_⟩
  · rw [e ((ex n k).1.2 m r a).2.1]
    exact Eigen.symmetric rfl a
  · rw [e ((ex n k).2.1.2 m r a).2.1]
    exact Eigen.exterior rfl a
  · rw [e ((ex n k).2.2.2 m r a).2.1]
    exact Eigen.adjoint rfl (fun i => Finset.prod_ne_zero_iff.1 ne i (Finset.mem_univ i)) a p

end MainClauses.ArithmeticGeometry.FunctorialOperations
