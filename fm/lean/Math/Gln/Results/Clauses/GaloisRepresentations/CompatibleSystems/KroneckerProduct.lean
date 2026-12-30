import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsStatement
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential

set_option autoImplicit false

open Matrix Kronecker Polynomial TensorProduct

namespace MainClauses.ArithmeticGeometry.System

section Roots

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem roots_diagonal (d : m → ℂ) : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
  have := roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
  rw [Multiset.map_map] at this
  rw [charpoly_diagonal]
  exact this

theorem charpoly_kronecker_comm (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (A ⊗ₖ B).charpoly = (B ⊗ₖ A).charpoly := by
  rw [← charpoly_reindex (Equiv.prodComm n m) (B ⊗ₖ A)]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩
  exact mul_comm _ _

theorem exists_diagonal {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ∃ a : Fin r → ℂ, A.charpoly = (diagonal a).charpoly := by
  have key (s : Multiset ℂ) (r : ℕ) : s.card = r → ∃ a : Fin r → ℂ, s = Finset.univ.val.map a :=
    Quotient.inductionOn s fun l h => by
      obtain rfl : l.length = r := h
      exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  obtain ⟨a, h⟩ := key A.charpoly.roots r (by rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin])
  refine ⟨a, ((IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic A)).trans ?_⟩
  rw [h, Multiset.map_map, charpoly_diagonal]
  rfl

theorem roots_kronecker {r r' : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r') (Fin r') ℂ) :
    (A ⊗ₖ B).charpoly.roots = AutomorphicTensorProduct.tens A.charpoly.roots B.charpoly.roots := by
  obtain ⟨a, ha⟩ := exists_diagonal A
  obtain ⟨b, hb⟩ := exists_diagonal B
  rw [DeRhamReciprocity.WeightFamilyOverP.KroneckerCharpolyDeterminant.charpoly_kronecker_congr A hb, charpoly_kronecker_comm, DeRhamReciprocity.WeightFamilyOverP.KroneckerCharpolyDeterminant.charpoly_kronecker_congr _ ha, charpoly_kronecker_comm,
    diagonal_kronecker_diagonal, ha, hb, roots_diagonal, roots_diagonal, roots_diagonal]
  change ((Finset.univ.val : Multiset (Fin r)).bind fun i => (Finset.univ.val : Multiset (Fin r')).map (Prod.mk i)).map _ = _
  simp only [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]

end Roots

variable {K E B : Type} [Field K] [Field E] [Algebra K E] [CommRing B] [Algebra K B] {r r' : ℕ}

def pureTensor (v : Fin r → E) (w : Fin r' → E) : Fin (r * r') → E := fun i => v (finProdFinEquiv.symm i).1 * w (finProdFinEquiv.symm i).2

theorem mulVec_pureTensor (M : Matrix (Fin r) (Fin r) E) (N : Matrix (Fin r') (Fin r') E) (v : Fin r → E) (w : Fin r' → E) :
    reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N) *ᵥ pureTensor v w = pureTensor (M *ᵥ v) (N *ᵥ w) := by
  funext i
  simp only [pureTensor, mulVec, dotProduct, reindex_apply, submatrix_apply]
  rw [finProdFinEquiv.symm.sum_comp fun p => (M ⊗ₖ N) (finProdFinEquiv.symm i) p * (v p.1 * w p.2), Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _

theorem eq_sum_pureTensor (x : Fin (r * r') → E) :
    x = ∑ a : Fin r, pureTensor (Pi.single a 1) fun b => x (finProdFinEquiv (a, b)) := by
  funext i
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Finset.sum_apply, Finset.sum_eq_single a]
  · simp only [pureTensor, Equiv.symm_apply_apply, Pi.single_eq_same, one_mul]
  · intro c _ ne
    simp only [pureTensor, Equiv.symm_apply_apply, Pi.single_eq_of_ne ne.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ a) h

variable (K E B r r') in
theorem exists_bilinear : ∃ μ : B ⊗[K] (Fin r → E) →ₗ[B] B ⊗[K] (Fin r' → E) →ₗ[B] B ⊗[K] (Fin (r * r') → E),
    ∀ a b v w, μ (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) ⊗ₜ pureTensor v w := by
  let k : (Fin r → E) →ₗ[K] (Fin r' → E) →ₗ[K] Fin (r * r') → E := LinearMap.mk₂ K pureTensor
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ => funext fun _ => mul_smul_comm _ _ _
  refine ⟨(TensorProduct.mk B _ _).compr₂ ((TensorProduct.lift k).baseChange B ∘ₗ
    (AlgebraTensorModule.distribBaseChange K B (Fin r → E) (Fin r' → E)).symm.toLinearMap), fun a b v w => ?_⟩
  simp only [LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul, TensorProduct.lift.tmul]
  rfl

variable {μ : B ⊗[K] (Fin r → E) →ₗ[B] B ⊗[K] (Fin r' → E) →ₗ[B] B ⊗[K] (Fin (r * r') → E)}
  (hμ : ∀ a b v w, μ (a ⊗ₜ v) (b ⊗ₜ w) = (a * b) ⊗ₜ pureTensor v w)
include hμ

theorem map_bilinear (φ : B →ₐ[K] B) (M : Matrix (Fin r) (Fin r) E) (N : Matrix (Fin r') (Fin r') E) (d : B ⊗[K] (Fin r → E))
    (d' : B ⊗[K] (Fin r' → E)) :
    TensorProduct.map φ.toLinearMap ((reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ N)).mulVecLin.restrictScalars K) (μ d d') =
      μ (TensorProduct.map φ.toLinearMap (M.mulVecLin.restrictScalars K) d)
        (TensorProduct.map φ.toLinearMap (N.mulVecLin.restrictScalars K) d') := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a v =>
    induction d' using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul b w =>
      simp only [hμ, TensorProduct.map_tmul, LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_pureTensor, AlgHom.toLinearMap_apply,
        map_mul]

theorem span_bilinear {S : Set (B ⊗[K] (Fin r → E))} {S' : Set (B ⊗[K] (Fin r' → E))} {T : Set (B ⊗[K] (Fin (r * r') → E))}
    (top : Submodule.span B S = ⊤) (top' : Submodule.span B S' = ⊤) (maps : ∀ d ∈ S, ∀ d' ∈ S', μ d d' ∈ T) : Submodule.span B T = ⊤ := by
  have all (d : B ⊗[K] (Fin r → E)) (d' : B ⊗[K] (Fin r' → E)) : μ d d' ∈ Submodule.span B T := by
    have le : Submodule.span B S ≤ (Submodule.span B T).comap (μ.flip d') := Submodule.span_le.2 fun x hx => by
      have le' : Submodule.span B S' ≤ (Submodule.span B T).comap (μ x) :=
        Submodule.span_le.2 fun y hy => Submodule.subset_span (maps x hx y hy)
      rw [top'] at le'
      exact le' (Submodule.mem_top (x := d'))
    rw [top] at le
    exact le (Submodule.mem_top (x := d))
  refine Submodule.eq_top_iff'.2 fun d => ?_
  induction d using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul b x =>
    rw [eq_sum_pureTensor x, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← mul_one b, ← hμ]
    exact all _ _

end MainClauses.ArithmeticGeometry.System
