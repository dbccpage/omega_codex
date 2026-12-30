import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix

namespace FDescend

theorem exists_restrictScalars (k L E : Type) [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [FiniteDimensional k L]
    [Algebra.IsSeparable k L] [IsAlgClosed E] (n d : ℕ) (b : Module.Basis (Fin d) k L) (τ : Fin d ≃ (L →ₐ[k] E)) :
    ∃ (φ : Matrix (Fin n) (Fin n) L →ₐ[k] Matrix (Fin (n * d)) (Fin (n * d)) k) (j : (Fin (n * d) → E) ≃ₗ[E] (Fin d → Fin n → E)),
      ∀ A x s, j ((φ A).map (algebraMap k E) *ᵥ x) s = A.map (τ s) *ᵥ j x s := by
  let φ : Matrix (Fin n) (Fin n) L →ₐ[k] Matrix (Fin (n * d)) (Fin (n * d)) k :=
    ((Matrix.compAlgEquiv _ _ k k).trans (Matrix.reindexAlgEquiv k k finProdFinEquiv)).toAlgHom.comp (Algebra.leftMulMatrix b).mapMatrix
  have hφ (A p q) : φ A (finProdFinEquiv p) (finProdFinEquiv q) = b.repr (A p.1 q.1 * b q.2) p.2 := by
    rw [← Algebra.leftMulMatrix_eq_repr_mul]
    change Algebra.leftMulMatrix b (A (finProdFinEquiv.symm (finProdFinEquiv p)).1 (finProdFinEquiv.symm (finProdFinEquiv q)).1)
      (finProdFinEquiv.symm (finProdFinEquiv p)).2 (finProdFinEquiv.symm (finProdFinEquiv q)).2 = _
    simp only [Equiv.symm_apply_apply]
  let j : (Fin (n * d) → E) →ₗ[E] (Fin d → Fin n → E) :=
    { toFun := fun x s i => ∑ a, τ s (b a) * x (finProdFinEquiv (i, a))
      map_add' := fun x y => by
        funext s i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext s i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm c] }
  have hj (x s i) : j x s i = ∑ a, τ s (b a) * x (finProdFinEquiv (i, a)) := rfl
  have hdet : (Algebra.embeddingsMatrixReindex k E b τ).det ≠ 0 := fun h => by
    have h' := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two k E b τ
    rw [h, zero_pow two_ne_zero, map_eq_zero] at h'
    exact Algebra.discr_not_zero_of_basis k b h'
  have hinj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun x hx => funext fun p => ?_
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    have h : (fun a => x (finProdFinEquiv (i, a))) ᵥ* Algebra.embeddingsMatrixReindex k E b τ = 0 := by
      funext s
      refine Eq.trans ?_ (congrFun (congrFun hx s) i)
      rw [hj]
      simp [vecMul, dotProduct, Algebra.embeddingsMatrixReindex, mul_comm]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h) a
  have key (s) (y : L) : ∑ a, τ s (b a) * algebraMap k E (b.repr y a) = τ s y := by
    conv_rhs => rw [← b.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Algebra.smul_def, mul_comm]
  refine ⟨φ, j.linearEquivOfInjective hinj (by simp [Module.finrank_pi_fintype, mul_comm]), fun A x s => funext fun i => ?_⟩
  change j _ s i = ∑ l, τ s (A i l) * j x s l
  simp only [hj, mulVec, dotProduct, map_apply, ← finProdFinEquiv.sum_comp, hφ, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, key]

end FDescend

theorem descend (h : MainClauses.IntegralRep.St_entries) : St_descend := by
  intro G _ _ _ _ _ ℓ n _ r
  obtain ⟨M, _, hM⟩ := h G ℓ n ⟨(Units.coeHom _).comp r.toMonoidHom, Units.continuous_val.comp r.continuous⟩
  replace hM : ∀ g i j, (r g).val i j ∈ M := hM
  let f (g : G) : Matrix (Fin n) (Fin n) M := .of fun i j => ⟨(r g).val i j, hM g i j⟩
  have hf (g) : M.val.mapMatrix (f g) = (r g).val := rfl
  have hinj : Function.Injective (M.val.mapMatrix (m := Fin n)) := Matrix.map_injective Subtype.val_injective
  have hone : f 1 = 1 := hinj (by rw [hf, map_one, map_one, Units.val_one])
  have hmul (g h) : f (g * h) = f g * f h := hinj (by simp only [map_mul, hf, Units.val_mul])
  have hc : Continuous f := continuous_matrix fun i j => ((Units.continuous_val.comp r.continuous).matrix_elem i j).subtype_mk _
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Module.finrank_pos (R := ℚ_[ℓ]) (M := M)).ne'
  let τ₀ : Fin (e + 1) ≃ (M →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) := (Fintype.equivFinOfCardEq ((AlgHom.card _ _ _).trans he)).symm
  let τ := (Equiv.swap 0 (τ₀.symm M.val)).trans τ₀
  have hτ : τ 0 = M.val := by simp [τ]
  have hs (i) : ∃ s : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ, (i = 0 → s = 1) ∧ ∀ x : M, s x = τ i x := by
    by_cases hi : i = 0
    · exact ⟨1, fun _ => rfl, fun x => by rw [hi, hτ]; rfl⟩
    · exact ⟨.ofBijective ((τ i).liftNormal (PadicAlgCl ℓ)) (Algebra.IsAlgebraic.algHom_bijective _), fun h => (hi h).elim,
        fun x => (τ i).liftNormal_commutes (PadicAlgCl ℓ) x⟩
  choose s hs0 hs using hs
  obtain ⟨φ, j, hj⟩ := FDescend.exists_restrictScalars ℚ_[ℓ] M (PadicAlgCl ℓ) n (e + 1) (Module.finBasisOfFinrankEq _ _ he) τ
  let F : G →* Matrix (Fin (n * (e + 1))) (Fin (n * (e + 1))) ℚ_[ℓ] := φ.toMonoidHom.comp ⟨⟨f, hone⟩, hmul⟩
  have hF : Continuous F := φ.toLinearMap.continuous_of_finiteDimensional.comp hc
  refine ⟨e, _, s, ⟨F.toHomUnits, Units.continuous_iff.2 ⟨hF, hF.comp continuous_inv⟩⟩, hs0 0 rfl, j, fun g x i => ?_⟩
  refine (hj (f g) x i).trans ?_
  congr 1
  ext a c
  exact (hs i (f g a c)).symm

end MainClauses.AbelianCuspForms
