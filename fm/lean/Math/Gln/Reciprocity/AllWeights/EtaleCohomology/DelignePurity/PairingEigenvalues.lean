import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Eigenvalues

noncomputable section

open Module

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] (ι : F →+* ℂ)


variable [Module.Finite F V] [Module.Finite F W] {u : End F V} {w : End F W}

theorem eigenvalues_dual (b : V →ₗ[F] W →ₗ[F] F) (left : ∀ x, (∀ y, b x y = 0) → x = 0) (rank : finrank F V = finrank F W) {c : F}
    (ne : c ≠ 0) (scales : ∀ x y, b (u x) (w y) = c * b x y) : eigenvalues ι w = (eigenvalues ι u).map (ι c / ·) := by
  let bV : Basis (Fin (finrank F W)) F V := finBasisOfFinrankEq F V rank
  let bW : Basis (Fin (finrank F W)) F W := finBasis F W
  have h1 : b.compl₁₂ u w = c • b := by
    ext x y
    simpa using scales x y
  have h2 := LinearMap.toMatrix₂_compl₁₂ bV bW bV bW b u w
  rw [h1, map_smul] at h2
  have h3 : (LinearMap.toMatrix₂ bV bW b).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv
    have h4 : bV.equivFun.symm v = 0 := by
      apply left
      intro y
      obtain ⟨y, rfl⟩ := bW.equivFun.symm.surjective y
      rw [← dotProduct_toMatrix₂_mulVec, Matrix.dotProduct_mulVec]
      have e' : Matrix.vecMul (RingHom.id F ∘ v) (LinearMap.toMatrix₂ bV bW b) = 0 := e
      rw [e', zero_dotProduct]
    exact (map_eq_zero_iff _ bV.equivFun.symm.injective).mp h4
  rw [ComplexEigenvalues.eq_matrix ι bV, ComplexEigenvalues.eq_matrix ι bW,
    ← Matrix.charpoly_transpose ((LinearMap.toMatrix bV bV u).map ι)]
  refine ComplexEigenvalues.roots_dual _ ((LinearMap.toMatrix₂ bV bW b).map ι) _ ((map_ne_zero ι).mpr ne) ?_ ?_
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι).mpr h3
  · rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← h2]
    ext i j
    simp

theorem PairingEigenvalues.le_prod {w' : End F (V × W)} (h : ∀ v, w' (v, 0) = (u v, 0)) :
    eigenvalues ι u ≤ eigenvalues ι w' := by
  rw [eigenvalues_eq, eigenvalues_eq]
  refine Polynomial.roots.le_of_dvd (w'.charpoly_monic.map ι).ne_zero (Polynomial.map_dvd ι ?_)
  let b := finBasis F V
  let c := finBasis F W
  let M := LinearMap.toMatrix (b.prod c) (b.prod c) w'
  have hb : ∀ j, (b.prod c) (Sum.inl j) = (b j, 0) := fun j => by ext <;> simp
  have h11 : M.toBlocks₁₁ = LinearMap.toMatrix b b u := by
    ext i j
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply, hb, h]
    simp
  have h21 : M.toBlocks₂₁ = 0 := by
    ext i j
    simp only [M, Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, hb, h]
    simp
  have hM : w'.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix w' (b.prod c)).symm
  rw [hM, ← Matrix.fromBlocks_toBlocks M, h11, h21, Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix]
  exact dvd_mul_right _ _

theorem eigenvalues_le {r : V →ₗ[F] W} (inj : Function.Injective r) (comm : r ∘ₗ u = w ∘ₗ r) : eigenvalues ι u ≤ eigenvalues ι w := by
  obtain ⟨Q, hQ⟩ := (LinearMap.range r).exists_isCompl
  let e : (V × Q) ≃ₗ[F] W :=
    ((LinearEquiv.ofInjective r inj).prodCongr (LinearEquiv.refl F Q)).trans
      (Submodule.prodEquivOfIsCompl _ _ hQ)
  have he : ∀ v, e (v, 0) = r v := fun v => by simp [e]
  rw [← eigenvalues_conj ι e.symm w]
  refine PairingEigenvalues.le_prod ι fun v => ?_
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.symm_apply_eq, he, he]
  exact (LinearMap.congr_fun comm v).symm

theorem eigenvalues_eq_of_bijective {r : V →ₗ[F] W} (bij : Function.Bijective r) (comm : r ∘ₗ u = w ∘ₗ r) :
    eigenvalues ι u = eigenvalues ι w := by
  refine Multiset.eq_of_le_of_card_le (eigenvalues_le ι bij.1 comm) ?_
  rw [card_eigenvalues, card_eigenvalues, (LinearEquiv.ofBijective r bij).finrank_eq]

theorem sq_mem_eigenvalues {β : V →ₗ[F] V →ₗ[F] W} (inj : Function.Injective (TensorProduct.lift β))
    (comm : ∀ x y, w (β x y) = β (u x) (u y)) {α : ℂ} (mem : α ∈ eigenvalues ι u) : α ^ 2 ∈ eigenvalues ι w := by
  have h : TensorProduct.lift β ∘ₗ TensorProduct.map u u = w ∘ₗ TensorProduct.lift β := by
    apply TensorProduct.ext'
    intro x y
    simp [comm]
  refine Multiset.mem_of_le (eigenvalues_le ι (u := TensorProduct.map u u) inj h) ?_
  let b := finBasis F V
  rw [ComplexEigenvalues.eq_matrix ι b] at mem
  rw [ComplexEigenvalues.eq_matrix ι (b.tensorProduct b), TensorProduct.toMatrix_map]
  have e : (Matrix.kroneckerMap (· * ·) (LinearMap.toMatrix b b u) (LinearMap.toMatrix b b u)).map ι =
      Matrix.kroneckerMap (· * ·) ((LinearMap.toMatrix b b u).map ι) ((LinearMap.toMatrix b b u).map ι) := by
    ext i j
    simp [Matrix.kroneckerMap]
  rw [e]
  exact ComplexEigenvalues.sq_mem_roots _ mem

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
