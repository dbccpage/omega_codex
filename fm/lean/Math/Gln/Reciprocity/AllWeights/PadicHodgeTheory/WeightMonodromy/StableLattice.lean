import Mathlib

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Model

theorem exists_bounded {K Γ : Type} [NormedField K] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] {r : ℕ}
    (ρ : Γ →* GL (Fin r) K) (hρ : Continuous ρ) : ∃ X : GL (Fin r) K, ∀ g i j, ‖(X⁻¹ * ρ g * X).val i j‖ ≤ 1 := by
  let M : (Fin r → Γ × Fin r) → Matrix (Fin r) (Fin r) K := fun x => of fun i j => (ρ (x j).1).val i (x j).2
  have cont : Continuous M := by
    refine continuous_matrix fun i j => ?_
    have : Continuous fun y : Γ × Fin r => (ρ y.1).val i y.2 :=
      continuous_prod_of_discrete_right.2 fun b => (Units.continuous_val.comp hρ).matrix_elem i b
    exact this.comp (continuous_apply j)
  obtain ⟨x, -, top⟩ := isCompact_univ.exists_isMaxOn ⟨fun j => (1, j), trivial⟩ cont.matrix_det.norm.continuousOn
  have le : ∀ y, ‖(M y).det‖ ≤ ‖(M x).det‖ := fun y => top (Set.mem_univ y)
  have pos : 0 < ‖(M x).det‖ := by
    have one : M (fun j => (1, j)) = 1 := by
      ext i j
      simp [M]
    have := le fun j => (1, j)
    rw [one, det_one, norm_one] at this
    linarith
  have ne : (M x).det ≠ 0 := norm_pos_iff.1 pos
  have column : ∀ g i c, ‖((M x)⁻¹ * (ρ g).val) i c‖ ≤ 1 := fun g i c => by
    have cramer := congrFun (det_smul_inv_mulVec_eq_cramer (M x) (fun a => (ρ g).val a c) ne.isUnit) i
    have update : M (Function.update x i (g, c)) = (M x).updateCol i fun a => (ρ g).val a c := by
      ext a b
      by_cases h : b = i
      · subst h
        simp [M]
      · simp [M, h]
    have := le (Function.update x i (g, c))
    rw [update, ← cramer_apply, ← cramer, Pi.smul_apply, norm_smul] at this
    exact (mul_le_iff_le_one_right pos).1 this
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ ne, fun g i j => ?_⟩
  have := column (g * (x j).1) i (x j).2
  rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, mul_apply] at this
  rw [Units.val_mul, Units.val_mul, mul_apply, coe_units_inv]
  exact this

theorem exists_lift {K : Type} [Field K] (O : ValuationSubring K) {r : ℕ} (Y : GL (Fin r) K) (h : ∀ i j, Y.val i j ∈ O)
    (h' : ∀ i j, Y⁻¹.val i j ∈ O) : ∃ Z : GL (Fin r) O, GeneralLinearGroup.map (algebraMap O K) Z = Y := by
  let A : Matrix (Fin r) (Fin r) O := of fun i j => ⟨_, h i j⟩
  let B : Matrix (Fin r) (Fin r) O := of fun i j => ⟨_, h' i j⟩
  have hA : A.map (algebraMap O K) = Y.val := rfl
  have hB : B.map (algebraMap O K) = Y⁻¹.val := rfl
  have mul : A * B = 1 := by
    apply Matrix.map_injective (f := algebraMap O K) Subtype.val_injective
    change (A * B).map (algebraMap O K) = (1 : Matrix (Fin r) (Fin r) O).map (algebraMap O K)
    rw [Matrix.map_mul, hA, hB, ← Units.val_mul, mul_inv_cancel, Matrix.map_one _ (map_zero _) (map_one _), Units.val_one]
  exact ⟨⟨A, B, mul, mul_eq_one_comm.1 mul⟩, Units.ext hA⟩

theorem continuous_fixingSubgroupEquiv {F E : Type} [Field F] [Field E] [Algebra F E] (K : IntermediateField F E)
    [FiniteDimensional F K] : Continuous K.fixingSubgroupEquiv := by
  refine continuous_of_continuousAt_one K.fixingSubgroupEquiv ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, fin, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ s).1 hs
  have fin' : FiniteDimensional F L := Module.Finite.trans K L
  have : FiniteDimensional F (L.restrictScalars F) := fin'
  have isOpen := (L.restrictScalars F).fixingSubgroup_isOpen.preimage (continuous_subtype_val (p := (· ∈ K.fixingSubgroup)))
  refine Filter.mem_map.2 (Filter.mem_of_superset (isOpen.mem_nhds (L.restrictScalars F).fixingSubgroup.one_mem) fun g hg => hL ?_)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff (L.restrictScalars F) g.1).1 hg x hx

variable {ℓ r : ℕ} [Fact ℓ.Prime]

theorem exists_integral {k : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField k]
    (ρ : Gal(AlgebraicClosure ℚ/k) →* GL (Fin r) (PadicAlgCl ℓ)) (hρ : Continuous ρ) :
    ∃ (X : GL (Fin r) (PadicAlgCl ℓ))
      (ρ₀ : Gal(AlgebraicClosure ℚ/ℚ) → GL (Fin r) (Valued.v : Valuation (PadicAlgCl ℓ) NNReal).valuationSubring),
      (∀ a ∈ k.fixingSubgroup, ∀ b ∈ k.fixingSubgroup, ρ₀ (a * b) = ρ₀ a * ρ₀ b) ∧
      ContinuousOn (fun g => (GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) (ρ₀ g)).val) k.fixingSubgroup ∧
      ∀ g (h : g ∈ k.fixingSubgroup),
        GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) (ρ₀ g) = X⁻¹ * ρ (k.fixingSubgroupEquiv ⟨g, h⟩) * X := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ (AlgebraicClosure ℚ) := IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ)
  obtain ⟨X, hX⟩ := exists_bounded ρ hρ
  have lift : ∀ g : Gal(AlgebraicClosure ℚ/ℚ), ∃ Z : GL (Fin r) (Valued.v : Valuation (PadicAlgCl ℓ) NNReal).valuationSubring,
      ∀ h : g ∈ k.fixingSubgroup,
        GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) Z = X⁻¹ * ρ (k.fixingSubgroupEquiv ⟨g, h⟩) * X := fun g => by
    by_cases h : g ∈ k.fixingSubgroup
    · obtain ⟨Z, hZ⟩ := exists_lift (Valued.v : Valuation (PadicAlgCl ℓ) NNReal).valuationSubring
        (X⁻¹ * ρ (k.fixingSubgroupEquiv ⟨g, h⟩) * X) (fun i j => hX _ i j) fun i j => by
          rw [show (X⁻¹ * ρ (k.fixingSubgroupEquiv ⟨g, h⟩) * X)⁻¹ = X⁻¹ * ρ (k.fixingSubgroupEquiv ⟨g, h⟩)⁻¹ * X by
            rw [map_inv]; group]
          exact hX _ i j
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose ρ₀ eq using lift
  refine ⟨X, ρ₀, fun a ha b hb => ?_, ?_, eq⟩
  · have : GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) (ρ₀ (a * b)) =
        GeneralLinearGroup.map (algebraMap _ (PadicAlgCl ℓ)) (ρ₀ a * ρ₀ b) := by
      rw [map_mul, eq a ha, eq b hb, eq _ (mul_mem ha hb),
        show (⟨a * b, mul_mem ha hb⟩ : k.fixingSubgroup) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, map_mul]
      group
    exact Units.ext (Matrix.map_injective (f := algebraMap _ (PadicAlgCl ℓ)) Subtype.val_injective (congrArg Units.val this))
  · refine continuousOn_iff_continuous_restrict.2 ?_
    have cont : Continuous fun g : k.fixingSubgroup => (X⁻¹ * ρ (k.fixingSubgroupEquiv g) * X).val :=
      Units.continuous_val.comp ((continuous_const.mul (hρ.comp (continuous_fixingSubgroupEquiv k))).mul continuous_const)
    exact cont.congr fun g => congrArg Units.val (eq g.1 g.2).symm

theorem norm_prime_lt_one : ‖(ℓ : PadicAlgCl ℓ)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem exists_coordinates {F K V V' : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    {c : V →ₗ[F] V'} (onto : Function.Surjective c) (b : Module.Basis (Fin r) F V') (X : GL (Fin r) K) :
    ∃ π : TensorProduct F K V →ₗ[K] (Fin r → K), Function.Surjective π ∧
      ∀ (a : V →ₗ[F] V) (a' : V' →ₗ[F] V') (Y : GL (Fin r) K), c ∘ₗ a = a' ∘ₗ c → Y.val = (LinearMap.toMatrix b b a').map (algebraMap F K) →
        ∀ x, π (a.baseChange K x) = (X⁻¹ * Y * X).val *ᵥ π x := by
  refine ⟨X⁻¹.val.mulVecLin ∘ₗ (Algebra.TensorProduct.basis K b).equivFun.toLinearMap ∘ₗ c.baseChange K, fun y => ?_,
    fun a a' Y comm hY x => ?_⟩
  · obtain ⟨x, hx⟩ := LinearMap.baseChange_surjective K onto ((Algebra.TensorProduct.basis K b).equivFun.symm (X.val *ᵥ y))
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, mulVecLin_apply, mulVec_mulVec,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  · have step : c.baseChange K (a.baseChange K x) = a'.baseChange K (c.baseChange K x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, comm, LinearMap.baseChange_comp, LinearMap.comp_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mulVecLin_apply, Module.Basis.equivFun_apply]
    rw [step, ← LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis K b), LinearMap.toMatrix_baseChange, ← hY, mulVec_mulVec,
      mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Model
