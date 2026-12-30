import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
open FramedDeformation (BlockMatrix₃ LocalRepCondition)

noncomputable section
namespace NormFunctor
namespace BlockFrameInvariance
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem blk_mul_right {A : Type} [CommRing A] (X α : BlockMatrix₃ m A) (h : α.toBlocks₁₂ = 0) :
    (X * α).toBlocks₂₂ = X.toBlocks₂₂ * α.toBlocks₂₂ := by
  ext i j
  have h0 : ∀ k, α (Sum.inl k) (Sum.inr j) = 0 := fun k => by
    simpa [Matrix.toBlocks₁₂] using congrFun (congrFun h k) j
  simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem blk_mul_left {A : Type} [CommRing A] (α X : BlockMatrix₃ m A) (h : α.toBlocks₂₁ = 0) :
    (α * X).toBlocks₂₂ = α.toBlocks₂₂ * X.toBlocks₂₂ := by
  ext i j
  have h0 : ∀ k, α (Sum.inr i) (Sum.inl k) = 0 := fun k => by
    simpa [Matrix.toBlocks₂₁] using congrFun (congrFun h i) k
  simp [Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, h0]

theorem unit_blk {A : Type} [CommRing A] (α : BlockMatrix₃ m A) (h21 : α.toBlocks₂₁ = 0)
    (hu : IsUnit α) : IsUnit α.toBlocks₂₂ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  have e : α = Matrix.fromBlocks α.toBlocks₁₁ α.toBlocks₁₂ 0 α.toBlocks₂₂ := by
    rw [← h21, Matrix.fromBlocks_toBlocks]
  rw [e, Matrix.det_fromBlocks_zero₂₁] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem exists_lowerBlock_rep_of_frame_change (C : LocalRepCondition l m) (hC : C.Inv) (k : Fld) (P : Ideal Zb) (σ σ' : G → BlockMatrix₃ m (Ql l)) (α : BlockMatrix₃ m (Ql l))
    (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0) (hu : IsUnit α)
    (hcomm : ∀ g ∈ AutomorphyLiftingStatement.loc k P, σ' g * α = α * σ g) (hbd : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i j, ‖σ' g i j‖ ≤ 1)
    (h : ∃ ρ : Rep m (Ol l), (∀ g ∈ loc k P, (gen ρ g).val = (σ g).toBlocks₂₂) ∧ C k P ρ) :
    ∃ ρ : Rep m (Ol l), (∀ g ∈ loc k P, (gen ρ g).val = (σ' g).toBlocks₂₂) ∧ C k P ρ := by
  obtain ⟨ρ, hρ, hCρ⟩ := h
  have hA := unit_blk α h21 hu
  let X : GL (Fin m) (Ql l) := hA.unit
  have rel : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ' g).toBlocks₂₂ * α.toBlocks₂₂ = α.toBlocks₂₂ * (gen ρ g).val := by
    intro g hg
    rw [← blk_mul_right _ _ h12, hcomm g hg, blk_mul_left _ _ h21, hρ g hg]
  have conj : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (σ' g).toBlocks₂₂ = X.val * (gen ρ g).val * X⁻¹.val := by
    intro g hg
    calc (σ' g).toBlocks₂₂ = (σ' g).toBlocks₂₂ * α.toBlocks₂₂ * X⁻¹.val := by
          rw [mul_assoc, hA.mul_val_inv, mul_one]
      _ = X.val * (gen ρ g).val * X⁻¹.val := by rw [rel g hg]; rfl
  have key : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ u : GL (Fin m) (Ol l),
      (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) u).val = (σ' g).toBlocks₂₂ := by
    intro g hg
    refine FramedDeformation.IntegralGeneralLinearLift.ex_gl _ (fun i j => hbd g hg (Sum.inr i) (Sum.inr j)) (ρ g) ?_
    have hg' : (gen ρ g).val = (algebraMap (Ol l) (Ql l)).mapMatrix (ρ g).val := rfl
    rw [conj g hg, Matrix.det_mul, Matrix.det_mul, mul_comm (X.val.det), mul_assoc,
      ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, mul_one, hg', ← RingHom.map_det]
  choose! f hf using key
  refine ⟨f, fun g hg => hf g hg, hC k P ρ f ⟨X, fun h hh => ?_⟩ hCρ⟩
  apply Units.ext
  rw [Units.val_mul, Units.val_mul]
  exact (hf h hh).trans (conj h hh)

theorem bothBlocks_invariant (pol : Prop) (C : LocalRepCondition l m) (hC : C.Inv) : (C.up2).Inv pol := by
  intro k P σ σ' α hα hu hcomm hbd h
  exact ⟨FramedDeformation.IntegralGeneralLinearLift.up_inv pol C hC k P σ σ' α hα hu hcomm hbd h.1,
    exists_lowerBlock_rep_of_frame_change C hC k P σ σ' α hα.1 hα.2.1 hu hcomm hbd h.2⟩

end BlockFrameInvariance
end NormFunctor
