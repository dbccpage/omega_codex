import Gln.Results.AllFields.SatoTate.GrandRiemannStatement

set_option autoImplicit false

open NumberField Matrix

namespace SectionsAndComplements.Close.Gb
open MainClauses.ArithmeticGeometry
open scoped FunctorialLifts
open AutomorphicRepresentation (Fam)

section
variable {m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Φ : V → Matrix (Fin m) (Fin m) ℂ} {x : V}

theorem differentiableAt_det (h : ∀ p q, DifferentiableAt ℂ (fun y => Φ y p q) x) : DifferentiableAt ℂ (fun y => (Φ y).det) x := by
  simp only [det_apply']
  exact .fun_sum fun s _ => (HasFDerivAt.finsetProd fun i _ => (h (s i) i).hasFDerivAt).differentiableAt.const_mul _

theorem differentiableAt_inverse (h : ∀ p q, DifferentiableAt ℂ (fun y => Φ y p q) x) (d : (Φ x).det ≠ 0) (p q) : DifferentiableAt ℂ (fun y => (Φ y)⁻¹ p q) x := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine ((differentiableAt_det h).inv d).mul (differentiableAt_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [differentiableAt_const _, h a b]

theorem intertwine_dual {M M' : Matrix (Fin m) (Fin m) ℂ} {X g B : GL (Fin m) ℂ} (h : M * X.val = X.val * g.val) (h' : Mᵀ * B.val * M' = B.val) :
    M' * (B⁻¹ * inverseTranspose ℂ m X).val = (B⁻¹ * inverseTranspose ℂ m X).val * (inverseTranspose ℂ m g).val := by
  obtain rfl : M = (X * g * X⁻¹).val := by rw [Units.val_mul, Units.val_mul, ← h, Units.mul_inv_cancel_right]
  obtain rfl : M' = ((inverseTranspose ℂ m (X * g * X⁻¹))⁻¹ * B)⁻¹.val * B.val := (Units.eq_inv_mul_iff_mul_eq _).2 h'
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1
  simp only [map_mul, map_inv]
  group

theorem exp_dual {N N' : Matrix (Fin m) (Fin m) ℂ} {B : GL (Fin m) ℂ} (h : Nᵀ * B.val = -(B.val * N')) (c : ℂ) :
    (NormedSpace.exp (c • N))ᵀ * B.val * NormedSpace.exp (c • N') = B.val := by
  have e : c • N' = B⁻¹.val * -(c • N)ᵀ * B.val := by
    rw [mul_assoc, transpose_smul, neg_mul, smul_mul_assoc, h, smul_neg, neg_neg, mul_smul_comm, Units.inv_mul_cancel_left]
  rw [e, exp_units_conj', ← exp_transpose, mul_assoc, mul_assoc, Units.mul_inv_cancel_left, ← mul_assoc, ← exp_add_of_commute _ _ (Commute.refl (c • N)ᵀ).neg_right,
    add_neg_cancel, NormedSpace.exp_zero, one_mul]

theorem equiv_dual {G : Type} [Group G] {a a' : Representation ℂ G (Fin m → ℂ)} (e : a'.Equiv a.dual) {H : Type} [Group H] {l : G →* H} {g : H →* GL (Fin m) ℂ} {X : GL (Fin m) ℂ}
    (h : ∀ w z, a w (X.val *ᵥ z) = X.val *ᵥ (g (l w)).val *ᵥ z) : ∃ Y : GL (Fin m) ℂ, ∀ w z, a' w (Y.val *ᵥ z) = Y.val *ᵥ (dual g (l w)).val *ᵥ z := by
  let T := (dotProductEquiv ℂ (Fin m)).trans e.toLinearEquiv.symm
  obtain ⟨Y, hY⟩ : ∃ Y : GL (Fin m) ℂ, ∀ z, Y.val *ᵥ z = T z := ⟨⟨LinearMap.toMatrix' T.toLinearMap, LinearMap.toMatrix' T.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id], by rw [← LinearMap.toMatrix'_comp, T.symm_comp, LinearMap.toMatrix'_id]⟩, LinearMap.toMatrix'_mulVec _⟩
  have pair (z y) : e.toLinearEquiv ((Y * inverseTranspose ℂ m X).val *ᵥ z) (X.val *ᵥ y) = z ⬝ᵥ y := by
    rw [Units.val_mul, ← mulVec_mulVec, hY, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    show (X⁻¹.valᵀ *ᵥ z) ⬝ᵥ (X.val *ᵥ y) = _
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec]
  refine ⟨Y * inverseTranspose ℂ m X, fun w z => e.toLinearEquiv.injective (LinearMap.ext fun x => ?_)⟩
  obtain ⟨y, rfl⟩ : ∃ y, X.val *ᵥ y = x := ⟨X⁻¹.val *ᵥ x, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  refine (LinearMap.congr_fun (LinearMap.congr_fun (e.1.2 w) _) _).trans ?_
  show e.toLinearEquiv _ (a w⁻¹ (X.val *ᵥ y)) = e.toLinearEquiv (_ *ᵥ (g (l w))⁻¹.valᵀ *ᵥ z) _
  rw [h, pair, pair, mulVec_transpose, ← dotProduct_mulVec, map_inv, map_inv]
end

variable {F : Type} [Field F] [NumberField F] {s m : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {r : FunctorialLifts.LGroup ℂ F E n →* GL (Fin m) ℂ}

theorem holomorphic_dual : FunctorialLifts.IsHolomorphic r → FunctorialLifts.IsHolomorphic (dual r) := fun ⟨c, h⟩ => by
  choose φ h using h
  refine ⟨Units.continuous_iff.2 ⟨(Units.continuous_coe_inv.comp c).matrix_transpose, (Units.continuous_val.comp c).matrix_transpose⟩,
    fun p q => ⟨fun y => (of fun p q => φ p q y)⁻¹ q p, fun a => ?_⟩⟩
  have e : (of fun p q => φ p q fun i t => (a i t).val) = (r ⟨a, 1⟩).val := Matrix.ext fun p q => (h p q a).2.symm
  refine ⟨differentiableAt_inverse (Φ := fun y => of fun p q => φ p q y) (fun p q => (h p q a).1) ?_ q p, ?_⟩
  · exact e ▸ (isUnits_det_units _).ne_zero
  · exact congrFun₂ ((coe_units_inv (r ⟨a, 1⟩)).trans (congrArg _ e.symm)) q p

theorem isLiftL_dual {ψ : ∀ i, Fam (E i) (n i)} {χ χ' : Fam F m} : FunctorialLifts.IsFunctorialLift r ψ χ → CompletedLFunctionResults.IsDualParameterFamily χ χ' → FunctorialLifts.IsFunctorialLift (dual r) ψ χ' := fun h d => by
  have i (a) : dual r a = inverseTranspose ℂ m (r a) := rfl
  refine ⟨fun v ι l N o f => ?_, fun θ l f => ?_⟩
  · obtain ⟨X, x, y⟩ := h.1 v ι l N o f
    obtain ⟨B, b, b'⟩ := d.1 v
    refine ⟨B⁻¹ * inverseTranspose ℂ m X, fun w => ?_, fun c a e => ?_⟩ <;> rw [i]
    exacts [intertwine_dual (x w) (b' w), intertwine_dual (y c a e) (exp_dual b c)]
  · obtain ⟨X, x⟩ := h.2 θ l f
    obtain ⟨e⟩ := d.2 (θ.comp (algebraMap F _))
    exact equiv_dual e x

end SectionsAndComplements.Close.Gb
