import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices

set_option maxHeartbeats 200000

noncomputable section

open Matrix TensorProduct Filter Topology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeR

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem exists_gl {R Q A B k I : Type} [CommRing R] [Field Q] [CommRing A] [Field B] [Field k] [Algebra R Q] [IsFractionRing R Q] [Algebra Q B]
    [Algebra Q k] [Algebra R k] [IsScalarTower R Q k] [Algebra R A] (f : A ≃+* B)
    (linear : ∀ c : R, f (algebraMap R A c) = algebraMap Q B (algebraMap R Q c)) {a : I → B →ₐ[Q] B} (s : I → A →ₐ[R] A)
    (moves : ∀ i x, f (s i x) = a i (f x)) {H : Set I} {M : I → Matrix n n Q} (h : Adm a H M) :
    ∃ W : GL n (k ⊗[R] A), ∀ i ∈ H,
      ((M i).map (algebraMap Q k)).map (algebraMap k _) * W.val.map (Algebra.TensorProduct.map (AlgHom.id k k) (s i)) = W.val := by
  obtain ⟨U, det, hU⟩ := h
  obtain ⟨φ, hφ⟩ : ∃ φ : B →+* k ⊗[R] A, ∀ x, φ (f x) = 1 ⊗ₜ x :=
    ⟨(Algebra.TensorProduct.includeRight (R := R) (A := k) (B := A)).toRingHom.comp f.symm.toRingHom, fun x => by simp⟩
  have key : φ.comp (algebraMap Q B) = (algebraMap k _).comp (algebraMap Q k) :=
    IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun c => by
      simp only [RingHom.comp_apply]
      rw [← linear, hφ, ← IsScalarTower.algebraMap_apply R Q k, ← IsScalarTower.algebraMap_apply R k]
      exact (Algebra.TensorProduct.algebraMap_apply' c).symm)
  obtain ⟨W, e⟩ := ((isUnit_iff_isUnit_det U).2 det.isUnit).map φ.mapMatrix
  refine ⟨W, fun i hi => ?_⟩
  rw [e]
  conv_rhs => rw [← hU i hi, map_mul]
  refine congrArg₂ _ (Matrix.ext fun l j => (RingHom.congr_fun key _).symm) (Matrix.ext fun l j => ?_)
  obtain ⟨x, hx⟩ := f.surjective (U l j)
  simp [← hx, ← moves, hφ]

theorem entry_eq {k B : Type} [Field k] [Field B] [Algebra k B] (σ : B ≃ₐ[k] B) {R : Matrix n n k} {U : Matrix n n B} (det : U.det ≠ 0)
    (h : R.map (algebraMap k B) * U.map σ = U) (a b) : algebraMap k B (R a b) = ∑ j, U⁻¹ j b * σ⁻¹ (U a j) := by
  have e : R.map (algebraMap k B) * U = U.map σ.symm := Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg σ.symm (congrFun₂ h i j)
  have : R.map (algebraMap k B) = U.map σ.symm * U⁻¹ := by rw [← e, mul_nonsing_inv_cancel_right _ _ det.isUnit]
  exact (congrFun₂ this a b).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem inv_mul {k Γ : Type} [CommRing k] [Group Γ] {H : Subgroup Γ} {R : Γ →* Matrix m m k} {R' : Γ → Matrix n n k} {π : Matrix n m k}
    {s : Matrix m n k} (one : π * s = 1) (comm : ∀ g ∈ H, π * R g = R' g * π) {g} (hg : g ∈ H) : R' g⁻¹ * R' g = 1 := by
  rw [← mul_one (R' g), ← one, ← Matrix.mul_assoc (R' g), ← comm g hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← comm _ (inv_mem hg),
    Matrix.mul_assoc π, ← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

theorem exists_subgroup {K L : Type} [Field K] [Field L] [Algebra K L] {H : Subgroup Gal(L/K)} (op : IsOpen (H : Set Gal(L/K)))
    {P : Gal(L/K) → Prop} (h : ∀ᶠ g in 𝓝 1, P g) : ∃ H' ≤ H, IsOpen (H' : Set Gal(L/K)) ∧ ∀ g ∈ H', P g := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff K L _).1 h
  exact ⟨H ⊓ E.fixingSubgroup, inf_le_left, op.inter E.fixingSubgroup_isOpen, fun g hg => le hg.2⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.DeR
