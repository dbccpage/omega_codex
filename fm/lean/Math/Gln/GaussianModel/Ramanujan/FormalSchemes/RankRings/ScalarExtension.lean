import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Dimension

namespace RamanujanBound.Formal
open Module Function TensorProduct

variable {R k M N P ι : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Field k] [Module k M] [Module k N] [Module k P]

noncomputable instance (priority := low) extendModule : Module (R ⊗[ℤ] k) (R ⊗[ℤ] M) :=
  letI μ := TensorProduct.map₂ (LinearMap.mul ℤ R) (Algebra.lsmul ℤ ℤ M (A := k)).toLinearMap
  { smul a x := μ a x
    one_smul x := show μ (1 ⊗ₜ 1) x = x by induction x <;> simp_all [μ]
    mul_smul a b x := show μ (a * b) x = μ a (μ b x) by
      induction a with
      | add _ _ u v => simp only [add_mul, map_add, LinearMap.add_apply, u, v]
      | tmul r c => induction b with
        | add _ _ u v => simp only [mul_add, map_add, LinearMap.add_apply, u, v]
        | tmul s d => induction x <;> simp_all [μ, mul_assoc]
    smul_zero a := map_zero (μ a)
    smul_add a := map_add (μ a)
    add_smul := μ.map_add₂
    zero_smul := μ.map_zero₂ }

@[simp] theorem tmul_smul_tmul (r s : R) (c : k) (x : M) : (r ⊗ₜ[ℤ] c) • (s ⊗ₜ[ℤ] x) = (r * s) ⊗ₜ (c • x) := rfl

omit [Module k N] in
theorem map_smul_of_tmul (f : R ⊗[ℤ] M →+ N) (μ : R ⊗[ℤ] k →+ N →+ N)
    (h : ∀ (r s : R) (c : k) (x : M), f ((r * s) ⊗ₜ (c • x)) = μ (r ⊗ₜ c) (f (s ⊗ₜ x))) (a : R ⊗[ℤ] k) (x : R ⊗[ℤ] M) : f (a • x) = μ a (f x) := by
  induction a with
  | add _ _ u v => simp [add_smul, u, v]
  | tmul r c => induction x with
    | add _ _ u v => simp [u, v]
    | tmul s x => exact h ..

theorem smul_eq_map_mul {A : Type*} [Ring A] [Algebra k A] (c : R ⊗[ℤ] k) (x : R ⊗[ℤ] A) :
    c • x = Algebra.TensorProduct.map (.id ℤ R) (algebraMap k A).toIntAlgHom c * x :=
  map_smul_of_tmul (.id _) (AddMonoidHom.mul.comp (Algebra.TensorProduct.map (.id ℤ R) (algebraMap k A).toIntAlgHom).toAddMonoidHom)
    (fun r s c x => by simp [Algebra.smul_def]) c x

variable (R) in
noncomputable def extend (f : M →ₗ[k] N) : R ⊗[ℤ] M →ₗ[R ⊗[ℤ] k] R ⊗[ℤ] N where
  toFun := (f.restrictScalars ℤ).lTensor R
  map_add' := map_add _
  map_smul' := map_smul_of_tmul ((f.restrictScalars ℤ).lTensor R).toAddMonoidHom (smulAddHom (R ⊗[ℤ] k) _) (by simp)

@[simp] theorem extend_tmul (f : M →ₗ[k] N) (r : R) (x : M) : extend R f (r ⊗ₜ x) = r ⊗ₜ f x := rfl
@[simp] theorem extend_id : extend R (.id : M →ₗ[k] M) = .id := LinearMap.ext fun x => by induction x <;> simp_all
theorem extend_comp (g : N →ₗ[k] P) (f : M →ₗ[k] N) : extend R (g ∘ₗ f) = extend R g ∘ₗ extend R f :=
  LinearMap.ext fun x => by induction x <;> simp_all
@[simp] theorem extend_zero : extend R (0 : M →ₗ[k] N) = 0 := LinearMap.ext fun x => by induction x <;> simp_all
theorem extend_add (f g : M →ₗ[k] N) : extend R (f + g) = extend R f + extend R g :=
  LinearMap.ext fun x => by induction x <;> simp_all [tmul_add, add_add_add_comm]

theorem extend_injective {f : M →ₗ[k] N} (h : Injective f) : Injective (extend R f) :=
  let ⟨g, e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  LinearMap.injective_of_comp_eq_id _ (extend R g) (by rw [← extend_comp, e, extend_id])

theorem extend_surjective {f : M →ₗ[k] N} (h : Surjective f) : Surjective (extend R f) := LinearMap.lTensor_surjective R (g := f.restrictScalars ℤ) h

theorem extend_exact {f : M →ₗ[k] N} {g : N →ₗ[k] P} (h : Exact f g) : Exact (extend R f) (extend R g) := by
  have : Exact (extend R f) (extend R g.rangeRestrict) := lTensor_exact R (f := f.restrictScalars ℤ) (g := g.rangeRestrict.restrictScalars ℤ)
    (fun y => Subtype.ext_iff.trans (h y)) g.surjective_rangeRestrict
  rw [show extend R g = _ from extend_comp g.range.subtype g.rangeRestrict]
  exact this.comp_injective (extend R g.range.subtype) (extend_injective g.range.injective_subtype) (map_zero _)

open Classical in
variable (R) in
noncomputable def extendBasis (b : Basis ι k M) : Basis ι (R ⊗[ℤ] k) (R ⊗[ℤ] M) :=
  letI e := (b.repr.restrictScalars ℤ).lTensor R ≪≫ₗ finsuppRight ℤ ℤ R k ι
  .ofRepr { e.toAddEquiv with map_smul' := map_smul_of_tmul e.toAddMonoidHom (smulAddHom (R ⊗[ℤ] k) _) fun _ _ _ _ => by ext; simp [e] }

@[simp] theorem extendBasis_repr (b : Basis ι k M) (r : R) (x : M) (i : ι) : (extendBasis R b).repr (r ⊗ₜ x) i = r ⊗ₜ b.repr x i := by
  simp [extendBasis]

@[simp] theorem extendBasis_apply (b : Basis ι k M) (i : ι) : extendBasis R b i = 1 ⊗ₜ b i :=
  (extendBasis R b).ext_elem fun j => by by_cases h : i = j <;> simp [h, Algebra.TensorProduct.one_def]

instance instFreeTensorProductInt : Free (R ⊗[ℤ] k) (R ⊗[ℤ] M) := .of_basis (extendBasis R (Free.chooseBasis k M))

instance instFinitePresentationTensorProductIntOfFiniteDimensional [FiniteDimensional k M] : FinitePresentation (R ⊗[ℤ] k) (R ⊗[ℤ] M) := .of_equiv (extendBasis R (finBasis k M)).equivFun.symm

theorem dim_extend [RankRing (R ⊗[ℤ] k)] : dim (R ⊗[ℤ] k) (R ⊗[ℤ] M) = dim k M * .ofReal (rk (1 : R ⊗[ℤ] k)) := by
  rw [dim_of_basis (extendBasis R (Free.chooseBasis k M)), dim_of_basis (Free.chooseBasis k M), dim_self, dim_self]; simp [rk]

end RamanujanBound.Formal
