import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.TraceInvolutionAlgebra
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Casimir
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.NonstandardField

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Filter TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O]

structure Hull (T : Traced ℓ O) (I : Index) extends StarField ℓ I where
  E : Type
  [ring : Ring E]
  [algebra : Algebra K E]
  A : Frob K E
  π : (I → O) →+* E
  π_eq_zero {x} : π x = 0 ↔ Null ℓ x
  π_smul (t : I → ℤ_[ℓ]) (x : I → O) : (π fun i => t i • x i) = θ t • π x
  θ_tr (x : I → O) : (θ fun i => T.tr (x i)) = A.tr (π x)
  proj_involution (x : I → O) : (π fun i => T.dag (x i)) = A.dag (π x)
  rank : Module.finrank K E = Module.finrank ℤ_[ℓ] O
  D : T.Dual
  fixed : A.IsDual (fun k => π fun _ => D.a k) fun k => (D.N : K)⁻¹ • π fun _ => D.b k

attribute [instance] Hull.ring Hull.algebra

instance (T : Traced ℓ O) (I : Index) : Nonempty (Hull T I) := by
  have := T.free
  have := T.finite
  obtain ⟨X⟩ : Nonempty (StarField ℓ I) := inferInstance
  obtain ⟨D⟩ := T.nonempty_dual
  obtain ⟨_, alg⟩ : ∃ _ : Algebra ℤ_[ℓ] X.K, ∀ c, (X.θ fun _ => c) = algebraMap _ _ c :=
    ⟨(X.θ.comp (Pi.constRingHom _ _)).toAlgebra, fun _ => rfl⟩
  let b := Module.finBasis ℤ_[ℓ] O
  let bE := b.baseChange X.K
  obtain ⟨π, hπ⟩ : ∃ π : (I → O) → X.K ⊗[ℤ_[ℓ]] O, ∀ x k, bE.repr (π x) k = X.θ fun i => b.repr (x i) k :=
    ⟨fun x => bE.equivFun.symm fun k => X.θ fun i => b.repr (x i) k, fun x => congrFun (bE.equivFun.apply_symm_apply _)⟩
  have add (x y : I → O) : (π fun i => x i + y i) = π x + π y := bE.ext_elem fun k => by simp [hπ, hom_add]
  have smul (t : I → ℤ_[ℓ]) (x : I → O) : (π fun i => t i • x i) = X.θ t • π x := bE.ext_elem fun k => by simp [hπ, hom_mul]
  have const (x : O) : (π fun _ => x) = 1 ⊗ₜ x := bE.ext_elem fun k => by
    rw [hπ, alg]; simp [bE, Algebra.algebraMap_eq_smul_one]
  have ind (P : (I → O) → Prop) (c : ∀ x, P fun _ => x)
      (s : ∀ (t : I → ℤ_[ℓ]) x y, P x → P y → P fun i => t i • x i + y i) (x) : P x := by
    have (u : Finset _) : P fun i => ∑ k ∈ u, b.repr (x i) k • b k := by
      induction u using Finset.induction_on with
      | empty => exact c _
      | insert k u no ih => simpa only [Finset.sum_insert no] using s _ _ _ (c _) ih
    simpa using this .univ
  have mul : ∀ x y : I → O, (π fun i => x i * y i) = π x * π y :=
    ind _ (fun x => ind _ (by simp [const]) fun t y z h k => by simp only [mul_add, mul_smul_comm, add, smul, h, k])
      fun t x y h k z => by simp only [add_mul, smul_mul_assoc, add, smul, h, k]
  let tr : X.K ⊗[ℤ_[ℓ]] O →ₗ[X.K] X.K := (Algebra.linearMap _ _ ∘ₗ T.tr).liftBaseChange X.K
  have tr_mk (c x) : tr (c ⊗ₜ x) = c * algebraMap _ _ (T.tr x) := rfl
  let A : Frob X.K (X.K ⊗[ℤ_[ℓ]] O) :=
    { tr := tr
      dag := T.dag.baseChange X.K
      comm x y := by
        induction x with
        | add _ _ h k => simp only [add_mul, mul_add, map_add, h, k]
        | tmul c x => induction y with
          | add _ _ h k => simp only [add_mul, mul_add, map_add, h, k]
          | tmul d y => simp [tr_mk, mul_comm c, T.comm x]
      daggerMul x y := by
        induction x with
        | add _ _ h k => simp only [add_mul, mul_add, map_add, h, k]
        | tmul c x => induction y with
          | add _ _ h k => simp only [add_mul, mul_add, map_add, h, k]
          | tmul d y => simp [mul_comm c, T.daggerMulRev]
      daggerDagger x := by induction x <;> simp [*, T.daggerInvolutive]
      trace_involution₂ x := by induction x <;> simp [*, T.trace_involution₂]
      r := D.r
      α k := π fun _ => D.a k
      β k := (D.N : X.K)⁻¹ • π fun _ => D.b k
      expand x := by
        induction x with
        | add _ _ h k => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, h, k]
        | tmul c x =>
          have ne : (D.N : X.K) ≠ 0 := by exact_mod_cast D.pos.ne'
          have := congrArg (((D.N : X.K)⁻¹ * c) ⊗ₜ[ℤ_[ℓ]] ·) (D.expand x)
          simp only [tmul_sum, ← smul_tmul, zsmul_eq_mul (_ * c), mul_inv_cancel_left₀ ne] at this
          refine (Finset.sum_congr rfl fun k _ => ?_).trans this
          simp only [const, Algebra.TensorProduct.tmul_mul_tmul, tr_mk, smul_tmul']
          simp [Algebra.smul_def, mul_comm] }
  refine ⟨{ toStarField := X, E := _, A := A, π := RingHom.mk' ⟨⟨π, const 1⟩, mul⟩ add, π_eq_zero := fun {x} => ?_
            π_smul := smul, θ_tr := ?_, proj_involution := ?_, rank := Module.finrank_baseChange, D := D, fixed := A.isDual }⟩
  · change π x = 0 ↔ _
    simp only [null_iff b, ← X.θ_eq_zero, ← hπ, bE.ext_elem_iff, map_zero, Finsupp.zero_apply]
  · change ∀ x, _ = tr (π x)
    exact ind _ (by simp [const, tr_mk, alg]) fun t x y h k => by simp [add, smul, hom_add, hom_mul, h, k]
  · change ∀ x, π _ = T.dag.baseChange X.K (π x)
    exact ind _ (by simp [const]) fun t x y h k => by simp [add, smul, h, k]

namespace Hull
variable {T : Traced ℓ O} {I : Index} (X : Hull T I) {ι κ : Type}

theorem π_zsmul (m : I → ℤ) (x : I → O) : (X.π fun i => m i • x i) = X.ζ m • X.π x := by
  simp only [← Int.cast_smul_eq_zsmul ℤ_[ℓ], π_smul, X.θ_int]

theorem π_int (m : I → ℤ) : (X.π fun i => m i) = algebraMap _ _ (X.ζ m) := by
  simpa [Algebra.algebraMap_eq_smul_one] using X.π_zsmul m 1

theorem mat_π_int (f : I → Matrix ι κ ℤ) : (mat X.π fun i => intMat O (f i)) = (mat X.ζ f).map (algebraMap _ _) :=
  Matrix.ext fun _ _ => X.π_int _

theorem mat_π_smul (t : I → ℤ_[ℓ]) (x : I → Matrix ι κ O) : (mat X.π fun i => t i • x i) = X.θ t • mat X.π x :=
  Matrix.ext fun _ _ => X.π_smul ..

theorem mat_π_zsmul (m : I → ℤ) (x : I → Matrix ι κ O) : (mat X.π fun i => m i • x i) = X.ζ m • mat X.π x :=
  Matrix.ext fun _ _ => X.π_zsmul ..

theorem mat_π_eq [Finite ι] [Finite κ] {x y : I → Matrix ι κ O} : mat X.π x = mat X.π y ↔ Null ℓ fun i => x i - y i := by
  rw [← sub_eq_zero, ← mat_sub]
  simp only [null_matrix, ← Matrix.ext_iff, mat_apply, Matrix.zero_apply, X.π_eq_zero]

theorem mat_app (x : I → Matrix ι ι O) (a : I → O) : (mat X.θ fun i => T.app (x i) (a i)) = X.A.app (mat X.π x) (X.π a) :=
  Matrix.ext fun k l => (X.θ_tr _).trans (congrArg _ (hom_mul X.π a (x · k l)))

theorem θ_form [Fintype ι] (x y : I → Matrix ι ι O) :
    (X.θ fun i => T.form (x i) (y i)) = X.A.tr (mat X.π x * mat X.π y).trace := by
  simp only [Traced.form, θ_tr, hom_trace, mat_mul]

theorem mat_dagger [Fintype ι] [DecidableEq ι] (ψ : I → Matrix ι ι ℤ) (x : I → Matrix ι ι O) :
    (mat X.π fun i => T.dagger (ψ i) (x i)) =
      (mat X.ζ fun i => (ψ i)⁻¹).map (algebraMap _ X.E) * (mat X.π x)ᵀ.map X.A.dag * (mat X.ζ ψ).map (algebraMap _ X.E) := by
  simp only [Traced.dagger, mat_mul, mat_π_int]
  congr 2
  exact Matrix.ext fun _ _ => X.proj_involution _

instance : Nontrivial X.E := by
  refine ⟨1, 0, fun e => ?_⟩
  have := T.nontrivial
  refine one_ne_zero (T.nondeg 1 fun y => ?_)
  have : (X.θ fun _ => T.tr (1 * y)) = 0 := by rw [θ_tr, hom_mul, hom_one, e, zero_mul, map_zero]
  by_contra ne
  obtain ⟨i, h⟩ := (X.θ_eq_zero.1 this _ (.const ((T.tr (1 * y)).valuation + 1))).exists
  have := (PadicInt.mem_span_pow_iff_le_valuation _ ne _).1 (Ideal.mem_span_singleton.2 (mem_mults_iff.1 h))
  omega

end Hull
end ShtukaTheory.Abelian.Order
