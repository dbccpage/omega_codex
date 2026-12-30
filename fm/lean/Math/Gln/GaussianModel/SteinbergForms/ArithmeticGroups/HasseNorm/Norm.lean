import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
namespace SteinbergForms.Hasse
open Module TensorProduct Finset
open Algebra (leftMulMatrix)
set_option linter.unusedSectionVars false

variable {F K R R' : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] {a b : F}

theorem leftMulMatrix_tmul {ι : Type} [Fintype ι] [DecidableEq ι] (e : Basis ι F K) (r : R) (x : K) :
    leftMulMatrix (Algebra.TensorProduct.basis R e) (r ⊗ₜ x) = r • (leftMulMatrix e x).map (algebraMap F R) := by
  ext i j; simp [Algebra.leftMulMatrix_eq_repr_mul]

theorem norm_map (φ : R →ₐ[F] R') (t : R ⊗[F] K) : Algebra.norm R' (Algebra.TensorProduct.map φ (.id F K) t) = φ (Algebra.norm R t) := by
  let e := finBasis F K
  rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R e), Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R' e), φ.map_det]
  congr 1
  induction t using TensorProduct.inductionOn with
  | tmul r x => ext i j; simp [leftMulMatrix_tmul]
  | add x y h k => simp only [map_add, h, k]

theorem norm_tmul (r : R) (x : K) : Algebra.norm R (r ⊗ₜ[F] x) = r ^ finrank F K * algebraMap F R (Algebra.norm F x) := by
  let e := finBasis F K
  rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R e), Algebra.norm_eq_matrix_det e, leftMulMatrix_tmul, Matrix.det_smul, RingHom.map_det]
  simp

theorem continuous_norm_sum [TopologicalSpace R] [IsTopologicalRing R] {ι : Type} [Fintype ι] (x : ι → K) :
    Continuous fun c : ι → R => Algebra.norm R (∑ i, c i ⊗ₜ[F] x i) := by
  simp only [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis R (finBasis F K)), map_sum, leftMulMatrix_tmul]
  fun_prop

theorem exists_eq_sum {ι : Type} [Fintype ι] {x : ι → K} (h : Submodule.span F (.range x) = ⊤) (t : R ⊗[F] K) : ∃ c : ι → R, ∑ i, c i ⊗ₜ x i = t := by
  induction t using TensorProduct.inductionOn with
  | tmul r y =>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (h.ge (Submodule.mem_top (x := y)))
    exact ⟨fun i => c i • r, by simp only [tmul_sum, smul_tmul]⟩
  | add _ _ h k => obtain ⟨c, rfl⟩ := h; obtain ⟨d, rfl⟩ := k; exact ⟨c + d, by simp [add_tmul, sum_add_distrib]⟩

variable (R) in
def act : Gal(K/F) →* R ⊗[F] K →ₐ[R] R ⊗[F] K where
  toFun g := Algebra.TensorProduct.map (.id R R) g.toAlgHom
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem act_tmul (g : Gal(K/F)) (r : R) (x) : act R g (r ⊗ₜ x) = r ⊗ₜ g x := rfl

theorem act_act (g h : Gal(K/F)) (t) : act R g (act R h t) = act R (g * h) t := by rw [map_mul]; rfl

theorem algebraMap_norm [IsGalois F K] (t : R ⊗[F] K) : algebraMap R _ (Algebra.norm R t) = ∏ g, act R g t := by
  classical
  let e := IsGalois.normalBasis F K
  let P : Matrix Gal(K/F) Gal(K/F) K := .of fun g h => g (e h)
  have z : P.det ≠ 0 := fun z => by
    obtain ⟨c, n, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
    exact n (funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algHom_toLinearMap F K K).comp (fun g : Gal(K/F) => g.toAlgHom)
      fun _ _ h => AlgEquiv.ext fun x => congr($h x)) c (e.ext fun i => by simpa [Matrix.vecMul, dotProduct, P] using congrFun h i)))
  let i : K →ₐ[F] R ⊗[F] K := Algebra.TensorProduct.includeRight
  have : i.mapMatrix P * (algebraMap R _).mapMatrix (leftMulMatrix (Algebra.TensorProduct.basis R e) t) = .diagonal (act R · t) * i.mapMatrix P := by
    induction t using TensorProduct.inductionOn with
    | tmul r x =>
      ext g h
      have := congr(r ⊗ₜ[F] g $(e.sum_repr (x * e h)))
      simp only [map_sum, tmul_sum, map_smul, ← smul_tmul] at this
      rw [Matrix.diagonal_mul, leftMulMatrix_tmul]
      simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
      simpa [i, P, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def, mul_comm r] using this
    | add x y h k => simp only [map_add, mul_add, h, k, ← Matrix.diagonal_add, add_mul]
  replace := congrArg Matrix.det this
  rw [Matrix.det_mul, Matrix.det_mul, ← i.map_det, ← RingHom.map_det, Matrix.det_diagonal, mul_comm, ← Algebra.norm_eq_matrix_det] at this
  exact (z.isUnit.map i).mul_right_cancel this

theorem isUnit_norm {t : R ⊗[F] K} : IsUnit (Algebra.norm R t) ↔ IsUnit t := by
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]

variable (K R) in
def IsNorm (b : F) : Prop := ∃ t : R ⊗[F] K, Algebra.norm R t = algebraMap F R b

namespace IsNorm

theorem of_pow {r : R} (h : r ^ finrank F K = algebraMap F R b) : IsNorm K R b := ⟨r ⊗ₜ 1, by simp [norm_tmul, h]⟩

theorem norm (x : K) : IsNorm K R (Algebra.norm F x) := ⟨1 ⊗ₜ x, by simp [norm_tmul]⟩

theorem one : IsNorm K R (1 : F) := ⟨1, by simp⟩

theorem mul : IsNorm K R a → IsNorm K R b → IsNorm K R (a * b) := fun ⟨s, h⟩ ⟨t, k⟩ => ⟨s * t, by simp [h, k]⟩

theorem pow (h : IsNorm K R a) (k : ℕ) : IsNorm K R (a ^ k) := have ⟨t, h⟩ := h; ⟨t ^ k, by simp [h]⟩

theorem pow_finrank (a : F) : IsNorm K R (a ^ finrank F K) := of_pow (map_pow ..).symm

theorem inv (h : IsNorm K R a) : IsNorm K R a⁻¹ := by
  obtain rfl | z := eq_or_ne a 0
  · simpa
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := F) (M := K)).ne'
  convert (h.pow k).mul (pow_finrank (K := K) a⁻¹)
  rw [e, pow_succ, ← mul_assoc, ← mul_pow]; simp [z]

theorem div (h : IsNorm K R a) (k : IsNorm K R b) : IsNorm K R (a / b) := div_eq_mul_inv a b ▸ h.mul k.inv

theorem map (h : IsNorm K R a) (φ : R →ₐ[F] R') : IsNorm K R' a := have ⟨t, h⟩ := h; ⟨_, (norm_map φ t).trans (by simp [h])⟩

end IsNorm

structure Generates (σ : Gal(K/F)) (n : ℕ) : Prop where
  finrank_eq : finrank F K = n
  orderOf_eq : orderOf σ = n

namespace Generates
variable {σ : Gal(K/F)} {n : ℕ} (h : Generates σ n)
include h

theorem pos : 0 < n := h.1 ▸ finrank_pos

theorem card : Nat.card Gal(K/F) = n := le_antisymm (by rw [← h.1, Nat.card_eq_fintype_card]; exact AlgEquiv.card_le) (h.2 ▸ orderOf_le_card)

theorem isGalois : IsGalois F K := .of_card_aut_eq_finrank F K (h.card.trans h.1.symm)

theorem pow_eq : σ ^ n = 1 := h.2 ▸ pow_orderOf_eq_one σ

theorem bijective : Function.Bijective fun i : Fin n => σ ^ i.1 := Function.Injective.bijective_of_nat_card_le
  (fun i j e => Fin.ext (pow_injOn_Iio_orderOf (by simp [h.2]) (by simp [h.2]) e)) (by rw [h.card]; simp)

theorem mem (g) : g ∈ Subgroup.zpowers σ := have ⟨i, e⟩ := h.bijective.2 g; ⟨i.1, by simpa using e⟩

theorem isCyclic : IsCyclic Gal(K/F) := ⟨σ, h.mem⟩

theorem prod {A : Type*} [CommMonoid A] (f : Gal(K/F) → A) : ∏ i ∈ range n, f (σ ^ i) = ∏ g, f g := (prod_range _).trans (h.bijective.prod_comp f)

theorem fixed {x : K} (e : σ x = x) : ∃ a, algebraMap F K a = x :=
  have := h.isGalois
  (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun g => smul_eq_self_of_mem_zpowers (h.mem g) (a := x) e

end Generates
end SteinbergForms.Hasse
