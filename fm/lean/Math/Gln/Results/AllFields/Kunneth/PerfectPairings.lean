import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

set_option autoImplicit false

noncomputable section

open TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Base

variable {F : Type} (K : Type) [Field F] [Field K] [Algebra F K] {A B C C' D D' P : Type} [AddCommMonoid A] [Module F A] [AddCommMonoid B] [Module F B] [AddCommMonoid C] [Module F C]
  [AddCommMonoid C'] [Module F C'] [AddCommMonoid D] [Module F D] [AddCommMonoid D'] [Module F D'] [AddCommMonoid P] [Module F P]

def fn (t : A →ₗ[F] F) : K ⊗[F] A →ₗ[K] K := (AlgebraTensorModule.rid F K K).toLinearMap ∘ₗ t.baseChange K

variable {K}

@[simp] theorem fn_tmul (t : A →ₗ[F] F) (a : K) (x : A) : fn K t (a ⊗ₜ x) = t x • a := rfl

theorem ext₂ {Q : Type} [AddCommMonoid Q] [Module K Q] {f g : K ⊗[F] A →ₗ[K] K ⊗[F] B →ₗ[K] Q} (e : ∀ a b x y, f (a ⊗ₜ x) (b ⊗ₜ y) = g (a ⊗ₜ x) (b ⊗ₜ y)) (x y) : f x y = g x y := by
  induction x with
  | add _ _ h h' => simp [h, h']
  | tmul a x => induction y with
    | add _ _ h h' => simp [h, h']
    | tmul b y => exact e a b x y

section

variable {m : LinearMap.BilinMap F C D} {m' : LinearMap.BilinMap F C' D'} {u : A →ₗ[F] C} {w : B →ₗ[F] C} {u' : A →ₗ[F] C'} {w' : B →ₗ[F] C'}

theorem mul_congr {t : D →ₗ[F] P} {t' : D' →ₗ[F] P} (e : ∀ x y, t (m (u x) (w y)) = t' (m' (u' x) (w' y))) (x : K ⊗[F] A) (y : K ⊗[F] B) :
    t.baseChange K (m.baseChange K (u.baseChange K x) (w.baseChange K y)) = t'.baseChange K (m'.baseChange K (u'.baseChange K x) (w'.baseChange K y)) :=
  ext₂ (f := ((m.baseChange K).compl₁₂ (u.baseChange K) (w.baseChange K)).compr₂ (t.baseChange K))
    (g := ((m'.baseChange K).compl₁₂ (u'.baseChange K) (w'.baseChange K)).compr₂ (t'.baseChange K)) (fun a b x y => congrArg ((a * b) ⊗ₜ[F] ·) (e x y)) x y

theorem fn_congr {t : D →ₗ[F] F} {t' : D' →ₗ[F] F} (e : ∀ x y, t (m (u x) (w y)) = t' (m' (u' x) (w' y))) (x : K ⊗[F] A) (y : K ⊗[F] B) :
    fn K t (m.baseChange K (u.baseChange K x) (w.baseChange K y)) = fn K t' (m'.baseChange K (u'.baseChange K x) (w'.baseChange K y)) :=
  congrArg (AlgebraTensorModule.rid F K K) (mul_congr e x y)

theorem map_mul {a : C →ₗ[F] C'} {b : D →ₗ[F] D'} (e : ∀ x y, b (m x y) = m' (a x) (a y)) (x y : K ⊗[F] C) :
    b.baseChange K (m.baseChange K x y) = m'.baseChange K (a.baseChange K x) (a.baseChange K y) := by
  simpa using mul_congr (u := .id) (w := .id) (t' := .id) e x y

theorem adjoint {t : D →ₗ[F] F} {t' : D' →ₗ[F] F} {a : C' →ₗ[F] C} {b : C →ₗ[F] C'} (e : ∀ x y, t (m (a x) y) = t' (m' x (b y))) (x : K ⊗[F] C') (y : K ⊗[F] C) :
    fn K t (m.baseChange K (a.baseChange K x) y) = fn K t' (m'.baseChange K x (b.baseChange K y)) := by
  simpa using fn_congr (w := .id) (u' := .id) e x y

theorem fn_mul {t : D →ₗ[F] F} {s : A →ₗ[F] F} {s' : B →ₗ[F] F} (e : ∀ x y, t (m (u x) (w y)) = s x * s' y) (x : K ⊗[F] A) (y : K ⊗[F] B) :
    fn K t (m.baseChange K (u.baseChange K x) (w.baseChange K y)) = fn K s x * fn K s' y :=
  ext₂ (f := ((m.baseChange K).compl₁₂ (u.baseChange K) (w.baseChange K)).compr₂ (fn K t)) (g := (LinearMap.mul K K).compl₁₂ (fn K s) (fn K s'))
    (fun a b x y => (congrArg (· • (a * b)) (e x y)).trans (smul_mul_smul_comm _ _ _ _).symm) x y

theorem lift_eq : TensorProduct.lift ((m.baseChange K).compl₁₂ (u.baseChange K) (w.baseChange K)) =
    (TensorProduct.lift (m.compl₁₂ u w)).baseChange K ∘ₗ (AlgebraTensorModule.distribBaseChange F K A B).symm.toLinearMap :=
  TensorProduct.ext (LinearMap.ext₂ (ext₂ fun a b x y => by simp))

theorem injective {f : A →ₗ[F] B} (h : Function.Injective f) : Function.Injective (f.baseChange K) := Module.Flat.lTensor_preserves_injective_linearMap f h

theorem bijective {f : A →ₗ[F] B} (h : Function.Bijective f) : Function.Bijective (f.baseChange K) := ⟨injective h.1, LinearMap.baseChange_surjective K h.2⟩

theorem lift_surjective (h : Function.Surjective (TensorProduct.lift (m.compl₁₂ u w))) :
    Function.Surjective (TensorProduct.lift ((m.baseChange K).compl₁₂ (u.baseChange K) (w.baseChange K))) := by
  rw [lift_eq]
  exact (LinearMap.baseChange_surjective K h).comp (LinearEquiv.surjective _)

theorem lift_bijective (h : Function.Bijective (TensorProduct.lift (m.compl₁₂ u w))) :
    Function.Bijective (TensorProduct.lift ((m.baseChange K).compl₁₂ (u.baseChange K) (w.baseChange K))) := by
  rw [lift_eq]
  exact (bijective h).comp (LinearEquiv.bijective _)

theorem separating {I : Type} (f : I → A →ₗ[F] F) (h : ∀ x, (∀ y, f y x = 0) → x = 0) (x : K ⊗[F] A) (hx : ∀ y, fn K (f y) x = 0) : x = 0 := by
  classical
  have key (y i) (x : K ⊗[F] A) : f y (equivFinsuppOfBasisLeft (Module.Basis.ofVectorSpace F K) x i) = (Module.Basis.ofVectorSpace F K).repr (fn K (f y) x) i := by
    induction x with
    | add _ _ h h' => simp only [map_add, Finsupp.add_apply, h, h']
    | tmul a x => simp [mul_comm]
  refine (equivFinsuppOfBasisLeft (Module.Basis.ofVectorSpace F K)).map_eq_zero_iff.1 (Finsupp.ext fun i => h _ fun y => ?_)
  rw [key, hx, map_zero, Finsupp.zero_apply]

theorem left {t : D →ₗ[F] F} (h : ∀ x, (∀ y, t (m x y) = 0) → x = 0) (x : K ⊗[F] C) (hx : ∀ y, fn K t (m.baseChange K x y) = 0) : x = 0 := by
  refine separating (fun y => t ∘ₗ m.flip y) h x fun y => Eq.trans ?_ (hx (1 ⊗ₜ y))
  clear hx
  induction x with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a x => simp

theorem right {t : D →ₗ[F] F} (h : ∀ x, (∀ y, t (m y x) = 0) → x = 0) (x : K ⊗[F] C) (hx : ∀ y, fn K t (m.baseChange K y x) = 0) : x = 0 := by
  refine separating (fun y => t ∘ₗ m y) h x fun y => Eq.trans ?_ (hx (1 ⊗ₜ y))
  clear hx
  induction x with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul a x => simp

end

variable {m : LinearMap.BilinMap F A A}

theorem assoc (e : ∀ x y z, m (m x y) z = m x (m y z)) (x y z : K ⊗[F] A) : m.baseChange K (m.baseChange K x y) z = m.baseChange K x (m.baseChange K y z) := by
  induction y with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul c y =>
    exact ext₂ (f := m.baseChange K ∘ₗ (m.baseChange K).flip (c ⊗ₜ y)) (g := (m.baseChange K).compl₂ (m.baseChange K (c ⊗ₜ y))) (fun a b x z => by simp [e, mul_assoc]) x z

theorem unit {o : A} (e : ∀ x, m o x = x ∧ m x o = x) (x : K ⊗[F] A) : m.baseChange K (1 ⊗ₜ o) x = x ∧ m.baseChange K x (1 ⊗ₜ o) = x := by
  induction x with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', and_self]
  | tmul a x => simp [e]

end MainClauses.ArithmeticGeometry.Chow.Tensor.Base
