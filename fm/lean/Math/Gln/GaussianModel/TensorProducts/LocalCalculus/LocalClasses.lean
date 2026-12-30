import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Operations

noncomputable section
namespace GaussianTensorProducts
open NNReal Finset

variable {P P' : Type} {A : Type*}

variable (P) in
def Poly : Type := SymmetricAlgebra ℂ (P → ℂ)

instance instCommRingPoly : CommRing (Poly P) := inferInstanceAs (CommRing (SymmetricAlgebra ℂ (P → ℂ)))
instance : Algebra ℂ (Poly P) := inferInstanceAs (Algebra ℂ (SymmetricAlgebra ℂ (P → ℂ)))

def Poly.of : (P → ℂ) →ₗ[ℂ] Poly P := SymmetricAlgebra.ι ℂ (P → ℂ)

def Poly.lift {B : Type*} [CommRing B] [Algebra ℂ B] (f : (P → ℂ) →ₗ[ℂ] B) : Poly P →ₐ[ℂ] B := SymmetricAlgebra.lift f

@[simp] theorem Poly.lift_of {B : Type*} [CommRing B] [Algebra ℂ B] (f : (P → ℂ) →ₗ[ℂ] B) (u) : Poly.lift f (Poly.of u) = f u :=
  SymmetricAlgebra.lift_ι_apply f u

@[elab_as_elim] theorem Poly.induction {M : Poly P → Prop} (const : ∀ c, M (algebraMap ℂ _ c)) (of : ∀ u, M (Poly.of u))
    (mul : ∀ x y, M x → M y → M (x * y)) (add : ∀ x y, M x → M y → M (x + y)) (x) : M x := SymmetricAlgebra.induction ℂ _ const of mul add x

variable (P) in
abbrev Loc : Type := P → ℝ≥0 → Poly P

def poly : Poly P →ₐ[ℂ] Loc P := (Pi.constAlgHom ℂ P _).comp (Pi.constAlgHom ℂ ℝ≥0 _)

def divisorCondition (u : P → ℂ) : Loc P := poly (Poly.of u)

def dv (u : P → ℝ) : Loc P := divisorCondition fun p => u p

def lab (w : P → ℂ) : Loc P := fun p _ => algebraMap ℂ _ (w p)

def cut (U : P → ℝ) : Loc P := fun p s => if s < U p then 1 else 0

variable {u v U V : P → ℝ} {w w' : P → ℂ} {X Y : Loc P}

@[simp] theorem poly_apply (η : Poly P) (p s) : poly η p s = η := rfl
@[simp] theorem complexDivisor_apply (p s) : divisorCondition w p s = Poly.of w := rfl
@[simp] theorem divisor_apply₂ (p s) : dv u p s = Poly.of fun p => (u p : ℂ) := rfl
@[simp] theorem label_apply₂ (p s) : lab w p s = algebraMap ℂ _ (w p) := rfl
theorem cut_apply (p s) : cut U p s = if s < U p then 1 else 0 := rfl

@[simp] theorem complexDivisor_zero : divisorCondition (fun _ : P => 0) = 0 := (poly.toLinearMap ∘ₗ Poly.of).map_zero
theorem complexDivisor_add (w w' : P → ℂ) : divisorCondition (fun p => w p + w' p) = divisorCondition w + divisorCondition w' := (poly.toLinearMap ∘ₗ Poly.of).map_add w w'
theorem complexDivisor_sub (w w' : P → ℂ) : divisorCondition (fun p => w p - w' p) = divisorCondition w - divisorCondition w' := (poly.toLinearMap ∘ₗ Poly.of).map_sub w w'
theorem complexDivisor_neg (w : P → ℂ) : divisorCondition (fun p => -w p) = -divisorCondition w := (poly.toLinearMap ∘ₗ Poly.of).map_neg w
theorem complexDivisor_mul (c : ℂ) (w : P → ℂ) : divisorCondition (fun p => c * w p) = c • divisorCondition w := (poly.toLinearMap ∘ₗ Poly.of).map_smul c w
theorem complexDivisor_sum (s : Finset A) (w : A → P → ℂ) : divisorCondition (fun p => ∑ a ∈ s, w a p) = ∑ a ∈ s, divisorCondition (w a) := by
  rw [← sum_fn]; exact map_sum (poly.toLinearMap ∘ₗ Poly.of) w s
@[simp] theorem complexDivisor_ofReal (u : P → ℝ) : divisorCondition (fun p => (u p : ℂ)) = dv u := rfl

theorem derivative_congr (h : ∀ p, u p = v p) : dv u = dv v := congrArg _ (funext h)
@[simp] theorem divisor_zero₃ : dv (fun _ : P => 0) = 0 := complexDivisor_zero
theorem divisor_add₂ (u v : P → ℝ) : dv (fun p => u p + v p) = dv u + dv v := by simp only [dv, Complex.ofReal_add, complexDivisor_add]
theorem divisor_sub₂ (u v : P → ℝ) : dv (fun p => u p - v p) = dv u - dv v := by simp only [dv, Complex.ofReal_sub, complexDivisor_sub]
theorem divisor_neg₂ (u : P → ℝ) : dv (fun p => -u p) = -dv u := by simp only [dv, Complex.ofReal_neg, complexDivisor_neg]
theorem divisor_const_mul (c : ℝ) (u : P → ℝ) : dv (fun p => c * u p) = (c : ℂ) • dv u := by simp only [dv, Complex.ofReal_mul, complexDivisor_mul]
theorem divisor_sum (s : Finset A) (u : A → P → ℝ) : dv (fun p => ∑ a ∈ s, u a p) = ∑ a ∈ s, dv (u a) := by simp only [dv, Complex.ofReal_sum, complexDivisor_sum]

theorem dvc_eq_dv_re_add_I_smul_dv_im (w : P → ℂ) : divisorCondition w = dv (fun p => (w p).re) + Complex.I • dv fun p => (w p).im := by
  rw [dv, dv, ← complexDivisor_mul, ← complexDivisor_add]; simp [mul_comm Complex.I]

@[simp] theorem label_zero₂ : lab (fun _ : P => 0) = 0 := by ext; simp
@[simp] theorem label_one₂ : lab (fun _ : P => 1) = 1 := by ext; simp
theorem label_const₂ (c : ℂ) : lab (fun _ : P => c) = algebraMap ℂ _ c := rfl
theorem label_add₂ (w w' : P → ℂ) : lab (fun p => w p + w' p) = lab w + lab w' := by ext; simp
theorem label_sub₂ (w w' : P → ℂ) : lab (fun p => w p - w' p) = lab w - lab w' := by ext; simp
theorem label_neg₂ (w : P → ℂ) : lab (fun p => -w p) = -lab w := by ext; simp
theorem label_mul₃ (w w' : P → ℂ) : lab (fun p => w p * w' p) = lab w * lab w' := by ext; simp
theorem label_const_mul (c : ℂ) (w : P → ℂ) : lab (fun p => c * w p) = c • lab w := by rw [label_mul₃, label_const₂, Algebra.smul_def]
theorem label_sum (s : Finset A) (w : A → P → ℂ) : lab (fun p => ∑ a ∈ s, w a p) = ∑ a ∈ s, lab (w a) := by ext; simp
theorem label_prod (s : Finset A) (w : A → P → ℂ) : lab (fun p => ∏ a ∈ s, w a p) = ∏ a ∈ s, lab (w a) := by ext; simp

theorem cut_congr (h : ∀ p, U p = V p) : cut U = cut V := congrArg _ (funext h)
@[simp] theorem cut_zero : cut (fun _ : P => 0) = 0 := by ext; simp [cut]
theorem cut_min (U V : P → ℝ) : cut (fun p => min (U p) (V p)) = cut U * cut V := by
  ext; simp only [cut, Pi.mul_apply, lt_min_iff]; split_ifs <;> simp_all
@[simp] theorem cut_mul_self (U : P → ℝ) : cut U * cut U = cut U := by simp [← cut_min]
theorem cut_mul_of_le (h : ∀ p, U p ≤ V p) : cut U * cut V = cut U := by simp [← cut_min, h]

inductive Step : Loc P → Prop
  | lab (w : P → ℂ) : Step (lab w)
  | cut (U : P → ℝ) : Step (cut U)
  | poly (η) : Step (poly η)
  | add {X Y : Loc P} : Step X → Step Y → Step (X + Y)
  | mul {X Y : Loc P} : Step X → Step Y → Step (X * Y)

variable (P) in
def steps : Subalgebra ℂ (Loc P) := { carrier := {X | Step X}, mul_mem' := .mul, add_mem' := .add, algebraMap_mem' _ := Step.lab _ }

namespace Step
protected theorem divisorCondition (w : P → ℂ) : Step (divisorCondition w) := .poly _
protected theorem dv (u : P → ℝ) : Step (dv u) := .poly _
protected theorem zero : Step (0 : Loc P) := (steps P).zero_mem
protected theorem one : Step (1 : Loc P) := (steps P).one_mem
protected theorem algebraMap (c : ℂ) : Step (algebraMap ℂ (Loc P) c) := .lab _
protected theorem natCast (k : ℕ) : Step (k : Loc P) := (steps P).natCast_mem k
protected theorem ofNat (k : ℕ) [k.AtLeastTwo] : Step (ofNat(k) : Loc P) := .natCast k
protected theorem neg : Step X → Step (-X) := (steps P).neg_mem
protected theorem sub : Step X → Step Y → Step (X - Y) := (steps P).sub_mem
protected theorem pow (h : Step X) (k : ℕ) : Step (X ^ k) := (steps P).pow_mem h k
protected theorem smul (h : Step X) (c : ℂ) : Step (c • X) := (steps P).smul_mem h c
protected theorem sum {s : Finset A} {X : A → Loc P} : (∀ a ∈ s, Step (X a)) → Step (∑ a ∈ s, X a) := (steps P).sum_mem
protected theorem prod {s : Finset A} {X : A → Loc P} : (∀ a ∈ s, Step (X a)) → Step (∏ a ∈ s, X a) := (steps P).prod_mem
end Step

def Homog (k : ℕ) (X : Loc P) : Prop := ∀ p s, X p s ∈ LinearMap.range (Poly.of (P := P)) ^ k

namespace Homog
variable {j k : ℕ}
protected theorem zero : Homog k (0 : Loc P) := fun _ _ => zero_mem _
protected theorem lab (w : P → ℂ) : Homog 0 (lab w) := fun _ _ => Submodule.algebraMap_mem _
protected theorem one : Homog 0 (1 : Loc P) := label_one₂ (P := P) ▸ .lab _
protected theorem cut (U : P → ℝ) : Homog 0 (cut U) := fun p s => by unfold cut; split_ifs; exacts [Homog.one p s, zero_mem _]
protected theorem divisorCondition (w : P → ℂ) : Homog 1 (divisorCondition w) := fun _ _ => by simp
protected theorem dv (u : P → ℝ) : Homog 1 (dv u) := .divisorCondition _
protected theorem add (a : Homog k X) (b : Homog k Y) : Homog k (X + Y) := fun p s => add_mem (a p s) (b p s)
protected theorem sub (a : Homog k X) (b : Homog k Y) : Homog k (X - Y) := fun p s => sub_mem (a p s) (b p s)
protected theorem neg (a : Homog k X) : Homog k (-X) := fun p s => neg_mem (a p s)
protected theorem smul (a : Homog k X) (c : ℂ) : Homog k (c • X) := fun p s => Submodule.smul_mem _ c (a p s)
protected theorem mul (a : Homog j X) (b : Homog k Y) : Homog (j + k) (X * Y) := fun p s => by
  rw [pow_add]; exact Submodule.mul_mem_mul (a p s) (b p s)
protected theorem cast (a : Homog j X) (e : j = k) : Homog k X := e ▸ a
protected theorem sum {s : Finset A} {X : A → Loc P} (h : ∀ a ∈ s, Homog k (X a)) : Homog k (∑ a ∈ s, X a) :=
  sum_induction _ _ (fun _ _ => .add) .zero h
protected theorem prod {s : Finset A} {X : A → Loc P} {k : A → ℕ} (h : ∀ a, Homog (k a) (X a)) : Homog (∑ a ∈ s, k a) (∏ a ∈ s, X a) := by
  induction s using cons_induction with
  | empty => exact .one
  | cons a s _ ih => rw [sum_cons, prod_cons]; exact (h a).mul ih
protected theorem pow (a : Homog 1 X) (k : ℕ) : Homog k (X ^ k) := by simpa using Homog.prod (s := range k) fun _ => a
end Homog

def Loc.pull (f : P' → P) : Loc P →ₐ[ℂ] Loc P' := AlgHom.pi fun p => AlgHom.pi fun s =>
  (Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ f)).comp ((Pi.evalAlgHom ℂ (fun _ => Poly P) s).comp (Pi.evalAlgHom ℂ (fun _ => ℝ≥0 → Poly P) (f p)))

theorem Loc.pull_apply (f : P' → P) (p s) : Loc.pull f X p s = Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ f) (X (f p) s) := rfl
@[simp] theorem Loc.pull_complexDivisor (f : P' → P) : Loc.pull f (divisorCondition w) = divisorCondition fun p => w (f p) := by ext; rw [Loc.pull_apply, complexDivisor_apply, Poly.lift_of]; rfl
@[simp] theorem Loc.pullback_divisor (f : P' → P) : Loc.pull f (dv u) = dv fun p => u (f p) := Loc.pull_complexDivisor f
@[simp] theorem Loc.pull_label₂ (f : P' → P) : Loc.pull f (lab w) = lab fun p => w (f p) := by ext; simp [Loc.pull_apply]
@[simp] theorem Loc.pull_cut (f : P' → P) : Loc.pull f (cut U) = cut fun p => U (f p) := by ext; simp [Loc.pull_apply, cut]

def Poly.conj : Poly P →+* Poly P :=
  let f := (algebraMap ℂ (Poly P)).comp (starRingEnd ℂ)
  let g : (P → ℂ) →+ Poly P := .mk' (fun u => Poly.of (star u)) fun _ _ => by simp
  have h (c : ℂ) (u) : g (c • u) = f c * g u := by simp only [g, AddMonoidHom.mk'_apply, star_smul, map_smul]; exact Algebra.smul_def ..
  let i := f.toAlgebra
  @AlgHom.toRingHom ℂ _ _ _ _ _ (_) i (@Poly.lift P _ _ i (@LinearMap.mk _ _ _ _ _ _ _ _ _ _ i.toModule g.toAddHom h))

@[simp] theorem Poly.conj_of (u : P → ℂ) : Poly.conj (Poly.of u) = Poly.of (star u) := @Poly.lift_of P _ _ (_) _ u
@[simp] theorem Poly.conj_algebraMap (c : ℂ) : Poly.conj (algebraMap ℂ (Poly P) c) = algebraMap ℂ _ (starRingEnd ℂ c) :=
  @AlgHom.commutes ℂ _ _ _ _ _ (_) (_) _ c

def Loc.conj : Loc P →+* Loc P := (Poly.conj.compLeft ℝ≥0).compLeft P

theorem Loc.conj_apply (p s) : Loc.conj X p s = Poly.conj (X p s) := rfl
@[simp] theorem Loc.conj_complexDivisor : Loc.conj (divisorCondition w) = divisorCondition fun p => starRingEnd ℂ (w p) := by ext; exact Poly.conj_of _
@[simp] theorem Loc.conj_divisor : Loc.conj (dv u) = dv u := by rw [dv, Loc.conj_complexDivisor]; simp
@[simp] theorem Loc.conj_label : Loc.conj (lab w) = lab fun p => starRingEnd ℂ (w p) := by ext; exact Poly.conj_algebraMap _
@[simp] theorem Loc.conj_cut : Loc.conj (cut U) = cut U := by ext; simp [Loc.conj_apply, cut]
@[simp] theorem Loc.conj_smul (c : ℂ) : Loc.conj (c • X) = starRingEnd ℂ c • Loc.conj X := by
  simp only [Algebra.smul_def, ← label_const₂, map_mul, Loc.conj_label]

end GaussianTensorProducts
