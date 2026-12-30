import Gln.GaussianModel.QuaternionForms.Length.GaugeConstruction
import Gln.GaussianModel.QuaternionForms.Rings.RightIdeal
import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MulOpposite MeasureTheory Matrix
open scoped ENNReal Pointwise

namespace Gauge
variable {Λ A B : Type} [Ring Λ] [Ring A] [Ring B]

instance instZero : Zero (Gauge Λ) := ⟨fun _ _ => 0, by simp, by simp, by simp, by simp⟩

open Classical in
irreducible_def ofFun (ℓ : Λ → ℝ≥0∞) : Gauge Λ := if g : Build.Good ℓ then g.gauge else 0

def along (G : Gauge Aᵐᵒᵖ) (φ : A →+* B) : Gauge Bᵐᵒᵖ := G.comap φ.op

variable (G : Gauge Aᵐᵒᵖ) (a : A) (I J : RIdeal A)

theorem smul_left : G (a • I) J = G I (J.colon a) := G.map_left (DistribSMul.toLinearMap Aᵐᵒᵖ A a) I J
theorem img_left : G (img a) I = G ⊤ (I.colon a) := by rw [← smul_left, ← img_one, smul_img, mul_one]
theorem smul_le : G (a • I) (a • J) ≤ G I J := G.map_le ..

theorem along_eq_pull {φ : A →+* B} {I J : RIdeal B} (l : J ≤ I) (h : ∀ b ∈ I, ∃ a, b - φ a ∈ J) : G.along φ I J = G (I.pull φ) (J.pull φ) :=
  let f : A →ₛₗ[φ.op] B := ⟨⟨φ, map_add φ⟩, fun _ _ => map_mul φ _ _⟩
  G.comap_apply f (X := I.pull φ) (fun _ m => Submodule.mem_sup_left (S := I) m) fun b m =>
    (h b m).imp fun a (k : b - φ a ∈ J) => ⟨by simpa using I.sub_mem m (l k), k⟩

end Gauge

class HasRank (A : Type) where
  rkOf : A → ℝ

export HasRank (rkOf)

variable {A B K E M N : Type} [OpField K] [VField E] [AddCommGroup M] [AddCommGroup N]

instance (priority := 90) OpField.hasRank : HasRank K := ⟨norm⟩
instance 𝒪.hasRank : HasRank (𝒪 E) := ⟨fun a => ‖(a : E)‖⟩
@[simp] theorem rkOf_field (a : K) : rkOf a = ‖a‖ := rfl
@[simp] theorem rkOf_int (a : 𝒪 E) : rkOf a = ‖(a : E)‖ := rfl

class Bezout (A : Type) [NRing A] [HasRank A] : Prop where
  out : ∃ (k K : Type) (_ : OpField k) (_ : OpField K) (c : k →ᵣ A) (φ : A →ᵣ K), Injective φ ∧ (∀ a, ‖φ a‖ = rkOf a) ∧
    ∀ x : K, ∃ (e : k) (a b : A), e * e = e ∧ b * a = c e ∧ a * c e = a ∧ img (φ a) = img x

def Rk [Ring A] [HasRank A] : Gauge Aᵐᵒᵖ := .ofFun fun a => .ofReal (1 - rkOf a.unop)

abbrev Saturated [Ring A] [HasRank A] [Module Aᵐᵒᵖ M] (Y : Submodule Aᵐᵒᵖ M) : Prop := Rk.Closed Y

class IsLat (A M : Type) [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M] : Prop extends Module.Finite Aᵐᵒᵖ M, Module.Projective Aᵐᵒᵖ M

namespace IsLat
variable [Ring A] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]

theorem of_split [IsLat A N] (i : M →ₗ[Aᵐᵒᵖ] N) (p : N →ₗ[Aᵐᵒᵖ] M) (h : ∀ x, p (i x) = x) : IsLat A M :=
  { toFinite := .of_surjective p fun x => ⟨_, h x⟩, toProjective := .of_split i p (LinearMap.ext h) }

theorem of_equiv [IsLat A N] (e : M ≃ₗ[Aᵐᵒᵖ] N) : IsLat A M := of_split e.toLinearMap e.symm.toLinearMap e.left_inv

instance self : IsLat A A :=
  have : IsLat A Aᵐᵒᵖ := {}
  of_equiv (opLinearEquiv Aᵐᵒᵖ)

instance prod [IsLat A M] [IsLat A N] : IsLat A (M × N) := {}

instance pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module Aᵐᵒᵖ (M i)] [∀ i, IsLat A (M i)] : IsLat A (∀ i, M i) :=
  have := Fintype.ofFinite ι
  { toProjective := .of_equiv (DFinsupp.linearEquivFunOnFintype (R := Aᵐᵒᵖ) (M := M)) }

instance (priority := 90) finitePresentation [IsLat A M] : Module.FinitePresentation Aᵐᵒᵖ M := Module.finitePresentation_of_projective ..

end IsLat

def Len : Gauge (𝒪 E)ᵐᵒᵖ := .ofFun fun a => len (a.unop : E)

instance 𝒪.rightModule : Module (𝒪 E)ᵐᵒᵖ E := .compHom E (𝒪.incl E).toRingHom.op
@[simp] theorem 𝒪.smul_field (c : (𝒪 E)ᵐᵒᵖ) (a : E) : c • a = a * c.unop := rfl
instance 𝒪.rightTower : IsScalarTower (𝒪 E)ᵐᵒᵖ Eᵐᵒᵖ E := ⟨fun _ _ _ => (mul_assoc ..).symm⟩
instance 𝒪.rightComm : SMulCommClass E (𝒪 E)ᵐᵒᵖ E := ⟨fun _ _ _ => (mul_assoc ..).symm⟩
instance 𝒪.rightComm' : SMulCommClass (𝒪 E)ᵐᵒᵖ E E := .symm ..

section
variable [Module (𝒪 E)ᵐᵒᵖ M]

def mulϖ (s : ℝ) (X : Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule (𝒪 E)ᵐᵒᵖ M := .span _ {y | ∃ c : 𝒪 E, s ≤ v (c : E) ∧ ∃ x ∈ X, op c • x = y}

def divϖ (s : ℝ) (Y : Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule (𝒪 E)ᵐᵒᵖ M where
  carrier := {x | ∀ c : 𝒪 E, s ≤ v (c : E) → op c • x ∈ Y}
  zero_mem' := by simp
  add_mem' h k c l := by simpa using add_mem (h c l) (k c l)
  smul_mem' d x h c l := by simpa [mul_smul] using h (d.unop * c) (l.trans (v_le_mul_left d.unop.2 _))

def rad (X : Submodule (𝒪 E)ᵐᵒᵖ M) : Submodule (𝒪 E)ᵐᵒᵖ M := .span _ {y | ∃ c : 𝒪 E, rks 0 (c : E) = 0 ∧ ∃ x ∈ X, op c • x = y}

def share (X Y : Submodule (𝒪 E)ᵐᵒᵖ M) : ℝ≥0∞ := ⨆ (Z) (_ : Z ≤ X) (s : ℝ) (_ : 0 < s), Len Z (mulϖ s Z ⊔ Y) / .ofReal s

end

namespace Mx
variable {ι κ μ : Type} [Ring A] [Ring B]

def push {F : Type*} [FunLike F A B] (φ : F) (X : Submodule Aᵐᵒᵖ (ι → A)) : Submodule Bᵐᵒᵖ (ι → B) := .span _ ((fun (x : ι → A) i => φ (x i)) '' X)

protected def v (a : Matrix ι κ E) : EReal := ⨅ (i) (j), v (a i j)

@[simp] theorem le_v {t : EReal} {a : Matrix ι κ E} : t ≤ Mx.v a ↔ ∀ i j, t ≤ v (a i j) := by simp [Mx.v]

variable [Fintype κ] [Fintype μ]

def lin (a : Matrix ι κ A) : (κ → A) →ₗ[Aᵐᵒᵖ] (ι → A) :=
  ⟨⟨(a *ᵥ ·), mulVec_add a⟩, fun c x => by ext; simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]⟩

protected def img (a : Matrix ι κ A) : Submodule Aᵐᵒᵖ (ι → A) := (lin a).range
protected def ker (a : Matrix ι κ A) : Submodule Aᵐᵒᵖ (κ → A) := (lin a).ker

variable {a : Matrix ι κ A}

@[simp] theorem lin_apply (x) : lin a x = a *ᵥ x := rfl
theorem lin_mul (a : Matrix ι κ A) (b : Matrix κ μ A) : lin (a * b) = lin a ∘ₗ lin b := LinearMap.ext fun _ => (mulVec_mulVec ..).symm
theorem mem_img {y} : y ∈ Mx.img a ↔ ∃ x, a *ᵥ x = y := .rfl
@[simp] theorem mem_ker {x} : x ∈ Mx.ker a ↔ a *ᵥ x = 0 := .rfl
theorem img_mul (a : Matrix ι κ A) (b : Matrix κ μ A) : Mx.img (a * b) = (Mx.img b).map (lin a) := by rw [Mx.img, lin_mul, LinearMap.range_comp]; rfl

def rk [HasRank A] (a : Matrix ι κ A) : ℝ := Rk.real (Mx.img a) ⊥

def lat (a : Matrix ι κ E) : Submodule (𝒪 E)ᵐᵒᵖ (ι → E) := .span _ (range fun j i => a i j)

protected def rks (s : ℝ) (a : Matrix ι κ E) : ℝ := ⨅ b : {b : Matrix ι κ E // s < Mx.v b}, rk (a - b.1)

protected def poleAt (s : ℝ) (a : Matrix ι κ E) : ℝ≥0∞ := ∫⁻ r in Iio s, .ofReal (Mx.rks r a)

protected abbrev pole (a : Matrix ι κ E) : ℝ≥0∞ := Mx.poleAt 0 a

variable [Fintype ι]

protected def len (a : Matrix ι κ E) : ℝ≥0∞ := ∫⁻ s in Ioi 0, .ofReal (Fintype.card ι - Mx.rks s a)

protected def lenTo (s : ℝ) (a : Matrix ι κ E) : ℝ := ∫ r in Ioc 0 s, (Fintype.card ι - Mx.rks r a)

structure Packing (e : A) (ι : Type) where
  inj : ι → A
  proj : ι → A
  proj_inj (i) : proj i * inj i = e
  proj_inj_of_ne {i j} : i ≠ j → proj i * inj j = 0
  inj_mul (i) : inj i * e = inj i
  mul_proj (i) : e * proj i = proj i

def pack {e : A} (P : Packing e ι) (Q : Packing e κ) (a : Matrix ι κ A) : A := ∑ i, ∑ j, P.inj i * a i j * Q.proj j

end Mx
end QuaternionForms
