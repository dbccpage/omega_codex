import Gln.GaussianModel.QuaternionForms.Disc.Group.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal

variable {F F' E E' D : Type} [VField F] [VField F'] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]

variable (F D) in
structure Scaling where
  toFun : D → F →ₒ F
  one_apply (a : F) : toFun 1 a = a
  mul_apply (σ τ : D) (a : F) : toFun (σ * τ) a = toFun τ (toFun σ a)
  const (σ : D) {c : F} : c ∈ consts F → toFun σ c = c
  v_apply (σ : D) (a : F) : v (toFun σ a) = expo σ * v a
  continuous (a : F) (σ : D) : TendstoM (toFun · a) (𝓝 σ) (toFun σ a)
  faithful (σ : D) : (∀ a, toFun σ a = a) → σ = 1

namespace Scaling

attribute [coe] toFun
attribute [simp] one_apply
instance : CoeFun (Scaling F D) fun _ => D → F →ₒ F := ⟨toFun⟩

variable (S : Scaling F D) (σ τ : D)

def int : 𝒪 F →ᵣ 𝒪 F where
  toFun a := .mk (S σ a) (by rw [S.v_apply]; exact mul_nonneg (by simp) a.v_nonneg)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem coe_int (a : 𝒪 F) : (S.int σ a : F) = S σ a := rfl
@[simp] theorem int_one : S.int 1 = .id _ := by ext; simp
theorem int_mul (a : 𝒪 F) : S.int (σ * τ) a = S.int τ (S.int σ a) := by ext; simp [S.mul_apply]
@[simp] theorem apply_const (c : Const F) : S σ c = c := S.const σ c.mem
@[simp] theorem int_const (c : Const F) : S.int σ (𝒪.ofConst F c) = 𝒪.ofConst F c := by ext; simp
@[simp] theorem inv_apply_apply (a : F) : S σ⁻¹ (S σ a) = a := by simp [← S.mul_apply]
@[simp] theorem apply_inv_apply (a : F) : S σ (S σ⁻¹ a) = a := by simp [← S.mul_apply]

end Scaling

variable (F) in
def ConstResidue : Prop := ∀ a : 𝒪 F, ∃ c ∈ consts F, rks 0 ((a : F) - c) = 0

variable {R R' R'' : Type} [NRing R] [NRing R'] [NRing R''] {c : Const F →ᵣ R}

structure Point (c : Const F →ᵣ R) where
  hom : 𝒪 F →ᵣ R
  const (a : Const F) : hom (𝒪.ofConst F a) = c a

namespace Point

variable (x : Point c)

attribute [simp] const
instance : CoeFun (Point c) fun _ => 𝒪 F → R := ⟨fun x => x.hom⟩

@[ext] theorem ext {x y : Point c} (h : ∀ a, x a = y a) : x = y := by cases x; cases y; congr; exact NHom.ext h
@[simp] theorem hom_comp : x.hom.comp (𝒪.ofConst F) = c := NHom.ext x.const

abbrev depth {c : Const F →ᵣ 𝒪 E} (x : Point c) : ℝ≥0∞ := x.hom.depth

variable (F) in
@[simps] protected def id : Point (𝒪.ofConst F) := ⟨.id _, fun _ => rfl⟩

@[simps] def map (φ : R →ᵣ R') : Point (φ.comp c) := ⟨φ.comp x.hom, by simp⟩

@[simps] def cast {c' : Const F →ᵣ R} (e : c = c') : Point c' := ⟨x.hom, e ▸ x.const⟩

end Point

@[simps] def Scaling.move (S : Scaling F D) (σ : D) (x : Point c) : Point c := ⟨x.hom.comp (S.int σ), by simp⟩

variable (S : Scaling F D) (x : Point c)

@[simp] theorem Scaling.move_one : S.move 1 x = x := by ext; simp
@[simp] theorem Scaling.move_move (σ τ : D) : S.move σ (S.move τ x) = S.move (σ * τ) x := by ext; simp [S.int_mul]
@[simp] theorem Scaling.map_move (σ : D) (φ : R →ᵣ R') : (S.move σ x).map φ = S.move σ (x.map φ) := rfl

end QuaternionForms
