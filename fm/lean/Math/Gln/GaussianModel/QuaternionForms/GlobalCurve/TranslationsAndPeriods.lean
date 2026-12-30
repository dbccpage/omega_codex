import Gln.GaussianModel.QuaternionForms.Specialisation.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Group.Defs
import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory
open GaussianFoundations (Flow)

instance flowScaled (Z : Flow) : Scaled Z where
  pos := Z.pos
  pos_mul := Z.pos_mul
  continuous_pos := Z.continuous_pos
  isCompact_pos := Z.isCompact_setOf_pos_mem_Icc
  exists_pos := ⟨Z.real 1, by simp⟩

theorem pos_flow {Z : Flow} (σ : Z) : pos σ = Z.pos σ := rfl
theorem discExp_flow_eq_exp {Z : Flow} (σ : Z) : expo σ = Z.exp σ := rfl

class Cocompact {Z : Flow} (D : Subgroup Z) : Prop where
  closed : IsClosed (D : Set Z)
  exists_pos : ∃ σ ∈ D, 0 < Z.pos σ

section
variable {Z : Flow} (D : Subgroup Z) [h : Cocompact D]

instance Cocompact.scaled : Scaled D where
  pos σ := Z.pos σ.1
  pos_mul σ τ := Z.pos_mul σ.1 τ.1
  continuous_pos := by fun_prop
  isCompact_pos a b := h.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (Z.isCompact_setOf_pos_mem_Icc a b)
  exists_pos := let ⟨σ, m, p⟩ := h.exists_pos; ⟨⟨σ, m⟩, p⟩
  second := inferInstanceAs (SecondCountableTopology (D : Set Z))
  borel := inferInstanceAs (BorelSpace (D : Set Z))

def Cocompact.incl : ScaledHom D Z := ⟨⟨D.subtype, continuous_subtype_val⟩, fun _ => rfl⟩

@[simp] theorem Cocompact.coe_incl : ⇑(incl D) = Subtype.val := rfl
theorem Cocompact.pos_coe (σ : D) : pos σ.1 = pos σ := rfl
theorem Cocompact.discExp_coe (σ : D) : expo σ.1 = expo σ := rfl

def IsCut (w : Profile Z) : Prop := ∀ σ : Z, ∫ δ : D, w (σ * δ) ∂haar D = 1

end

structure Translations (L : Type) [CField L] (Z : Type) [Group Z] [TopologicalSpace Z] where
  toFun : Z → L →ₒ L
  one_apply (a : L) : toFun 1 a = a
  mul_apply (σ τ : Z) (a : L) : toFun (σ * τ) a = toFun τ (toFun σ a)
  const (σ : Z) {c : L} : c ∈ consts L → toFun σ c = c
  continuous (a : L) : Continuous (toFun · a)
  faithful (σ : Z) : (∀ a, toFun σ a = a) → σ = 1

namespace Translations
variable {L E Z : Type} [CField L] [OpField E] [Group Z] [TopologicalSpace Z]

instance : CoeFun (Translations L Z) fun _ => Z → L →ₒ L := ⟨toFun⟩

attribute [simp] one_apply
attribute [fun_prop] continuous

variable (α : Translations L Z) (σ : Z)

@[simp] theorem apply_const (c : Const L) : α σ c = c := α.const σ c.mem
@[simp] theorem inv_apply_apply (a : L) : α σ⁻¹ (α σ a) = a := by simp [← mul_apply]
@[simp] theorem apply_inv_apply (a : L) : α σ (α σ⁻¹ a) = a := by simp [← mul_apply]

def periods (z : Special L E) : Subgroup Z where
  carrier := {σ | ∀ a, z (α σ a) = z a}
  one_mem' := by simp
  mul_mem' h k a := by rw [mul_apply, k, h]
  inv_mem' {σ} h a := by simpa using (h (α σ⁻¹ a)).symm

variable {α σ}

theorem mem_periods {z : Special L E} : σ ∈ α.periods z ↔ ∀ a, z (α σ a) = z a := .rfl

end Translations
end QuaternionForms
