import Gln.GaussianModel.QuaternionForms.Specialisation.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

noncomputable section
namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function

structure OpsIn (L : Type) [OpField L] (Λ : Lin) [Sited Λ] extends L →+* Op Λ where
  map_smul' (g : 𝔖) (a : L) : toRingHom (g • a) = g • toRingHom a
  rank_map' (a : L) : ‖toRingHom a‖ = ‖a‖

namespace OpsIn

variable {L E : Type} [OpField L] [OpField E] {Λ : Lin} [Sited Λ]

instance : FunLike (OpsIn L Λ) L (Op Λ) := ⟨fun φ => φ.toRingHom, fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : RingHomClass (OpsIn L Λ) L (Op Λ) where
  map_add φ := map_add φ.toRingHom
  map_zero φ := map_zero φ.toRingHom
  map_mul φ := map_mul φ.toRingHom
  map_one φ := map_one φ.toRingHom

variable (φ : OpsIn L Λ)

@[simp] theorem coe_mk (f : L →+* Op Λ) (h k) : ⇑(mk f h k) = f := rfl
@[simp] theorem coe_toRingHom : ⇑φ.toRingHom = φ := rfl
@[simp] protected theorem map_smul (g : 𝔖) (a : L) : φ (g • a) = g • φ a := φ.map_smul' g a
@[simp] theorem rank_map (a : L) : ‖φ a‖ = ‖a‖ := φ.rank_map' a
def comp (ψ : E →ₒ L) : OpsIn E Λ := ⟨φ.toRingHom.comp ψ.toRingHom, by simp, by simp⟩
@[simp] theorem comp_apply (ψ : E →ₒ L) (a) : φ.comp ψ a = φ (ψ a) := rfl

def of {Λ : Lin} [Tensor Λ] [Complete Λ] [Products Λ] (φ : L →ₒ Op Λ) : OpsIn L Λ := ⟨φ.toRingHom, φ.map_smul', φ.norm_map'⟩
@[simp] theorem coe_of {Λ : Lin} [Tensor Λ] [Complete Λ] [Products Λ] (φ : L →ₒ Op Λ) : ⇑(of φ) = φ := rfl

end OpsIn

variable {L E : Type} [CField L] [OpField E] {Λ Ω : Lin}

def HasValue [Ranked Λ] [Ranked Ω] (x : Spec Λ Ω) (a : Op Λ) (b : Op Ω) : Prop := x a.graph = b.graph

def Special.IsPoint [Sited Λ] [Sited Ω] (z : Special L E) (φ : OpsIn L Λ) (x : Galois.Point Λ Ω) (ψ : OpsIn E Ω) : Prop :=
  ∀ a b, HasValue x.toSpec (φ a) b ↔ a ∈ z.finite ∧ ψ (z a) = b

variable (L E) in
def Specialisation : Type 1 := {x : Galois.Point (lin L) (lin E) // ∀ c ∈ consts L, ∃ b, HasValue x.toSpec (toOp L c) b}

def SpecialisationsAgree : Prop := ∀ (L E : Type) [CField L] [OpField E],
  ∃ e : Special L E ≃ Specialisation L E, ∀ z : Special L E, z.IsPoint (.of (toOp L)) (e z).1 (.of (toOp E))

end QuaternionForms
