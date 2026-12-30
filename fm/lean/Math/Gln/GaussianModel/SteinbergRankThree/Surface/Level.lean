import Gln.GaussianModel.SteinbergRankThree.Surface.Defs
noncomputable section
namespace SteinbergRankThree
open Maass Filter Topology MeasureTheory
open scoped Pointwise

variable {G : HaarGroup}

variable (G) in
structure Level extends Subgroup G where
  compact : IsCompact carrier
  normal : ∀ᶠ g in 𝓝 (1 : G), ∀ u ∈ carrier, g * u * g⁻¹ ∈ carrier

namespace Level

instance : SetLike (Level G) G := ⟨fun U => U.carrier, by rintro ⟨U, _⟩ ⟨V, _⟩ h; congr; exact SetLike.coe_injective h⟩

instance : PartialOrder (Level G) := .ofSetLike (Level G) G

instance : SubgroupClass (Level G) G where
  mul_mem {U} := U.mul_mem
  one_mem U := U.one_mem
  inv_mem {U} := U.inv_mem

instance : OrderBot (Level G) where
  bot := ⟨⊥, isCompact_singleton, .of_forall fun g u (h : u = 1) => show _ = 1 by simp [h]⟩
  bot_le U u (h : u = 1) := h ▸ one_mem U

@[simp] theorem mem_bot {g : G} : g ∈ (⊥ : Level G) ↔ g = 1 := .rfl

variable (U : Level G)

def Fixes (ψ : Profile G) : Prop := ∀ u ∈ U, ∀ g, ψ (g * u) = ψ g

def thin : Filter (Profile G) :=
  comap (fun α => tsupport α) (𝓝ˢ (U : Set G)).smallSets ⊓ comap Divisor.peak (𝓝 0) ⊓ 𝓟 {α | α ≠ 0 ∧ U.Fixes α}

end Level
end SteinbergRankThree
