import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Datum
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal

variable [Datum]

abbrev Cl := PadicAlgCl ℓ

structure Coef where
  field : IntermediateField ℚ_[ℓ] Cl
  [finite : FiniteDimensional ℚ_[ℓ] field]

attribute [instance] Coef.finite

theorem one_lt_ell : (1 : ℝ≥0) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
theorem ell_pos : (0 : ℝ≥0) < ℓ := one_pos.trans one_lt_ell
@[simp] theorem nnnorm_ell : ‖(ℓ : Cl)‖₊ = (ℓ : ℝ≥0)⁻¹ := (PadicAlgCl.valuation_p ℓ).trans (one_div _)
@[simp] theorem norm_ell : ‖(ℓ : Cl)‖ = (ℓ : ℝ)⁻¹ := by rw [← coe_nnnorm, nnnorm_ell]; simp

namespace Coef

instance : SetLike Coef Cl where
  coe 𝕜 := 𝕜.field
  coe_injective := by rintro ⟨a⟩ ⟨b⟩ h; congr; exact SetLike.coe_injective h

instance : PartialOrder Coef := .ofSetLike Coef Cl

instance : SubfieldClass Coef Cl where
  mul_mem {𝕜} := 𝕜.field.mul_mem
  one_mem 𝕜 := 𝕜.field.one_mem
  add_mem {𝕜} := 𝕜.field.add_mem
  zero_mem 𝕜 := 𝕜.field.zero_mem
  neg_mem {𝕜} := 𝕜.field.neg_mem
  inv_mem {𝕜} := 𝕜.field.inv_mem

instance : SemilatticeSup Coef where
  sup a b := ⟨a.field ⊔ b.field⟩
  le_sup_left a b := le_sup_left (a := a.field)
  le_sup_right a b := le_sup_right (a := a.field)
  sup_le a b c := sup_le (a := a.field) (b := b.field) (c := c.field)

instance : OrderBot Coef where
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.field)

variable {𝕜 : Coef} {c : Cl}

@[simp] theorem mem_field : c ∈ 𝕜.field ↔ c ∈ 𝕜 := .rfl
@[simp] theorem algebraMap_mem (𝕜 : Coef) (a : ℚ_[ℓ]) : algebraMap ℚ_[ℓ] Cl a ∈ 𝕜 := 𝕜.field.algebraMap_mem a

theorem exists_subset {s : Set Cl} (h : s.Finite) : ∃ 𝕜 : Coef, s ⊆ 𝕜 :=
  have := h.to_subtype
  ⟨@mk _ (.adjoin _ s) (IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x),
    IntermediateField.subset_adjoin _ s⟩

theorem eventually_mem (c : Cl) : ∀ᶠ 𝕜 : Coef in Filter.atTop, c ∈ 𝕜 :=
  let ⟨𝕜, h⟩ := exists_subset (Set.finite_singleton c)
  (Filter.eventually_ge_atTop 𝕜).mono fun _ l => l (h rfl)

def int (𝕜 : Coef) : Subring Cl where
  carrier := {c | c ∈ 𝕜 ∧ ‖c‖₊ ≤ 1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [nnnorm_mul]; exact mul_le_one' a.2 b.2⟩
  one_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le a.2 b.2)⟩
  zero_mem' := by simp
  neg_mem' := by simp

theorem mem_int : c ∈ 𝕜.int ↔ c ∈ 𝕜 ∧ ‖c‖₊ ≤ 1 := .rfl

end Coef
end SteinbergRankThree.Half
