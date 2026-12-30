import Gln.Results.AllFields.RestrictedTensorProducts.Steps

set_option autoImplicit false

open NumberField Filter Matrix Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LanglandsQuotient (IsGKSubmodule)

theorem universal : Universal := by
  intro ι Z Y _ _ _ _ e m hm
  have key : ∀ (y : ∀ i, Y i) i a, (∀ᶠ j in cofinite, Function.update y i a j = e j) ↔ ∀ᶠ j in cofinite, y j = e j := fun y i a =>
    eventually_congr ((eventually_cofinite_ne i).mono fun j h => by rw [Function.update_of_ne h])
  let M : MultilinearMap ℂ Y Z :=
    { toFun := fun y => if ∀ᶠ j in cofinite, y j = e j then m y else 0
      map_update_add' := by
        intro inst y i a b
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        by_cases h : ∀ᶠ j in cofinite, y j = e j
        · rw [if_pos ((key y i _).2 h), if_pos ((key y i _).2 h), if_pos ((key y i _).2 h)]
          exact (hm y h i).map_add a b
        · rw [if_neg (mt (key y i _).1 h), if_neg (mt (key y i _).1 h), if_neg (mt (key y i _).1 h), add_zero]
      map_update_smul' := by
        intro inst y i c a
        obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
        by_cases h : ∀ᶠ j in cofinite, y j = e j
        · rw [if_pos ((key y i _).2 h), if_pos ((key y i _).2 h)]
          exact (hm y h i).map_smul c a
        · rw [if_neg (mt (key y i _).1 h), if_neg (mt (key y i _).1 h), smul_zero] }
  have ex : ∀ y (t : restricted e), (∀ᶠ i in cofinite, y i = e i) → t.1 = PiTensorProduct.tprod ℂ y →
      (PiTensorProduct.lift M ∘ₗ (restricted e).subtype) t = m y := fun y t h ht => by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ht, PiTensorProduct.lift.tprod]
    exact if_pos h
  refine ⟨_, ex, fun L hL => LinearMap.ext fun ⟨t, ht⟩ => ?_⟩
  generalize PiTensorProduct.lift M ∘ₗ (restricted e).subtype = L' at ex
  induction ht using Submodule.span_induction with
  | mem t h => obtain ⟨y, a, b⟩ := h; exact (hL y _ a b).trans (ex y _ a b).symm
  | zero => exact L.map_zero.trans L'.map_zero.symm
  | add s t hs ht a b => exact (L.map_add ⟨s, hs⟩ ⟨t, ht⟩).trans ((congrArg₂ (· + ·) a b).trans (L'.map_add ⟨s, hs⟩ ⟨t, ht⟩).symm)
  | smul c t ht a => exact (L.map_smul c ⟨t, ht⟩).trans ((congrArg (c • ·) a).trans (L'.map_smul c ⟨t, ht⟩).symm)

end MainClauses.ArithmeticGeometry.FlathDecomposition
