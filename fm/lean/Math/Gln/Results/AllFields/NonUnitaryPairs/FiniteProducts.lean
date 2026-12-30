import Mathlib

set_option autoImplicit false

theorem SectionsAndComplements.Close.NonUnitaryPairs.hasProd_all {α ι : Type} [Fintype ι] {f : ι → α → ℂ} {y : ι → ℂ} (h : ∀ i, HasProd (f i) (y i)) : HasProd (fun v => ∏ i, f i v) (∏ i, y i) :=
  hasProd_prod fun i _ => h i
