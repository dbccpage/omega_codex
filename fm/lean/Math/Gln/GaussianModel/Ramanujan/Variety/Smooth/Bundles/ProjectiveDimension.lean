import Mathlib

namespace RamanujanBound.Bundles
open CategoryTheory Function
variable {A M N P : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  {f : M →ₗ[A] N} {g : N →ₗ[A] P} {m n : ℕ}

variable (A M) in
abbrev ProjectiveDimensionLE₃ (n : ℕ) : Prop := HasProjectiveDimensionLE (ModuleCat.of A M) n

theorem projDimLE_zero_iff₂ : ProjectiveDimensionLE₃ A M 0 ↔ Module.Projective A M := ((IsProjective.iff_projective M).trans (projective_iff_hasProjectiveDimensionLE_zero _)).symm
theorem projDimLE_mono (h : ProjectiveDimensionLE₃ A M m) (l : m ≤ n) : ProjectiveDimensionLE₃ A M n := hasProjectiveDimensionLT_of_ge _ (m + 1) _ (by omega)

theorem projDimLE_congr (e : M ≃ₗ[A] N) : ProjectiveDimensionLE₃ A M n ↔ ProjectiveDimensionLE₃ A N n :=
  ⟨fun _ => hasProjectiveDimensionLT_of_iso e.toModuleIso _, fun _ => hasProjectiveDimensionLT_of_iso e.symm.toModuleIso _⟩

variable (i : Injective f) (e : Exact f g) (s : Surjective g)
include i e s

theorem shortExact : (ModuleCat.shortComplexOfCompEqZero f g e.linearMap_comp_eq_zero).ShortExact := ModuleCat.shortComplex_shortExact _ e i s
theorem projDimLE_extension (hM : ProjectiveDimensionLE₃ A M n) (hP : ProjectiveDimensionLE₃ A P n) : ProjectiveDimensionLE₃ A N n := (shortExact i e s).hasProjectiveDimensionLT_X₂ _ hM hP
theorem projDimLE_kernel (hN : ProjectiveDimensionLE₃ A N n) (hP : ProjectiveDimensionLE₃ A P (n + 1)) : ProjectiveDimensionLE₃ A M n := (shortExact i e s).hasProjectiveDimensionLT_X₁ _ hN hP
theorem projDimLE_cokernel (hM : ProjectiveDimensionLE₃ A M n) (hN : ProjectiveDimensionLE₃ A N (n + 1)) : ProjectiveDimensionLE₃ A P (n + 1) := (shortExact i e s).hasProjectiveDimensionLT_X₃ _ hM hN

end RamanujanBound.Bundles
