import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

namespace QuaternionForms
open GaussianFoundations.Laurent Function PowerSeries

structure Puiseux (k : Type) [OpField k] where
  carrier : Type
  [field : VField carrier]
  [complete : VComplete carrier]
  const : k →ₒ Const carrier
  surjective : Surjective const
  residue (a : 𝒪 carrier) : ∃ c, rks 0 ((a : carrier) - const c) = 0
  series : k⟦X⟧ →+* 𝒪 carrier
  series_C (c : k) : series (C c) = 𝒪.ofConst carrier (const c)
  smul_series (g : 𝔖) (f : k⟦X⟧) : g • series f = series (PowerSeries.mk fun n => g • coeff n f)
  within_X : Within 1 1 (series X : carrier)
  le_v_series {n : ℕ} {f : k⟦X⟧} : (n : ℝ) ≤ v (series f : carrier) ↔ ∀ m < n, coeff m f = 0
  rks_series (s : ℝ) (f : k⟦X⟧) : rks s (series f : carrier) = rks ⌊s⌋ (series f : carrier)

attribute [instance] Puiseux.field Puiseux.complete

end QuaternionForms
