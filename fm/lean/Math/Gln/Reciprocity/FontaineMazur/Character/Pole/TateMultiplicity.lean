import Gln.Reciprocity.FontaineMazur.Character.Pole.CompositionSeries
import Gln.Reciprocity.FontaineMazur.Character.Galois

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime]

structure IsTateMultiplicity (H : Subgroup Gal(Ω/ℚ)) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (m : ℕ) : Prop where
  odd : Odd w → m = 0
  even : ∀ k, w = 2 * k → HasAverage (fun g => ind H τ g * (inverseCyclotomic Ω ℓ ^ k) g⁻¹) m

variable [IsAlgClosed Ω] {Ω' : Type} [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω']

theorem cyclotomicCharacter_eq_of_comm (f : Ω →+* Ω') {g : Ω ≃+* Ω} {g' : Ω' ≃+* Ω'} (comm : ∀ x, g' (f x) = f (g x)) :
    cyclotomicCharacter Ω' ℓ g' = cyclotomicCharacter Ω ℓ g := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  have hζ' := hζ.map_of_injective f.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec ℓ g' _ hζ'.pow_eq_one, comm, cyclotomicCharacter.spec ℓ g _ hζ.pow_eq_one, map_pow]

theorem inverseCyclotomic_pow_eq (f : Ω →+* Ω') {g : Gal(Ω/ℚ)} {g' : Ω' ≃+* Ω'} (comm : ∀ x, g' (f x) = f (g x)) (k : ℕ) :
    (inverseCyclotomic Ω ℓ ^ k) g = algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter Ω' ℓ g') ^ (-(k : ℤ)) := by
  rw [cyclotomicCharacter_eq_of_comm f (g := g.toRingEquiv) comm, zpow_neg, zpow_natCast, ← inv_pow, ← map_units_inv]
  rfl

end FontaineMazurTheory.Character
