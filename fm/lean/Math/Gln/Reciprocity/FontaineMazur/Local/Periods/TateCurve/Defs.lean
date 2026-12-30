import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.Reciprocity.FontaineMazur.Character.Defs

noncomputable section

open PeriodRingTheory FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Periods

variable {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

def IsKummerCocycle (c : GalK ℚ_[q] → ℤ_[ℓ]) : Prop :=
  ∃ (a : ℚ_[q]) (ζ x : ℕ → PadicAlgCl q), a ≠ 0 ∧ ‖a‖ < 1 ∧ x 0 = algebraMap _ _ a ∧
    ∀ n, IsPrimitiveRoot (ζ n) (ℓ ^ n) ∧ ζ (n + 1) ^ ℓ = ζ n ∧ x (n + 1) ^ ℓ = x n ∧
      ∀ g, g (x n) = ζ n ^ ((c g).toZModPow n).val * x n

structure IsTateCurve (e : Ω →+* PadicAlgCl q) (ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : Prop where
  continuous : Continuous ρ
  span_eq : Submodule.span (PadicAlgCl ℓ) (Set.range fun g => (ρ g).map (algebraMap _ (PadicAlgCl ℓ))) = ⊤
  isArithmetic : ∃ bad, IsArithmetic bad ⊤ 1 fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace
  kummer : ∃ (c : GalK ℚ_[q] → ℤ_[ℓ]) (H : Subgroup (GalK ℚ_[q])), IsKummerCocycle c ∧
    IsOpen (H : Set (GalK ℚ_[q])) ∧
    ∀ g ∈ H, (cyclo ℓ g : ℤ_[ℓ]) • ρ (restrict e g) = !![(cyclo ℓ g : ℤ_[ℓ]), c g; 0, 1]

end FontaineMazurTheory.Local.Periods
