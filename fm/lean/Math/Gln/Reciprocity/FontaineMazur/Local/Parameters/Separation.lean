import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.AuxiliaryField

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} {j : ℕ}

theorem eq_of_integral_fixedCount {t t' : 𝔓.group → ℂ} (pos : 0 < j) (smooth : IsLocallyConstant t) (smooth' : IsLocallyConstant t')
    (conj : ∀ x φ, t (x⁻¹ * φ * x) = t φ) (conj' : ∀ x φ, t' (x⁻¹ * φ * x) = t' φ)
    (h : ∀ H : Subgroup Gal(Ω/ℚ), IsOpen (H : Set Gal(Ω/ℚ)) →
      ∫ φ, t φ * fixedCount H φ.val ∂𝔓.measure j = ∫ φ, t' φ * fixedCount H φ.val ∂𝔓.measure j)
    {φ : 𝔓.group} (deg : HasDegree j φ) : t φ = t' φ :=
  Count.eq_of_means deg pos Filter.univ_mem (fun x => (smooth.eventually_eq _).mono fun _ e _ => e.trans (conj x φ))
    (fun x => (smooth'.eventually_eq _).mono fun _ e _ => e.trans (conj' x φ)) fun H hH _ => h H hH

end FontaineMazurTheory.Local.Parameters
