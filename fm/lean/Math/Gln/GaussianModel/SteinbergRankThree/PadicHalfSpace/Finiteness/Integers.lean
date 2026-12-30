import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter

variable [Datum] {𝕜 : Coef} {c : Cl}

theorem isIntegral_of_nnnorm_le (h : ‖c‖₊ ≤ 1) : IsIntegral ℤ_[ℓ] c := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) c)
  obtain ⟨p, e, -, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[ℓ] ℚ_[ℓ])
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨p, m, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[ℓ], e, minpoly.aeval]⟩

theorem nnnorm_le_of_isIntegral {R : Type*} [CommRing R] [Algebra R Cl] (b : ∀ a, ‖algebraMap R Cl a‖₊ ≤ 1) (h : IsIntegral R c) :
    ‖c‖₊ ≤ 1 := by
  obtain ⟨p, m, e⟩ := h
  let v : Valuation Cl ℝ≥0 := Valued.v
  exact (Valuation.integer.integers v).mem_of_integral ⟨_, m.map ((algebraMap R Cl).codRestrict v.integer b), (p.eval₂_map ..).trans e⟩

namespace Coef

theorem isIntegral_iff : IsIntegral 𝕜.int c ↔ ‖c‖₊ ≤ 1 := by
  refine ⟨nnnorm_le_of_isIntegral fun a => a.2.2, fun h => ?_⟩
  obtain ⟨p, m, e⟩ := isIntegral_of_nnnorm_le h
  exact ⟨_, m.map ((algebraMap ℤ_[ℓ] Cl).codRestrict 𝕜.int fun a => ⟨𝕜.algebraMap_mem a, (nnnorm_algebraMap' Cl a.1).trans_le a.2⟩),
    (p.eval₂_map ..).trans e⟩

theorem dvd_iff {a b : 𝕜.int} : a ∣ b ↔ ‖b.1‖₊ ≤ ‖a.1‖₊ := by
  refine ⟨?_, fun h => ⟨⟨b / a, div_mem b.2.1 a.2.1, ?_⟩, Subtype.ext (mul_div_cancel_of_imp' fun e => by simpa [e] using h).symm⟩⟩
  · rintro ⟨c, rfl⟩; exact (nnnorm_mul a.1 c.1).trans_le (mul_le_of_le_one_right' c.2.2)
  · rw [nnnorm_div]; exact div_le_one_of_le₀ h zero_le

instance valuationRing : ValuationRing 𝕜.int := ValuationRing.iff_dvd_total.2 ⟨fun _ _ => by simpa only [dvd_iff] using le_total ..⟩

instance isNoetherianRing : IsNoetherianRing 𝕜.int := by
  have := IsIntegralClosure.isNoetherianRing ℤ_[ℓ] ℚ_[ℓ] 𝕜.field (integralClosure ℤ_[ℓ] 𝕜.field)
  let f := 𝕜.field.val.restrictScalars ℤ_[ℓ]
  refine isNoetherianRing_of_surjective _ _ ((f.comp (integralClosure ℤ_[ℓ] 𝕜.field).val).toRingHom.codRestrict 𝕜.int fun a =>
    ⟨a.1.2, nnnorm_le_of_isIntegral (fun a : ℤ_[ℓ] => (nnnorm_algebraMap' Cl a.1).trans_le a.2) (IsIntegral.map f a.2)⟩) fun a => ?_
  exact ⟨⟨⟨a, a.2.1⟩, (isIntegral_algHom_iff f Subtype.val_injective).1 (isIntegral_of_nnnorm_le a.2.2)⟩, rfl⟩

instance isPrincipalIdealRing : IsPrincipalIdealRing 𝕜.int := inferInstance

theorem exists_dvd_pow {a : 𝕜.int} (h : a ≠ 0) : ∃ n : ℕ, a ∣ ℓ ^ n := by
  simpa [dvd_iff] using (NNReal.exists_pow_lt_of_lt_one (a := ‖a.1‖₊) (by simpa) (inv_lt_one_of_one_lt₀ one_lt_ell)).imp fun _ => le_of_lt

theorem faithfulSMul (𝕜 : Coef) {A : Type*} [CommRing A] [IsDomain A] [Algebra 𝕜.int A] (h : (ℓ : A) ≠ 0) : FaithfulSMul 𝕜.int A := by
  refine (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero _).2 fun a e => by_contra fun n => ?_)
  obtain ⟨n, d⟩ := exists_dvd_pow n
  simpa [e, h] using map_dvd (algebraMap 𝕜.int A) d

end Coef
end SteinbergRankThree.Half
