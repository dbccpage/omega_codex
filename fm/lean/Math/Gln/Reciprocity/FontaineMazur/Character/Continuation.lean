import Gln.Reciprocity.FontaineMazur.Character.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.Main
import Gln.Reciprocity.FontaineMazur.Zeros.Conductor

namespace FontaineMazurTheory.Character

theorem HasCurve.continues {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} (h : HasCurve law) {n : ℕ}
    (U : K →* Matrix.unitaryGroup (Fin n) ℂ) (hU : Continuous U) :
    ∃ m : ℕ, m = ∫ k, (U k).1.trace ∧ Continues (fun p j => ∫ k, (U (k ^ j)).1.trace ∂law.measure p) m := by
  obtain ⟨Λ, P, V, Q, G, h⟩ := h
  have sees := h.choose_spec.seesPrimes
  obtain ⟨smooth, ⟨m, hm⟩, spectrum⟩ :=
    Zeros.Spectrum.hasSpectrum_character sees (Zeros.pairing_reflect_one Q) (fun _ => h.elementary_nonneg) U hU
  obtain ⟨M, hM⟩ := spectrum.continues sees smooth hm
  refine ⟨m, hm, M, hM.1, hM.2, fun s hs => ?_⟩
  have bound := Zeros.Spectrum.isBigO_primeCoeff (law := law) smooth.continuous
  rw [hM.3 s (one_pos.trans hs) hs, LSeries.ofLogDeriv, LSeries, eulerProduct,
    tsum_eq_tsum_primes_of_support_subset_prime_powers (LSeriesSummable_of_isBigO_vonMangoldt bound hs).div_log
      (Function.support_subset_iff'.2 fun k hk => by simp [LSeries.term, LSeries.eq_zero_of_isBigO_vonMangoldt bound hk])]
  congr 2
  refine tsum_congr₂ fun p j => ?_
  have : (Real.log (p : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Primes.log_prime_pos p.2).ne'
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), Zeros.Spectrum.primeCoeff_pow p.2, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_neg, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_succ]
  field

end FontaineMazurTheory.Character
