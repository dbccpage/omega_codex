import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.IntervalRingWeights
import Gln.PadicHodgeTheory.DeRham.PeriodRings.DeRhamPeriodRing

set_option maxHeartbeats 200000

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt

variable {p : ℕ} [Fact p.Prime]

theorem tI_dvd_jI_iff_mem_kerTheta (a : DeRhamLocal.Ainf p) : DeRhamLocal.tI p ∣ DeRhamLocal.ainfToRobbaInterval p a ↔ a ∈ DeRhamLocal.kerTheta p := by
  rw [DeRhamLocal.associated_period_omega.dvd_iff_dvd_left, ← DeRhamLocal.thetaI_eq_zero_iff, DeRhamLocal.thetaInterval_toInterval, ← DeRhamLocal.ker_theta, RingHom.mem_ker]

theorem exists_pow_dvd_prime_pow_mul_sub (b : DeRhamLocal.ExtendedRobbaInterval p) (k : ℕ) : ∃ (m : ℕ) (a : DeRhamLocal.Ainf p), DeRhamLocal.tI p ^ k ∣ (p : DeRhamLocal.ExtendedRobbaInterval p) ^ m * b - DeRhamLocal.ainfToRobbaInterval p a := by
  obtain ⟨x, near⟩ := DeRhamLocal.BdRAux.dense_fP b k
  obtain ⟨m, a, eq⟩ := IsLocalization.Away.surj (p : DeRhamLocal.Ainf p) x
  refine ⟨m, a, ?_⟩
  rw [DeRhamLocal.BdRAux.fP_omegaP] at near
  rw [← DeRhamLocal.BdRAux.fP_algebraMap, ← eq, map_mul, map_pow, DeRhamLocal.BdRAux.fP_algebraMap, map_natCast, mul_comm (DeRhamLocal.BdRAux.fP p x), ← mul_sub]
  exact ((pow_dvd_pow_of_dvd DeRhamLocal.associated_period_omega.dvd k).trans near).mul_left _

theorem bridge {A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p (DeRhamLocal.PadicAbsoluteGaloisGroup₃ p) A} {u : A →+* DeRhamLocal.Ainf p} {ξ : A}
    (onto : Function.Surjective u) (I : S.I = Ideal.span {ξ}) (ker : ∀ a, u a ∈ DeRhamLocal.kerTheta p ↔ a ∈ S.I)
    (linear : ∀ c, u (algebraMap ℤ_[p] A c) = DeRhamLocal.zW p c) (natural : ∀ g a, u (S.σ g a) = WittVector.map (DeRhamLocal.flatMap g) (u a))
    (χ : ∀ g, S.χ g = DeRhamLocal.chi p g) : Bridge S ((DeRhamLocal.ainfToRobbaInterval p).comp u) := by
  have one (a : A) : DeRhamLocal.tI p ∣ (DeRhamLocal.ainfToRobbaInterval p).comp u a ↔ ξ ∣ a := by
    rw [RingHom.comp_apply, tI_dvd_jI_iff_mem_kerTheta, ker, I, Ideal.mem_span_singleton]
  have to_xi := (one _).2 dvd_rfl
  have to_t : (DeRhamLocal.ainfToRobbaInterval p).comp u ξ ∣ DeRhamLocal.tI p := by
    obtain ⟨w, eq⟩ := onto (DeRhamLocal.omega p)
    have ass : Associated (DeRhamLocal.tI p) ((DeRhamLocal.ainfToRobbaInterval p).comp u w) := by
      rw [RingHom.comp_apply, eq]
      exact DeRhamLocal.associated_period_omega
    exact (map_dvd _ ((one w).1 ass.dvd)).trans ass.symm.dvd
  have reg : (DeRhamLocal.ainfToRobbaInterval p).comp u ξ ∈ nonZeroDivisors (DeRhamLocal.ExtendedRobbaInterval p) := by
    obtain ⟨c, eq⟩ := to_t
    exact (mul_mem_nonZeroDivisors.1 (eq ▸ DeRhamLocal.BdRAux.period_t_mem_nonZeroDivisors)).1
  refine ⟨χ, fun g a => ?_, fun c => ?_, ⟨1, fun a => DeRhamLocal.norm_toInterval_le_one _⟩, fun b k => ?_, fun k a => ?_⟩
  · rw [RingHom.comp_apply, natural]
    exact (DeRhamLocal.robbaIntervalMap_toInterval (.gal g) (u a)).symm
  · rw [RingHom.comp_apply, linear, DeRhamLocal.jI_zW_eq_algebraMap]
  · obtain ⟨m, a, near⟩ := exists_pow_dvd_prime_pow_mul_sub b k
    obtain ⟨a, rfl⟩ := onto a
    exact ⟨m, a, near⟩
  · rw [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨fun h => DeRhamLocal.BdRAux.cont_of_one _ reg (fun a h => (one a).1 (to_xi.trans h)) k a ((pow_dvd_pow_of_dvd to_t k).trans h),
      fun h => (pow_dvd_pow_of_dvd to_xi k).trans ?_⟩
    rw [← map_pow]
    exact map_dvd _ h

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Tilt
