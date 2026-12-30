import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.ProjectionFormula

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem roots_unit {Z : System K} {f : Place K → ℕ} (pos : ∀ w, 0 < f w) {v : Place F}
    (h : ∀ w : Place K, w.under (𝓞 F) = v → Z w ≠ 0 ∧ ∀ z ∈ Z w, ‖z‖ = 1) :
    ∑ᶠ w ∈ {w : Place K | w.under (𝓞 F) = v}, (Z w).bind (Polynomial.nthRoots (f w)) ≠ 0 ∧
      ∀ z ∈ ∑ᶠ w ∈ {w : Place K | w.under (𝓞 F) = v}, (Z w).bind (Polynomial.nthRoots (f w)), ‖z‖ = 1 := by
  have mem (z : ℂ) : z ∈ ∑ᶠ w ∈ {w : Place K | w.under (𝓞 F) = v}, (Z w).bind (Polynomial.nthRoots (f w)) ↔
      ∃ w : Place K, w.under (𝓞 F) = v ∧ z ^ f w ∈ Z w := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_over K v)]
    simp [Multiset.mem_sum, Polynomial.mem_nthRoots (pos _)]
  refine ⟨fun zero => ?_, fun z hz => ?_⟩
  · obtain ⟨P, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
    let w : Place K := ⟨P, max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
    have e : w.under (𝓞 F) = v := HeightOneSpectrum.ext lies.over.symm
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (h w e).1
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (pos w)
    exact Multiset.notMem_zero z (zero ▸ (mem z).2 ⟨w, e, ha⟩)
  · obtain ⟨w, e, k⟩ := (mem z).1 hz
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pos w).ne').1 (norm_pow z _ ▸ (h w e).2 _ k)

theorem ramificationIdx_eq_one_of_mem {w : Place K} {p : ℕ} (hp : p.Prime) (mem : (p : 𝓞 K) ∈ w.asIdeal) (good : p ∉ ramifiedPrimes K) :
    w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  rw [ramifiedPrimes, Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero K)), and_iff_right hp, ← Int.natCast_dvd,
    not_dvd_discr_iff_forall_mem K (𝓞 K) (Nat.prime_iff_prime_int.1 hp)] at good
  have := w.isPrime
  have := good w.asIdeal this (mod_cast mem)
  exact Nat.eq_one_of_mul_eq_one_left ((Setting.Laws.ramificationIdx_tower w).symm.trans (Ideal.ramificationIdx_eq_one ..))

end ReciprocityAllWeights
