import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.LocalRingRoots

noncomputable section

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusRootsLocalRing

local notation "Qb" => AlgebraicClosure ℚ

variable {k : IntermediateField ℚ Qb} [NumberField k] {w : HeightOneSpectrum (𝓞 k)}
  {φ : Localization.AtPrime w.asIdeal →+* Qb} {P : Ideal (𝓞 Qb)}

theorem exists_frac (z : Localization.AtPrime w.asIdeal) :
    ∃ a s : 𝓞 k, s ∉ w.asIdeal ∧ z * algebraMap (𝓞 k) _ s = algebraMap (𝓞 k) _ a := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl z
  exact ⟨a, s, s.2, h⟩

omit [NumberField k] in
theorem coe_ne_zero {s : 𝓞 k} (hs : s ≠ 0) : ((s : k) : Qb) ≠ 0 := by
  intro h
  apply hs
  apply RingOfIntegers.ext
  exact Subtype.ext h

theorem coe_ne_zero' {s : 𝓞 k} (hs : s ∉ w.asIdeal) : ((s : k) : Qb) ≠ 0 :=
  coe_ne_zero fun h => hs (h ▸ w.asIdeal.zero_mem)

theorem mem_field (hφ : ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = ((a : k) : Qb)) (z) : φ z ∈ k := by
  obtain ⟨a, s, hs, h⟩ := exists_frac z
  have h1 := congrArg φ h
  rw [map_mul, hφ, hφ] at h1
  rw [eq_div_of_mul_eq (coe_ne_zero' hs) h1]
  exact div_mem (a : k).2 (s : k).2

theorem injective (hφ : ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = ((a : k) : Qb)) : Function.Injective φ := by
  refine (injective_iff_map_eq_zero φ).2 fun z hz => ?_
  obtain ⟨a, s, hs, h⟩ := exists_frac z
  have h1 := congrArg φ h
  rw [map_mul, hφ, hφ, hz, zero_mul] at h1
  have ha : a = 0 := by_contra fun ha => coe_ne_zero ha h1.symm
  rw [ha, map_zero] at h
  exact (IsLocalization.map_units (Localization.AtPrime w.asIdeal) (⟨s, hs⟩ : w.asIdeal.primeCompl)).mul_left_eq_zero.1 h

theorem isDatumAt_local {ℓ : ℕ} {K : Type} [Field K] (finite : Finite K) {g : Gal(Qb/ℚ)}
    (hφ : ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = ((a : k) : Qb)) (max : P.IsMaximal) (away : (ℓ : 𝓞 Qb) ∉ P)
    (lies : w.asIdeal = P.comap (algebraMap (𝓞 k) (𝓞 Qb))) (fixes : ∀ x ∈ k, g x = x)
    (frobenius : ∀ x : 𝓞 Qb, g • x - x ^ Nat.card K ∈ P) {res : Localization.AtPrime w.asIdeal →+* K} {j : K →+* 𝓞 Qb ⧸ P}
    (hj : ∀ a : 𝓞 k, j (res (algebraMap (𝓞 k) _ a)) = Ideal.Quotient.mk P (algebraMap (𝓞 k) (𝓞 Qb) a)) :
    IsDatumAt ℓ φ res g P j where
  finite := finite
  max := max
  away := away
  number := ⟨k, NumberField.to_finiteDimensional, mem_field hφ⟩
  reduces z := by
    obtain ⟨a, s, hs, h⟩ := exists_frac z
    refine ⟨algebraMap (𝓞 k) (𝓞 Qb) a, algebraMap (𝓞 k) (𝓞 Qb) s, fun hP => hs (lies.ge (Ideal.mem_comap.2 hP)), ?_, ?_⟩
    · rw [coe_algebraMap, coe_algebraMap, ← hφ, ← hφ, ← map_mul, h]
    · rw [← hj, ← hj, ← map_mul, ← map_mul, h]
  fixes z := fixes _ (mem_field hφ z)
  frobenius := frobenius

theorem exists_eq_of_integral (hφ : ∀ a : 𝓞 k, φ (algebraMap (𝓞 k) _ a) = ((a : k) : Qb)) (prime : P.IsPrime)
    (lies : w.asIdeal = P.comap (algebraMap (𝓞 k) (𝓞 Qb))) {x : Qb} (hx : x ∈ k) {a b : 𝓞 Qb} (hb : b ∉ P)
    (h : x * b = a) : ∃ z, φ z = x := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 k) w.ne_bot (Localization.AtPrime w.asIdeal)
  obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 k)) (⟨x, hx⟩ : k)
  have hv : (((v : 𝓞 k) : k) : Qb) ≠ 0 := coe_ne_zero (nonZeroDivisors.ne_zero v.2)
  have huv' : x * (((v : 𝓞 k) : k) : Qb) = ((u : k) : Qb) := congrArg Subtype.val huv
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (𝓞 k) (Localization.AtPrime w.asIdeal) u) (algebraMap (𝓞 k) _ (v : 𝓞 k))
  · have h1 := congrArg φ hc
    rw [map_mul, hφ, hφ, ← huv'] at h1
    have h2 : x * φ c = 1 := mul_right_cancel₀ hv (by linear_combination h1)
    obtain ⟨m, s, hs, hm⟩ := exists_frac c
    have h3 := congrArg φ hm
    rw [map_mul, hφ, hφ] at h3
    have h4 : x * ((m : k) : Qb) = ((s : k) : Qb) := by rw [← h3, ← mul_assoc, h2, one_mul]
    by_cases hw : m ∈ w.asIdeal
    · exfalso
      have h5 : a * algebraMap (𝓞 k) (𝓞 Qb) m = algebraMap (𝓞 k) (𝓞 Qb) s * b := by
        apply RingOfIntegers.ext
        change (a : Qb) * ((m : k) : Qb) = ((s : k) : Qb) * (b : Qb)
        rw [← h, ← h4]; ring
      have h6 : algebraMap (𝓞 k) (𝓞 Qb) s * b ∈ P := h5 ▸ P.mul_mem_left a (Ideal.mem_comap.1 (lies.le hw))
      rcases prime.mem_or_mem h6 with h7 | h7
      · exact hs (lies.ge (Ideal.mem_comap.2 h7))
      · exact hb h7
    · refine ⟨IsLocalization.mk' _ s (⟨m, hw⟩ : w.asIdeal.primeCompl), mul_right_cancel₀ (coe_ne_zero' hw) ?_⟩
      rw [h4, ← hφ, ← hφ, ← map_mul]
      exact congrArg φ (IsLocalization.mk'_spec _ s (⟨m, hw⟩ : w.asIdeal.primeCompl))
  · have h1 := congrArg φ hc
    rw [map_mul, hφ, hφ, ← huv'] at h1
    exact ⟨c, mul_right_cancel₀ hv (by linear_combination h1)⟩

omit [NumberField k] in
theorem res_eq {ℓ : ℕ} {R R' K : Type} [CommRing R] [CommRing R'] [Field K] {g : Gal(Qb/ℚ)} {φ : R →+* Qb} {φ' : R' →+* Qb}
    {res : R →+* K} {res' : R' →+* K} {j : K →+* 𝓞 Qb ⧸ P} (h : IsDatumAt ℓ φ res g P j) (h' : IsDatumAt ℓ φ' res' g P j)
    {r r'} (e : φ r = φ' r') : res r = res' r' := by
  have := h.max
  obtain ⟨a, b, hb, h1, h2⟩ := h.reduces r
  obtain ⟨a', b', hb', h1', h2'⟩ := h'.reduces r'
  have h3 : a * b' = a' * b := by
    apply RingOfIntegers.ext
    change (a : Qb) * (b' : Qb) = (a' : Qb) * (b : Qb)
    rw [← h1, ← h1', e]; ring
  have h4 := congrArg (Ideal.Quotient.mk P) h3
  rw [map_mul, map_mul, ← h2, ← h2'] at h4
  apply j.injective
  refine mul_right_cancel₀ (mul_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 hb) (mt Ideal.Quotient.eq_zero_iff_mem.1 hb')) ?_
  linear_combination h4

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.FrobeniusRootsLocalRing
