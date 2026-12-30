import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions
set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.CompletelySplitPlaces

theorem arith {ℓ d n : ℕ} (hℓ : ℓ.Prime) (hd : 0 < d) (h : ℓ ^ (padicValNat ℓ (4 * d) + 1) ∣ n ^ 2 + d) :
    ∃ j, padicValNat ℓ (4 * d) = 2 * j ∧ ℓ ^ j ∣ 2 * n := by
  have := Fact.mk hℓ
  set a := padicValNat ℓ (4 * d) with ha
  have h4 : (4 * d) ≠ 0 := by omega
  have hN : ℓ ^ (a + 1) ∣ (2 * n) ^ 2 + 4 * d := by
    have e : (2 * n) ^ 2 + 4 * d = 4 * (n ^ 2 + d) := by ring
    rw [e]; exact Dvd.dvd.mul_left h 4
  have hnd : ¬ ℓ ^ (a + 1) ∣ 4 * d := pow_succ_padicValNat_not_dvd h4
  have hda : ℓ ^ a ∣ 4 * d := pow_padicValNat_dvd
  by_cases h0 : 2 * n = 0
  · exact absurd (by rw [h0] at hN; simpa using hN) hnd
  set b := padicValNat ℓ (2 * n)
  have hsq0 : (2 * n) ^ 2 ≠ 0 := pow_ne_zero _ h0
  have hv2 : padicValNat ℓ ((2 * n) ^ 2) = 2 * b := padicValNat.pow (2 * n) 2
  rcases lt_trichotomy (2 * b) a with hlt | heq | hgt
  · exfalso
    have h1 : ℓ ^ (2 * b + 1) ∣ 4 * d := (pow_dvd_pow ℓ hlt).trans hda
    have h2 : ℓ ^ (2 * b + 1) ∣ (2 * n) ^ 2 + 4 * d := (pow_dvd_pow ℓ (by omega)).trans hN
    have h3 : ℓ ^ (2 * b + 1) ∣ (2 * n) ^ 2 := (Nat.dvd_add_left h1).1 h2
    rw [padicValNat_dvd_iff_le hsq0] at h3
    omega
  · exact ⟨b, heq.symm, pow_padicValNat_dvd⟩
  · exfalso
    have h1 : ℓ ^ (a + 1) ∣ (2 * n) ^ 2 := (padicValNat_dvd_iff_le hsq0).2 (by omega)
    exact hnd ((Nat.dvd_add_right h1).1 hN)

theorem conj_neg {L : Type} [Field L] [NumberField L] [IsCMField L] {d : ℕ} (hd : 0 < d) (x : L)
    (hx : x ^ 2 = -(d : L)) : IsCMField.complexConj L x = -x := by
  let φ : L →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj, map_neg]
  have h : φ x ^ 2 = -(d : ℂ) := by rw [← map_pow, hx]; simp
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
    Complex.natCast_im] at h1 h2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e1 : (φ x).re * (φ x).im = 0 := by linarith
  have ha : (φ x).re = 0 := by
    rcases mul_eq_zero.1 e1 with e | e
    · exact e
    · rw [e] at h1; nlinarith [sq_nonneg (φ x).re]
  apply Complex.ext <;> simp [ha]

theorem splitE_of {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {E₀ : CharactersWithLocalConditions.Fld} (hB : UnitarySimilitudeShimura.Base L E₀) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) (w : HeightOneSpectrum (𝓞 L)) (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) :
    UnitarySimilitudeShimura.SplitE E₀ w := by
  obtain ⟨d, δ, hd, hδ, hE⟩ := hB.iq
  have hc := (hs w hw).1
  have hv := AutomorphicCohomology.SplitPlacesConjugationFree.intValuation_prime_eq_exp_neg_one w (hs w hw).2
  have hδE : δ ∈ E₀ := hE ▸ IntermediateField.mem_adjoin_simple_self ℚ δ
  have hδL : δ ∈ L := hB.le hδE
  set δL : L := ⟨δ, hδL⟩ with hδLdef
  have hsq : δL ^ 2 = -(d : L) := Subtype.ext (by simpa using hδ)
  have hint : IsIntegral ℤ δL := IsIntegral.of_pow two_pos (by
    rw [hsq]
    have : IsIntegral ℤ (algebraMap ℤ L (-(d : ℤ))) := isIntegral_algebraMap
    simpa using this)
  set y : 𝓞 L := ⟨δL, hint⟩ with hydef
  have hyL : (y : L) = δL := rfl
  have hy2 : y ^ 2 = -(d : 𝓞 L) := RingOfIntegers.ext (by simpa [hyL] using hsq)
  by_contra H
  simp only [UnitarySimilitudeShimura.SplitE, not_exists, not_and, not_not] at H
  set c := IsCMField.ringOfIntegersComplexConj L
  have st1 : ∀ x : 𝓞 L, ((x : L) : Qb) ∈ E₀ → x - c x ∈ w.asIdeal := fun x hx => by
    obtain ⟨n, hn⟩ := AutomorphicCohomology.SplitPlacesConjugationFree.exists_nat hℓ w hw hc hv 1 x
    rw [pow_one] at hn
    have hxE : (((x - n : 𝓞 L) : L) : Qb) ∈ E₀ := by
      have := E₀.sub_mem hx (E₀.natCast_mem n)
      simpa using this
    have h1 : c (x - n) ∈ w.asIdeal := (UnitarySimilitudeShimura.E.mem_cPl w _).1 (H _ hn hxE)
    have h2 := w.asIdeal.sub_mem hn (by simpa [map_sub, map_natCast] using h1)
    have e : x - (n : 𝓞 L) - (c x - n) = x - c x := by ring
    rw [← e]; simpa using h2
  have hdL : (0 : L) ≠ (ℓ : L) := by exact_mod_cast hℓ.ne_zero.symm
  obtain ⟨n, hn⟩ := AutomorphicCohomology.SplitPlacesConjugationFree.exists_nat hℓ w hw hc hv (padicValNat ℓ (4 * d) + 1) y
  have hmem : ((n ^ 2 + d : ℕ) : 𝓞 L) ∈ w.asIdeal ^ (padicValNat ℓ (4 * d) + 1) := by
    have e : ((n ^ 2 + d : ℕ) : 𝓞 L) = -((y - n) * (y + n)) := by push_cast; linear_combination hy2
    rw [e]; exact neg_mem (Ideal.mul_mem_right _ _ hn)
  have hdv := (AutomorphicCohomology.SplitPlacesConjugationFree.nat_mem_pow_iff hℓ w hw hv _ _).1 hmem
  obtain ⟨j, hj, hjn⟩ := arith hℓ hd hdv
  obtain ⟨T, hT⟩ := hjn
  obtain ⟨N₀, hN₀⟩ := (pow_dvd_pow ℓ (show 2 * j ≤ padicValNat ℓ (4 * d) + 1 by omega)).trans hdv
  have := Fact.mk hℓ
  obtain ⟨M, hM⟩ : ℓ ^ (2 * j) ∣ 4 * d := hj ▸ pow_padicValNat_dvd
  have hMl : ¬ ℓ ∣ M := fun ⟨r, hr⟩ => pow_succ_padicValNat_not_dvd (p := ℓ) (n := 4 * d) (by omega)
    (by rw [hj, hM, hr, pow_succ]; exact ⟨r, by ring⟩)
  set u : L := (ℓ : L) ^ j with hu
  have hu0 : u ≠ 0 := pow_ne_zero _ hdL.symm
  have hTu : (T : L) * u = 2 * n := by
    have := congrArg (fun t : ℕ => (t : L)) hT; push_cast at this; rw [this, hu]; ring
  have hNu : (N₀ : L) * u ^ 2 = n ^ 2 + d := by
    have := congrArg (fun t : ℕ => (t : L)) hN₀; push_cast at this; rw [this, hu, ← pow_mul]; ring
  have hMu : (M : L) * u ^ 2 = 4 * d := by
    have := congrArg (fun t : ℕ => (t : L)) hM; push_cast at this; rw [this, hu, ← pow_mul]; ring
  set αL : L := (δL - n) / u with hαL
  have e1 : αL * u = δL - n := div_mul_cancel₀ _ hu0
  have key : αL ^ 2 + (T : L) * αL + (N₀ : L) = 0 := by
    have h' : (αL ^ 2 + (T : L) * αL + (N₀ : L)) * u ^ 2 = 0 := by
      linear_combination (αL * u + δL - n + 2 * n) * e1 + (αL * u) * hTu + hNu + hsq
    exact (mul_eq_zero.1 h').resolve_right (pow_ne_zero _ hu0)
  have hαint : IsIntegral ℤ αL := by
    refine ⟨X ^ 2 + C (T : ℤ) * X + C (N₀ : ℤ), by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simpa using key
  set α : 𝓞 L := ⟨αL, hαint⟩ with hαdef
  have hαE : ((α : L) : Qb) ∈ E₀ := by
    show ((αL : L) : Qb) ∈ E₀
    rw [hαL]
    have := E₀.div_mem (E₀.sub_mem hδE (E₀.natCast_mem n)) (pow_mem (E₀.natCast_mem ℓ) j)
    simpa [hu] using this
  have hβ := st1 α hαE
  have hcα : ((c α : 𝓞 L) : L) = (-δL - n) / u := by
    rw [IsCMField.coe_ringOfIntegersComplexConj]
    show IsCMField.complexConj L αL = _
    rw [hαL, map_div₀, map_sub, map_natCast, hu, map_pow, map_natCast, conj_neg hd δL hsq]
  have hβL : ((α : L) - (c α : L)) * u = 2 * δL := by
    rw [hcα, sub_mul, div_mul_cancel₀ _ hu0]
    show αL * u - _ = _
    rw [e1]; ring
  have hM2 : (M : 𝓞 L) = -((α - c α) ^ 2) := by
    apply RingOfIntegers.ext
    push_cast
    have h' : ((M : L) + ((α : L) - (c α : L)) ^ 2) * u ^ 2 = 0 := by
      linear_combination hMu + (((α : L) - (c α : L)) * u + 2 * δL) * hβL + 4 * hsq
    have := (mul_eq_zero.1 h').resolve_right (pow_ne_zero _ hu0)
    linear_combination this
  have hMw : (M : 𝓞 L) ∈ w.asIdeal := by
    rw [hM2]; exact neg_mem (Ideal.pow_mem_of_mem _ hβ 2 two_pos)
  exact AutomorphicCohomology.SplitPlacesConjugationFree.not_mem_of_coprime hℓ w hw hMl hMw

end NormFunctor.CompletelySplitPlaces
