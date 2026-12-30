import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.SplitPrime
section
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PrimesUnderPlaces

theorem absNorm_span_nat {L : Fld} [NumberField L] (n : ℕ) :
    Ideal.absNorm (Ideal.span {((n : ℕ) : 𝓞 L)}) = n ^ Module.finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton]
  have : ((n : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) (n : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

theorem prime_dvd_absNorm {L : Fld} [NumberField L] {ℓ : ℕ} (hℓ : ℓ.Prime) (w : Pl L)
    (h : ((ℓ : ℕ) : 𝓞 L) ∈ w.asIdeal) : ℓ ∣ Ideal.absNorm w.asIdeal := by
  have h1 : Ideal.absNorm w.asIdeal ∣ ℓ ^ Module.finrank ℚ L :=
    absNorm_span_nat (L := L) ℓ ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hℓ).1 h1
  have h2 := NumberField.HeightOneSpectrum.one_lt_absNorm w
  rw [hf] at h2 ⊢
  exact dvd_pow_self ℓ (by rintro rfl; simp at h2)

theorem absNorm_ne_zero' {L : Fld} [NumberField L] (w : Pl L) : Ideal.absNorm w.asIdeal ≠ 0 := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm w
  omega

theorem exists_over {L : Fld} [NumberField L] {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ w : Pl L, ((ℓ : ℕ) : 𝓞 L) ∈ w.asIdeal := by
  have hne : Ideal.span {((ℓ : ℕ) : 𝓞 L)} ≠ ⊤ := by
    intro h
    have h1 := absNorm_span_nat (L := L) ℓ
    rw [h, Ideal.absNorm_top] at h1
    have hd : 0 < Module.finrank ℚ L := Module.finrank_pos
    have : 1 < ℓ ^ Module.finrank ℚ L := Nat.one_lt_pow hd.ne' hℓ.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem : ((ℓ : ℕ) : 𝓞 L) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have h0 : ((ℓ : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  refine ⟨⟨M, hM.isPrime, ?_⟩, hmem⟩
  rintro rfl
  exact h0 ((Submodule.mem_bot _).1 hmem)

theorem mem_comparisonPlaces {L : Fld} [NumberField L] [IsCMField L] {l c : ℕ} {E₀ : Fld} {S : Finset (Pl L)} {w : Pl L}
    (h1 : w ∉ S) (h2 : cP w ≠ w) (h3 : UnitarySimilitudeShimura.SplitE E₀ w) (h4 : ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1) :
    w ∈ ComparisonPlaces₃ l c E₀ S := ⟨h1, h2, h3, h4⟩

end PrimesUnderPlaces
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LargePrimeOffSet

theorem absNorm_dvd_pow {L : Fld} [NumberField L] {p : ℕ} (w : Pl L) (h : ((p : ℕ) : 𝓞 L) ∈ w.asIdeal) :
    Ideal.absNorm w.asIdeal ∣ p ^ Module.finrank ℚ L :=
  PrimesUnderPlaces.absNorm_span_nat (L := L) p ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)

theorem exists_off {L : Fld} [NumberField L] {l : ℕ} (hl : l.Prime) :
    ∃ w : Pl L, ((l : ℕ) : 𝓞 L) ∉ w.asIdeal := by
  obtain ⟨p, hp, hpl⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ l := by
    by_cases h : l = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, fun e => h e.symm⟩
  obtain ⟨w, hw⟩ := PrimesUnderPlaces.exists_over (L := L) hp
  refine ⟨w, fun hl' => hpl ?_⟩
  have h1 := (PrimesUnderPlaces.prime_dvd_absNorm hl w hl').trans (absNorm_dvd_pow w hw)
  exact ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h1)).symm

theorem not_dvd {l q c e : ℕ} (hl : l.Prime) (hq : 1 < q) (hc : q ^ 4 ≤ c) (he : 0 < e) (he2 : e ≤ 2) :
    ¬ l ^ (c + 1) ∣ q ^ (2 * e) - 1 := by
  have h1 : 1 < q ^ (2 * e) := Nat.one_lt_pow (by omega) hq
  have h2 : q ^ (2 * e) ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
  have h4 : 2 ^ (c + 1) ≤ l ^ (c + 1) := Nat.pow_le_pow_left hl.two_le _
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem bigEx_main : BigEx := by
  intro L _ l hl
  obtain ⟨w, hw⟩ := exists_off (L := L) hl
  refine ⟨Ideal.absNorm w.asIdeal ^ 4, fun c hc => ⟨w, hw, fun e he he2 => ?_⟩⟩
  exact not_dvd hl (NumberField.HeightOneSpectrum.one_lt_absNorm w) hc he he2

end LargePrimeOffSet
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GoodPrimeComparisonPlaces

theorem s1_sub {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime] {a : ℕ} {δ₀ : ℝ}
    {D : WeightedPointData L l m a δ₀} {q : ℕ} (V : WeightedPointLevelData D q) : V.S1 ⊆ V.S2 := by
  have hS : D.S ⊆ D.S₂ := by
    rw [D.hq₂.2.2.2]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  intro w hw
  simp only [WeightedPointLevelData.S1, WeightedPointLevelData.S2, addTaylorWilesPlaces, Finset.mem_union] at hw ⊢
  rcases hw with (h | h) | h
  · exact Or.inl (Or.inl (hS h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem comparison_places_over_good_prime : ComparisonPlacesOverGoodPrime := by
  intro L _ _ l m _ a δ₀ D A q V
  refine ⟨⟨V.S2.biUnion (fun v => (Ideal.absNorm v.asIdeal).primeFactors), ?_⟩, ?_⟩
  · intro ℓ hℓ hbad v hv hmem
    exact hbad (Finset.mem_biUnion.2 ⟨v, hv, Nat.mem_primeFactors.2
      ⟨hℓ, PrimesUnderPlaces.prime_dvd_absNorm hℓ v hmem, PrimesUnderPlaces.absNorm_ne_zero' v⟩⟩)
  · rintro ℓ ⟨hp, hsp, hdiv, hS2⟩
    obtain ⟨w, hw⟩ := PrimesUnderPlaces.exists_over (L := L) hp
    obtain ⟨hne, hse, habs⟩ := FramedDeformation.PlacesOverSplitPrime.placesOverSplitPrimeInCM_main L D.E₀ ℓ w D.fld.bl.1 hp hsp hw
    have h2 : w ∉ V.S2 := fun h => hS2 w h hw
    have h4 : ¬ l ^ (D.c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 := by rw [habs]; exact hdiv
    exact ⟨w, hw, PrimesUnderPlaces.mem_comparisonPlaces (fun h => h2 (s1_sub V h)) hne hse h4, PrimesUnderPlaces.mem_comparisonPlaces h2 hne hse h4⟩

end GoodPrimeComparisonPlaces
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem comparisonPlacesOverGoodPrime_holds : ComparisonPlacesOverGoodPrime := GoodPrimeComparisonPlaces.comparison_places_over_good_prime

theorem bigEx_holds : BigEx := LargePrimeOffSet.bigEx_main

end WeightedShifting

end
