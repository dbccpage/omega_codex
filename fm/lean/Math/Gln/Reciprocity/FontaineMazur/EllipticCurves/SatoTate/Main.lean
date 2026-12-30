import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.NormalisedTraces
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.LargeImage
import Gln.Reciprocity.FontaineMazur.SatoTate.RankTwo.Semicircle
import Gln.AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion

open NumberField SerreUniformityQuestion GaloisImages

namespace FontaineMazurTheory

theorem Elliptic.exists_containsSpecialLinear {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h : ∀ (e : K →+* ℂ) (α : ℂ), ¬HasComplexMultiplier (W.map e) α) : ∃ ℓ, ℓ.Prime ∧ 3 < ℓ ∧ ContainsSpecialLinear W ℓ := by
  obtain ⟨c, large⟩ : ∃ c, LargeImageAbove c := ⟨_, SerreUniformityQuestion.statement.1⟩
  obtain ⟨ℓ, le, prime⟩ := Nat.exists_infinite_primes (c * Module.finrank ℚ K ^ 4 + 4)
  exact ⟨ℓ, prime, by omega, (large K W (fun e L periods α keeps =>
    by_contra fun no => h e α ⟨not_exists.1 no, L, periods.1, periods.2, keeps⟩) ℓ prime (by omega)).1⟩

open Elliptic in
theorem satoTateForEllipticCurves : SatoTateForEllipticCurves := by
  intro K _ _ W ne without
  have := isElliptic_of_ne_zero ne
  obtain ⟨ℓ, prime, large, image⟩ := exists_containsSpecialLinear (W.baseChange K) without
  have := Fact.mk prime
  obtain ⟨ρ, h⟩ := exists_isTateRep ℓ (W.baseChange K)
  exact semicircleLawInRankTwo K ℓ 1 _ _ (h.hasNormalisedTraces ne) fun H _ ⟨_, ne, eigen⟩ => ne (h.eq_zero_of_finiteIndex image large H eigen)

end FontaineMazurTheory
