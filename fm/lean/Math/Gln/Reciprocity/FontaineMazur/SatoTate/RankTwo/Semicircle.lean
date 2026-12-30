import Gln.Reciprocity.FontaineMazur.SatoTate.RankTwo.ChebyshevTraces

namespace FontaineMazurTheory

open SatoTate.RankTwo in
theorem semicircleLawInRankTwo : SemicircleLawInRankTwo := by
  intro F _ _ ℓ _ w ρ t h large a b
  obtain ⟨ι, h⟩ := h.exists_hasTraces
  refine semicircle_of_means h.abs_le fun n ne => ?_
  obtain ⟨m, mean, occurs⟩ := h.exists_mean ne
  obtain rfl : m = 0 := by_contra fun pos => (occurs pos).elim (not_isSummand_symmetric large ne)
  simpa using mean

end FontaineMazurTheory
