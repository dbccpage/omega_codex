import number_theory.ostmann.zero_density.ActualPageUniqueness
import number_theory.ostmann.zero_density.ComplexRegionFromPage

namespace OAI

/-! # The full-height zero-free region -/

namespace Ostmann

theorem actualComplexZeroRegion : PublishedComplexZeroRegion actualCharacterZeros := by
  obtain ⟨κ, hκ, hpage⟩ := exists_actual_page_uniqueness
  exact complexZeroRegion_of_page κ hκ hpage

end Ostmann

end OAI
