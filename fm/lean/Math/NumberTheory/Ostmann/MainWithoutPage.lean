import number_theory.ostmann.preliminaries.ReducedPublishedInputs
import number_theory.ostmann.zero_density.ProgressionWithoutPage
import number_theory.ostmann.zero_density.ActualComplexZeroRegion

namespace OAI

/-! # Exact main statements after discharging the Page and zero-region inputs -/

namespace Ostmann

theorem twoInfiniteSummandsImpossible_without_page_input
    (P : PublishedProgressionEstimate) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    TwoInfiniteSummandsImpossible :=
  twoInfiniteSummandsImpossible_without_real_zero_input P.toPublished ls hsize hSiegel
    sieve hD actualComplexZeroRegion

theorem inverseGoldbach_without_page_input
    (P : PublishedProgressionEstimate) (ls : PublishedAdditiveLargeSieve)
    (hsize : PublishedSummandSizeBound) (hSiegel : PublishedSiegelBound)
    (sieve : PublishedQuadraticLargeSieve)
    (hD : PublishedComplexZeroDensity actualCharacterZeros) :
    InverseGoldbach :=
  inverseGoldbach_without_real_zero_input P.toPublished ls hsize hSiegel
    sieve hD actualComplexZeroRegion

end Ostmann

end OAI
