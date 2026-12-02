import analysis.hyperinvariant.Witness
import analysis.hyperinvariant.HilbertClassification
import analysis.hyperinvariant.Transport
import analysis.hyperinvariant.CommutantTopology

namespace OAI

namespace Hyperinvariant
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Every infinite-dimensional separable complex Hilbert space admits a nonzero
norm-quasinilpotent operator with a proper strongly closed transitive commutant. -/
theorem main_theorem (hInf : ¬FiniteDimensional ℂ H) : FullClaim (H := H) := by
  let : Nontrivial H := not_subsingleton_iff_nontrivial.mp (by
    intro hs
    let : Subsingleton H := hs
    exact hInf inferInstance)
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv
    (H := FiniteFactor.SourceHilbert FiniteFactor.SourceCoordinate)
    (K := H) source_infiniteDimensional hInf
  exact fullClaim_of_mainClaim (mainClaim_transport e source_mainClaim)

end Hyperinvariant

end OAI
