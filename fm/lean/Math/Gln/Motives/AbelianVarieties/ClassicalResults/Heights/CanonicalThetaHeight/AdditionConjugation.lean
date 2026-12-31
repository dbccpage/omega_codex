import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AdditionGraphClosed
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates

set_option autoImplicit false

namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight

theorem sConj : SiegelFamilyConjugation := by
  intro ℓ _ g d U ζ ε D Φ _ L τ p hp
  obtain ⟨φ, h, ht⟩ := (SiegelFamily.AdditionGraphClosed.mem_graph VersalFamily.coords L p).1 hp
  exact (SiegelFamily.AdditionGraphClosed.mem_graph VersalFamily.coords L _).2 ⟨τ.toRingHom.comp φ, congrArg (τ ∘ ·) h, ht.map VersalFamily.coords τ.toRingHom⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
