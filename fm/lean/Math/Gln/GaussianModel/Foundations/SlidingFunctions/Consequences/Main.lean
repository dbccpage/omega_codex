import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.FieldOfMotives
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Conductor
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ZetaExample

namespace GaussianFoundations.SlidingFunctions.Consequences
variable [Weights] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : GaussianFoundations.Integers.Theta L} {F : Motives.Frobenii Θ.primes} {Z : Flow}
  (G : Ground Θ F) (E : Extension Θ F Z) [P : HasPackets (G.tower E)]
include P

theorem theorems (int : IntegerTraces) : Theorems :=
  letI 𝒢 := lift (G.tower E)
  ⟨choices, riemannForMotives 𝒢, riemannForSystems 𝒢, squareRootCancellation 𝒢 int, independenceOfL 𝒢, conductorOfProduct 𝒢, (hasFieldsOfMotives G E).oneGroup⟩

theorem fieldOfMotives : FieldOfMotives := ⟨L, ‹_›, ‹_›, ‹_›, Θ, F, G.large, G.appendix, ⟨Z, E, P.theorems⟩, hasFieldsOfMotives G E⟩

theorem hasLFunctions : LFunctions := lFunctions (lift (G.tower E))

end GaussianFoundations.SlidingFunctions.Consequences
