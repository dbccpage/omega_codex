import mathematical_physics.boltzmann.branching.PeriodicExistenceReduction
import mathematical_physics.boltzmann.compactness.PeriodicExistenceDischarge

namespace OAI

/-! # Global nonuniqueness via periodic continuation -/
namespace BoltzmannNonuniqueness

theorem nonuniqueness_proved : NonuniquenessStatement :=
  nonuniqueness_without_averaging_input periodicExistenceInput

end BoltzmannNonuniqueness

end OAI
