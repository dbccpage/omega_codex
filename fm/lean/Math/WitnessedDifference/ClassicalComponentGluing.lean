import WitnessedDifference.TraceAndGluing

namespace WitnessedDifference.TraceAndGluing

/-- The classical host instance supplies the choice operation explicitly priced in the DAG. -/
theorem unrestricted_gluing_classical : ComponentHolonomy.UnrestrictedGluing :=
  unrestricted_gluing_of_choice Classical.choice

end WitnessedDifference.TraceAndGluing
