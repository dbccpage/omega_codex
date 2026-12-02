import mathematical_physics.transonic.phase.MellinCoefficients
import mathematical_physics.transonic.profile.FiniteExistence
import mathematical_physics.transonic.shooting.FiniteExistence
import mathematical_physics.transonic.phase.Existence
import mathematical_physics.transonic.shooting.ExteriorSegment
import mathematical_physics.transonic.shooting.RegularLowRange
import mathematical_physics.transonic.shooting.RegularHighRange

/-!
# Relativistic transonic profiles for the septic wave equation

The global profile construction follows Buckmaster and Chen, and the phase
identities follow Shao, Wei, and Zhang. These profiles provide the relativistic
profile input in *Real-valued blowup for the defocusing septic wave equation*
by OpenAI.
-/
