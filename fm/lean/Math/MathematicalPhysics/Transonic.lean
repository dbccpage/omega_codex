import MathematicalPhysics.Transonic.Phase.MellinCoefficients
import MathematicalPhysics.Transonic.Profile.FiniteExistence
import MathematicalPhysics.Transonic.Shooting.FiniteExistence
import MathematicalPhysics.Transonic.Phase.Existence
import MathematicalPhysics.Transonic.Shooting.ExteriorSegment
import MathematicalPhysics.Transonic.Shooting.RegularLowRange
import MathematicalPhysics.Transonic.Shooting.RegularHighRange

/-!
# Relativistic transonic profiles for the septic wave equation

The global profile construction follows Buckmaster and Chen, and the phase
identities follow Shao, Wei, and Zhang. These profiles provide the relativistic
profile input in *Real-valued blowup for the defocusing septic wave equation*
by OpenAI.
-/
