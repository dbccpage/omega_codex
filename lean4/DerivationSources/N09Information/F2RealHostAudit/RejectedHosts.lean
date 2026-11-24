import WitnessedDifference.ActivationScore

/-! Negative interface probes in the current F2 import closure.
These check unavailable instances/names, not a theorem that no future host exists.
All three expected errors must occur for this fixture to elaborate successfully. -/

/--
error: failed to synthesize
  Lean.Grind.Field Float

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Lean.Grind.Field Float

/--
error: failed to synthesize
  Lean.Grind.Field Int

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Lean.Grind.Field Int

/-- error: Unknown identifier `Real` -/
#guard_msgs in
#check Real
