import ResearchNativeBridge.Observe

/-!
# Observation test for the frozen Genesis profile

Compile this file in the native_bridge package at Genesis revision
`f7bc4af97ed616c9f03c791dc038ae65146bd9ff`. The two states have distinct
budget encodings, and the target replays the exact budget writes in both
directions. The faithful-observation statement ranges over every static map
and every commuting translation into the fixed passage.
-/

open ResearchNativeBridge PrimitivePassage

example : toggleSim.enc true ≠ toggleSim.enc false ∧
    core (toggleSim.enc true) = core (toggleSim.enc false) := toggle_encoding

example : toggleSim.tr false () = [.setBudget 1] ∧ toggleSim.tr true () = [.setBudget 0] ∧
    (run step (toggleSim.tr false ()) (toggleSim.enc false)).budget = 1 ∧
    run step [PEvent.setBudget 1, PEvent.setBudget 0] (toggleSim.enc false) = toggleSim.enc false :=
  ⟨rfl, rfl, rfl, rfl⟩

example : nobs (toggleSim.enc true) = nobs (toggleSim.enc false) := rfl

example : ¬ ∃ m : ObsSim toggle id, ∀ a b, m.obsMap a = m.obsMap b → a = b :=
  fun ⟨m, faithful⟩ => toggle_no_faithful_obs m faithful

example : ∃ m : ObsSim step nobs, ∀ a b, m.obsMap a = m.obsMap b → a = b :=
  ⟨idObsSim, idObsSim_faithful⟩
