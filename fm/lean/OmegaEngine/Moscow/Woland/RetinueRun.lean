/-!
W-RUN decisions for the Woland retinue runner.

These predicates match the shipped checks in `matryoshka_distill.py` and
`woland_live_suite.py`. They do not discharge a later wave, a live provider
call, or an archive move. `modelFamily` classifies the recorded model ids by
whole-string equality. It does not decode a general UTF-8 prefix.
-/
set_option autoImplicit false

namespace OmegaEngine.Moscow.Woland

def runnerVersion : String := "v1.3"

/-- Family label for the recorded W-RUN model ids. Any other id returns `""`. -/
def modelFamily (modelId : String) : String :=
  if modelId == "meta/muse-ember-1.1:free" || modelId == "meta/other" then "meta"
  else if modelId == "nvidia/nemotron-3.5-super-vl:free"
      || modelId == "nvidia/nemotron-3-ultra-550b-a55b:free" then "nvidia"
  else if modelId == "recursive/flint-v1.1:free" then "recursive"
  else ""

def firstDifferentFamily (avoid : String) (pool : List String) : Option String :=
  match pool with
  | [] => none
  | model :: rest =>
      if modelFamily model != modelFamily avoid then some model
      else firstDifferentFamily avoid rest

/-- Archive moves only when both fields match these strings exactly. -/
def archiveAdmitted (completeness stopAfter : String) : Bool :=
  completeness == "FULL" && stopAfter == "l4"

/-- A fallback is rejected exactly when the string is not empty. -/
def fallbackRejected (fallback : String) : Bool :=
  fallback != ""

def liveModeAuthorized (mode : String) : Bool :=
  mode == "offline"

def missingFuguBaseError : String :=
  "fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env"

def wave0Paths : List String := [
  "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/001_the_omega_engine.md",
  "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/textbook.md",
  "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/the_white_barn.md",
  "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_narrative_system.md",
  "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_trace_system.md"
]

def heldOutExtraction : List String := [
  "experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md",
  "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md"
]

/-- `W-RUN` lists no archive path. -/
def wRunAllowedArchive : List String := []

theorem runner_version_is_v13 : runnerVersion = "v1.3" := rfl

theorem exact_full_l4 : archiveAdmitted "FULL" "l4" = true := by decide

theorem trailing_completeness_refused : archiveAdmitted "FULL " "l4" = false := by decide

theorem trailing_stop_refused : archiveAdmitted "FULL" "l4 " = false := by decide

theorem nonempty_fallback_rejected :
    fallbackRejected "https://silent-fallback.invalid/v1" = true := by decide

theorem empty_fallback_not_rejected : fallbackRejected "" = false := by decide

theorem live_mode_refused : liveModeAuthorized "live" = false := by decide

theorem offline_mode_authorized : liveModeAuthorized "offline" = true := by decide

theorem missing_fugu_base_names_the_variable :
    missingFuguBaseError = "fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env" := rfl

theorem recorded_models_differ_in_family :
    firstDifferentFamily "meta/muse-ember-1.1:free"
      ["meta/muse-ember-1.1:free",
       "nvidia/nemotron-3.5-super-vl:free",
       "nvidia/nemotron-3-ultra-550b-a55b:free",
       "recursive/flint-v1.1:free"]
      = some "nvidia/nemotron-3.5-super-vl:free" := by decide

theorem same_family_pool_refuses :
    firstDifferentFamily "meta/muse-ember-1.1:free"
      ["meta/muse-ember-1.1:free", "meta/other"] = none := by decide

theorem held_002_not_in_wave0 :
    wave0Paths.elem
      "experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md" = false := by
  decide

theorem held_003_not_in_wave0 :
    wave0Paths.elem
      "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md" = false := by
  decide

theorem held_out_pair_matches_the_two_names :
    heldOutExtraction =
      ["experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md",
       "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md"] := rfl

theorem wRun_allows_no_archive : wRunAllowedArchive = [] := rfl

end OmegaEngine.Moscow.Woland
