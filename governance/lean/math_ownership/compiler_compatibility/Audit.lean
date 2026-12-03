import Lean
import BlackHoles.HappyThreeReadings
import CheapPhases.EighthTurnBoundary
import CognitiveWarfare.Source.BoundedLoss
import CognitiveWarfare.Source.CheckedArchive
import CognitiveWarfare.Source.InterventionPlanning
import CognitiveWarfare.Source.LatencyEndpoints
import CognitiveWarfare.Source.ReportFibers
import Computation.ModularDigons
import Computation.WordRewriting
import Reasoning.EncounterTestimony
import WitnessedDifference.DyadicEncounterHandover
import WitnessedDifference.H3SeedBaseSecond
import WitnessedDifference.LorentzSprinklingObstruction
import WitnessedDifference.ResidueRefinement
import WitnessedDifference.ToricCodeSmallSurfaces
import WitnessedDifference.TseitinParity

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modNames : List Name := [`BlackHoles.HappyThreeReadings, `CheapPhases.EighthTurnBoundary, `CognitiveWarfare.Source.BoundedLoss, `CognitiveWarfare.Source.CheckedArchive, `CognitiveWarfare.Source.InterventionPlanning, `CognitiveWarfare.Source.LatencyEndpoints, `CognitiveWarfare.Source.ReportFibers, `Computation.ModularDigons, `Computation.WordRewriting, `Reasoning.EncounterTestimony, `WitnessedDifference.DyadicEncounterHandover, `WitnessedDifference.H3SeedBaseSecond, `WitnessedDifference.LorentzSprinklingObstruction, `WitnessedDifference.ResidueRefinement, `WitnessedDifference.ToricCodeSmallSurfaces, `WitnessedDifference.TseitinParity]
  let owners ← modNames.mapM fun mod => do
    let some idx := env.getModuleIdx? mod | throwError "module {mod} missing"
    pure idx
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless owners.contains idx do continue
    unless ci.isTheorem do continue
    let attrs ← collectAxioms n
    let t ← liftTermElabM <| withOptions (fun o => ((o.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.explicit true) do
      pure (← Meta.ppExpr ci.type).pretty
    let row := Json.mkObj [("module", toJson env.header.moduleNames[idx.toNat]!.toString), ("name", toJson (privateToUserName n).toString), ("private", toJson (isPrivateName n)), ("type", toJson t), ("axioms",toJson ((attrs.qsort Name.lt).map Name.toString))]
    IO.println row.compress
