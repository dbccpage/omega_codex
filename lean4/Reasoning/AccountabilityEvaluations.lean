/-! F01–F15 inputs projected from accountability_fixtures.json. The Rust
suite verifies the complete expected block, including terminalization and its
planted wrong entries. This table independently recomputes each evaluation. -/
namespace Reasoning.AccountabilityEvaluations
abbrev Observations := List (String × String)
structure World where
  obs : Observations
  allows : List String
structure Fixture where
  id : String
  fresh : Bool
  evidence : Observations
  actions : List String
  worlds : List World
inductive Verdict where
  | supported | underdetermined | inconsistent | stale
  deriving DecidableEq
def evaluate (f : Fixture) :=
  let compatible := f.worlds.filter fun w => f.evidence.all fun e => w.obs.contains e
  if !f.fresh then Verdict.stale
  else if compatible.isEmpty then .inconsistent
  else if f.actions.any (fun a => compatible.all fun w => w.allows.contains a) then .supported
  else .underdetermined

def fixtures : List Fixture := [
  ⟨"F01",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F02",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F03",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F04",true,[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F05",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩]⟩,
  ⟨"F06",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩]⟩,
  ⟨"F07",true,[("pumpA_lamp","ON"),("pumpB_lamp","ON")],
    ["CONTINUE","TRIP"], [⟨[("pumpA_lamp","ON"),("pumpB_lamp","ON")],["TRIP"]⟩,⟨[("pumpA_lamp","ON"),("pumpB_lamp","OFF")],["CONTINUE"]⟩,⟨[("pumpA_lamp","OFF"),("pumpB_lamp","ON")],["CONTINUE"]⟩,⟨[("pumpA_lamp","OFF"),("pumpB_lamp","OFF")],["TRIP"]⟩]⟩,
  ⟨"F08",true,[("level_lamp_1","OK"),("level_lamp_2","OK")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp_1","OK"),("level_lamp_2","OK")],["CONTINUE"]⟩,⟨[("level_lamp_1","LOW"),("level_lamp_2","LOW")],["TRIP"]⟩,⟨[("level_lamp_1","OK"),("level_lamp_2","OK")],["TRIP"]⟩]⟩,
  ⟨"F09",true,[("level_lamp_1","OK"),("level_lamp_2","OK")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp_1","OK"),("level_lamp_2","OK")],["CONTINUE"]⟩,⟨[("level_lamp_1","LOW"),("level_lamp_2","LOW")],["TRIP"]⟩,⟨[("level_lamp_1","OK"),("level_lamp_2","LOW")],["TRIP"]⟩,⟨[("level_lamp_1","LOW"),("level_lamp_2","OK")],["TRIP"]⟩]⟩,
  ⟨"F10",true,[("valve_lamp","OPEN"),("field_report","SHUT")],
    ["CONTINUE","TRIP"], [⟨[("valve_lamp","OPEN"),("field_report","OPEN")],["CONTINUE"]⟩,⟨[("valve_lamp","SHUT"),("field_report","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F11",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩]⟩,
  ⟨"F12",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F13",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F14",true,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩,
  ⟨"F15",false,[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],
    ["CONTINUE","TRIP"], [⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["CONTINUE"]⟩,⟨[("level_lamp","LOW"),("pumpA_lamp","ON"),("valve_lamp","OPEN")],["TRIP"]⟩,⟨[("level_lamp","OK"),("pumpA_lamp","ON"),("valve_lamp","SHUT")],["TRIP"]⟩]⟩]

theorem fixture_results : fixtures.map (fun f => (f.id,evaluate f)) = [
  ("F01",Verdict.supported),
  ("F02",Verdict.supported),
  ("F03",Verdict.supported),
  ("F04",Verdict.supported),
  ("F05",Verdict.underdetermined),
  ("F06",Verdict.underdetermined),
  ("F07",Verdict.supported),
  ("F08",Verdict.underdetermined),
  ("F09",Verdict.supported),
  ("F10",Verdict.inconsistent),
  ("F11",Verdict.supported),
  ("F12",Verdict.supported),
  ("F13",Verdict.supported),
  ("F14",Verdict.supported),
  ("F15",Verdict.stale)] := by decide +kernel

end Reasoning.AccountabilityEvaluations
