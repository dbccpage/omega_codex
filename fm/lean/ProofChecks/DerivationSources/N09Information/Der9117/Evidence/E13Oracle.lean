import WitnessedDifference.LggrIPacketInsufficiency
open WitnessedDifference LggrIPacketInsufficiency LggrIPacketInsufficiency.Source
open LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source
open LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def packetFields (p : DefectPacket) : List String := [toString p.delta,toString (b p.ngd),toString (b p.pgd),toString (b p.zdr),toString (b p.egd)]
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 81) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let x := point i
    let t := toOmega x
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 10 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    require (tok[3]! == toString (b (isLocalGreenTriple x)) && isLocalGreenTriple x == EvaluatorGluingDefect.loc t) "local verdict"
    require (tok[4]! == toString (b (isGlobalGreenTriple x)) && isGlobalGreenTriple x == t.eg) "global verdict"
    let p := defectPacket x
    require (omegaPacket t == p) "packet transport"
    let fields := (packetFields p).toArray
    for k in List.range 5 do require (tok[5+k]! == fields[k]!) "full packet"
    row := row+1
  let mut collisions := 0
  let mut samePackets := 0
  for i in List.range 8 do
    for j in List.range 8 do
      let x := point i; let y := point j
      let ox := toOmega x; let oy := toOmega y
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let pe := defectPacket x == defectPacket y
      let sd := sameDiagnosticDashboardDiff x y
      let od := EvaluatorGluingDefect.diagClass ox == EvaluatorGluingDefect.diagClass oy
      let ld := isLocalGreenTriple x != isLocalGreenTriple y
      let gd := isGlobalGreenTriple x != isGlobalGreenTriple y
      let ke := EvaluatorGluingDefect.kindOf ox == EvaluatorGluingDefect.kindOf oy
      require (tok[3]! == toString (b pe) && pe == (omegaPacket ox == omegaPacket oy)) "packet equality"
      require (tok[4]! == toString (b sd) && tok[5]! == toString (b od) && sd == od && (!sd || pe)) "diagnostic relation"
      require (tok[6]! == toString (b ld)) "local inequality"
      require (tok[7]! == toString (b gd)) "global inequality"
      require (tok[8]! == toString (b ke) && ke == pe && pe == (EvaluatorGluingDefect.delta ox == EvaluatorGluingDefect.delta oy)) "kind bridge"
      if pe then samePackets := samePackets+1
      if pe && !sd then
        collisions := collisions+1
        require (ld && gd) "both absolute verdicts"
      row := row+1
  require (samePackets == 26 && collisions == 6) "collision census"
  for code in List.range 8 do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 4 && tok[0]! == "F" && tok[1]! == toString code) "readout identity"
    let value := fun i => code / 2^((defectPacket (point i)).delta+1).toNat % 2 == 1
    let localRecovery := (List.range 8).all fun i => value i == isLocalGreenTriple (point i)
    let globalRecovery := (List.range 8).all fun i => value i == isGlobalGreenTriple (point i)
    require (tok[2]! == toString (b localRecovery) && tok[3]! == toString (b globalRecovery) && !localRecovery && !globalRecovery) "readout obstruction"
    row := row+1
  require (rows[row]! == "W 7 0 1 1 1 1") "named witness"
  let x := LggrILocalQuotient.Source.allGreenTriple
  let y := localRedGlobalRedTriple
  require (x.e1 && x.e2 && x.eg && !y.e1 && !y.e2 && !y.eg) "source witness identity"
  require (defectPacket x == defectPacket y && isLocalGreenTriple x != isLocalGreenTriple y && isGlobalGreenTriple x != isGlobalGreenTriple y && !sameDiagnosticDashboardDiff x y) "source witness claims"
  IO.println "E13 VERIFIED: exact 111/000 witness; all five packet fields; 64 pairs; 8 Boolean packet readouts; both verdicts unrecoverable"
