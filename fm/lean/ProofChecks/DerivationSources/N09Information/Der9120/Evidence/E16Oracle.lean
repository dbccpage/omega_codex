import WitnessedDifference.LggrIBoolKeyMinimality
open WitnessedDifference LggrIBoolKeyMinimality LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source
def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def sq (i : Nat) : SourceQuotient := OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (point i)
def slabel (i : Nat) : Nat := ((List.range 8).find? (fun j => sameDiagnosticDashboardDiff (point j) (point i))).getD 8
def tlabel (i : Nat) : Nat := ((List.range 8).find? (fun j => EvaluatorGluingDefect.diagClass (toOmega (point (7-j))) == EvaluatorGluingDefect.diagClass (toOmega (point (7-i))))).getD 8
def digit (base code k : Nat) : Nat := code / base^k % base
def congruent (code : Nat) (target : Bool) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    let d := if target then EvaluatorGluingDefect.diagClass (toOmega (point i)) == EvaluatorGluingDefect.diagClass (toOmega (point j)) else sameDiagnosticDashboardDiff (point i) (point j)
    !d || digit 2 code i == digit 2 code j
def witness (code : Nat) : Nat × Nat :=
  ([(7,6),(7,0),(6,0)].find? (fun (i,j) => digit 2 code i == digit 2 code j)).getD (8,8)
def sread (base code : Nat) (q : SourceQuotient) : Nat := digit base code (sourceKeyFactor q).val
def tread (base code : Nat) (q : OmegaQuotient) : Nat := digit base code (omegaKeyFactor q).val
def exactReadout (base code : Nat) : Bool :=
  (List.range 8).all fun i => (List.range 8).all fun j =>
    (sread base code (sq i) == sread base code (sq j)) == sameDiagnosticDashboardDiff (point i) (point j)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 688) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let x := point i
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 10 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    require (tok[3]! == toString (b (isLocalGreenTriple x))) "local verdict"
    require (tok[4]! == toString (b (isGlobalGreenTriple x))) "global verdict"
    let k := (sourceKey4 x).val
    require (tok[5]! == toString k) "four-valued key"
    require (tok[6]! == toString (sourceKeyFactor (sq i)).val) "source factor"
    require (tok[7]! == toString (omegaKeyFactor (toOmegaQuotient (sq i))).val) "target factor"
    require (tok[8]! == toString (slabel i)) "source class"
    require (tok[9]! == toString (tlabel (7-i))) "target class"
    row := row+1
  for i in List.range 8 do
    for j in List.range 8 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 8 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let sd := sameDiagnosticDashboardDiff (point i) (point j)
      let td := EvaluatorGluingDefect.diagClass (toOmega (point i)) == EvaluatorGluingDefect.diagClass (toOmega (point j))
      require (tok[3]! == toString (b sd)) "source relation"
      require (tok[4]! == toString (b td)) "target relation"
      require (tok[5]! == toString (b (sourceKey4 (point i) == sourceKey4 (point j)))) "key equality"
      require (tok[6]! == toString (b (slabel i == slabel j))) "source class equality"
      require (tok[7]! == toString (b (tlabel (7-i) == tlabel (7-j)))) "target class equality"
      require (sd == td && sd == (sourceKey4 (point i) == sourceKey4 (point j))) "exact key correspondence"
      row := row+1
  for k in List.finRange 4 do
    let x := keyRepresentative k
    let i := 4*b x.e1+2*b x.e2+b x.eg
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 7 && tok[0]! == "Q" && tok[1]! == toString k.val) "representative identity"
    require (tok[2]! == toString i) "representative trace"
    require (tok[3]! == toString (slabel i) && tok[4]! == toString (tlabel (7-i))) "representative classes"
    require (tok[5]! == toString (sourceKeyFactor (classForKey k)).val && sourceKeyFactor (classForKey k) == k) "source inverse"
    require (tok[6]! == toString (omegaKeyFactor (toOmegaQuotient (classForKey k))).val) "target inverse"
    row := row+1
  let mut boolCongruent := 0
  for code in List.range 256 do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 10 && tok[0]! == "B" && tok[1]! == toString code) "Boolean key identity"
    let sc := congruent code false;let tc := congruent code true
    require (tok[2]! == toString (b sc) && sc == tc) "source congruence"
    require (tok[3]! == toString (b tc)) "target congruence"
    let (i,j) := witness code
    require (tok[4]! == toString i && tok[5]! == toString j && i < 8 && j < 8) "collision identity"
    require (tok[6]! == toString (digit 2 code i) && tok[7]! == toString (digit 2 code j) && digit 2 code i == digit 2 code j) "collision value"
    require (tok[8]! == toString (sourceKey4 (point i)).val && tok[9]! == toString (sourceKey4 (point j)).val && !sameDiagnosticDashboardDiff (point i) (point j)) "collision distinction"
    if sc then boolCongruent := boolCongruent+1
    row := row+1
  require (boolCongruent == 16) "Boolean congruence census"
  let mut exactCounts : Array Nat := #[]
  for base in [2,3,4] do
    let mut exactCount := 0
    for code in List.range (base^4) do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 12 && tok[0]! == "D" && tok[1]! == toString base && tok[2]! == toString code) "quotient readout identity"
      let exact := exactReadout base code
      require (tok[3]! == toString (b exact)) "readout exactness"
      for k in List.finRange 4 do
        let q := classForKey k
        let s := sread base code q;let t := tread base code (toOmegaQuotient q)
        require (tok[4+k.val]! == toString s && s == digit base code k.val) "source readout"
        require (tok[8+k.val]! == toString t && t == s) "target readout"
      if exact then exactCount := exactCount+1
      row := row+1
    exactCounts := exactCounts.push exactCount
  require (exactCounts == #[0,0,24]) "exact readout census"
  for base in [2,3,4] do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 5 && tok[0]! == "S" && tok[1]! == toString base) "census identity"
    require (tok[2]! == toString (base^8)) "trace key count"
    require (tok[3]! == toString (base^4)) "congruent key count"
    require (tok[4]! == toString exactCounts[base-2]!) "exact key count"
    row := row+1
  require (row == rows.size) "coverage consumed"
  IO.println "E16 VERIFIED: no Boolean exact key; four diagnostic classes; actual quotient keys; all Boolean trace keys and finite quotient readouts"
