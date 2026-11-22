import WitnessedDifference.LggrIDefectKindNormalForm
open WitnessedDifference LggrIDefectKindNormalForm LggrIDefectKindNormalForm.Source
open LggrIDiagnosticQuotient LggrIDiagnosticQuotient.Source LggrIMetricDefinitions LggrIMetricDefinitions.Source LggrICountGap.Source

def point (i : Nat) : EvalTriple := ⟨i/4%2 == 1,i/2%2 == 1,i%2 == 1⟩
def b (v : Bool) : Nat := if v then 1 else 0
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def sc : Source.DefectKind → Nat | .ngd => 0 | .pgd => 1 | .zdr => 2
def tc : EvaluatorGluingDefect.DefectKind → Nat | .negative => 0 | .zero => 1 | .positive => 2
def sq (i : Nat) : SourceQuotient := OmegaCore.PrimitiveDifference.classOf diagnosticDashboardPrimitiveDifference (point i)
def rawPacket (delta : Int) (flags : Nat) : DefectPacket := ⟨delta,flags%2 == 1,flags/2%2 == 1,flags/4%2 == 1,flags/8%2 == 1⟩
def fields (p : DefectPacket) : Array String := #[toString p.delta,toString (b p.ngd),toString (b p.pgd),toString (b p.zdr),toString (b p.egd)]
def classify (p : DefectPacket) : Int :=
  match (List.range 8).find? (fun i => defectPacket (point i) == p) with
  | none => -1
  | some i => Int.ofNat (sc (defectKind (point i)))
def reconstruct (k : Source.DefectKind) (bit localSide omegaSide : Bool) : Int :=
  let ks := fun i => if omegaSide then fromOmegaKind (EvaluatorGluingDefect.kindOf (toOmega (point i))) else defectKind (point i)
  let loc := fun i => if omegaSide then EvaluatorGluingDefect.loc (toOmega (point i)) else isLocalGreenTriple (point i)
  let glo := fun i => if omegaSide then (toOmega (point i)).eg else isGlobalGreenTriple (point i)
  match (List.range 8).find? (fun i => ks i == k && (if localSide then loc i else glo i) == bit) with
  | none => -1
  | some i => Int.ofNat (2*b (loc i)+b (glo i))

def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 4177) "row coverage"
  let mut row := 0
  for i in List.range 8 do
    let x := point i;let ox := toOmega x
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 16 && tok[0]! == "C" && tok[1]! == toString i && tok[2]! == toString (7-i)) "carrier identity"
    let p := defectPacket x;let f := fields p
    for j in List.range 5 do require (tok[3+j]! == f[j]!) "full packet"
    let l := isLocalGreenTriple x;let g := isGlobalGreenTriple x
    require (tok[8]! == toString (b l)) "local verdict"
    require (tok[9]! == toString (b g)) "global verdict"
    let k := defectKind x;let ok := EvaluatorGluingDefect.kindOf ox
    require (tok[10]! == toString (sc k)) "source kind"
    require (tok[11]! == toString (tc ok) && toOmegaKind k == ok) "target kind"
    let sl := sourceLocalFactor (sq i);let sg := sourceGlobalFactor (sq i)
    let tl := omegaLocalFactor (toOmegaQuotient (sq i));let tg := omegaGlobalFactor (toOmegaQuotient (sq i))
    require (sl == defectKindWithLocal x && tok[12]! == toString (2*sc sl.1+b sl.2)) "source local factor"
    require (sg == defectKindWithGlobal x && tok[13]! == toString (2*sc sg.1+b sg.2)) "source global factor"
    require (tl == omegaKindWithLocal ox && tl == toOmegaPair sl && tok[14]! == toString (2*tc tl.1+b tl.2)) "target local factor"
    require (tg == omegaKindWithGlobal ox && tg == toOmegaPair sg && tok[15]! == toString (2*tc tg.1+b tg.2)) "target global factor"
    row := row+1
  let mut packetPairs := 0;let mut diagnosticPairs := 0
  for i in List.range 8 do
    for j in List.range 8 do
      let x := point i;let y := point j
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 9 && tok[0]! == "P" && tok[1]! == toString i && tok[2]! == toString j) "pair identity"
      let pe := defectPacket x == defectPacket y;let ke := defectKind x == defectKind y
      let le := defectKindWithLocal x == defectKindWithLocal y;let ge := defectKindWithGlobal x == defectKindWithGlobal y
      let sd := sameDiagnosticDashboardDiff x y;let td := EvaluatorGluingDefect.diagClass (toOmega x) == EvaluatorGluingDefect.diagClass (toOmega y)
      require (tok[3]! == toString (b pe)) "packet equality"
      require (tok[4]! == toString (b ke) && ke == pe) "kind equivalence"
      require (tok[5]! == toString (b le) && le == sd) "local pair equivalence"
      require (tok[6]! == toString (b ge) && ge == sd) "global pair equivalence"
      require (tok[7]! == toString (b sd)) "source diagnostic relation"
      require (tok[8]! == toString (b td) && td == sd) "target diagnostic relation"
      if pe then packetPairs := packetPairs+1
      if sd then diagnosticPairs := diagnosticPairs+1
      row := row+1
  require (packetPairs == 26 && diagnosticPairs == 20) "pair census"
  for (k,i) in [(Source.DefectKind.ngd,6),(Source.DefectKind.pgd,1),(Source.DefectKind.zdr,0)] do
    let tok := (rows[row]!.splitOn " ").toArray
    require (tok.size == 9 && tok[0]! == "K" && tok[1]! == toString (sc k)) "normal form identity"
    require (tok[2]! == toString (tc (toOmegaKind k))) "forward enum map"
    require (tok[3]! == toString (sc (fromOmegaKind (toOmegaKind k))) && fromOmegaKind (toOmegaKind k) == k && toOmegaKind (fromOmegaKind (toOmegaKind k)) == toOmegaKind k) "inverse enum map"
    require (defectKind (point i) == k) "normal form representative"
    let f := fields (defectPacket (point i))
    for j in List.range 5 do require (tok[4+j]! == f[j]!) "canonical packet"
    row := row+1
  let mut accepted := 0
  for k in [Source.DefectKind.ngd,.pgd,.zdr] do
    for bitN in List.range 2 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 5 && tok[0]! == "R" && tok[1]! == toString (sc k) && tok[2]! == toString bitN) "reconstruction identity"
      let bit := bitN == 1;let l := reconstruct k bit true false;let g := reconstruct k bit false false
      require (tok[3]! == toString l && l == reconstruct k bit true true) "local reconstruction"
      require (tok[4]! == toString g && g == reconstruct k bit false true) "global reconstruction"
      if l >= 0 then accepted := accepted+1
      if g >= 0 then accepted := accepted+1
      row := row+1
  require (accepted == 8) "reconstruction census"
  let mut legal := 0
  for n in List.range 256 do
    let delta := Int.ofNat n-128
    for flags in List.range 16 do
      let tok := (rows[row]!.splitOn " ").toArray
      require (tok.size == 4 && tok[0]! == "A" && tok[1]! == toString delta && tok[2]! == toString flags) "admission identity"
      let k := classify (rawPacket delta flags)
      require (tok[3]! == toString k) "packet classification"
      if k >= 0 then legal := legal+1
      row := row+1
  require (legal == 3 && row == rows.size) "admission census"
  IO.println "E15 VERIFIED: exact three-kind normal form; source/Omega quotient factors; 64 pairs; 4096 packets; both verdict reconstructions"
