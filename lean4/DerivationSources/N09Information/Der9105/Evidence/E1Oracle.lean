import WitnessedDifference.LggrIMetricDefinitions
open WitnessedDifference.EvaluatorGluingDefect
open WitnessedDifference.LggrIMetricDefinitions
open WitnessedDifference.FiniteHermitianization
local instance : Inhabited Q := ⟨0⟩

def fraction (n : Int) (d : Int) (h : 0 < d) : Q := Q.mk ⟨n,d,h⟩
def scalarValues : Array Q := #[fraction (-2) 1 (by decide),fraction (-1) 3 (by decide),0,
  fraction 1 3 (by decide),1,2,7]
def epsValues : Array Q := #[Q.ofInt (-1),0,defaultEpsilon,fraction 1 3 (by decide),2]
def modes : Array KernelMode := #[.action,.proposalCostRisk,.hybrid]
def sample (n code : Nat) : List EvalTriple :=
  (List.range n).map fun k =>
    let value := code / 8^k
    ⟨value / 4 % 2 == 1,value / 2 % 2 == 1,value % 2 == 1⟩

def require (p : Bool) (what : String) : IO Unit :=
  if p then pure () else throw (IO.userError what)

def parseQ (s : String) : IO Q := do
  match s.splitOn "/" with
  | [ns,ds] =>
    match ns.toInt?,ds.toInt? with
    | some n,some d =>
      if h : 0 < d then return fraction n d h
      else throw (IO.userError "nonpositive comparison denominator")
    | _,_ => throw (IO.userError "invalid integer in comparison")
  | _ => throw (IO.userError "invalid rational token")

def checkQ (q : Q) (s label : String) : IO Unit := do
  let expected ← parseQ s
  require (decide (q=expected)) label

def checkOptional (q : Option Q) (s label : String) : IO Unit := do
  match q with
  | none => require (s == "NONE") label
  | some x => checkQ x s label

def main (args : List String) : IO Unit := do
  let file ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "expected one fresh Rust comparison path")
  let text ← IO.FS.readFile file
  let rows := ((text.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 4926) "comparison row coverage"
  let mut row := 0
  for n in List.range 5 do
    for code in List.range (8^n) do
      let tokens := (rows[row]!.splitOn " ").toArray
      require (tokens[0]! == "R" && tokens[1]! == toString n && tokens[2]! == toString code) "sample identity/order"
      let ts := sample n code
      match metrics ts with
      | none => require (tokens.size == 4 && tokens[3]! == "NONE" && n == 0) "empty sample refusal"
      | some m =>
        require (tokens.size == 19 && m.size == n) "rate fields/denominator coverage"
        let counts : Array Int := #[(cnt loc ts : Int),(cnt gpass ts : Int),sumDelta ts,
          (cnt ngd ts : Int),(cnt pgd ts : Int),(cnt zdr ts : Int),(egd ts : Int)]
        for i in List.range 7 do
          require (tokens[i+3]! == toString counts[i]!) s!"count {row}/{i}"
        checkQ m.lpr tokens[10]! s!"LPR {row}"
        checkQ m.gpr tokens[11]! s!"GPR {row}"
        checkQ m.meanDelta tokens[12]! s!"mean {row}"
        checkQ m.ngdAll tokens[13]! s!"NGD {row}"
        checkOptional m.ngdCond tokens[14]! s!"conditional NGD {row}"
        checkQ m.pgdRate tokens[15]! s!"PGD {row}"
        checkQ m.zdrRate tokens[16]! s!"ZDR {row}"
        checkQ m.egdRate tokens[17]! s!"EGD {row}"
        checkQ (qAbs m.meanDelta) tokens[18]! s!"pass rate gap {row}"
      row := row+1
  require (row == 4681) "sample count"
  for i in List.range 7 do
    for j in List.range 7 do
      for k in List.range 5 do
        let tokens := (rows[row]!.splitOn " ").toArray
        require (tokens.size == 8 && tokens[0]! == "K" && tokens[1]! == toString i &&
          tokens[2]! == toString j && tokens[3]! == toString k) "kernel identity/coverage"
        let a := scalarValues[i]!
        let b := scalarValues[j]!
        let e := epsValues[k]!
        checkQ (rke a b) tokens[4]! s!"RKE {row}"
        checkOptional (nrke a b e) tokens[5]! s!"nRKE {row}"
        checkQ (a+e) tokens[6]! s!"normalization denominator {row}"
        let mut admission := ""
        for ma in modes do
          for mb in modes do
            admission := admission ++ (if (checkedKernelMetrics ⟨ma,a⟩ ⟨mb,b⟩ e).isSome then "1" else "0")
        require (tokens[7]! == admission) s!"mode/domain guard {row}"
        row := row+1
  require (row == rows.size) "unused comparison row"
  IO.println "E1 VERIFIED: 4681 samples; 245 scalar cases; 2205 mode/domain cases"
