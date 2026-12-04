import WitnessedDifference.LggrICarrierKernel
open WitnessedDifference.LggrICarrierKernel WitnessedDifference.LggrICarrierKernel.Source
def require (v : Bool) (label : String) : IO Unit := if v then pure () else throw (IO.userError label)
def b (v : Bool) : Nat := if v then 1 else 0
def csv {α : Type} [ToString α] (xs : List α) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)
def digit (base code k : Nat) : Nat := code / base^k % base
def projection (n m code : Nat) : Option (Fin n → Fin m) :=
  if hm : 0 < m then some (fun i => ⟨digit m code i.val,Nat.mod_lt _ hm⟩)
  else if hn : n = 0 then some (fun i => Fin.elim0 (hn ▸ i))
  else none
def sourceLabel {n m : Nat} (π : Fin n → Fin m) (v : Fin m) : Nat :=
  (((List.finRange n).find? (fun i => π i == v)).map (·.val)).getD n
def targetLabel {n m : Nat} (π : Fin n → Fin m) (v : Fin m) : Nat :=
  (((List.finRange n).find? (fun i => π (Fin.rev i) == v)).map (·.val)).getD n
def sourceDecision {n m : Nat} (π : Fin n → Fin m) (q r : SourceQuotient π) : Decidable (q = r) :=
  if h : sourceKey π q = sourceKey π r then isTrue ((source_key_injective π q r).mp h)
  else isFalse (fun eq => h ((source_key_injective π q r).mpr eq))
def omegaDecision {n m : Nat} (π : Fin n → Fin m) (q r : OmegaQuotient π) : Decidable (q = r) := by
  letI := sourceDecision π (fromOmegaQuotient π q) (fromOmegaQuotient π r)
  if h : fromOmegaQuotient π q = fromOmegaQuotient π r then
    exact isTrue (by have hh := congrArg (toOmegaQuotient π) h; simpa only [quotient_right_inverse] using hh)
  else exact isFalse (fun eq => h (congrArg (fromOmegaQuotient π) eq))
def sourceEqual {n m : Nat} (π : Fin n → Fin m) (q r : SourceQuotient π) : Bool :=
  @decide (q = r) (sourceDecision π q r)
def omegaEqual {n m : Nat} (π : Fin n → Fin m) (q r : OmegaQuotient π) : Bool :=
  @decide (q = r) (omegaDecision π q r)
def main (args : List String) : IO Unit := do
  let file ← match args with | [p] => pure p | _ => throw (IO.userError "expected fresh Rust table")
  let raw ← IO.FS.readFile file
  let rows := ((raw.replace "\r" "").splitOn "\n").filter (· != "") |>.toArray
  require (rows.size == 13752) "row coverage"
  let mut row := 0;let mut maps := 0;let mut pairs := 0;let mut readouts := 0;let mut empty := 0;let mut single := 0
  for n in List.range 5 do
    for m in List.range 5 do
      for code in List.range (m^n) do
        let π ← match projection n m code with | some f => pure f | none => throw (IO.userError "invalid projection admitted")
        let ids := List.finRange n
        let image := ids.map (fun i => (π i).val)
        let sc := ids.map (fun i => sourceLabel π (π i));let tc := ids.map (fun i => targetLabel π (π (Fin.rev i)))
        let sk := ids.map (fun i => if sourceLabel π (π i) == i.val then toString (sourceKey π (sourceClass π i)).val else "x")
        let tk := ids.map (fun i => if targetLabel π (π (Fin.rev i)) == i.val then toString (omegaKey π (omegaClass π (Fin.rev i))).val else "x")
        let fw := ids.map (fun i => if sourceLabel π (π i) == i.val then toString (targetLabel π (omegaKey π (toOmegaQuotient π (sourceClass π i)))) else "x")
        let bw := ids.map (fun i => if targetLabel π (π (Fin.rev i)) == i.val then toString (sourceLabel π (sourceKey π (fromOmegaQuotient π (omegaClass π (Fin.rev i))))) else "x")
        let sr := ids.map (fun i => sourceLabel π (sourceKey π (fromOmegaQuotient π (toOmegaQuotient π (sourceClass π i)))))
        let tr := ids.map (fun i => targetLabel π (omegaKey π (toOmegaQuotient π (fromOmegaQuotient π (omegaClass π (Fin.rev i))))))
        let classes := (ids.filter (fun i => sourceLabel π (π i) == i.val)).length
        let tok := (rows[row]!.splitOn " ").toArray
        require (tok.size == 14 && tok[0]! == "M" && tok[1]! == toString n && tok[2]! == toString m && tok[3]! == toString code) "projection identity"
        require (tok[4]! == csv image) "projection image"
        require (tok[5]! == toString classes) "class count"
        require (tok[6]! == csv sc) "source labels"
        require (tok[7]! == csv tc) "target labels"
        require (tok[8]! == csv sk) "source quotient key"
        require (tok[9]! == csv tk) "target quotient key"
        require (tok[10]! == csv fw) "forward quotient map"
        require (tok[11]! == csv bw) "backward quotient map"
        require (tok[12]! == csv sr && sr == sc) "source inverse"
        require (tok[13]! == csv tr && tr == tc) "target inverse"
        if n == 0 then
          empty := empty+1
          require (classes == 0 && sk.isEmpty && tk.isEmpty && fw.isEmpty && bw.isEmpty) "empty quotient"
        if n == 1 then
          single := single+1
          require (classes == 1) "singleton quotient"
        row := row+1;maps := maps+1
        for i in ids do
          for j in ids do
            let tok := (rows[row]!.splitOn " ").toArray
            require (tok.size == 13 && tok[0]! == "P" && tok[1]! == toString n && tok[2]! == toString m && tok[3]! == toString code && tok[4]! == toString i.val && tok[5]! == toString j.val) "pair identity"
            let eq := π i == π j
            let se := sourceEqual π (sourceClass π i) (sourceClass π j)
            let te := omegaEqual π (omegaClass π i) (omegaClass π j)
            require (tok[6]! == toString (b eq)) "carrier collision"
            require (tok[7]! == toString (b (@decide ((carrierKernelPD π).ZeroRel i j) (inferInstanceAs (Decidable (π i = π j)))))) "source zero relation"
            require (tok[8]! == toString (b (@decide (OmegaCodex.ZeroEquivalence.ZeroRel (omegaCarrierKernel π) i j) (inferInstanceAs (Decidable (π i = π j)))))) "target zero relation"
            require (tok[9]! == toString (b se) && se == eq) "source quotient equality"
            require (tok[10]! == toString (b te) && te == eq) "target quotient equality"
            require (tok[11]! == toString (b (sourceKey π (sourceClass π i) == sourceKey π (sourceClass π j)))) "source key equality"
            require (tok[12]! == toString (b (omegaKey π (omegaClass π i) == omegaKey π (omegaClass π j)))) "target key equality"
            row := row+1;pairs := pairs+1
        for ec in List.range (2^m) do
          let e := fun p : Fin m => digit 2 ec p.val == 1
          let ev := (List.finRange m).map (fun p => b (e p))
          let sv := ids.map (fun i => b (inducedEvaluator π e i));let tv := ids.map (fun i => b (inducedEvaluator π e (Fin.rev i)))
          let sf := ids.map (fun i => if sourceLabel π (π i) == i.val then toString (b (sourceReadout π e (sourceClass π i))) else "x")
          let tf := ids.map (fun i => if targetLabel π (π (Fin.rev i)) == i.val then toString (b (omegaReadout π e (omegaClass π (Fin.rev i)))) else "x")
          let agreement := ids.flatMap (fun i => ids.map (fun j => if π i == π j then toString (b (sourceReadout π e (sourceClass π i) == sourceReadout π e (sourceClass π j))) else "x"))
          let tok := (rows[row]!.splitOn " ").toArray
          require (tok.size == 11 && tok[0]! == "R" && tok[1]! == toString n && tok[2]! == toString m && tok[3]! == toString code && tok[4]! == toString ec) "readout identity"
          require (tok[5]! == csv ev) "evaluator values"
          require (tok[6]! == csv sv) "source verdicts"
          require (tok[7]! == csv tv) "target verdicts"
          require (tok[8]! == csv sf) "source readout factor"
          require (tok[9]! == csv tf) "target readout factor"
          require (tok[10]! == csv agreement) "guarded verdict agreement"
          for i in ids do
            require (sourceReadout π e (sourceClass π i) == omegaReadout π e (toOmegaQuotient π (sourceClass π i))) "readout transport"
          row := row+1;readouts := readouts+1
  require (maps == 499 && pairs == 6694 && readouts == 6559 && empty == 5 && single == 10 && row == rows.size) "exhaustive census"
  IO.println "E17 VERIFIED: 499 projections; 6694 pairs; 6559 evaluators; actual quotient maps, equality, keys and readouts; empty and singleton carriers"
