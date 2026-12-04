import TransportRecovery

private def die (s : String) : IO α := throw (IO.userError s)
private def integer (s : String) : IO Int :=
  match s.toInt? with | some v => pure v | none => die "bad integer"

/- Independent executable scalar specialisation of the declared matrix laws.
   This finite oracle is not a proof about the Rust implementation. -/
private def verify (line : String) : IO Unit := do
  match line.splitOn " " with
  | ["S", aS,bS,cS,dS,eS,fS,gS,status] =>
    let a ← integer aS; let b ← integer bS
    let c ← integer cS; let d ← integer dS
    let e ← integer eS; let f ← integer fS
    let expected := if d*a != b*c then "invalid"
      else if gS == "false" then "commuting"
      else if f*b == a*e && e*c == 1 && f*d == 1 then "retraction"
      else "rejected"
    if status != expected then die "transport mismatch"
  | ["T",aS,bS,cS,exactS,pS,qS] =>
    let a ← integer aS; let b ← integer bS; let c ← integer cS
    let image := WitnessedDifference.PrefixEndpointAdmissibility.chordDrop (a,b,c)
    if LggrVIII.lossyChordDrop a b c != image then die "source chord mismatch"
    let expected := toString (decide (a+b=c))
    if exactS != expected || pS != toString image.1 || qS != toString image.2 then
      die "triangle mismatch"
  | _ => die "bad row"

def main (args : List String) : IO Unit := do
  let [path] := args | die "one comparison file required"
  let raw ← IO.FS.readFile path
  let rows := (raw.splitOn "\n").filter (· != "")
  for row in rows do verify row
  IO.println s!"TRANSPORT_VERIFIED {rows.length}"
