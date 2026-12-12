import Aleph.«0.3.3.1.0.PracticePassage»
import Lean.Data.Json

/-!
# Finite passage certificate IR, version 1

A state uses the nine fields of PState. An observation is null before
declaration, or an array of columns after declaration. History events are
arrays containing a constructor tag followed by its arguments. Indices,
occurrence tokens, budget and price are natural numbers. The repair operation
uses the same addCol or refineCol encoding as the corresponding history event.
The source and target are supplied records. Each verdict below is computed by
Aleph.PassageCertificates.check.
-/

open Lean PrimitivePassage Aleph.PassageReports Aleph.PassageCertificates

private def wireEvent : PEvent → Json
  | .admitOcc t => .arr #[.str "admitOcc", toJson t]
  | .assertWit i j => .arr #[.str "assertWit", toJson i, toJson j]
  | .admitWit i j => .arr #[.str "admitWit", toJson i, toJson j]
  | .protect i j => .arr #[.str "protect", toJson i, toJson j]
  | .declareObs => .arr #[.str "declareObs"]
  | .refineCol v p => .arr #[.str "refineCol", toJson v, toJson p]
  | .addCol c => .arr #[.str "addCol", toJson c]
  | .refuse i j => .arr #[.str "refuse", toJson i, toJson j]
  | .setBudget n => .arr #[.str "setBudget", toJson n]
  | .setLicense b => .arr #[.str "setLicense", toJson b]
  | .halt => .arr #[.str "halt"]

private def wireState (s : PState) : Json :=
  Json.mkObj [("occ", toJson s.occ), ("asserted", toJson s.asserted), ("wit", toJson s.wit),
    ("prot", toJson s.prot), ("obs", toJson s.obs), ("budget", toJson s.budget),
    ("licensed", toJson s.licensed), ("refusals", toJson s.refusals), ("halted", toJson s.halted)]

private def row (label : String) (history : List PEvent) (s : PState) (op : Operation)
    (target : PState) (demand : Nat × Nat) (price : Nat) (policy : Preservation) : Json :=
  let policyName := match policy with
    | .projectOldReport => "projectOldReport"
    | .keepProtectedSeparations => "keepProtectedSeparations"
  Json.mkObj [("name", .str label), ("history", toJson (history.map wireEvent)),
    ("source", wireState s), ("operation", wireEvent op.event), ("target", wireState target),
    ("demand", toJson demand), ("cost", toJson price), ("policy", .str policyName),
    ("accepted", toJson (check history s op target demand price policy))]

private def replayRow (label : String) (history : List PEvent) (op : Operation) (pair : Nat × Nat) : Json :=
  let s := replayP history genesisP
  row label history s op (step s op.event) pair 1 op.policy

private def examples : List Json :=
  let extend := Operation.extend [0]
  let refine := Operation.refine [2] 1
  let s := replayP fundedHistory genesisP
  let t := step s extend.event
  let practiceCol := Aleph.PracticePassage.featureColumn (Aleph.FinitePractice.poolLesson 0 1)
  [replayRow "funded extension" fundedHistory extend (0, 1),
   replayRow "protected refinement" refineHistory refine (0, 1),
   replayRow "need-free practice lesson" Aleph.PracticePassage.practiceHistory (.extend practiceCol) (0, 1),
   replayRow "refusal recorded before extension" (fundedHistory ++ [.refuse 0 1]) extend (0, 1),
   replayRow "unfunded proposal" forwardHistory extend (0, 1),
   replayRow "unlicensed proposal" (fundedHistory ++ [.setLicense false]) extend (0, 1),
   replayRow "halted passage" (fundedHistory ++ [.halt]) extend (0, 1),
   replayRow "constant column" fundedHistory (.extend []) (0, 1),
   row "wrong directional demand" fundedHistory s extend t (1, 0) 1 extend.policy,
   row "wrong price" fundedHistory s extend t (0, 1) 0 extend.policy,
   row "wrong preservation contract" fundedHistory s extend t (0, 1) 1 .keepProtectedSeparations,
   row "unperformed change" fundedHistory s extend s (0, 1) 1 extend.policy,
   row "forged resource record" fundedHistory s extend {t with budget := 9} (0, 1) 1 extend.policy,
   row "forged diagonal source" fundedHistory forgedDiagonal extend t (0, 0) 1 extend.policy]

def main : IO Unit :=
  IO.println (Json.mkObj [("schema", .str "aleph.passage-certificate.v1"),
    ("sourceModule", .str "Aleph.«0.3.3.0.0.Passage»"),
    ("sourceBlob", .str "976db8928a07ceffb9a8211f2c552e3bed975199"),
    ("soundness", .str "Aleph.PassageCertificates.check_iff_certificate"),
    ("checkerBlob", .str "087605e6997f53267fb7133acf85571745b35dd2"),
    ("simulatorBlob", .str "febdd2f0925f5a6a25bfa003047c40f486bbd714"),
    ("cases", toJson examples)]).compress
