import Aleph.«1.1.0.0.148.ResidueRefinement»

namespace Reasoning.EncounterTestimony

open OmegaCodex.Reasoning.ReportClosure
open WitnessedDifference.ResidueRefinement (appendReport same_appendReport_iff)

inductive Answer where
  | yes | no | cannotTell | noticedLater
  deriving DecidableEq

structure Account where
  speaker : Nat
  event : Nat
  sealedBeforeReview : Bool
  confirmedAtReadback : Bool
  answer : Answer

/-- The agreed evidence is the participant's own confirmed account of this
occurrence. Uncertain, retrospective, and unmatched answers stay undecided. -/
def attribution (speaker event : Nat) (a : Account) : Option Bool :=
  if a.speaker == speaker && a.event == event && a.sealedBeforeReview && a.confirmedAtReadback then
    match a.answer with
    | .yes => some true
    | .no => some false
    | _ => none
  else none

theorem account_controls :
    attribution 1 3 ⟨1,3,true,true,.yes⟩ = some true ∧
    attribution 1 3 ⟨1,3,true,true,.no⟩ = some false ∧
    attribution 1 3 ⟨2,3,true,true,.yes⟩ = none ∧
    attribution 1 3 ⟨1,4,true,true,.yes⟩ = none ∧
    attribution 1 3 ⟨1,3,false,true,.yes⟩ = none ∧
    attribution 1 3 ⟨1,3,true,false,.yes⟩ = none ∧
    attribution 1 3 ⟨1,3,true,true,.cannotTell⟩ = none ∧
    attribution 1 3 ⟨1,3,true,true,.noticedLater⟩ = none := by decide

/-- Four possible trials. All share the original cue, latch and tally. -/
def coarse (_ : Fin 4) : Fin 2 := 0
def pulse (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1
def delivery (i : Fin 4) : Int := (pulse i).val
def sealedAnswer (i : Fin 4) : Bool := i.val % 2 == 0

theorem adding_pulse_identifies_delivery (x y : Fin 4) :
    Same (appendReport (fun _ : Fin 1 => coarse) pulse) x y ↔ delivery x = delivery y := by
  rw [same_appendReport_iff]
  constructor
  · rintro ⟨_, h⟩; exact congrArg (fun z : Fin 2 => (z.val : Int)) h
  · intro h
    exact ⟨fun _ => rfl, Fin.ext (Int.ofNat_inj.mp h)⟩

theorem flag_changes_on_same_trial :
    ambiguous coarse delivery 0 = true ∧ ambiguous pulse delivery 0 = false ∧
    sealedAnswer 0 = true := by decide

/-- Every predetermined proxy computed from the refined packet makes at
least one wrong prediction on these four trials. This includes any tally,
flag or additional predicate computed solely from those same packet fields. -/
theorem proxy_disagrees (prediction : Fin 2 → Bool) :
    ∃ i : Fin 4, prediction (pulse i) ≠ sealedAnswer i := by
  cases h : prediction 0 with
  | false => exact ⟨0, by change prediction 0 ≠ true; rw [h]; decide⟩
  | true => exact ⟨1, by change prediction 0 ≠ false; rw [h]; decide⟩

def withAnswer (i : Fin 4) : Fin 2 × Bool := (pulse i, sealedAnswer i)

/-- Appending the sealed answer distinguishes all four possible trials, and
reading that field recovers the original testimony for each trial. -/
theorem sharing_answer_recovers :
    (∀ i j : Fin 4, withAnswer i = withAnswer j ↔ i = j) ∧
    (∀ i : Fin 4, (withAnswer i).2 = sealedAnswer i) := by decide

end Reasoning.EncounterTestimony
