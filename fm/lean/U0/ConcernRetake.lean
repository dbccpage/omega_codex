import Participation

namespace Participation.ConcernRetake

def early : Cues := ⟨10, 14⟩
def latePair : Cues := ⟨22, 26⟩

/-- Tom offers either pair for a single trial. The original route and aim still authorize the trial.
    The two rivals predict a frame; Liv's agreed landmark selects the Boolean readout. -/
def usable (mark : Nat) (c : Cues) : Prop :=
  (c = early ∨ c = latePair) ∧
    Separates (exampleRequest c .frame).available entrance
      (fun frame => decide (mark < frame)) c .lean .beat

theorem declared_landmark_changes_offer :
    (∃ choose : Nat → Cues, ∀ mark, (mark = 12 ∨ mark = 24) → usable mark (choose mark)) ∧
    ¬ (∃ c, ∀ mark, (mark = 12 ∨ mark = 24) → usable mark c) := by
  constructor
  · refine ⟨fun mark => if mark = 12 then early else latePair, ?_⟩
    intro mark allowed
    rcases allowed with rfl | rfl
    · exact ⟨Or.inl rfl, ⟨rfl, rfl⟩, by decide⟩
    · exact ⟨Or.inr rfl, ⟨rfl, rfl⟩, by decide⟩
  · rintro ⟨c, works⟩
    have first := works 12 (Or.inl rfl)
    have second := works 24 (Or.inr rfl)
    rcases first.1 with h | h
    · subst c
      exact second.2.2 rfl
    · subst c
      exact first.2.2 rfl

#print axioms declared_landmark_changes_offer

end Participation.ConcernRetake
