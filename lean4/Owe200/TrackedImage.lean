import WitnessedDifference.FiniteHostPrinciples

namespace Owe200.TrackedImage

open WitnessedDifference.FiniteHostPrinciples
open WitnessedDifference.LocatedCellPrices (EM)

/-- Elements of the diagonal graph carry their input and Boolean output as data. -/
abbrev Graph (T : Nat → Nat → Prop) := {p : Nat × Bool // Diagonal T p.1 p.2}

/-- A necessary coequalizer law for the projection to Nat: a tracked Boolean
    readout constant on its fibers must descend along that projection.
    Here we test just the second projection, tracked by ordinary pair decoding. -/
def Descends (T : Nat → Nat → Prop) : Prop :=
  ∃ f : Nat → Bool, Tracked T f ∧ ∀ x : Graph T, f x.val.1 = x.val.2

theorem diagonal_image_obstruction (T : Nat → Nat → Prop) (em : EM) :
    (∀ n : Nat, ∃ x : Graph T, x.val.1 = n) ∧
    (∀ x y : Graph T, x.val.1 = y.val.1 → x.val.2 = y.val.2) ∧
    ¬ Descends T := by
  have total := diagonal_total_unique T em
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨b, hb, _⟩ := total n
    exact ⟨⟨(n, b), hb⟩, rfl⟩
  · rintro ⟨⟨n,b⟩,hb⟩ ⟨⟨m,c⟩,hc⟩ eq
    change n = m at eq
    subst m
    obtain ⟨d, _, unique⟩ := total n
    exact (unique b hb).trans (unique c hc).symm
  · rintro ⟨f, hf, sq⟩
    apply diagonal_untracked T
    refine ⟨f, hf, ?_⟩
    intro n
    obtain ⟨b, hb, _⟩ := total n
    have eq : f n = b := sq ⟨(n, b), hb⟩
    exact eq.symm ▸ hb

/-- The same obstruction tests large elimination for a putative HoTT truncation.
    The unique Boolean witness forms a subsingleton data fiber. -/
abbrev Fiber (T : Nat → Nat → Prop) (n : Nat) := {b : Bool // Diagonal T n b}

theorem no_tracked_truncation_eliminator (T : Nat → Nat → Prop) (em : EM) :
    (∀ n, Nonempty (Fiber T n)) ∧ (∀ n, Subsingleton (Fiber T n)) ∧
      ¬ ∃ s : (n : Nat) → Fiber T n, Tracked T (fun n => (s n).val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    obtain ⟨b, hb, _⟩ := diagonal_total_unique T em n
    exact ⟨⟨b, hb⟩⟩
  · intro n
    obtain ⟨b, _, unique⟩ := diagonal_total_unique T em n
    exact ⟨fun x y => Subtype.ext ((unique x.val x.property).trans (unique y.val y.property).symm)⟩
  · rintro ⟨s, hs⟩
    exact diagonal_untracked T ⟨fun n => (s n).val, hs, fun n => (s n).property⟩

#print axioms diagonal_image_obstruction
#print axioms no_tracked_truncation_eliminator

end Owe200.TrackedImage
