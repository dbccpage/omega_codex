import Aleph.«1.2.0.0.29.IncidenceIdentity»

/-! Counterexamples on the generated equivalence of two incidences. -/
namespace Reasoning.IncidenceCountermodels
open OmegaCodex.IncidenceIdentity

abbrev End := Pole Bool
abbrev A0 : End := (false, false)
abbrev A1 : End := (false, true)
abbrev B0 : End := (true, false)
abbrev B1 : End := (true, true)

def flip (p : End) : End := (p.1, !p.2)

inductive SingleLink : End → End → Prop where
  | join : SingleLink A0 B0

inductive CrossedLinks : End → End → Prop where
  | first : CrossedLinks A0 B1
  | second : CrossedLinks A1 B0

def Factors {Y : Type} (links : End → End → Prop) (f : End → Y) : Prop :=
  ∃ g : QuotientOccupants links → Y, ∀ p, g (quotientFill links p) = f p

private theorem factors_of_respects {Y : Type} {links : End → End → Prop} (f : End → Y)
    (h : RespectsLinks links f) : Factors links f :=
  let ⟨g, hg, _⟩ := quotient_factorization f h
  ⟨g, hg⟩

private theorem equal_on_link {Y : Type} {links : End → End → Prop} {f : End → Y}
    (h : Factors links f) {p q : End} (edge : links p q) : f p = f q := by
  obtain ⟨g, hg⟩ := h
  exact (hg p).symm.trans ((congrArg g (quotient_fill_respects links edge)).trans (hg q))

/-- OWE-3981. The quotient separates the partners of the two linked left poles. -/
theorem single_link_descent :
    Factors SingleLink Prod.snd ∧ ¬ Factors SingleLink (quotientFill SingleLink ∘ flip) := by
  constructor
  · apply factors_of_respects
    intro p q e
    cases e
    rfl
  · intro partner
    have eq := equal_on_link partner SingleLink.join
    have identified := (quotient_fill_eq_iff SingleLink A1 B1).mp eq
    let mark : End → Bool := fun p => p.1 && p.2
    have respects : RespectsLinks SingleLink mark := by
      intro p q e
      cases e
      rfl
    exact Bool.noConfusion (respects_generated_identity respects identified)

/-- OWE-3982. Flipping exchanges the two declared links. Each crosses readout values. -/
theorem crossed_link_descent :
    Factors CrossedLinks (quotientFill CrossedLinks ∘ flip) ∧ ¬ Factors CrossedLinks Prod.snd := by
  constructor
  · apply factors_of_respects
    intro p q e
    cases e with
    | first => exact quotient_fill_respects CrossedLinks CrossedLinks.second
    | second => exact quotient_fill_respects CrossedLinks CrossedLinks.first
  · intro readout
    exact Bool.noConfusion (equal_on_link readout CrossedLinks.first)

/-- OWE-3988. With no links a completion is precisely a locally distinct filling. -/
theorem incompatible_possibilities :
    (∃ fill : End → Bool, LocallyDistinct fill ∧ fill A0 = fill B0) ∧
    (∃ fill : End → Bool, LocallyDistinct fill ∧ fill A0 = fill B1) ∧
    ∀ (X : Type) (fill : End → X), LocallyDistinct fill →
      ¬ (fill A0 = fill B0 ∧ fill A0 = fill B1) := by
  refine ⟨⟨Prod.snd, fun _ => Bool.noConfusion, rfl⟩, ?_, ?_⟩
  · exact ⟨fun p => Bool.xor p.1 p.2, fun i => by cases i <;> decide, rfl⟩
  · intro X fill distinct ⟨left, right⟩
    exact distinct true (left.symm.trans right)

/-- OWE-3820. Take Y to be the image of the quotient. The round trip fixes all
chosen representatives, is idempotent, and fixes every point exactly when all fibres are singletons. -/
theorem section_round_trip {X Y : Type} (q : X → Y) (s : Y → X) (sectionLaw : ∀ y, q (s y) = y) :
    (∀ y, s (q (s y)) = s y) ∧ (∀ x, s (q (s (q x))) = s (q x)) ∧
    ((∀ x, s (q x) = x) ↔ ∀ a b, q a = q b → a = b) := by
  refine ⟨fun y => congrArg s (sectionLaw y), fun x => congrArg s (sectionLaw (q x)), ?_⟩
  constructor
  · intro fixed a b same
    exact (fixed a).symm.trans ((congrArg s same).trans (fixed b))
  · intro single x
    exact single _ _ (sectionLaw _)

def mate {X : Type} (r : X → Bool) (s : Bool → X) (x : X) := s (!(r x))

def readThree (i : Fin 3) : Bool := decide (i ≠ 0)
def chooseThree (b : Bool) : Fin 3 := if b then 1 else 0

/-- OWE-3983 and the upper bound in OWE-3986. Index 2 is the extra true point. -/
theorem three_point_section :
    (readThree 0 = false ∧ readThree 1 = true ∧ readThree 2 = true) ∧
    (chooseThree false = 0 ∧ chooseThree true = 1) ∧
    (∀ b, readThree (chooseThree b) = b) ∧
    mate readThree chooseThree 2 = 0 ∧
    mate readThree chooseThree (mate readThree chooseThree 2) = 1 ∧ (1 : Fin 3) ≠ 2 := by
  decide

/-- OWE-3986. Every failure needs three pairwise distinct carrier points.
The comparison class is all Boolean readouts with a section, measured by carrier size. -/
theorem failed_involution_needs_three {X : Type} (r : X → Bool) (s : Bool → X)
    (sectionLaw : ∀ b, r (s b) = b) (x : X) (fails : mate r s (mate r s x) ≠ x) :
    ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have apart : r x ≠ !(r x) := by cases r x <;> decide
  refine ⟨x, s (r x), s (!(r x)), ?_, ?_, ?_⟩
  · intro eq
    apply fails
    simpa only [mate, sectionLaw, Bool.not_not] using eq.symm
  · intro eq
    exact apart ((congrArg r eq).trans (sectionLaw _))
  · intro eq
    exact apart ((sectionLaw _).symm.trans ((congrArg r eq).trans (sectionLaw _)))

end Reasoning.IncidenceCountermodels
