import research.unnamed_structure.C5.Reflective

namespace Unnamed.Reflective

open WitnessedDifference.LocatedCellPrices
  (DecidedProp UniqueChoiceBool uniqueChoiceBool_iff_decided_readout)
open OmegaCodex.Computation.ReachCertificate
  (Word checkWord encodeInput swapRules wrong_target_refused)

/-- The two-proposition subtype pays exactly DER-400's decided readout
price. Membership in the subtype is the corresponding propositional decision. -/
theorem prop_readout_iff_unique_choice : PropReadout ↔ UniqueChoiceBool := by
  constructor
  · rintro ⟨f, hfalse, htrue⟩
    apply uniqueChoiceBool_iff_decided_readout.mpr
    let toPair (p : DecidedProp) : PropPair := ⟨p.val, p.property.symm⟩
    refine ⟨fun p => f (toPair p), fun p => ?_⟩
    change p.val ↔ f (toPair p) = true
    have property : p.val = True ∨ p.val = False := p.property
    rcases property with e | e
    · have h : toPair p = propTrue := Subtype.ext e
      rw [h, htrue]
      exact ⟨fun _ => rfl, fun _ => Eq.mpr e trivial⟩
    · have h : toPair p = propFalse := Subtype.ext e
      rw [h, hfalse]
      exact ⟨fun hp => False.elim (Eq.mp e hp), fun hft => Bool.noConfusion hft⟩
  · exact prop_readout_of_unique_choice

def VerdictImage := { b : Bool // Nonempty (VerdictOf b) }

def witnessedVerdict (b : Bool) : VerdictImage :=
  match b with
  | false => ⟨false, ⟨refused⟩⟩
  | true => ⟨true, ⟨accepted⟩⟩

/-- The actual image of the checker has a partner given by negating the
verdict. The witnesses come from the accepted and refused fibres. -/
def verdictImageModel : U0 :=
  ⟨VerdictImage, ⟨fun v => witnessedVerdict (Bool.not v.val),
    (by rintro ⟨b, _⟩; apply Subtype.ext; cases b <;> rfl),
    (by rintro ⟨b, _⟩ e; cases b <;> exact Bool.noConfusion (congrArg Subtype.val e)),
    ⟨witnessedVerdict false, (by
      rintro ⟨b, _⟩
      cases b
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr (Subtype.ext rfl))⟩⟩⟩

def imageOf (w : Word) : VerdictImage := ⟨checkWord w, ⟨⟨w, rfl⟩⟩⟩

theorem checker_image_iso : IsIso verdictImageModel boolModel :=
  ⟨Subtype.val, witnessedVerdict,
    (by rintro ⟨b, _⟩; apply Subtype.ext; cases b <;> rfl),
    (by intro b; cases b <;> rfl),
    (by rintro ⟨b, _⟩; cases b <;> rfl)⟩

theorem checker_image_receives : ∀ v : VerdictImage, ∃ w : Word, imageOf w = v := by
  rintro ⟨b, ⟨⟨w, hw⟩⟩⟩
  exact ⟨w, Subtype.ext hw⟩

/-- Both verdicts also occur on syntactically encoded inputs. The negative
example has a valid move list with a different requested target. -/
theorem checker_encoded_verdicts :
    ∃ positive negative : Word, imageOf positive = witnessedVerdict true ∧
      imageOf negative = witnessedVerdict false ∧
      negative = encodeInput swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)] := by
  refine ⟨accepted.val, _, Subtype.ext accepted.property, ?_, rfl⟩
  apply Subtype.ext
  exact (OmegaCodex.Computation.ReachCertificate.checkWord_encodeInput _ _ _ _).trans wrong_target_refused

end Unnamed.Reflective

#print axioms Unnamed.Reflective.prop_readout_iff_unique_choice
#print axioms Unnamed.Reflective.checker_image_iso
#print axioms Unnamed.Reflective.checker_image_receives
#print axioms Unnamed.Reflective.checker_encoded_verdicts
