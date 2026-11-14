import research.unnamed_structure.C3.ApartnessFibres
import research.unnamed_structure.C4.ContextualModels
import research.unnamed_structure.C4.HalfExchangeExtension
import research.unnamed_structure.C6.OrientationPrice

namespace Unnamed.ReviewMutants

open Unnamed.Presentations
open Unnamed.ApartFirst
open Unnamed.LocalDifference
open Unnamed.QuantumFork
open Unnamed.Reflective
open WitnessedDifference.PointedInitiality (D2 loop)
open WitnessedDifference.ChshRepairFloor (prBox)
open OmegaCodex.Computation.ReachCertificate (encodeInput swapRules)

def M01 : Prop := ∀ x y : Bool, y = boolModel.ends.swap x ↔ D2 x y
example (h : M01) : False := Bool.noConfusion ((h true false).mp rfl).1

def M02 : Prop := (∀ x : Bool × Bool, fourCycle x ≠ x) → ∀ x, fourCycle (fourCycle x) = x
example (h : M02) : False := Bool.noConfusion (congrArg Prod.fst (h (by rintro ⟨a, b⟩; cases a <;> cases b <;> decide) (false, false)))

def M03 : Prop := occurrenceAt boolModel.ends false ≠ occurrenceAt boolModel.ends true
example (h : M03) : False := h (occurrence_independent boolModel.ends false true)

def M04 : Prop :=
  (partnerOf (occurrenceAt (X := Bool) boolModel.ends false)).swap false = false
example (h : M04) : False := by
  have recovered := (@occurrence_roundtrips Bool inferInstance
    (occurrenceAt boolModel.ends false) boolModel.ends false).2
  unfold M04 at h
  rw [recovered] at h
  exact boolModel.ends.free false h

def M05 : Prop := ∃ m : Map boolModel boolModel, m.f false = m.f true
example (h : M05) : False := by
  obtain ⟨m, equal⟩ := h
  exact boolModel.ends.free (m.f false) ((m.commutes false).symm.trans equal.symm)

def M06 : Prop := Tight nonTightPair
example (h : M06) : False := cotransitive_pair_can_fail_tightness.2 h

def M07 : Prop :=
  ∀ x y a b : Bool, prBox (outcomeIndex x y a b) = 1 ↔ b = a
example (h : M07) : False :=
  Bool.noConfusion ((h true true false true).mp ((pr_table_support true true false true).mpr rfl))

def M08 : Prop :=
  prBox (outcomeIndex true true false false) + prBox (outcomeIndex true true false true) = 2
example (h : M08) : False := by
  have actual := (pr_table_matching_overlap true true false false).1
  exact (by decide : (1 : Int) ≠ 2) (actual.symm.trans h)

def M09 : Prop := Nonempty (Section prSupport)
example (h : M09) : False := pr_no_section h

def M10 : Prop := ¬ Nonempty (Section untwistedTriangle)
example (h : M10) : False := h triangle_can_glue

def M11 : Prop := ∃ r : boolModel.H → boolModel.H, ∀ x, r (r x) = boolModel.ends.swap x
example (h : M11) : False := no_internal_half_exchange boolModel h

def M12 : Prop := ∃ f : Bool → PropPair, f false = f true ∧ f false = propFalse ∧ f true = propTrue
example (h : M12) : False := by
  obtain ⟨_, e, f0, f1⟩ := h
  exact Eq.mpr (congrArg Subtype.val (f0.symm.trans (e.trans f1))) True.intro

def M13 : Prop := ∃ (f : VerdictImage → Unit) (g : Unit → VerdictImage), ∀ v, g (f v) = v
example (h : M13) : False := by
  obtain ⟨_, _, inverse⟩ := h
  have e := (inverse (witnessedVerdict false)).symm.trans (inverse (witnessedVerdict true))
  exact Bool.noConfusion (congrArg Subtype.val e)

def M14 : Prop := ∃ w : List Nat, (fun _ : List Nat => witnessedVerdict false) w = witnessedVerdict true
example (h : M14) : False := by
  obtain ⟨_, e⟩ := h
  exact Bool.noConfusion (congrArg Subtype.val e)

def M15 : Prop :=
  imageOf (encodeInput swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]) = witnessedVerdict true
example (h : M15) : False := by
  obtain ⟨_, _, _, negative, rfl⟩ := checker_encoded_verdicts
  exact Bool.noConfusion (congrArg Subtype.val (negative.symm.trans h))

def M16 : Prop := UnnamedStructure.C1.localBill loop
example (h : M16) : False := by
  obtain ⟨_, ha, hb, _⟩ := h
  exact Bool.noConfusion (ha.symm.trans hb)

def M17 : Prop := ∃ r : HermitianMass → MassPair,
  (∀ c, r (embed c) = c) ∧
    ∀ p q, r p = r q → p.coherence.im = q.coherence.im
example (h : M17) : False := by
  obtain ⟨r, retract, keep⟩ := h
  obtain ⟨p, q, sameImage, different⟩ := retraction_loses_imaginary_coherence r retract
  exact different (keep p q sameImage)

def M18 : Prop :=
  ∀ x y : Bool,
    if x then (prNext x y).1 = x else (prNext x y).2 = y
example (h : M18) : False := Bool.noConfusion (h false false)

end Unnamed.ReviewMutants
