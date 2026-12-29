import Aleph.«0.0.2.5.1.ApartFirst»

namespace Aleph.Unpointed.ApartFirst.C3Mutants

open WitnessedDifference.ApartnessSchemaPrices (DiffObs obsApart Cotrans Tri oriented_not_cotrans)
open WitnessedDifference.Beginning (beginningBill HasThird Forced bill_leaves_open)

def M01 : Prop :=
  ∀ S : Signature (Bool × Bool), Equivalence (Same S)
example (h : M01) : False := by
  obtain ⟨s, bad⟩ := same_can_fail_transitivity
  exact bad (fun _ _ _ => (h s).trans)

def M02 : Prop := ∃ S : Signature Unit, ¬ (∀ x y z, Same S x y → Same S y z → Same S x z)
example (h : M02) : False := by
  obtain ⟨_, bad⟩ := h
  exact bad (fun _ _ _ _ hyz => hyz)

def M03 : Prop := Nonempty (Ends Unit)
example (h : M03) : False := h.elim fun e => e.free () rfl

def M04 : Prop := ¬ Cotrans (U0.apartSignature boolModel).apart
example (h : M04) : False := h (single_orbit_apart boolModel).1

def M05 : Prop := ∀ r : Tri → Tri → Prop, Cotrans r
example (h : M05) : False := oriented_not_cotrans (h _)

def M06 : Prop := Forced beginningBill (fun p => ¬ HasThird p)
example (h : M06) : False := restricted_forcing_can_be_stronger.2 h

def M07 : Prop := ¬ HasUniqueMapsOn (⟨Unit, fun _ => boolModel⟩ : Catalog U0) boolModel
example (h : M07) : False :=
  h (@relative_unique_map_class _ boolModel (inferInstanceAs (DecidableEq Bool)))

def M08 : Prop := ∀ a b : TypePair, a = b
example (h : M08) : False := by
  obtain ⟨a, b, ne, _⟩ := distinction_at_type_level
  exact ne (h a b)

end Aleph.Unpointed.ApartFirst.C3Mutants
