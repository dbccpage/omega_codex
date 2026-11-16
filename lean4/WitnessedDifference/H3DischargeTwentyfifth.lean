/-!
# Twenty-fifth file remainder: one integer table

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Headlines read: `lean4_core/Twentyfifth/Map.lean`, `Record.lean`, `Rename.lean`.
The zero-loop rank stays the finite account on DER-9302. This file does not restate it.
The entries are the fixture `blindThree` in `lean4/WitnessedDifference/TriangleBlindness.lean`.
`Blind3` is that file's blindness predicate cut to the six ordered triples on three terms.
The rank walk and the open equality stay outside this file.

Layer: formal distinction on one table. No second rank. No cost minimum.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwentyfifth

def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

/-- Same entries as `TriangleBlindness.blindThree`. -/
def table : Nat → Nat → Int
  | 0, 1 => 1
  | 0, 2 => 1
  | 2, 1 => -1
  | 2, 0 => -1
  | _, _ => 0

def renamed (x y : Nat) : Int :=
  table (swap01 x) (swap01 y)

def around (e : Nat → Nat → Int) (x y z : Nat) : Int :=
  e x y + e y z + e z x

/-- Every around-sum on an ordered triple of `0, 1, 2` is zero. -/
def Blind3 (e : Nat → Nat → Int) : Prop :=
  around e 0 1 2 = 0 ∧ around e 0 2 1 = 0 ∧
  around e 1 0 2 = 0 ∧ around e 1 2 0 = 0 ∧
  around e 2 0 1 = 0 ∧ around e 2 1 0 = 0

/-- The record of this table: the three stored pair entries. -/
def recordTriple : Int × Int × Int :=
  (table 0 1, table 0 2, table 2 1)

/-- Map. The swap of names 0 and 1 sends the entry at `(0, 2)` to the renamed entry. -/
theorem map_renames_entry :
    swap01 (swap01 0) = 0 ∧
    swap01 0 = 1 ∧
    swap01 2 = 2 ∧
    renamed (swap01 0) (swap01 2) = table 0 2 ∧
    table 0 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Record. The stored pairs are one triple. -/
theorem record_triple :
    recordTriple = (1, 1, -1) ∧
    recordTriple.1 = table 0 1 ∧
    recordTriple.2.1 = table 0 2 ∧
    recordTriple.2.2 = table 2 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Rename. `Blind3` holds for the table and for the swapped names. -/
theorem rename_keeps_blind :
    Blind3 table ∧ Blind3 renamed :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end WitnessedDifference.H3DischargeTwentyfifth
