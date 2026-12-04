/-!
# Two tagged carriers

Section 1 of
`dag/derivations/01_pregenesis/owe_05/evidence/der_9150/route-wave1-sol-adversary.answer.md`.
A carrier tagged by `k : Bool` is the pair `(k, b)`.
Both tags satisfy one point per bit.
The frame numeral is the same on both tags.
The points themselves differ.
The readout-preserving map from tag `false` to tag `true` is `sect true ∘ read false`.
Any other map that preserves the readout agrees with it on every point.
This is a finite distinction. It is not a minimum.
-/

set_option autoImplicit false

namespace OmegaCodex.TaggedCarrier

def OnePerBit {X : Type} (r : X → Bool) : Prop :=
  ∀ b, ∃ x, r x = b ∧ ∀ y, r y = b → y = x

abbrev Carrier (k : Bool) := { p : Bool × Bool // p.1 = k }

def read (k : Bool) (x : Carrier k) : Bool := x.val.2

def sect (k b : Bool) : Carrier k := ⟨(k, b), rfl⟩

/-- The same frame numeral on both tags. -/
def frameScope (_ : Bool) : Nat := 7

theorem section_law (k b : Bool) : read k (sect k b) = b := rfl

theorem onePerBit_read (k : Bool) : OnePerBit (read k) := by
  intro b
  refine ⟨sect k b, rfl, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Prod.ext
  · exact y.property
  · exact hy

theorem scopes_agree : frameScope false = frameScope true := rfl

theorem carriers_distinct (b : Bool) : (sect false b).val ≠ (sect true b).val := by
  cases b <;> decide

def iso (x : Carrier false) : Carrier true := sect true (read false x)

theorem iso_is_sb_ra (x : Carrier false) : iso x = sect true (read false x) := rfl

theorem iso_preserves (x : Carrier false) : read true (iso x) = read false x := rfl

theorem unique_readout_map (f : Carrier false → Carrier true)
    (hf : ∀ x, read true (f x) = read false x) (x : Carrier false) :
    f x = iso x := by
  apply Subtype.ext
  apply Prod.ext
  · exact (f x).property
  · simpa [read, iso, sect] using hf x

end OmegaCodex.TaggedCarrier
