import WitnessedDifference.FamilyClosureNaturality

/-!
# Embedding a flat family into a heterogeneous family

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from
`research/family_embedding/lean/FamilyEmbedding.lean` (the embedding, the transport laws, the
one-object case and the two-object fixtures) and `research/family_embedding/STATUS.md` (the
non-claims). The base (`DiffObs`, `PresIso`, `NonZeroPair`, `Family`, `Sec`, `IsNatural`,
`HFamily`, `HSec`, `HIsNatural`, the `mapPair` laws, the fixture observer `boolEqObs` and the
negation isomorphism `negIso`) is imported from `WitnessedDifference.FamilyClosureNaturality`.

Layer: formal distinction. DAG parent: DER-15.

States: the embedding `H F` of a flat family `F` into a heterogeneous family, where
`Hom a b` is the subtype of arrows with source `a` and target `b` and the isomorphism is the
declared one recast along the two endpoint equalities (`recast`); the transport law
`mapPair_recast_val` (stated on the values of pairs, free of casts) and `recast_rfl`;
`natural_of_hnatural` and `hnatural_of_natural` (a section natural on one side is natural on the
other, the same section), hence `natural_section_iff_embed`; the one-object case
`one_object_section_iff` for the family `oneObj O K` with one object and one arrow `K`, read as
a fixed admissible pair of `K`; and two-object fixtures (`obstructed`, `clean`) with four arrows,
all four `Hom` cells inhabited.

Admissions: chosen carriers `Type` and one carrier `X` shared by all objects of the flat family;
the per-arrow isomorphisms are supplied data; the fixture carrier is `Bool` with the imported
`boolEqObs` readout and the imported `negIso`; the families are declared, not derived. No
`DecidableEq` is used beyond `decide` on `Bool`.

Definitional notes, not carried as results: the recast at `rfl` is the declared isomorphism
(`recast_rfl`, `embedIso_self`, helpers closed by `rfl`); `Hom` cells at the loop arrows are
inhabited by the pair of endpoints (`hom_cells`, a helper for the fixtures).

Differences from the legacy: the recast is built by `subst` instead of `▸`, and the transport
law is stated on pair values instead of through a cast of the pair; the one-object statement
is made against the one-object family of this module and reads as a fixed admissible pair of
the arrow, instead of composing with the archival `hAuto_iff_auto` (which is in a sealed module
not available here); the legacy `autoFamily_hom_inhabited` is not carried separately.

Negative fixtures: `obstructed_no_section` and `obstructed_H_no_section` show that naturality
is a real condition on both sides (the loop is negation, which fixes no admissible pair);
`clean_has_section` and `clean_H_has_section` show the iff is not vacuous on the positive side.
`embedding_iff` has no hypotheses besides the family itself.

NOT carried: the bridge to DER-15's `natural_section_exists_iff_fixed_pair` in
`LocalGlobalObstruction` is not carried, since that statement is over a plain observer map on a
bare carrier and not over `DiffObs`; no translation between the two is stated. OPEN: embedding
with heterogeneous crossing carriers (the sealed module's heterogeneous section) is untouched;
both fixtures use one carrier. No categorical structure is claimed.
-/

namespace WitnessedDifference.FamilyEmbedding

open WitnessedDifference.FamilyClosureNaturality

variable {X R : Type}

/-! ## 1. Transport along observer equalities -/

/-- Recast a presentation isomorphism along equalities of its endpoint observers. -/
def recast {O O' P P' : DiffObs X R} (h : O = P) (h' : O' = P')
    (K : PresIso O O') : PresIso P P' := by
  subst h
  subst h'
  exact K

/-- At `rfl` the recast is the isomorphism itself. -/
theorem recast_rfl {O O' : DiffObs X R} (K : PresIso O O') :
    recast (rfl : O = O) (rfl : O' = O') K = K :=
  rfl

/-- Transport of `mapPair` along the recast, stated on the values of pairs (no cast of the
pair): a pair of the new source with the same value goes to a pair with the same value. -/
theorem mapPair_recast_val {O O' P P' : DiffObs X R} (h : O = P) (h' : O' = P')
    (K : PresIso O O') (u : NonZeroPair O) (v : NonZeroPair P) (hv : v.val = u.val) :
    ((recast h h' K).mapPair v).val = (K.mapPair u).val := by
  subst h
  subst h'
  have : v = u := Subtype.ext hv
  subst this
  rfl

/-! ## 2. The embedding -/

/-- The heterogeneous family with the objects and observers of `F` and `Hom a b` the arrows
from `a` to `b`, the isomorphism being the declared one recast along the endpoint equalities. -/
def H (F : Family X R) : HFamily where
  Obj := F.Obj
  car _ := X
  res _ := R
  obs := F.obs
  Hom a b := { f : F.Arr // F.src f = a ∧ F.tgt f = b }
  iso _ _ g := recast (congrArg F.obs g.property.1) (congrArg F.obs g.property.2) (F.iso g.val)

/-- An arrow presented at its own endpoints carries its declared isomorphism. -/
theorem embedIso_self (F : Family X R) (f : F.Arr) :
    (H F).iso (F.src f) (F.tgt f) ⟨f, rfl, rfl⟩ = F.iso f :=
  rfl

/-- A section natural for the flat family is natural for its embedding. -/
theorem hnatural_of_natural (F : Family X R) (s : Sec F) (hs : IsNatural F s) :
    HIsNatural (H F) s := by
  intro i j g
  rcases g with ⟨f, hsrc, htgt⟩
  subst hsrc
  subst htgt
  exact hs f

/-- A section natural for the embedding is natural for the flat family. -/
theorem natural_of_hnatural (F : Family X R) (s : HSec (H F)) (hs : HIsNatural (H F) s) :
    IsNatural F s :=
  fun f => hs (F.src f) (F.tgt f) ⟨f, rfl, rfl⟩

/-- A natural section exists for the flat family exactly when one exists for its embedding;
the section is the same one in both directions. -/
theorem natural_section_iff_embed (F : Family X R) :
    (∃ s : Sec F, IsNatural F s) ↔ (∃ s : HSec (H F), HIsNatural (H F) s) :=
  ⟨fun ⟨s, hs⟩ => ⟨s, hnatural_of_natural F s hs⟩,
   fun ⟨s, hs⟩ => ⟨s, natural_of_hnatural F s hs⟩⟩

/-! ## 3. One object -/

/-- One object, one arrow carrying `K`. -/
def oneObj (O : DiffObs X R) (K : PresIso O O) : Family X R :=
  ⟨Unit, fun _ => O, Unit, fun _ => (), fun _ => (), fun _ => K⟩

/-- At one object, a natural section of the embedding exists exactly when the arrow fixes an
admissible pair. -/
theorem one_object_section_iff (O : DiffObs X R) (K : PresIso O O) :
    (∃ s : HSec (H (oneObj O K)), HIsNatural (H (oneObj O K)) s) ↔
      ∃ u : NonZeroPair O, K.mapPair u = u :=
  ⟨fun hh => by
     obtain ⟨s, hs⟩ := (natural_section_iff_embed (oneObj O K)).mpr hh
     exact ⟨s (), hs ()⟩,
   fun ⟨u, hu⟩ =>
     (natural_section_iff_embed (oneObj O K)).mp ⟨fun _ => u, fun _ => hu⟩⟩

/-! ## 4. Two-object fixtures -/

/-- The two-object graph: objects are `Bool`, an arrow is an ordered pair of objects (source,
target), so there are four arrows, a loop at each object and a crossing each way. A loop carries
`L`, a crossing carries the identity; `boolEqObs` is the observer at both objects. -/
def twoFamily (L : PresIso boolEqObs boolEqObs) : Family Bool Bool where
  Obj := Bool
  obs _ := boolEqObs
  Arr := Bool × Bool
  src p := p.1
  tgt p := p.2
  iso p := if p.1 = p.2 then L else PresIso.refl boolEqObs

/-- Loops are the fixed-point-free negation, crossings the identity. -/
def obstructed : Family Bool Bool := twoFamily negIso

/-- Identities everywhere. -/
def clean : Family Bool Bool := twoFamily (PresIso.refl boolEqObs)

/-- Every `Hom` cell of the embedding is inhabited, for any loop isomorphism. -/
theorem hom_cells (L : PresIso boolEqObs boolEqObs) (x y : Bool) :
    Nonempty ((H (twoFamily L)).Hom x y) :=
  ⟨⟨(x, y), rfl, rfl⟩⟩

/-- No natural section on the flat obstructed family. -/
theorem obstructed_no_section : ¬ ∃ s : Sec obstructed, IsNatural obstructed s :=
  fun ⟨s, hs⟩ => negIso_moves (s false) (hs (false, false))

/-- No natural section on its embedding either. -/
theorem obstructed_H_no_section : ¬ ∃ s : HSec (H obstructed), HIsNatural (H obstructed) s :=
  fun hh => obstructed_no_section ((natural_section_iff_embed obstructed).mpr hh)

/-- The constant pair is a natural section of the clean family. -/
theorem clean_natural : IsNatural clean (fun _ => boolPair) := by
  intro ⟨x, y⟩
  cases x <;> cases y <;> exact mapPair_refl boolEqObs boolPair

/-- A natural section of the clean family exists. -/
theorem clean_has_section : ∃ s : Sec clean, IsNatural clean s :=
  ⟨_, clean_natural⟩

/-- The same constant pair is natural on the embedding of the clean family. -/
theorem clean_H_has_section : ∃ s : HSec (H clean), HIsNatural (H clean) s :=
  ⟨fun _ => boolPair, hnatural_of_natural clean _ clean_natural⟩

end WitnessedDifference.FamilyEmbedding
