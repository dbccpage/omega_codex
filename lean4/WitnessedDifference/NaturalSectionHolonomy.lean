import WitnessedDifference.FamilyClosureNaturality

/-!
# Natural sections over many objects: walks, forest generators, holonomy

Core-only reconstruction of the legacy repository `19L57G1`, revision
`217130a61a1c591d42f746f7508ffa27b6f7b03b`, from
`research/natural_sections/lean/NaturalSections.lean` (walks, transport, forests and the two
criteria), `research/natural_sections/lean/NaturalSections/Represent.lean` (pointwise
re-presentation), `.../HopFixture.lean` (two labels on six objects), `.../HopFixture3.lean`
(three labels, hole picture) and `.../HopFixture4.lean` (four labels). The Python census of the
same directory (`holonomy_fixture.py`, `holonomy_group.py` and their receipts) is not carried.
The base (`DiffObs`, `NonZeroPair`, `Bij`, `PresIso`, `mapPair` and its laws, `HFamily`, `HSec`,
`HIsNatural`) is imported from `WitnessedDifference.FamilyClosureNaturality`, and nothing is
redefined. The module is written so that a later module can import the walk, transport and
section interface: objects, declared arrows with invertible transports on the pair bundle, and
nothing about the carriers beyond what `HFamily` already records, so a family whose arrows carry
group-valued phases is an instance of `HFamily`.

Layer: structural obstruction. DAG parent: DER-15 (the one-object fixed-pair criterion and a
twisted Bool-triangle obstruction); DER-64 (marked gauge transport over rooted spanning trees
and cycle holonomy) sits beside it. OWE-08 is mentioned only here.

Section 1: `Walk D a b`, a word of declared arrows of an `HFamily` taken forwards (`fwd`) or
backwards (`bwd`), with `transport` on admissible pairs, `append`, `reverse`; the bundle laws
`transport_append`, `transport_reverse_transport` and `reverse_transport_transport` (the reverse
walk undoes transport both ways), the packaging `Walk.bij` of transport as an explicit
bijection, and `transport_of_natural` (a natural section is carried to itself along every walk).
Section 2: `Forest` (data: a root object and a walk from it, per object), the generator `gen` of
a declared arrow, `section_iff_generators`, `LoopFixed`, and
`section_iff_loops_fixed` under `hroot`. Section 3: the one-object family `oneObject`,
`trivialForest`, `section_iff_fixed_pair` and `section_iff_one_object_loops`.
Section 4: `Repres` (an isomorphism at each object, transports conjugated) and
`section_iff_represent`. Sections 5 to 7: the hop fixtures.

Admissions: chosen carrier `Type` and the readout carriers of `HFamily` (monomorphic as in
`WitnessedDifference.FamilyClosureNaturality`); the invertible per-arrow maps are supplied (each
`PresIso` is data with an explicit inverse; Omega has no `PresIso` outside that module); the
family, the arrows and the forest are declared, not derived; `DecidableEq` on the index types
`Fin n` through `eqObs`, with readout `Bool` and zero predicate `= true`; the hop rule of the
fixtures (a declared hop relation on sorted site pairs and a declared flip rule); `Nat` site
labels, the four-site chain, square and star; carriers `Bool`, `Fin 3`, `Fin 4`. No choice
principle is used: a forest is given as data.

Definitional notes, not carried as results: `Walk.transport` on `nil`, `fwd`, `bwd` is its
defining equation; `trivialForest_gen`, `squareWalk_transport` and `Forest.gen_transport`
unfold a definition of a walk or of a generator. They are helpers closed by unfolding, not
results.

The word "forest" is a name for the data of `Forest`: no tree property, no acyclicity, no
spanning property and no connectedness is required or encoded. Both criteria hold for every
`Forest`, whatever it is.

Negative fixtures. `squareFlip_section_without_free` shows that the hypothesis that the flip
map moves every pair is needed for `squareFlip_no_natural_section` (with the identity as flip
map the square has a natural section). `starFlip_no_natural_section` has the same single
hypothesis; `star_nonInvolutive_no_section` applies it to a flip map that is not an involution
(a 3-cycle on `Fin 3` indices). The k = 3 square
(`square3_no_section`) has holonomy an even 3-cycle fixing no index and has no section,
so parity of the holonomy is not the criterion; the k = 4 fixture
(`loop_moves_pair_yet_section`) has a nontrivial loop transport and a natural
section, so triviality of holonomy is not the criterion either; the fixed admissible pair is.
For `section_iff_loops_fixed` the hypothesis `hroot` (roots constant along arrows) is a
sufficient condition, kept so that the derivation stays choice-free. It is not shown to be
needed: the statement without it holds classically (by choosing a base root per component) and
is not carried here, since it uses `Classical.choice`.

Differences from the legacy. The base is imported, not pinned verbatim. Walks are one inductive
type with `nil`, `fwd`, `bwd` constructors (the legacy has a separate `Step`); statements are
the legacy ones. The legacy's one-object families were built on a sealed kernel; here the
one-object family is `oneObject` over `HFamily`, and DER-15 is related in words only (its
carrier is its own Bool-triangle data; no bridge theorem is stated, and `LocalGlobalObstruction`
is not imported). The hop fixtures are re-derived: the hop relation is computed from a list of
site edges and a list of moves, the flip rule is computed from positions, and the transports of
the two-label and four-label fixtures are one generic family `flipFamily` (the flip map is a
parameter), of which the legacy has two copies. The generic statements for the square and star
(`squareFlip_no_natural_section`, `starFlip_no_natural_section`) are stronger than the legacy's:
they hold for every flip map that moves every pair, with no involution hypothesis. The k = 3 hole fixture computes the index permutation from the lists of
occupied sites. The legacy `chain_square_star_separation` is carried as
`adjacency_separation_two_labels`; the legacy claim that "adjacency alone decides" is read as: same
objects, carriers and flip rule, three adjacencies, three outcomes (two without a section).

OPEN, not carried: the Python census (chains P2..P6, ladder, holonomy groups, order of the
k = 3 and k = 4 groups, uniform flip as a gauge); the holonomy criterion without `hroot` (holds classically); non-flat compositions; any claim that the forest data is derivable from the arrows
without a choice. The k = 3 chain and the converse direction of the generic fixtures are not
carried.
-/

namespace WitnessedDifference.NaturalSectionHolonomy

open WitnessedDifference.FamilyClosureNaturality

/-! ## 1. Walks and transport -/

/-- A walk of declared arrows of `D`: each step is a declared arrow taken forwards or
backwards. No closure is assumed and nothing is composed beyond listing. -/
inductive Walk (D : HFamily) : (_ : D.Obj) → (_ : D.Obj) → Type where
  | nil (a : D.Obj) : Walk D a a
  | fwd {a b m : D.Obj} (h : D.Hom a b) (w : Walk D b m) : Walk D a m
  | bwd {a b m : D.Obj} (h : D.Hom a b) (w : Walk D a m) : Walk D b m

section Walks

variable {D : HFamily}

/-- Transport of admissible pairs along a walk: a forward step applies the declared arrow's
pair map, a backward step the pair map of its reverse. -/
def Walk.transport : {a m : D.Obj} → Walk D a m →
    NonZeroPair (D.obs a) → NonZeroPair (D.obs m)
  | _, _, .nil _, p => p
  | _, _, .fwd h w, p => w.transport ((D.iso _ _ h).mapPair p)
  | _, _, .bwd h w, p => w.transport ((D.iso _ _ h).symm.mapPair p)

/-- Concatenation of walks. -/
def Walk.append : {i j k : D.Obj} → Walk D i j → Walk D j k → Walk D i k
  | _, _, _, .nil _, v => v
  | _, _, _, .fwd h w, v => .fwd h (w.append v)
  | _, _, _, .bwd h w, v => .bwd h (w.append v)

/-- Reversal of a walk: the steps in the opposite order, each taken the other way. -/
def Walk.reverse : {i j : D.Obj} → Walk D i j → Walk D j i
  | _, _, .nil a => .nil a
  | _, _, .fwd h w => w.reverse.append (.bwd h (.nil _))
  | _, _, .bwd h w => w.reverse.append (.fwd h (.nil _))

/-- Transport along a concatenation is transport along the pieces in order. -/
theorem transport_append :
    ∀ {i j k : D.Obj} (w : Walk D i j) (v : Walk D j k) (x : NonZeroPair (D.obs i)),
      (w.append v).transport x = v.transport (w.transport x)
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .fwd h w, v, p => transport_append w v ((D.iso _ _ h).mapPair p)
  | _, _, _, .bwd h w, v, p => transport_append w v ((D.iso _ _ h).symm.mapPair p)

/-- Transport along the reverse walk undoes transport along the walk. -/
theorem transport_reverse_transport :
    ∀ {i j : D.Obj} (w : Walk D i j) (x : NonZeroPair (D.obs i)),
      w.reverse.transport (w.transport x) = x
  | _, _, .nil _, _ => rfl
  | _, _, .fwd h w, p => by
      show (w.reverse.append (.bwd h (.nil _))).transport
        (w.transport ((D.iso _ _ h).mapPair p)) = p
      rw [transport_append, transport_reverse_transport w]
      exact mapPair_symm_left (D.iso _ _ h) p
  | _, _, .bwd h w, p => by
      show (w.reverse.append (.fwd h (.nil _))).transport
        (w.transport ((D.iso _ _ h).symm.mapPair p)) = p
      rw [transport_append, transport_reverse_transport w]
      exact mapPair_symm_right (D.iso _ _ h) p

/-- Transport along the walk undoes transport along its reverse. -/
theorem reverse_transport_transport :
    ∀ {i j : D.Obj} (w : Walk D i j) (y : NonZeroPair (D.obs j)),
      w.transport (w.reverse.transport y) = y
  | _, _, .nil _, _ => rfl
  | _, _, .fwd h w, q => by
      show w.transport ((D.iso _ _ h).mapPair
        ((w.reverse.append (.bwd h (.nil _))).transport q)) = q
      rw [transport_append]
      show w.transport ((D.iso _ _ h).mapPair ((D.iso _ _ h).symm.mapPair
        (w.reverse.transport q))) = q
      rw [mapPair_symm_right]
      exact reverse_transport_transport w q
  | _, _, .bwd h w, q => by
      show w.transport ((D.iso _ _ h).symm.mapPair
        ((w.reverse.append (.fwd h (.nil _))).transport q)) = q
      rw [transport_append]
      show w.transport ((D.iso _ _ h).symm.mapPair ((D.iso _ _ h).mapPair
        (w.reverse.transport q))) = q
      rw [mapPair_symm_left]
      exact reverse_transport_transport w q

/-- Transport along a walk, packaged as a bijection of admissible pairs with the reverse walk
as inverse. -/
def Walk.bij {a b : D.Obj} (w : Walk D a b) :
    Bij (NonZeroPair (D.obs a)) (NonZeroPair (D.obs b)) :=
  ⟨w.transport, w.reverse.transport, reverse_transport_transport w,
    transport_reverse_transport w⟩

/-- A step of a natural section: backwards along a declared arrow. -/
theorem symm_of_natural {s : HSec D} (hs : HIsNatural D s) {a b : D.Obj} (h : D.Hom a b) :
    (D.iso a b h).symm.mapPair (s b) = s a := by
  rw [← hs a b h, mapPair_symm_left]

/-- A natural section is carried to itself along every walk, forward and backward steps
alike. -/
theorem transport_of_natural {s : HSec D} (hs : HIsNatural D s) :
    ∀ {a m : D.Obj} (w : Walk D a m), w.transport (s a) = s m
  | _, _, .nil _ => rfl
  | _, _, .fwd h w => by
      show w.transport ((D.iso _ _ h).mapPair (s _)) = _
      rw [hs _ _ h]
      exact transport_of_natural hs w
  | _, _, .bwd h w => by
      show w.transport ((D.iso _ _ h).symm.mapPair (s _)) = _
      rw [symm_of_natural hs h]
      exact transport_of_natural hs w

/-! ## 2. Forests as data, the generator criterion and the holonomy criterion -/

/-- A forest as data: a root object for every object, and a walk from the root to it.
No tree property is required or encoded: the walks may repeat, may pass through any object,
and the roots are arbitrary. -/
structure Forest (D : HFamily) : Type where
  root : D.Obj → D.Obj
  path : ∀ a : D.Obj, Walk D (root a) a

/-- The generator of a declared arrow `h : a → b`: from the root of `a` to `a`, across `h`,
and from `b` back to the root of `b`. -/
def Forest.gen (T : Forest D) {a b : D.Obj} (e : D.Hom a b) :
    Walk D (T.root a) (T.root b) :=
  ((T.path a).append (.fwd e (.nil b))).append (T.path b).reverse

/-- The section built from a choice of pairs: the pair at the root of an object, carried out
along its walk. -/
def Forest.spread (T : Forest D) (p : HSec D) : HSec D :=
  fun i => (T.path i).transport (p (T.root i))

/-- The generator acts as: out along the walk, across the arrow, back along the reverse walk. -/
theorem Forest.gen_transport (T : Forest D) {a b : D.Obj} (e : D.Hom a b)
    (z : NonZeroPair (D.obs (T.root a))) :
    (T.gen e).transport z =
      (T.path b).reverse.transport ((D.iso a b e).mapPair ((T.path a).transport z)) := by
  unfold Forest.gen
  rw [transport_append, transport_append]
  rfl

/-- Generator criterion. For every forest `T` given as data, a natural section exists exactly
when some choice `p` of pairs satisfies `(T.gen h).transport (p (T.root a)) = p (T.root b)` for
every declared arrow `h : a → b`. Nothing is assumed of `T`. -/
theorem section_iff_generators (T : Forest D) :
    (∃ σ : HSec D, HIsNatural D σ) ↔
      ∃ q : HSec D, ∀ {i j : D.Obj} (e : D.Hom i j),
        (T.gen e).transport (q (T.root i)) = q (T.root j) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun h => transport_of_natural hs (T.gen h)⟩
  · rintro ⟨p, hp⟩
    refine ⟨T.spread p, fun a b h => ?_⟩
    show (D.iso a b h).mapPair ((T.path a).transport (p (T.root a))) =
      (T.path b).transport (p (T.root b))
    rw [← hp h, Forest.gen_transport, reverse_transport_transport]

/-- A pair at an object is fixed by every closed walk at that object. -/
def LoopFixed (D : HFamily) (a : D.Obj) (x : NonZeroPair (D.obs a)) : Prop :=
  ∀ w : Walk D a a, w.transport x = x

/-- A pair fixed by every closed walk at `r` is carried to the pair at `r'` along any walk
from `r` to `r'`, when `r = r'`. -/
theorem transport_of_loopFixed (p : HSec D) {r r' : D.Obj} (hr : r = r')
    (hx : LoopFixed D r (p r)) (w : Walk D r r') : w.transport (p r) = p r' := by
  subst hr
  exact hx w

/-- Holonomy criterion. When the roots are constant along declared arrows (one root per
component, supplied as `hroot`), a natural section exists exactly when some choice of pairs at
the roots is fixed by every closed walk at its root. -/
theorem section_iff_loops_fixed (T : Forest D)
    (hroot : ∀ {i j : D.Obj}, D.Hom i j → T.root i = T.root j) :
    (∃ σ : HSec D, HIsNatural D σ) ↔
      ∃ p : HSec D, ∀ a : D.Obj, LoopFixed D (T.root a) (p (T.root a)) := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, fun _ w => transport_of_natural hs w⟩
  · rintro ⟨p, hp⟩
    refine (section_iff_generators T).mpr
      ⟨p, fun {a b} h => transport_of_loopFixed p (hroot h) (hp a) (T.gen h)⟩

end Walks

/-! ## 3. The one-object case -/

/-- The one-object family: one object, one declared arrow, carrying the automorphism `F`. -/
def oneObject {X R : Type} (O : DiffObs X R) (F : PresIso O O) : HFamily where
  Obj := Unit
  car _ := X
  res _ := R
  obs _ := O
  Hom _ _ := Unit
  iso _ _ _ := F

/-- The trivial forest on the one-object family: the object is its own root. -/
def trivialForest {X R : Type} (O : DiffObs X R) (F : PresIso O O) :
    Forest (oneObject O F) where
  root _ := ()
  path a := match a with
    | () => Walk.nil (D := oneObject O F) ()

/-- The generator of the one arrow of the trivial forest is the automorphism itself. -/
theorem trivialForest_gen {X R : Type} (O : DiffObs X R) (F : PresIso O O)
    (x : NonZeroPair O) : ((trivialForest O F).gen (D := oneObject O F) (a := ()) (b := ()) ()).transport x
      = F.mapPair x :=
  rfl

/-- One object: a natural section exists exactly when the automorphism fixes an admissible
pair. This is `section_iff_generators` at the trivial forest, where the only generator
is the automorphism itself. In words, it is the one-object fixed-pair criterion that DER-15
states over its own carriers. -/
theorem section_iff_fixed_pair {X R : Type} (O : DiffObs X R) (F : PresIso O O) :
    (∃ s : HSec (oneObject O F), HIsNatural (oneObject O F) s) ↔
      ∃ p : NonZeroPair O, F.mapPair p = p :=
  (section_iff_generators (trivialForest O F)).trans
    ⟨fun ⟨p, hp⟩ => ⟨p (), (trivialForest_gen O F (p ())).symm.trans (hp (i := ()) (j := ()) ())⟩,
     fun ⟨p, hp⟩ => ⟨fun _ => p, fun {a b} h => by
       cases a; cases b; cases h
       exact (trivialForest_gen O F p).trans hp⟩⟩

/-- At one object, a pair fixed by the automorphism is fixed by every closed walk. -/
theorem oneObject_walk_fixed {X R : Type} (O : DiffObs X R) (F : PresIso O O)
    (p : NonZeroPair O) (hp : F.mapPair p = p) :
    ∀ {a m : Unit} (w : Walk (oneObject O F) a m), w.transport p = p
  | _, _, .nil _ => rfl
  | _, _, .fwd _ w => by
      show w.transport (F.mapPair p) = p
      rw [hp]
      exact oneObject_walk_fixed O F p hp w
  | _, _, .bwd _ w => by
      show w.transport (F.symm.mapPair p) = p
      have hs : F.symm.mapPair p = p := by
        have h2 := congrArg F.symm.mapPair hp
        rw [mapPair_symm_left] at h2
        exact h2.symm
      rw [hs]
      exact oneObject_walk_fixed O F p hp w

/-- The holonomy form at one object: some pair fixed by every closed walk exists exactly when
the automorphism fixes an admissible pair. It is the holonomy criterion `section_iff_loops_fixed`
at the trivial forest, which satisfies `hroot`. -/
theorem section_iff_one_object_loops {X R : Type} (O : DiffObs X R)
    (F : PresIso O O) :
    (∃ p : NonZeroPair O, LoopFixed (oneObject O F) () p) ↔
      ∃ p : NonZeroPair O, F.mapPair p = p :=
  ⟨fun ⟨p, hp⟩ => ⟨p, hp (Walk.fwd (D := oneObject O F) () (Walk.nil (D := oneObject O F) ()))⟩,
   fun ⟨p, hp⟩ => ⟨p, fun w => oneObject_walk_fixed O F p hp w⟩⟩

/-- The holonomy criterion, instantiated: with the trivial forest (`hroot` holds) a natural
section on the one-object family exists exactly when some pair is fixed by every closed walk. -/
theorem one_object_holonomy_recovered {X R : Type} (O : DiffObs X R) (F : PresIso O O) :
    (∃ s : HSec (oneObject O F), HIsNatural (oneObject O F) s) ↔
      ∃ p : NonZeroPair O, LoopFixed (oneObject O F) () p :=
  (section_iff_loops_fixed (trivialForest O F) (fun _ => rfl)).trans
    ⟨fun ⟨p, hp⟩ => ⟨p (), hp ()⟩, fun ⟨p, hp⟩ => ⟨fun _ => p, fun _ => hp⟩⟩

/-! ## 4. Pointwise re-presentation -/

/-- A pointwise re-presentation of a family: a new observer at each object and an isomorphism
to it from the old one. -/
structure Repres (D : HFamily) : Type 1 where
  car : D.Obj → Type
  res : D.Obj → Type
  obs : ∀ a : D.Obj, DiffObs (car a) (res a)
  g : ∀ a : D.Obj, PresIso (D.obs a) (obs a)

/-- The re-presented family: same objects and arrows, every transport conjugated by the object
isomorphisms. -/
def Repres.family {D : HFamily} (P : Repres D) : HFamily where
  Obj := D.Obj
  car := P.car
  res := P.res
  obs := P.obs
  Hom := D.Hom
  iso a b h := (P.g a).symm.trans ((D.iso a b h).trans (P.g b))

/-- The conjugated transport, as an equation on pairs. -/
theorem Repres.iso_mapPair {D : HFamily} (P : Repres D) {a b : D.Obj} (h : D.Hom a b)
    (q : NonZeroPair (P.obs a)) :
    (P.family.iso a b h).mapPair q =
      (P.g b).mapPair ((D.iso a b h).mapPair ((P.g a).symm.mapPair q)) := by
  show ((P.g a).symm.trans ((D.iso a b h).trans (P.g b))).mapPair q = _
  rw [mapPair_trans, mapPair_trans]

/-- Re-presentation invariance. A natural section exists for a family exactly when one exists
for any pointwise re-presentation of it. -/
theorem section_iff_represent {D : HFamily} (P : Repres D) :
    (∃ s : HSec D, HIsNatural D s) ↔ ∃ s' : HSec P.family, HIsNatural P.family s' := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun a => (P.g a).mapPair (s a), fun (a b : D.Obj) (h : D.Hom a b) => ?_⟩
    show (P.family.iso a b h).mapPair ((P.g a).mapPair (s a)) = (P.g b).mapPair (s b)
    rw [Repres.iso_mapPair P h, mapPair_symm_left, hs a b h]
  · rintro ⟨s', hs'⟩
    refine ⟨fun a => (P.g a).symm.mapPair (s' a), fun (a b : D.Obj) (h : D.Hom a b) => ?_⟩
    have e : (P.g b).mapPair ((D.iso a b h).mapPair ((P.g a).symm.mapPair (s' a))) = s' b :=
      (Repres.iso_mapPair P h (s' a)).symm.trans (hs' a b h)
    show (D.iso a b h).mapPair ((P.g a).symm.mapPair (s' a)) = (P.g b).symm.mapPair (s' b)
    rw [← e, mapPair_symm_left]

/-- An obstruction is not an artifact of presentation. -/
theorem obstruction_survives_represent {D : HFamily} (P : Repres D)
    (h : ¬ ∃ s : HSec D, HIsNatural D s) : ¬ ∃ s' : HSec P.family, HIsNatural P.family s' :=
  fun e => h ((section_iff_represent P).mpr e)

/-! ## 5. Fixture family: hard-core particles on four sites

Objects are the six sorted pairs of occupied sites. A hop moves one particle along an edge of a
declared site graph to a free site. A hop is declared as an arrow, and its flip bit says
whether the mover passed the stayer (the sorted order of the two particles changed). The
transport of an arrow is the flip map `σ` when the bit is set and the identity otherwise.
`σ` is a parameter: `negIso` of the base module gives the two-label fixture, a transposition
of indices `0` and `1` inside four labels gives the four-label fixture. -/

/-- The six sorted pairs of occupied sites on four sites. -/
inductive Pair4 where
  | c01 | c02 | c03
  | c12 | c13 | c23
  deriving DecidableEq

/-- The occupied sites of an object, smaller first. -/
def Pair4.sites (c : Pair4) : Nat × Nat :=
  match c with
  | .c01 => (0, 1)
  | .c02 => (0, 2)
  | .c03 => (0, 3)
  | .c12 => (1, 2)
  | .c13 => (1, 3)
  | .c23 => (2, 3)

/-- Sort two sites into a pair. -/
def sortSites (x y : Nat) : Nat × Nat := if x < y then (x, y) else (y, x)

/-- Adjacency of a site graph given by a list of edges, read both ways. -/
def edgesAdj (es : List (Nat × Nat)) (u v : Nat) : Bool := es.contains (u, v) || es.contains (v, u)

/-- The open chain `0-1-2-3`. -/
def chainAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (1, 2), (2, 3)]

/-- The square `0-1, 0-2, 1-3, 2-3`. -/
def squareAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (0, 2), (1, 3), (2, 3)]

/-- The star with hub `0`. -/
def starAdj : Nat → Nat → Bool := edgesAdj [(0, 1), (0, 2), (0, 3)]

/-- Every hop out of a sorted pair, with its flip bit: move one particle to a free adjacent
site; the bit says that the two particles changed their sorted order. -/
def hopsFrom (adj : Nat → Nat → Bool) (a : Nat × Nat) : List ((Nat × Nat) × Bool) :=
  ((List.range 4).filter (fun x => adj a.1 x && x != a.2)).map
      (fun x => (sortSites x a.2, decide (a.2 < x))) ++
    ((List.range 4).filter (fun y => adj a.2 y && y != a.1)).map
      (fun y => (sortSites a.1 y, decide (y < a.1)))

/-- `b` is one hop from `a`. -/
def hopB (adj : Nat → Nat → Bool) (u v : Nat × Nat) : Bool :=
  (hopsFrom adj u).any (fun e => e.1 == v)

/-- The hop from `a` to `b` has its flip bit set. -/
def flipB (adj : Nat → Nat → Bool) (u v : Nat × Nat) : Bool :=
  (hopsFrom adj u).any (fun e => e.1 == v && e.2)

/-- The declared family of a site graph and a flip map: carrier and readout those of `O`, one
arrow per hop, transport `σ` where the hop flips and the identity elsewhere. -/
def flipFamily {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (adj : Nat → Nat → Bool) : HFamily where
  Obj := Pair4
  car _ := X
  res _ := R
  obs _ := O
  Hom a b := PLift (hopB adj a.sites b.sites = true)
  iso a b _ := cond (flipB adj a.sites b.sites) σ (PresIso.refl O)

/-- The arrow for a hop, with the hop condition decided by `decide`. -/
def hop {X R : Type} {O : DiffObs X R} {σ : PresIso O O} {adj : Nat → Nat → Bool}
    (a b : Pair4) (h : hopB adj a.sites b.sites = true := by decide) :
    (flipFamily O σ adj).Hom a b :=
  ⟨h⟩

/-- A flip map that fixes a pair makes the constant section on that pair natural, whatever the
site graph. -/
theorem flipFamily_const_natural {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (adj : Nat → Nat → Bool) (p : NonZeroPair O) (hp : σ.mapPair p = p) :
    HIsNatural (flipFamily O σ adj) (fun _ => p) := by
  intro a b _
  show (cond (flipB adj a.sites b.sites) σ (PresIso.refl O)).mapPair p = p
  generalize flipB adj a.sites b.sites = f
  cases f
  · exact mapPair_refl O p
  · exact hp

/-- On the chain no hop flips: the particles cannot pass. -/
theorem chain_hops_keep_order :
    ∀ a b : Pair4, hopB chainAdj a.sites b.sites = true → flipB chainAdj a.sites b.sites = false := by
  intro a b
  cases a <;> cases b <;> decide

/-- The chain carries a natural section for every flip map: any constant pair is natural. -/
theorem chainFlip_const_natural {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (p : NonZeroPair O) :
    HIsNatural (flipFamily O σ chainAdj) (fun _ => p) := by
  intro a b h
  show (cond (flipB chainAdj a.sites b.sites) σ (PresIso.refl O)).mapPair p = p
  rw [chain_hops_keep_order a b h.down]
  exact mapPair_refl O p

/-- The closed walk of the square: `{0,1} → {0,3} → {0,2} → {1,2} → {0,1}`; only the last hop
moves a particle below the other, so exactly one flip occurs. -/
def squareWalk {X R : Type} (O : DiffObs X R) (σ : PresIso O O) :
    Walk (flipFamily O σ squareAdj) .c01 .c01 :=
  .fwd (hop .c01 .c03) (.fwd (hop .c03 .c02) (.fwd (hop .c02 .c12) (.fwd (hop .c12 .c01) (.nil _))))

/-- The closed walk of the star through the hub: six hops, three of them flipping. -/
def starWalk {X R : Type} (O : DiffObs X R) (σ : PresIso O O) :
    Walk (flipFamily O σ starAdj) .c01 .c01 :=
  .fwd (hop .c01 .c13) (.fwd (hop .c13 .c03) (.fwd (hop .c03 .c23)
    (.fwd (hop .c23 .c02) (.fwd (hop .c02 .c12) (.fwd (hop .c12 .c01) (.nil _))))))

/-- One flip: the square's closed walk acts as the flip map. -/
theorem squareWalk_transport {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (p : NonZeroPair O) : (squareWalk O σ).transport p = σ.mapPair p :=
  rfl

/-- Three flips: the star's closed walk acts as the flip map applied three times. -/
theorem starWalk_transport {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (p : NonZeroPair O) :
    (starWalk O σ).transport p = σ.mapPair (σ.mapPair (σ.mapPair p)) :=
  rfl

/-- Square, any flip map that moves every pair: no natural section. A natural section is
carried to itself by the closed walk (`transport_of_natural`), and the closed walk acts as the
flip map. -/
theorem squareFlip_no_natural_section {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (hfree : ∀ q : NonZeroPair O, σ.mapPair q ≠ q) :
    ¬ ∃ s : HSec (flipFamily O σ squareAdj), HIsNatural (flipFamily O σ squareAdj) s :=
  fun ⟨s, hs⟩ => hfree (s .c01)
    ((squareWalk_transport O σ (s .c01)).symm.trans (transport_of_natural hs (squareWalk O σ)))

/-- Star (a tree of sites), any flip map that moves every pair: no natural section. The arrows
`c01 -> c13` and `c13 -> c01` both flip, so a natural section is fixed by the flip map twice;
with the three flips of the closed walk this gives a fixed pair. No involution hypothesis is
needed. -/
theorem starFlip_no_natural_section {X R : Type} (O : DiffObs X R) (σ : PresIso O O)
    (hfree : ∀ q : NonZeroPair O, σ.mapPair q ≠ q) :
    ¬ ∃ s : HSec (flipFamily O σ starAdj), HIsNatural (flipFamily O σ starAdj) s := by
  rintro ⟨s, hs⟩
  have h1 : σ.mapPair (s .c01) = s .c13 := hs .c01 .c13 (hop .c01 .c13)
  have h2 : σ.mapPair (s .c13) = s .c01 := hs .c13 .c01 (hop .c13 .c01)
  have h3 : σ.mapPair (σ.mapPair (σ.mapPair (s .c01))) = s .c01 :=
    (starWalk_transport O σ (s .c01)).symm.trans (transport_of_natural hs (starWalk O σ))
  rw [show σ.mapPair (σ.mapPair (s .c01)) = s .c01 by rw [h1, h2]] at h3
  exact hfree _ h3

/-- The hypothesis that the flip map moves every pair is needed in
`squareFlip_no_natural_section`: with the identity as flip map the square has a natural
section. -/
theorem squareFlip_section_without_free {X R : Type} (O : DiffObs X R) (p : NonZeroPair O) :
    ∃ s : HSec (flipFamily O (PresIso.refl O) squareAdj),
      HIsNatural (flipFamily O (PresIso.refl O) squareAdj) s :=
  ⟨fun _ => p, flipFamily_const_natural O (PresIso.refl O) squareAdj p (mapPair_refl O p)⟩

/-! ## 6. Two labels: chain, square, star -/

/-- The chain `0-1-2-3` carries a natural section (the constant orientation). -/
theorem chain2_has_section :
    ∃ s : HSec (flipFamily boolEqObs negIso chainAdj), HIsNatural (flipFamily boolEqObs negIso chainAdj) s :=
  ⟨fun _ => boolPair, chainFlip_const_natural boolEqObs negIso boolPair⟩

/-- The square has no natural section at two labels. -/
theorem square2_no_section :
    ¬ ∃ s : HSec (flipFamily boolEqObs negIso squareAdj),
        HIsNatural (flipFamily boolEqObs negIso squareAdj) s :=
  squareFlip_no_natural_section boolEqObs negIso negIso_moves

/-- The star has no natural section at two labels. -/
theorem star2_no_section :
    ¬ ∃ s : HSec (flipFamily boolEqObs negIso starAdj),
        HIsNatural (flipFamily boolEqObs negIso starAdj) s :=
  starFlip_no_natural_section boolEqObs negIso negIso_moves

/-- Same six objects, same carrier, same flip rule; only the site adjacency differs, and the
chain has a natural section while the square and the star have none. -/
theorem adjacency_separation_two_labels :
    (∃ s : HSec (flipFamily boolEqObs negIso chainAdj), HIsNatural (flipFamily boolEqObs negIso chainAdj) s) ∧
    (¬ ∃ s : HSec (flipFamily boolEqObs negIso squareAdj),
        HIsNatural (flipFamily boolEqObs negIso squareAdj) s) ∧
    ¬ ∃ s : HSec (flipFamily boolEqObs negIso starAdj),
        HIsNatural (flipFamily boolEqObs negIso starAdj) s :=
  ⟨chain2_has_section, square2_no_section, star2_no_section⟩

/-- Re-presentation does not remove the square's obstruction, whatever carriers and observers it
is presented in. -/
theorem square2_obstruction_survives (P : Repres (flipFamily boolEqObs negIso squareAdj)) :
    ¬ ∃ s' : HSec P.family, HIsNatural P.family s' :=
  obstruction_survives_represent P square2_no_section

/-! ## 7. Three and four labels: the fixed pair, not parity and not trivial holonomy -/

/-- The observer on `α` that identifies exactly equal points: readout `Bool`, zero when `true`. -/
def eqObs (α : Type) [DecidableEq α] : DiffObs α Bool where
  delta t k := decide (t = k)
  Zero b := b = true
  zero_refl _ := decide_eq_true rfl
  zero_symm := fun h => decide_eq_true (of_decide_eq_true h).symm
  zero_trans := fun h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))

/-- An ordered pair of distinct points as an admissible pair of `eqObs`. -/
def mkPair {α : Type} [DecidableEq α] (x y : α) (h : x ≠ y) : NonZeroPair (eqObs α) :=
  ⟨(x, y), fun hh => h (of_decide_eq_true hh)⟩

/-- A permutation of `Fin n` with a two-sided inverse, as a presentation automorphism of
`eqObs (Fin n)`. -/
def permIso {n : Nat} (σ τ : Fin n → Fin n) (hστ : ∀ i, τ (σ i) = i) (hτσ : ∀ i, σ (τ i) = i) :
    PresIso (eqObs (Fin n)) (eqObs (Fin n)) where
  car := ⟨σ, τ, hτσ, hστ⟩
  res := Bij.rfl' Bool
  delta_transport t k :=
    decide_eq_decide.mpr
      ⟨congrArg σ, fun h => by have e := congrArg τ h; rwa [hστ, hστ] at e⟩
  zero_transport _ := Iff.rfl

/-- The transposition of the indices `0` and `1` of `Fin 4`. -/
def swapLow (i : Fin 4) : Fin 4 := if i.val = 0 then 1 else if i.val = 1 then 0 else i

theorem swapLow_invol : ∀ i : Fin 4, swapLow (swapLow i) = i := by decide

/-- `swapLow` as an automorphism of the four-index observer. -/
def swapLowIso : PresIso (eqObs (Fin 4)) (eqObs (Fin 4)) :=
  permIso swapLow swapLow swapLow_invol swapLow_invol

/-- The four-label family: the two-label hop rule acting on indices `0` and `1`; indices `2`
and `3` are frozen. -/
abbrev fourFamily : HFamily := flipFamily (eqObs (Fin 4)) swapLowIso squareAdj

/-- The pair `(0, 1)`, which the square's closed walk moves. -/
def pair01 : NonZeroPair (eqObs (Fin 4)) := mkPair 0 1 (by decide)

/-- The frozen pair `(2, 3)`. -/
def pair23 : NonZeroPair (eqObs (Fin 4)) := mkPair 2 3 (by decide)

/-- The holonomy of the four-label square is nontrivial: its closed walk moves `(0, 1)`. -/
theorem fourWalk_moves_pair01 :
    (squareWalk (eqObs (Fin 4)) swapLowIso).transport pair01 ≠ pair01 := by
  intro e
  have hv : swapLow (0 : Fin 4) = 0 := congrArg (fun q => q.val.1) e
  exact absurd hv (by decide)

/-- The constant pair `(2, 3)` is a natural section of the four-label square family. -/
theorem constant23_natural : HIsNatural fourFamily (fun _ => pair23) :=
  flipFamily_const_natural (eqObs (Fin 4)) swapLowIso squareAdj pair23 (Subtype.ext (by decide))

/-- Nontrivial holonomy and a natural section together: the criterion is a fixed admissible
pair, not trivial holonomy. -/
theorem loop_moves_pair_yet_section :
    ((squareWalk (eqObs (Fin 4)) swapLowIso).transport pair01 ≠ pair01) ∧
      ∃ s : HSec fourFamily, HIsNatural fourFamily s :=
  ⟨fourWalk_moves_pair01, fun _ => pair23, constant23_natural⟩

/-- A hole at one of four sites; three particles occupy the other sites. -/
inductive Hole where
  | h0 | h1 | h2 | h3
  deriving DecidableEq

/-- The site of the hole. -/
def Hole.pos : Hole → Nat
  | .h0 => 0
  | .h1 => 1
  | .h2 => 2
  | .h3 => 3

/-- The occupied sites when the hole is at `h`, smaller first. -/
def occupied (h : Hole) : List Nat := (List.range 4).filter (fun s => s != h.pos)

/-- Index, among the occupied sites with the hole at `h'`, of the particle that had index `i`
with the hole at `h`: the particle at the new hole's site moves into the old hole. -/
def hopIdx (h h' : Hole) (i : Nat) : Nat :=
  let s := (occupied h).getD i 0
  (occupied h').idxOf (if s == h'.pos then h.pos else s)

/-- The index permutation of a hop of the hole, computed from positions. -/
def hopPerm (h h' : Hole) (i : Fin 3) : Fin 3 :=
  ⟨hopIdx h h' i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- The reverse hop undoes a hop, for every pair of hole positions. -/
theorem hopPerm_back : ∀ (h h' : Hole) (i : Fin 3), hopPerm h' h (hopPerm h h' i) = i := by
  intro h h'
  cases h <;> cases h' <;> decide

/-- A hop of the hole as an automorphism of the three-index observer. -/
def holeIso (a b : Hole) : PresIso (eqObs (Fin 3)) (eqObs (Fin 3)) :=
  permIso (hopPerm a b) (hopPerm b a) (hopPerm_back a b) (hopPerm_back b a)

/-- The three-label family of a site graph: objects the hole positions, one arrow per hop of
the hole, transport the induced permutation of indices. -/
def holeFamily (adj : Nat → Nat → Bool) : HFamily where
  Obj := Hole
  car _ := Fin 3
  res _ := Bool
  obs _ := eqObs (Fin 3)
  Hom a b := PLift (adj a.pos b.pos = true)
  iso a b _ := holeIso a b

/-- The arrow for a hole hop, with the adjacency decided. -/
def holeHop {adj : Nat → Nat → Bool} (a b : Hole) (h : adj a.pos b.pos = true := by decide) :
    (holeFamily adj).Hom a b :=
  ⟨h⟩

/-- The pair `(0, 1)` of three indices. -/
def pair01' : NonZeroPair (eqObs (Fin 3)) := mkPair 0 1 (by decide)

/-- The cyclic shift `0 → 1 → 2 → 0` of three indices. -/
def cyc3 (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩

/-- The transposition of indices `0` and `1` of `Fin 3`. -/
def tauA (i : Fin 3) : Fin 3 := if i.val = 0 then 1 else if i.val = 1 then 0 else i

/-- The transposition of indices `1` and `2` of `Fin 3`. -/
def tauB (i : Fin 3) : Fin 3 := if i.val = 1 then 2 else if i.val = 2 then 1 else i

/-- The cyclic shift is even (a composite of two transpositions) and fixes no index. -/
theorem cyc3_even_no_fixed :
    (∀ i : Fin 3, cyc3 i = tauA (tauB i)) ∧ ∀ i : Fin 3, cyc3 i ≠ i := by
  exact ⟨by decide, by decide⟩

/-- The cyclic shift of three indices as an automorphism of the three-index observer: it moves
every pair and is not an involution (`cyc3Iso_not_involution`). -/
def cyc3Iso : PresIso (eqObs (Fin 3)) (eqObs (Fin 3)) :=
  permIso cyc3 (fun i => ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩) (by decide) (by decide)

/-- The cyclic shift moves every admissible pair. -/
theorem cyc3Iso_moves (q : NonZeroPair (eqObs (Fin 3))) : cyc3Iso.mapPair q ≠ q := by
  intro e
  have h : cyc3 q.val.1 = q.val.1 := congrArg (fun r => r.val.1) e
  exact cyc3_even_no_fixed.2 _ h

/-- Applying the cyclic shift twice does not return the pair `(0, 1)`: not an involution. -/
theorem cyc3Iso_not_involution :
    ∃ q : NonZeroPair (eqObs (Fin 3)), cyc3Iso.mapPair (cyc3Iso.mapPair q) ≠ q :=
  ⟨mkPair 0 1 (by decide), fun e => absurd (congrArg (fun r => r.val.1) e) (by decide)⟩

/-- The star has no natural section for a flip map that is not an involution. -/
theorem star_nonInvolutive_no_section :
    ¬ ∃ s : HSec (flipFamily (eqObs (Fin 3)) cyc3Iso starAdj),
        HIsNatural (flipFamily (eqObs (Fin 3)) cyc3Iso starAdj) s :=
  starFlip_no_natural_section _ cyc3Iso cyc3Iso_moves

/-- The square's closed walk of the hole: `3 → 1 → 0 → 2 → 3`. -/
def hole3Walk : Walk (holeFamily squareAdj) .h3 .h3 :=
  .fwd (holeHop .h3 .h1) (.fwd (holeHop .h1 .h0) (.fwd (holeHop .h0 .h2)
    (.fwd (holeHop .h2 .h3) (.nil _))))

/-- The four hops compose to the cyclic shift of the indices. -/
theorem hole3_comp : ∀ i : Fin 3,
    hopPerm .h2 .h3 (hopPerm .h0 .h2 (hopPerm .h1 .h0 (hopPerm .h3 .h1 i))) = cyc3 i := by
  decide

/-- The closed walk acts on a pair by the cyclic shift of both entries. -/
theorem hole3Walk_transport_val (p : NonZeroPair (eqObs (Fin 3))) :
    (hole3Walk.transport p).val = (cyc3 p.val.1, cyc3 p.val.2) := by
  show (hopPerm .h2 .h3 (hopPerm .h0 .h2 (hopPerm .h1 .h0 (hopPerm .h3 .h1 p.val.1))),
    hopPerm .h2 .h3 (hopPerm .h0 .h2 (hopPerm .h1 .h0 (hopPerm .h3 .h1 p.val.2)))) = _
  rw [hole3_comp, hole3_comp]

/-- The closed walk fixes no admissible pair. -/
theorem hole3Walk_fixes_no_pair (p : NonZeroPair (eqObs (Fin 3))) : hole3Walk.transport p ≠ p := by
  intro e
  have hv : (hole3Walk.transport p).val.1 = p.val.1 := congrArg (fun q => q.val.1) e
  rw [hole3Walk_transport_val] at hv
  exact cyc3_even_no_fixed.2 p.val.1 hv

/-- The three-label square has no natural section. -/
theorem square3_no_section :
    ¬ ∃ s : HSec (holeFamily squareAdj), HIsNatural (holeFamily squareAdj) s :=
  fun ⟨s, hs⟩ => hole3Walk_fixes_no_pair (s .h3) (transport_of_natural hs hole3Walk)

/-- Parity and the fixed pair come apart: the holonomy of the closed walk is even, fixes no
index, and the family has no natural section. -/
theorem even_loop_no_fixed_pair :
    (∀ i : Fin 3, cyc3 i = tauA (tauB i)) ∧
      (∀ p : NonZeroPair (eqObs (Fin 3)), hole3Walk.transport p ≠ p) ∧
      ¬ ∃ s : HSec (holeFamily squareAdj), HIsNatural (holeFamily squareAdj) s :=
  ⟨cyc3_even_no_fixed.1, hole3Walk_fixes_no_pair, square3_no_section⟩

/-- Pairs of three indices are equal when their values are; stated at the concrete type so
that `decide` finds its instance. -/
theorem pair_ext3 {x y : NonZeroPair (eqObs (Fin 3))} (e : x.val = y.val) : x = y :=
  Subtype.ext e

/-- The star forest of the hole: root the hub position, one hop out to each leaf. -/
def star3Forest : Forest (holeFamily starAdj) where
  root _ := .h0
  path
    | .h0 => .nil _
    | .h1 => .fwd (holeHop .h0 .h1) (.nil _)
    | .h2 => .fwd (holeHop .h0 .h2) (.nil _)
    | .h3 => .fwd (holeHop .h0 .h3) (.nil _)

/-- Every generator of the star forest fixes the pair `(0, 1)`, decided hop by hop. -/
theorem star3_gen_fixes :
    ∀ {a b : Hole} (h : (holeFamily starAdj).Hom a b),
      (star3Forest.gen h).transport (pair01' : NonZeroPair ((holeFamily starAdj).obs (star3Forest.root a)))
        = pair01' := by
  intro a b h
  refine (Forest.gen_transport star3Forest h pair01').trans ?_
  show (star3Forest.path b).reverse.transport
    ((holeIso a b).mapPair ((star3Forest.path a).transport pair01')) = pair01'
  cases a <;> cases b <;> first
    | exact absurd h.down (by decide)
    | exact pair_ext3 (by decide)

/-- The three-label star has a natural section, by the generator criterion at the star forest. -/
theorem star3_has_section :
    ∃ s : HSec (holeFamily starAdj), HIsNatural (holeFamily starAdj) s :=
  (section_iff_generators star3Forest).mpr ⟨fun _ => pair01', star3_gen_fixes⟩

/-- The holonomy form applies to the star: its roots are constant, so a natural section
exists exactly when some pair is fixed by every closed walk at the hub position. -/
theorem star3_holonomy_form :
    (∃ s : HSec (holeFamily starAdj), HIsNatural (holeFamily starAdj) s) ↔
      ∃ p : HSec (holeFamily starAdj), ∀ a : Hole, LoopFixed (holeFamily starAdj)
        (star3Forest.root a) (p (star3Forest.root a)) :=
  section_iff_loops_fixed star3Forest (fun _ => rfl)

/-- Same four objects, same carrier, same hop rule; the star has a natural section and the
square, whose holonomy is even, has none. -/
theorem star3_square3_adjacency_separation :
    (∃ s : HSec (holeFamily starAdj), HIsNatural (holeFamily starAdj) s) ∧
      ¬ ∃ s : HSec (holeFamily squareAdj), HIsNatural (holeFamily squareAdj) s :=
  ⟨star3_has_section, square3_no_section⟩

end WitnessedDifference.NaturalSectionHolonomy
