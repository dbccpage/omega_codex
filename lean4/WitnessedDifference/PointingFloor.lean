import WitnessedDifference.NineReadings
import WitnessedDifference.PointedInitiality

/-!
# The pointing floor: what one supplied pair, or one supplied token, already gives

Source: sections C, D and F of `research/involution_primitive/WirPrimitiveChecks.lean` and
its statement `k5_padoa`, the check file of the referee answer
`research/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md` (2026-11-11). The statements
are taken over with their proofs. Renamed: the predicate `O` of the check file is `OneWay`
here, because this module does not add a tenth reading to the matrix of NineReadings. No
legacy Lean is reconstructed here. Prior work this module leans on and does not restate:
`Setting`, the readings `W`, `A`, `D`, `D_iff_ne` and the fixture `d2Bare` of NineReadings
(DER-103), and `PtdRel`, `Hom` of PointedInitiality (DER-102).

Layer: formal distinction throughout. Nothing here is an occurrence, a record, an
operational specification or a performed witnessing. A token `o : Oc` below is a term of a
supplied sort; that something occurred is not stated.

Content.
* The least relation on a pair. `edge a b` relates `a` to `b` and nothing else. It is
  contained in every relation that relates `a` to `b` (`edge_least`), the asserted edge
  holds by reflexivity of equality (`edge_holds`), and irreflexivity, one-way-ness and
  `a ≠ b` are one proposition (`edge_irrefl_iff`, `edge_oneway_iff`). So with a carrier and
  an ordered pair supplied, reading A holds of the least relation exactly when `a ≠ b`
  (`rebuild_a_iff`), and likewise the one-way property (`rebuild_oneway_iff`): the relation
  itself need not be supplied.
* Two independence pairs in the style of Padoa. The pointing is not determined by carrier,
  relation and irreflexivity, even up to a relation-preserving map (`k2_padoa`: the path
  `0 -> 1 -> 2` pointed at its first and at its second edge). Irreflexivity is not recovered
  from the asserted edge, endpoint inequality and one-way-ness together (`k5_padoa`, where
  the two relations differ at one diagonal place only, `k5_padoa_off_diagonal`).
* Occurrence first. A quiver is a sort of occurrences with source and target maps into a
  vertex sort; its relation is "some occurrence runs from `x` to `y`" (`qRel`,
  `quiver_token`). Irreflexivity is the no-loop law, stated with the identity of the vertex
  sort (`quiver_irrefl_iff`). With unshared ends, vertex sort `Oc × Bool`: given the host with `Bool`, an
  occurrence sort and one token, no additional relation or pointing need be supplied for
  this constructed setting to have reading A and the one-way property (`own_ends_a_o`); the
  inequality used is `false ≠ true` of the host, and the relation is witnessed by that one
  bit (`own_ends_bit_readout`). Every quiver relation is the image of the unshared-ends
  relation under the gluing of ends (`quiver_is_glued`), and irreflexivity says that the
  gluing never joins the two ends of one occurrence (`irrefl_iff_glue_separates`).
* Half-occurrences with a partner map. If the partner map is an involution the relation is
  symmetric and has no one-way pair (`half_symm`, `half_never_oneway`). With the halves as
  vertices, irreflexivity is fixed-point-freeness (`half_self_irrefl_iff`); a
  fixed-point-free map and one token give reading A without the involution law (`half_a`),
  and the involution law alone allows the identity, whose relation is reflexive
  (`half_law_allows_reflexive`). The deck swap of the unshared ends is a fixed-point-free
  involution (`deck_invol`, `deck_fixed_point_free`), and its half relation is the symmetric
  closure of the quiver relation (`half_of_quiver`): the involution is defined from the
  quiver. The passage does not determine the direction: a quiver and its reverse have the
  same half relation (`half_reverse_iff`), and the one-occurrence quiver from `false` to
  `true` and its reverse have different quiver relations (`fwd_rev_quiver_differ`,
  `direction_not_recovered`).

Supplied, not derived: the host (Lean core, with `Bool` and its two distinct constructors);
in the first block a carrier and an ordered pair, with `a ≠ b` as a hypothesis where it is
used; in the occurrence blocks a sort `Oc` and one term of it.

Not claimed. No minimum: "one token" is a sufficient supply for reading A in the
unshared-ends signature, and no comparison class or cost measure is fixed under which it is
least. Whether the pointing of a single-edge relation can be produced as data, and whether
some formulation of irreflexivity avoids a readout, are open and are not settled here
(`pointing_of_single_edge` is the propositional half only). The Bool-valued form of the
relation and the one-way property as a reading against the nine readings are not carried.
-/

namespace WitnessedDifference.PointingFloor

open WitnessedDifference.NineReadings
open WitnessedDifference.PointedInitiality (PtdRel Hom)

/-! ## The least relation on a pair -/

/-- The least relation containing the pair `(a, b)`. -/
def edge {X : Type} (a b : X) : X → X → Prop := fun x y => x = a ∧ y = b

theorem edge_holds {X : Type} (a b : X) : edge a b a b := ⟨rfl, rfl⟩

/-- `edge a b` is contained in every relation that relates `a` to `b`. -/
theorem edge_least {X : Type} (r : X → X → Prop) (a b : X) (h : r a b) :
    ∀ x y, edge a b x y → r x y := by
  intro x y hxy
  obtain ⟨hx, hy⟩ := hxy
  rw [hx, hy]
  exact h

theorem edge_irrefl_iff {X : Type} (a b : X) : Irrefl (edge a b) ↔ a ≠ b :=
  ⟨fun hi e => hi a ⟨rfl, e⟩, fun hne _ h => hne (h.1.symm.trans h.2)⟩

theorem edge_oneway_iff {X : Type} (a b : X) : ¬ edge a b b a ↔ a ≠ b :=
  ⟨fun h e => h ⟨e.symm, e⟩, fun hne h => hne h.1.symm⟩

/-- Irreflexivity as a statement about maps: no map from the one-point carrier sends the
full relation on it into `r`. The same point is still used at both places. -/
theorem irrefl_iff_no_loop_map {X : Type} (r : X → X → Prop) :
    Irrefl r ↔ ¬ ∃ f : Unit → X, ∀ u v : Unit, r (f u) (f v) :=
  ⟨fun hi ⟨f, hf⟩ => hi (f ()) (hf () ()), fun h x hx => h ⟨fun _ => x, fun _ _ => hx⟩⟩

/-- A pointing of a single-edge relation is determined by the relation, as a proposition.
No term for the pointing is produced from the relation. -/
theorem pointing_of_single_edge {X : Type} (r : X → X → Prop) (a b : X)
    (hs : ∀ x y, r x y → x = a ∧ y = b) (a' b' : X) (h : r a' b') : a' = a ∧ b' = b :=
  hs a' b' h

/-- The rebuilt setting: carrier and pointing supplied, relation the least one. -/
def rebuild (X : Type) (a b : X) : Setting where
  X := X
  r := edge a b
  a := a
  b := b
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- One-way designated edge: asserted from `a` to `b` and refuted from `b` to `a`. No
irreflexivity is part of it. -/
def OneWay (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.b S.a

/-- **With carrier and ordered pair supplied, reading A holds of the least relation exactly
when the two points differ.** -/
theorem rebuild_a_iff (X : Type) (a b : X) : A (rebuild X a b) ↔ a ≠ b :=
  ⟨fun h => (edge_irrefl_iff a b).mp h.2, fun h => ⟨edge_holds a b, (edge_irrefl_iff a b).mpr h⟩⟩

theorem rebuild_oneway_iff (X : Type) (a b : X) : OneWay (rebuild X a b) ↔ a ≠ b :=
  ⟨fun h => (edge_oneway_iff a b).mp h.2, fun h => ⟨edge_holds a b, (edge_oneway_iff a b).mpr h⟩⟩

/-! ## Irreflexivity is not recovered from edge, inequality and one-way-ness -/

/-- Every edge points at `1`: one-way from `0` to `1`, with a loop at `1`. -/
def loopR : Fin 2 → Fin 2 → Prop := fun _ y => y = 1

/-- One-way designated edge with a loop elsewhere. -/
def oLoop : Setting where
  X := Fin 2
  r := loopR
  a := 0
  b := 1
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

theorem oLoop_oneway : OneWay oLoop :=
  ⟨rfl, fun e => absurd (show (0 : Fin 2) = 1 from e) (by decide)⟩

theorem oLoop_not_a : ¬ A oLoop := fun h => h.2 (1 : Fin 2) rfl

theorem oLoop_d : D oLoop := (D_iff_ne oLoop).mpr (show (0 : Fin 2) ≠ 1 by decide)

theorem d2_no_back : ¬ d2r 1 0 := by decide

theorem d2Bare_oneway : OneWay d2Bare := ⟨d2_edge, d2_no_back⟩

theorem d2Bare_d : D d2Bare := (D_iff_ne d2Bare).mpr (show (0 : Fin 2) ≠ 1 by decide)

/-- **Irreflexivity is not recovered from the asserted edge, endpoint inequality and
one-way-ness together**: `oLoop` has all three and a loop; `d2Bare` has all three and no
loop, on the same carrier with the same pointing. -/
theorem k5_padoa :
    (W oLoop ∧ D oLoop ∧ OneWay oLoop ∧ ¬ A oLoop) ∧
    (W d2Bare ∧ D d2Bare ∧ OneWay d2Bare ∧ A d2Bare) ∧
    oLoop.X = d2Bare.X ∧ oLoop.a = d2Bare.a ∧ oLoop.b = d2Bare.b :=
  ⟨⟨oLoop_oneway.1, oLoop_d, oLoop_oneway, oLoop_not_a⟩,
    ⟨d2Bare_oneway.1, d2Bare_d, d2Bare_oneway, d2Bare_a⟩, rfl, rfl, rfl⟩

/-- The two relations of `k5_padoa` agree off the diagonal: they differ at `(1, 1)` only. -/
theorem k5_padoa_off_diagonal : ∀ x y : Fin 2, x ≠ y → (loopR x y ↔ d2r x y) := by
  unfold loopR
  decide

/-! ## The pointing is not recovered from carrier, relation and irreflexivity -/

/-- The path `0 -> 1 -> 2`. -/
def pathR : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

instance (x y : Fin 3) : Decidable (pathR x y) := by
  unfold pathR
  exact inferInstance

theorem path_irrefl : Irrefl pathR := by unfold Irrefl; decide

/-- The path pointed at its first edge. -/
def path01 : PtdRel := ⟨Fin 3, pathR, 0, 1, by decide⟩

/-- The path pointed at its second edge. -/
def path12 : PtdRel := ⟨Fin 3, pathR, 1, 2, by decide⟩

theorem path_no_edge_from_two : ∀ k : Fin 3, ¬ pathR 2 k := by decide

theorem path_no_edge_into_zero : ∀ k : Fin 3, ¬ pathR k 0 := by decide

/-- **The pointing is not determined by carrier, relation and irreflexivity, even up to a
relation-preserving map**: the two pointed paths share all three and have no morphism in
either direction. -/
theorem k2_padoa :
    path01.X = path12.X ∧ path01.r = path12.r ∧ Irrefl path01.r ∧
    ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01) := by
  refine ⟨rfl, rfl, path_irrefl, ?_, ?_⟩
  · intro ⟨h⟩
    have h1 : pathR (h.f (1 : Fin 3)) (h.f (2 : Fin 3)) :=
      h.hr (1 : Fin 3) (2 : Fin 3) (show pathR 1 2 by decide)
    have hb : h.f (1 : Fin 3) = (2 : Fin 3) := h.hb
    rw [hb] at h1
    exact path_no_edge_from_two _ h1
  · intro ⟨h⟩
    have h1 : pathR (h.f (0 : Fin 3)) (h.f (1 : Fin 3)) :=
      h.hr (0 : Fin 3) (1 : Fin 3) (show pathR 0 1 by decide)
    have ha : h.f (1 : Fin 3) = (0 : Fin 3) := h.ha
    rw [ha] at h1
    exact path_no_edge_into_zero _ h1

/-! ## Occurrence first: quivers and unshared ends -/

/-- The relation of a quiver: some occurrence runs from `x` to `y`. -/
def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

/-- An occurrence token supplies a pointing and its asserted edge. -/
theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=
  ⟨o, rfl, rfl⟩

/-- Irreflexivity of the quiver relation is the no-loop law, stated with the identity of
the vertex sort. -/
theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=
  ⟨fun h o e => h (s o) ⟨o, rfl, e.symm⟩,
    fun h _ k => k.elim fun o ho => h o (ho.1.trans ho.2.symm)⟩

/-- Unshared ends: every occurrence has its own source. -/
def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

/-- Unshared ends, target. -/
def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

theorem own_ends_noloop {Oc : Type} (o : Oc) : endS o ≠ endT o :=
  fun e => Bool.noConfusion (congrArg Prod.snd e)

/-- On unshared ends the relation is witnessed by the one-bit end label. -/
theorem own_ends_bit_readout {Oc : Type} :
    ∀ x y : Oc × Bool, qRel endS endT x y → x.2 ≠ y.2 := by
  intro x y h
  obtain ⟨o, hs, ht⟩ := h
  rw [← hs, ← ht]
  exact fun e => Bool.noConfusion (show false = true from e)

/-- The unshared-ends setting of one occurrence token. -/
def ownEndsSetting (Oc : Type) (o : Oc) : Setting where
  X := Oc × Bool
  r := qRel endS endT
  a := endS o
  b := endT o
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- **Given the host with `Bool`, an occurrence sort and one token, no additional relation
or pointing need be supplied for this constructed setting**: it has reading A and the
one-way property. Carrier, pointing, relation, edge, irreflexivity and one-way-ness are all
defined; the inequality used is `false ≠ true` in the host's `Bool`. The sort, the token
and the unshared-ends representation `Oc × Bool` are parameters and a chosen definition;
nothing here is a performed witnessing. -/
theorem own_ends_a_o (Oc : Type) (o : Oc) :
    A (ownEndsSetting Oc o) ∧ OneWay (ownEndsSetting Oc o) := by
  have hw : qRel endS endT (endS o) (endT o) := quiver_token endS endT o
  refine ⟨⟨hw, (quiver_irrefl_iff endS endT).mpr own_ends_noloop⟩, hw, ?_⟩
  intro h
  obtain ⟨o', hs, _⟩ := h
  exact Bool.noConfusion (show false = true from congrArg Prod.snd hs)

/-- Gluing of unshared ends onto the vertices of a quiver. -/
def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

/-- Every quiver relation is the image of the unshared-ends relation under the gluing. -/
theorem quiver_is_glued {Oc V : Type} (s t : Oc → V) (x y : V) :
    qRel s t x y ↔ ∃ u v, qRel endS endT u v ∧ glue s t u = x ∧ glue s t v = y := by
  constructor
  · intro h
    obtain ⟨o, hs, ht⟩ := h
    exact ⟨endS o, endT o, quiver_token endS endT o, hs, ht⟩
  · intro h
    obtain ⟨u, v, ⟨o, hu, hv⟩, hx, hy⟩ := h
    rw [← hu] at hx
    rw [← hv] at hy
    exact ⟨o, hx, hy⟩

/-- Irreflexivity of a quiver relation says that the gluing never joins the two ends of
one occurrence. -/
theorem irrefl_iff_glue_separates {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, glue s t (endS o) ≠ glue s t (endT o) :=
  quiver_irrefl_iff s t

/-! ## Half-occurrences with a partner map -/

/-- The deck swap of the unshared ends. -/
def deck {Oc : Type} (p : Oc × Bool) : Oc × Bool := (p.1, !p.2)

theorem not_ne_self : ∀ u : Bool, (!u) ≠ u := by decide

theorem deck_invol {Oc : Type} (p : Oc × Bool) : deck (deck p) = p := by
  obtain ⟨o, c⟩ := p
  cases c <;> rfl

theorem deck_fixed_point_free {Oc : Type} (p : Oc × Bool) : deck p ≠ p := by
  obtain ⟨o, c⟩ := p
  intro e
  exact not_ne_self c (congrArg Prod.snd e)

/-- The relation of a half-occurrence structure: some half sits at `x` and its partner
at `y`. -/
def hRel {H V : Type} (i : H → H) (v : H → V) : V → V → Prop :=
  fun x y => ∃ h, v h = x ∧ v (i h) = y

/-- The involution law makes the half-occurrence relation symmetric. -/
theorem half_symm {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
    ∀ x y, hRel i v x y → hRel i v y x := by
  intro x y hxy
  obtain ⟨h, hx, hy⟩ := hxy
  refine ⟨i h, hy, ?_⟩
  rw [hinv]
  exact hx

/-- Hence no half-occurrence structure with the involution law has a one-way pair. -/
theorem half_never_oneway {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
    ¬ ∃ a b, hRel i v a b ∧ ¬ hRel i v b a :=
  fun ⟨a, b, hab, hba⟩ => hba (half_symm i v hinv a b hab)

theorem half_irrefl_iff {H V : Type} (i : H → H) (v : H → V) :
    Irrefl (hRel i v) ↔ ∀ h, v h ≠ v (i h) :=
  ⟨fun hi h e => hi (v h) ⟨h, rfl, e.symm⟩,
    fun hn _ k => k.elim fun h hh => hn h (hh.1.trans hh.2.symm)⟩

/-- With the halves themselves as vertices, irreflexivity is fixed-point-freeness. -/
theorem half_self_irrefl_iff {H : Type} (i : H → H) :
    Irrefl (hRel i (fun h => h)) ↔ ∀ h, i h ≠ h :=
  ⟨fun hi h e => hi h ⟨h, rfl, e⟩, fun hn _ k => k.elim fun h hh => hn h (hh.2.trans hh.1.symm)⟩

/-- The half-occurrence setting with the halves as vertices, pointed at a token and its
partner. -/
def halfSetting (H : Type) (i : H → H) (h : H) : Setting where
  X := H
  r := hRel i (fun k => k)
  a := h
  b := i h
  ret := fun _ _ => False
  prot := fun _ _ => False
  Ops := fun _ => False

/-- A fixed-point-free map and one token give reading A; the involution law is not used. -/
theorem half_a (H : Type) (i : H → H) (h : H) (hf : ∀ k, i k ≠ k) : A (halfSetting H i h) :=
  ⟨⟨h, rfl, rfl⟩, (half_self_irrefl_iff i).mpr hf⟩

/-- The involution law alone allows the identity, whose relation is reflexive. -/
theorem half_law_allows_reflexive {H : Type} :
    (∀ h : H, (fun k : H => k) ((fun k : H => k) h) = h) ∧
    ∀ x : H, hRel (fun k : H => k) (fun k : H => k) x x :=
  ⟨fun _ => rfl, fun x => ⟨x, rfl, rfl⟩⟩

/-- **The half-occurrence relation built from a quiver by the deck swap is the symmetric
closure of the quiver relation**: the involution is defined from the quiver. That the
direction is not determined by the half relation is `direction_not_recovered` below. -/
theorem half_of_quiver {Oc V : Type} (s t : Oc → V) (x y : V) :
    hRel deck (glue s t) x y ↔ qRel s t x y ∨ qRel s t y x := by
  constructor
  · intro h
    obtain ⟨⟨o, c⟩, hx, hy⟩ := h
    cases c with
    | false => exact Or.inl ⟨o, hx, hy⟩
    | true => exact Or.inr ⟨o, hy, hx⟩
  · intro h
    rcases h with ⟨o, hs, ht⟩ | ⟨o, hs, ht⟩
    · exact ⟨(o, false), hs, ht⟩
    · exact ⟨(o, true), ht, hs⟩

/-! ## The half relation does not determine the direction -/

/-- The relation of the reversed quiver (source and target exchanged) is the converse. -/
theorem quiver_reverse_iff {Oc V : Type} (s t : Oc → V) (x y : V) :
    qRel t s x y ↔ qRel s t y x :=
  ⟨fun h => h.elim fun o ho => ⟨o, ho.2, ho.1⟩, fun h => h.elim fun o ho => ⟨o, ho.2, ho.1⟩⟩

/-- A quiver and its reverse have the same half relation. -/
theorem half_reverse_iff {Oc V : Type} (s t : Oc → V) (x y : V) :
    hRel deck (glue s t) x y ↔ hRel deck (glue t s) x y :=
  (half_of_quiver s t x y).trans (Or.comm.trans ((or_congr (quiver_reverse_iff s t x y).symm
    (quiver_reverse_iff s t y x).symm).trans (half_of_quiver t s x y).symm))

/-- Source map of the one-occurrence quiver from `false` to `true`. -/
def fwdS : Unit → Bool := fun _ => false

/-- Target map of the one-occurrence quiver from `false` to `true`. -/
def fwdT : Unit → Bool := fun _ => true

/-- The one-occurrence quiver from `false` to `true` and its reverse have different quiver
relations: the forward one relates `false` to `true`, the reverse one does not. -/
theorem fwd_rev_quiver_differ : qRel fwdS fwdT false true ∧ ¬ qRel fwdT fwdS false true :=
  ⟨⟨(), rfl, rfl⟩, fun h => h.elim fun _ ho => Bool.noConfusion (show true = false from ho.1)⟩

/-- **The half relation of the deck swap does not determine the quiver relation**: the
forward and the reversed one-occurrence quiver on `Bool` have the same half relation and
quiver relations that are not equivalent. -/
theorem direction_not_recovered :
    (∀ x y, hRel deck (glue fwdS fwdT) x y ↔ hRel deck (glue fwdT fwdS) x y) ∧
    ¬ (∀ x y, qRel fwdS fwdT x y ↔ qRel fwdT fwdS x y) :=
  ⟨half_reverse_iff fwdS fwdT,
    fun h => fwd_rev_quiver_differ.2 ((h false true).mp fwd_rev_quiver_differ.1)⟩

end WitnessedDifference.PointingFloor
