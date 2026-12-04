import WitnessedDifference.PointedInitiality

/-!
# The external witness (SelD): what a mandatory third costs the two-point floor

Source of the admission: Omnisyndetics, Volume I (T. G. Anderson, v2.1, 2 March 2026),
section 0.3 and section 1.9. Its licence `L c x y` ("c licenses x → y") is subject to
`LC`, `CD` (a licence implies a distinction), `C2` (distinction is symmetric), `L∥`
(no licensor licenses both orientations), and the externality selector

  `SelD : L c x y → D c x ∧ D c y`.

DAG: DER-337, with the admission recorded as OWE-117. It sits off the spine, as a side
branch: a road tried and shown unnecessary for the floor.

Layer: formal distinction. None of these statements is an operational specification or a
performed witnessing. Core only. The only import is DER-102 (`PointedInitiality`), used
for the comparison category.

Two words are kept apart. In the source, a witness certifies closure and enters after
distinction (section 2.2, the predicate `Inv`, not formalised here). The licensor `c` of
this module is the source's "external witness component" of a licence. Neither is the
Codex's use of "witness" for whatever might come before the ability to distinguish. No
statement below is about that.

Pinned definitions. The source gives two versions of two abbreviations, and they are not
combined here.
* `NoRev`: Vol I section 1.9 has `¬∃c L c y x`; the Glossary ledger has
  `∀c1 c2 (L c1 x y ∧ L c2 y x → c1 = c2)`. `Unc` below uses Vol I. Under `L∥` the two
  give the same directed site (`unc_glossary_iff`).
* `Nons`: Vol I has opposition only; the Glossary ledger has opposition or no licence.
  They differ on a pair with no licence (`nons_definitions_differ`). `Nons` is used in
  no other statement.

Statements.
* Licence existence is separate from SelD. SelD constrains a licence that is asserted.
  The empty licence satisfies it on two points, over the symmetric relation `S2`
  (`selD_without_licence`).
* Every assumption behind the three-place result (`three_distinct_of`, over bare
  relations): an asserted licence, SelD, irreflexivity C1 (for the licensor against
  each end), and `L∥` (for the two ends). Licence-implies-distinction with C1 can stand
  in for `L∥` (`ends_ne_of_ld`). Symmetry is not used. Each is needed: no licence
  (`selD_without_licence`), no SelD (`needs_selD`), no C1 (`selD_needs_irrefl`), neither
  `L∥` nor licence-implies-distinction (`needs_par_or_ld`).
* Symmetry is separate from the external-witness requirement. The source's distinction
  is symmetric, so its two-point comparison in the Codex is `S2`, not the directed `D2`.
  `S2` is admitted on two points (`selD_without_licence`). What is excluded there is a
  licence, the directed part (`no_licence_on_bool`, `unc_empty_on_bool`).
* Exclusion is not loss of initiality. Two-point carriers are excluded from the class of
  irreflexive licensed relations with an asserted licence (`two_points_excluded`). `d2`
  stays initial in its own class, the pointed witnessed relations of DER-102
  (`exclusion_not_loss`). Compare `D2_initial_pointed` in `TorsorAndOperations.lean`.
* Inside the licensed classes, which are different classes from DER-102's: pointed at
  the two ends, no irreflexive object is initial among irreflexive ones
  (`no_initial_two_pointed`), though the triad is weakly initial
  (`triad2_weakly_initial`). Pointed at the licensor too, the triad is initial
  (`triad_initial`), and every irreflexive initial object has a carrier in bijection
  with three places (`initial_carrier_tri`). These say nothing about `d2` in DER-102.
* The triad's directed site is one one-way edge `a → b` (`triad_unc_iff`), equal to `D2`
  on the ends (`triad_site_iso_d2`). As a DER-102 pointed relation it is not initial,
  because the licensor is unrelated there (`triad_site_not_initial`).
* SelD and cotransitivity (the three-place law priced as WLEM in DER-90) are independent
  (`cotrans_without_licence`, `licence_without_cotrans`).

What these carry: SelD is an admission. Given an asserted licence, SelD, C1 and `L∥`, it
costs one more place than the two-point floor, and one more pointing if a unique map out
is wanted. No minimum across a common class is claimed.
-/

namespace WitnessedDifference.ExternalWitness

open WitnessedDifference.PointedInitiality (PtdRel Initial d2 D2 S2 d2_initial)

/-! ## The admitted structure -/

/-- A licensed relation on `X` in the sense of Omnisyndetics Vol I: distinction `D`,
indexed licence `L c x y`, with C2, LC∘CD, SelD and `L∥`. Irreflexivity C1 is kept apart
so that its price can be stated. -/
structure Lic (X : Type) where
  D : X → X → Prop
  L : X → X → X → Prop
  symm : ∀ x y, D x y → D y x
  ld : ∀ c x y, L c x y → D x y
  selD : ∀ c x y, L c x y → D c x ∧ D c y
  par : ∀ c x y, L c x y → ¬ L c y x

/-- C1: distinction is irreflexive. -/
def Irrefl {X : Type} (s : Lic X) : Prop := ∀ x, ¬ s.D x x

/-- Directed site (`Unc`, with `NoRev` as in Vol I section 1.9): some licence on
`x → y` and none on `y → x`. -/
def Unc {X : Type} (s : Lic X) (x y : X) : Prop :=
  (∃ c, s.L c x y) ∧ ¬ ∃ c, s.L c y x

/-- The directed site with `NoRev` as in the Glossary ledger: any two licences in
opposite orientations share their licensor. -/
def UncGlossary {X : Type} (s : Lic X) (x y : X) : Prop :=
  (∃ c, s.L c x y) ∧ ∀ c1 c2, s.L c1 x y → s.L c2 y x → c1 = c2

/-- Opposition: licences in both orientations. -/
def Opp {X : Type} (s : Lic X) (x y : X) : Prop :=
  (∃ c, s.L c x y) ∧ ∃ c, s.L c y x

/-- No licence in either orientation. -/
def NoLic {X : Type} (s : Lic X) (x y : X) : Prop :=
  (¬ ∃ c, s.L c x y) ∧ ¬ ∃ c, s.L c y x

/-- `Nons` as in Vol I section 1.9. -/
def NonsVol {X : Type} (s : Lic X) (x y : X) : Prop := Opp s x y

/-- `Nons` as in the Glossary ledger. -/
def NonsGlossary {X : Type} (s : Lic X) (x y : X) : Prop := Opp s x y ∨ NoLic s x y

/-- Under `L∥` the two versions of `NoRev` give the same directed site. -/
theorem unc_glossary_iff {X : Type} (s : Lic X) (x y : X) :
    UncGlossary s x y ↔ Unc s x y := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, hg⟩ := h
    refine ⟨⟨c, hc⟩, ?_⟩
    intro hr
    obtain ⟨d, hd⟩ := hr
    have e : c = d := hg c d hc hd
    subst e
    exact s.par c x y hc hd
  · intro h
    obtain ⟨hl, hn⟩ := h
    exact ⟨hl, fun c1 c2 _ h2 => absurd ⟨c2, h2⟩ hn⟩

/-! ## What SelD forces, and what it needs -/

/-- `L∥` alone separates the two ends of a licence; no irreflexivity is used. -/
theorem licence_ends_ne {X : Type} (s : Lic X) {c x y : X} (h : s.L c x y) : x ≠ y := by
  intro e
  subst e
  exact s.par c x x h h

/-- Given an asserted licence: SelD with C1 separates the licensor from each end, and
`L∥` separates the ends (`three_distinct_of` lists the assumptions over bare relations). -/
theorem licence_three_distinct {X : Type} (s : Lic X) (hi : Irrefl s) {c x y : X}
    (h : s.L c x y) : x ≠ y ∧ c ≠ x ∧ c ≠ y := by
  obtain ⟨hcx, hcy⟩ := s.selD c x y h
  refine ⟨licence_ends_ne s h, ?_, ?_⟩
  · intro e
    subst e
    exact hi c hcx
  · intro e
    subst e
    exact hi c hcy

/-- Three pairwise distinct elements do not inject into `Bool`. -/
theorem no_three_in_bool {X : Type} (f : X → Bool) (hf : ∀ u v, f u = f v → u = v)
    {x y z : X} (h1 : x ≠ y) (h2 : z ≠ x) (h3 : z ≠ y) : False := by
  cases hx : f x <;> cases hy : f y <;> cases hz : f z
  all_goals first
    | exact h1 (hf _ _ (hx.trans hy.symm))
    | exact h2 (hf _ _ (hz.trans hx.symm))
    | exact h3 (hf _ _ (hz.trans hy.symm))

/-- The source's "duads cannot orient": on any carrier that injects into `Bool`, an
irreflexive licensed relation asserts no licence. The symmetric distinction itself is
still admitted there (`selD_without_licence`). -/
theorem no_licence_of_inj_bool {X : Type} (f : X → Bool) (hf : ∀ u v, f u = f v → u = v)
    (s : Lic X) (hi : Irrefl s) : ∀ c x y, ¬ s.L c x y := by
  intro c x y h
  obtain ⟨h1, h2, h3⟩ := licence_three_distinct s hi h
  exact no_three_in_bool f hf h1 h2 h3

theorem no_licence_on_bool (s : Lic Bool) (hi : Irrefl s) : ∀ c x y, ¬ s.L c x y :=
  no_licence_of_inj_bool id (fun _ _ e => e) s hi

/-- Hence no directed site on two points. -/
theorem unc_empty_on_bool (s : Lic Bool) (hi : Irrefl s) : ∀ x y, ¬ Unc s x y :=
  fun x y h => by
    obtain ⟨⟨c, hc⟩, _⟩ := h
    exact no_licence_on_bool s hi c x y hc

/-- Without C1, SelD does not give a third: on `Bool` with the full relation, `false`
licenses `false → true`, with the licensor equal to an end. -/
def boolFull : Lic Bool where
  D := fun _ _ => True
  L := fun k x y => k = false ∧ x = false ∧ y = true
  symm := fun _ _ _ => trivial
  ld := fun _ _ _ _ => trivial
  selD := fun _ _ _ _ => ⟨trivial, trivial⟩
  par := by
    intro c x y h h'
    obtain ⟨_, hx, hy⟩ := h
    obtain ⟨_, hy', _⟩ := h'
    subst hx
    subst hy
    cases hy'

theorem selD_needs_irrefl :
    boolFull.L false false true ∧ ¬ Irrefl boolFull :=
  ⟨⟨rfl, rfl, rfl⟩, fun h => h false trivial⟩

/-- The directed comparison. The edge `D2` of `d2` is irreflexive and one way on two
places, while no irreflexive licensed relation on `Bool` has a directed site. `D2` is
not a licensed relation: it is not symmetric, and it asserts no licensor. -/
theorem orientation_without_third :
    ((∀ x, ¬ D2 x x) ∧ D2 false true ∧ ¬ D2 true false) ∧
    (∀ s : Lic Bool, Irrefl s → ∀ x y, ¬ Unc s x y) := by
  refine ⟨⟨?_, ⟨rfl, rfl⟩, ?_⟩, unc_empty_on_bool⟩
  · intro x h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    cases h2
  · intro h
    cases h.1

/-! ## Licence existence, the assumption list, and symmetry -/

/-- The licensed relation with no licence over a symmetric distinction. Every law about
licences, SelD included, holds for want of a licence. -/
def emptyLic {X : Type} (D : X → X → Prop) (hs : ∀ x y, D x y → D y x) : Lic X where
  D := D
  L := fun _ _ _ => False
  symm := hs
  ld := fun _ _ _ h => h.elim
  selD := fun _ _ _ h => h.elim
  par := fun _ _ _ h => h.elim

/-- The symmetric two-point relation `S2` of DER-102 with no licence. -/
def s2Lic : Lic Bool :=
  emptyLic S2 (fun x y h => by
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨hy, hx⟩
    · exact Or.inl ⟨hy, hx⟩)

/-- Licence existence is separate from SelD, and symmetry is separate from the
external-witness requirement: `S2` on two points is an irreflexive licensed relation. It
satisfies SelD with no third place, because it asserts no licence. -/
theorem selD_without_licence :
    Irrefl s2Lic ∧ (∀ x y, s2Lic.D x y ↔ S2 x y) ∧ (∀ c x y, ¬ s2Lic.L c x y) ∧
    s2Lic.D false true ∧ s2Lic.D true false := by
  refine ⟨?_, fun _ _ => Iff.rfl, fun _ _ _ h => h, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  intro x h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [hx] at hy
    cases hy
  · rw [hx] at hy
    cases hy

/-- The two versions of `Nons` differ on a pair with no licence. -/
theorem nons_definitions_differ :
    NonsGlossary s2Lic false true ∧ ¬ NonsVol s2Lic false true := by
  refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨_, hc⟩ := h
    exact hc
  · intro h
    obtain ⟨_, hc⟩ := h
    exact hc
  · intro h
    obtain ⟨⟨_, hc⟩, _⟩ := h
    exact hc

/-- The three-place result over bare relations, with every assumption named: an asserted
licence `h`, SelD, irreflexivity, and `L∥`. Symmetry and licence-implies-distinction are
not used. -/
theorem three_distinct_of {X : Type} (D : X → X → Prop) (L : X → X → X → Prop)
    (hsel : ∀ c x y, L c x y → D c x ∧ D c y) (hirr : ∀ x, ¬ D x x)
    (hpar : ∀ c x y, L c x y → ¬ L c y x) {c x y : X} (h : L c x y) :
    x ≠ y ∧ c ≠ x ∧ c ≠ y := by
  obtain ⟨hcx, hcy⟩ := hsel c x y h
  refine ⟨?_, ?_, ?_⟩
  · intro e
    subst e
    exact hpar c x x h h
  · intro e
    subst e
    exact hirr c hcx
  · intro e
    subst e
    exact hirr c hcy

/-- Licence-implies-distinction with irreflexivity can stand in for `L∥` at the ends. -/
theorem ends_ne_of_ld {X : Type} (D : X → X → Prop) (L : X → X → X → Prop)
    (hld : ∀ c x y, L c x y → D x y) (hirr : ∀ x, ¬ D x x) {c x y : X} (h : L c x y) :
    x ≠ y := by
  intro e
  subst e
  exact hirr x (hld c x x h)

/-- SelD is needed. On `Bool` with `≠`, let `false` license `false → true`: symmetry,
irreflexivity, licence-implies-distinction and `L∥` hold and a licence is asserted, on two
places with the licensor equal to an end. SelD fails. -/
theorem needs_selD :
    let D : Bool → Bool → Prop := fun x y => x ≠ y
    let L : Bool → Bool → Bool → Prop := fun k x y => k = false ∧ x = false ∧ y = true
    (∀ x y, D x y → D y x) ∧ (∀ x, ¬ D x x) ∧ (∀ c x y, L c x y → D x y) ∧
    (∀ c x y, L c x y → ¬ L c y x) ∧ L false false true ∧
    ¬ (∀ c x y, L c x y → D c x ∧ D c y) := by
  refine ⟨fun _ _ h e => h e.symm, fun _ h => h rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro _ x y h
    obtain ⟨_, hx, hy⟩ := h
    subst hx
    subst hy
    exact (fun e => nomatch e)
  · intro _ x y h h'
    obtain ⟨_, hx, _⟩ := h
    obtain ⟨_, _, hx'⟩ := h'
    subst hx
    cases hx'
  · intro h
    exact (h false false true ⟨rfl, rfl, rfl⟩).1 rfl

/-- `L∥` or licence-implies-distinction is needed for the two ends. On `Bool` with `≠`, let
`true` license `false → false`: symmetry, irreflexivity and SelD hold and a licence is
asserted, with both ends the same place. Both `L∥` and licence-implies-distinction
fail. -/
theorem needs_par_or_ld :
    let D : Bool → Bool → Prop := fun x y => x ≠ y
    let L : Bool → Bool → Bool → Prop := fun k x y => k = true ∧ x = false ∧ y = false
    (∀ x y, D x y → D y x) ∧ (∀ x, ¬ D x x) ∧ (∀ c x y, L c x y → D c x ∧ D c y) ∧
    L true false false ∧ ¬ (∀ c x y, L c x y → ¬ L c y x) ∧
    ¬ (∀ c x y, L c x y → D x y) := by
  refine ⟨fun _ _ h e => h e.symm, fun _ h => h rfl, ?_, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro k x y h
    obtain ⟨hk, hx, hy⟩ := h
    subst hk
    subst hx
    subst hy
    exact ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
  · intro h
    exact h true false false ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
  · intro h
    exact h true false false ⟨rfl, rfl, rfl⟩ rfl

/-! ## Exclusion is not loss of initiality -/

/-- Exclusion: an irreflexive licensed relation with an asserted licence has no injection
of its carrier into `Bool`. -/
theorem two_points_excluded {X : Type} (s : Lic X) (hi : Irrefl s) {c x y : X}
    (h : s.L c x y) (f : X → Bool) : ¬ ∀ u v, f u = f v → u = v :=
  fun hf => no_licence_of_inj_bool f hf s hi c x y h

/-- Exclusion from the licensed class does not touch DER-102: `d2` is initial in the
class of pointed witnessed relations, and in the same breath no irreflexive licensed
relation on `Bool` asserts a licence. The two facts are about different classes. -/
theorem exclusion_not_loss :
    Initial d2 ∧ (∀ s : Lic Bool, Irrefl s → ∀ c x y, ¬ s.L c x y) :=
  ⟨d2_initial, no_licence_on_bool⟩

/-! ## The triad -/

/-- Three places. -/
inductive Tri where
  | a | b | c
  deriving DecidableEq

/-- The triad: distinction is the off-diagonal (the least symmetric relation holding the
three edges that `LC∘CD` and SelD force from one licence), and `c` licenses `a → b`
and nothing else. -/
def triad : Lic Tri where
  D := fun x y => x ≠ y
  L := fun k x y => k = .c ∧ x = .a ∧ y = .b
  symm := fun _ _ h e => h e.symm
  ld := by
    intro _ x y h
    obtain ⟨_, hx, hy⟩ := h
    subst hx
    subst hy
    intro e
    cases e
  selD := by
    intro k x y h
    obtain ⟨hk, hx, hy⟩ := h
    subst hk
    subst hx
    subst hy
    exact ⟨(fun e => nomatch e), (fun e => nomatch e)⟩
  par := by
    intro _ x y h h'
    obtain ⟨_, hx, _⟩ := h
    obtain ⟨_, _, hx'⟩ := h'
    subst hx
    cases hx'

theorem triad_irrefl : Irrefl triad := fun _ h => h rfl

/-- Every distinction edge of the triad is forced by one licence `L c a b`: any licensed
relation on `Tri` with that licence contains the triad's distinction. -/
theorem triad_D_forced (s : Lic Tri) (w : s.L .c .a .b) : ∀ x y, triad.D x y → s.D x y := by
  have hab := s.ld _ _ _ w
  obtain ⟨hca, hcb⟩ := s.selD _ _ _ w
  intro x y hxy
  cases x <;> cases y
  all_goals first
    | exact absurd rfl hxy
    | exact hab
    | exact s.symm _ _ hab
    | exact hca
    | exact s.symm _ _ hca
    | exact hcb
    | exact s.symm _ _ hcb

/-- The triad's directed site is the single one-way edge `a → b`. -/
theorem triad_unc_iff (x y : Tri) : Unc triad x y ↔ x = .a ∧ y = .b := by
  constructor
  · intro h
    obtain ⟨⟨k, _, hx, hy⟩, _⟩ := h
    exact ⟨hx, hy⟩
  · intro h
    obtain ⟨hx, hy⟩ := h
    subst hx
    subst hy
    refine ⟨⟨.c, rfl, rfl, rfl⟩, ?_⟩
    intro hk
    obtain ⟨_, _, hb, _⟩ := hk
    cases hb

/-- On its two ends the triad's directed site is `d2`: `false ↦ a`, `true ↦ b` carries
`D2` edges exactly onto directed sites. -/
def ends : Bool → Tri
  | false => .a
  | true => .b

theorem triad_site_iso_d2 (x y : Bool) : D2 x y ↔ Unc triad (ends x) (ends y) := by
  rw [triad_unc_iff]
  cases x <;> cases y <;> simp [D2, ends]

/-- The triad's directed site as a DER-102 pointed relation. -/
def triadSite : PtdRel :=
  ⟨Tri, Unc triad, .a, .b, (triad_unc_iff .a .b).mpr ⟨rfl, rfl⟩⟩

/-- As a DER-102 pointed relation the triad's directed site is not initial. The
licensor `c` is unrelated there and can be sent to either point of `d2`. This is DER-102's
"a third point breaks uniqueness" (`larger_not_initial`). -/
theorem triad_site_not_initial : ¬ Initial triadSite := by
  intro hI
  let fA : Tri → Bool := fun t => match t with | .a => false | .b => true | .c => false
  let fB : Tri → Bool := fun t => match t with | .a => false | .b => true | .c => true
  have pres : ∀ f : Tri → Bool, f .a = false → f .b = true →
      ∀ x y, Unc triad x y → D2 (f x) (f y) := by
    intro f ha hb x y h
    obtain ⟨hx, hy⟩ := (triad_unc_iff x y).mp h
    subst hx
    subst hy
    exact ⟨ha, hb⟩
  let hA : WitnessedDifference.PointedInitiality.Hom triadSite d2 :=
    ⟨fA, rfl, rfl, pres fA rfl rfl⟩
  let hB : WitnessedDifference.PointedInitiality.Hom triadSite d2 :=
    ⟨fB, rfl, rfl, pres fB rfl rfl⟩
  have e : hA = hB := WitnessedDifference.PointedInitiality.initial_unique hI hA hB
  have : fA .c = fB .c := congrArg (fun h => h.f .c) e
  cases this

/-! ## The licensed category with two points: no initial object -/

/-- A licensed relation pointed at two ends, with some licence between them. -/
structure P2 where
  X : Type
  s : Lic X
  a : X
  b : X
  w : ∃ c, s.L c a b

/-- Morphisms preserve both points, distinction and licences. -/
structure Hom2 (P Q : P2) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hD : ∀ x y, P.s.D x y → Q.s.D (f x) (f y)
  hL : ∀ k x y, P.s.L k x y → Q.s.L (f k) (f x) (f y)

theorem hom2_ext {P Q : P2} {h k : Hom2 P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

/-- Initial among irreflexive two-pointed licensed relations. -/
def Initial2 (P : P2) : Prop :=
  ∀ Q : P2, Irrefl Q.s → ∃ h : Hom2 P Q, ∀ h' : Hom2 P Q, h' = h

/-- The doubling of `P`: carrier `P.X × Prop`, distinction and licences read on the
first factor. It is irreflexive when `P` is. -/
def double (P : P2) : P2 where
  X := P.X × Prop
  s :=
    { D := fun u v => P.s.D u.1 v.1
      L := fun k u v => P.s.L k.1 u.1 v.1
      symm := fun u v h => P.s.symm u.1 v.1 h
      ld := fun k u v h => P.s.ld k.1 u.1 v.1 h
      selD := fun k u v h => P.s.selD k.1 u.1 v.1 h
      par := fun k u v h h' => P.s.par k.1 u.1 v.1 h h' }
  a := (P.a, False)
  b := (P.b, False)
  w := by
    obtain ⟨c, hc⟩ := P.w
    exact ⟨(c, False), hc⟩

theorem double_irrefl (P : P2) (hi : Irrefl P.s) : Irrefl (double P).s :=
  fun u h => hi u.1 h

/-- Inside the licensed class pointed at two ends (a different class from DER-102's; this
says nothing about `d2` there), no irreflexive object is initial among irreflexive ones: the map `x ↦ (x, False)` and the map that marks every
point other than the ends differ at the licensor, which SelD with C1 keeps off both ends.
No choice: the mark is a proposition, and `propext` identifies it with `False` at the
ends. -/
theorem no_initial_two_pointed (P : P2) (hi : Irrefl P.s) : ¬ Initial2 P := by
  intro hI
  have hab : P.a ≠ P.b := by
    obtain ⟨c, hc⟩ := P.w
    exact licence_ends_ne P.s hc
  have markA : (P.a ≠ P.a ∧ P.a ≠ P.b) = False :=
    propext ⟨fun h => h.1 rfl, False.elim⟩
  have markB : (P.b ≠ P.a ∧ P.b ≠ P.b) = False :=
    propext ⟨fun h => h.2 rfl, False.elim⟩
  let hF : Hom2 P (double P) :=
    ⟨fun x => (x, False), rfl, rfl, fun _ _ h => h, fun _ _ _ h => h⟩
  let hG : Hom2 P (double P) :=
    ⟨fun x => (x, x ≠ P.a ∧ x ≠ P.b), by simp only [markA]; rfl, by simp only [markB]; rfl,
      fun _ _ h => h, fun _ _ _ h => h⟩
  obtain ⟨u, hu⟩ := hI (double P) (double_irrefl P hi)
  have e : hF = hG := (hu hF).trans (hu hG).symm
  obtain ⟨c, hc⟩ := P.w
  obtain ⟨_, hca, hcb⟩ := licence_three_distinct P.s hi hc
  have e2 : (False : Prop) = (c ≠ P.a ∧ c ≠ P.b) := congrArg (fun h => (h.f c).2) e
  exact (e2 ▸ ⟨hca, hcb⟩ : False)

/-- The triad pointed at its two ends is still weakly initial among irreflexive objects:
a map exists into every one. -/
def triad2 : P2 := ⟨Tri, triad, .a, .b, ⟨.c, rfl, rfl, rfl⟩⟩

theorem triad2_weakly_initial (Q : P2) (hi : Irrefl Q.s) : Nonempty (Hom2 triad2 Q) := by
  obtain ⟨k, hk⟩ := Q.w
  obtain ⟨hab, hka, hkb⟩ := licence_three_distinct Q.s hi hk
  have hDab := Q.s.ld _ _ _ hk
  obtain ⟨hDka, hDkb⟩ := Q.s.selD _ _ _ hk
  let f : Tri → Q.X := fun t => match t with | .a => Q.a | .b => Q.b | .c => k
  refine ⟨⟨f, rfl, rfl, ?_, ?_⟩⟩
  · intro x y hxy
    cases x <;> cases y
    all_goals first
      | exact absurd rfl hxy
      | exact hDab
      | exact Q.s.symm _ _ hDab
      | exact hDka
      | exact Q.s.symm _ _ hDka
      | exact hDkb
      | exact Q.s.symm _ _ hDkb
  · intro t x y h
    obtain ⟨ht, hx, hy⟩ := h
    subst ht
    subst hx
    subst hy
    exact hk

/-! ## The licensed category with three points: the triad is initial -/

/-- A licensed relation pointed at two ends and a licensor of the first to the second. -/
structure P3 where
  X : Type
  s : Lic X
  a : X
  b : X
  c : X
  w : s.L c a b

structure Hom3 (P Q : P3) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hc : f P.c = Q.c
  hD : ∀ x y, P.s.D x y → Q.s.D (f x) (f y)
  hL : ∀ k x y, P.s.L k x y → Q.s.L (f k) (f x) (f y)

theorem hom3_ext {P Q : P3} {h k : Hom3 P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

def id3 (P : P3) : Hom3 P P :=
  ⟨fun x => x, rfl, rfl, rfl, fun _ _ h => h, fun _ _ _ h => h⟩

def comp3 {P Q R : P3} (g : Hom3 Q R) (h : Hom3 P Q) : Hom3 P R :=
  ⟨fun x => g.f (h.f x), (congrArg g.f h.ha).trans g.ha, (congrArg g.f h.hb).trans g.hb,
    (congrArg g.f h.hc).trans g.hc, fun x y hxy => g.hD _ _ (h.hD x y hxy),
    fun k x y hk => g.hL _ _ _ (h.hL k x y hk)⟩

/-- Initial among irreflexive three-pointed licensed relations. -/
def Initial3 (P : P3) : Prop :=
  ∀ Q : P3, Irrefl Q.s → ∃ h : Hom3 P Q, ∀ h' : Hom3 P Q, h' = h

def triad3 : P3 := ⟨Tri, triad, .a, .b, .c, ⟨rfl, rfl, rfl⟩⟩

/-- With the licensor pointed, the triad has exactly one map into every irreflexive
object. Irreflexivity is not used for existence or uniqueness here; it is the class. -/
theorem triad_initial : Initial3 triad3 := by
  intro Q _
  have hDab := Q.s.ld _ _ _ Q.w
  obtain ⟨hDca, hDcb⟩ := Q.s.selD _ _ _ Q.w
  let f : Tri → Q.X := fun t => match t with | .a => Q.a | .b => Q.b | .c => Q.c
  refine ⟨⟨f, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    cases x <;> cases y
    all_goals first
      | exact absurd rfl hxy
      | exact hDab
      | exact Q.s.symm _ _ hDab
      | exact hDca
      | exact Q.s.symm _ _ hDca
      | exact hDcb
      | exact Q.s.symm _ _ hDcb
  · intro t x y h
    obtain ⟨ht, hx, hy⟩ := h
    subst ht
    subst hx
    subst hy
    exact Q.w
  · intro h'
    apply hom3_ext
    funext t
    cases t with
    | a => exact h'.ha
    | b => exact h'.hb
    | c => exact h'.hc

theorem initial3_unique_endo {P : P3} (hP : Initial3 P) (hi : Irrefl P.s) (h : Hom3 P P) :
    h = id3 P := by
  obtain ⟨u, hu⟩ := hP P hi
  exact (hu h).trans (hu (id3 P)).symm

/-- The three-point floor is exactly three points: every irreflexive initial object has a
carrier in bijection with `Tri`, by the unique maps to and from the triad. -/
theorem initial_carrier_tri {P : P3} (hP : Initial3 P) (hi : Irrefl P.s) :
    ∃ (to : P.X → Tri) (of : Tri → P.X),
      (∀ x, of (to x) = x) ∧ (∀ t, to (of t) = t) ∧
      to P.a = .a ∧ to P.b = .b ∧ to P.c = .c := by
  obtain ⟨g, _⟩ := hP triad3 triad_irrefl
  obtain ⟨h, _⟩ := triad_initial P hi
  have e1 : comp3 h g = id3 P := initial3_unique_endo hP hi _
  have e2 : comp3 g h = id3 triad3 := initial3_unique_endo triad_initial triad_irrefl _
  refine ⟨g.f, h.f, ?_, ?_, g.ha, g.hb, g.hc⟩
  · intro x
    exact congrFun (congrArg Hom3.f e1) x
  · intro t
    exact congrFun (congrArg Hom3.f e2) t

/-! ## SelD and cotransitivity are independent (link to DER-90) -/

/-- Cotransitivity of a distinction: the three-point law priced as WLEM in DER-90. -/
def Cotrans {X : Type} (D : X → X → Prop) : Prop :=
  ∀ x y z, D x y → D x z ∨ D z y

/-- `≠` on `Bool` is cotransitive and irreflexive, and every irreflexive licensed relation
on `Bool` is licence-free: cotransitivity does not give SelD's witness. -/
theorem cotrans_without_licence :
    Cotrans (fun x y : Bool => x ≠ y) ∧
    (∀ s : Lic Bool, Irrefl s → ∀ c x y, ¬ s.L c x y) := by
  refine ⟨?_, no_licence_on_bool⟩
  intro x y z h
  cases x <;> cases y <;> cases z <;> simp_all

/-- Four places: the triad plus one isolated place. -/
inductive Quad where
  | a | b | c | d
  deriving DecidableEq

/-- The triad on `a, b, c` with `d` distinguished from nothing. -/
def quadLic : Lic Quad where
  D := fun x y => x ≠ y ∧ x ≠ .d ∧ y ≠ .d
  L := fun k x y => k = .c ∧ x = .a ∧ y = .b
  symm := fun _ _ h => ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩
  ld := by
    intro _ x y h
    obtain ⟨_, hx, hy⟩ := h
    subst hx
    subst hy
    exact ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩
  selD := by
    intro k x y h
    obtain ⟨hk, hx, hy⟩ := h
    subst hk
    subst hx
    subst hy
    exact ⟨⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩,
      ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩⟩
  par := by
    intro _ x y h h'
    obtain ⟨_, hx, _⟩ := h
    obtain ⟨_, _, hx'⟩ := h'
    subst hx
    cases hx'

/-- An irreflexive licensed relation with a licence whose distinction is not
cotransitive: SelD does not give cotransitivity. -/
theorem licence_without_cotrans :
    Irrefl quadLic ∧ quadLic.L .c .a .b ∧ ¬ Cotrans quadLic.D := by
  refine ⟨fun _ h => h.1 rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  have hab : quadLic.D .a .b := ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩
  rcases h .a .b .d hab with h1 | h1
  · exact h1.2.2 rfl
  · exact h1.2.1 rfl

end WitnessedDifference.ExternalWitness
