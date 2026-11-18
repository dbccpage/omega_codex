import WitnessedDifference.WitnessedIdentityGroupoid

/-!
# CoherentPresentation2Groupoid: coherent 2-groupoids, Eckmann-Hilton on 2-loops, and strictness on ungraded presentations (DER-14400)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (Rung 6, Stage 4 Problem 1). `DER-14300` (`WitnessedIdentityGroupoid`) equipped bundled
presentations `Pres` with witnessed 1-paths `WPath A B := PresIso A.obs B.obs` and pointwise
2-paths `WPath2 K L`, showing vertical and horizontal operations, interchange, and 0-truncation
`wpath2_subsingleton`. Because every 1-path carrier `WPath A B` is 0-truncated, 2-cell coherence
identities on `Pres` hold automatically once their endpoints match.

To test higher-categorical laws without relying on 2-cell proof irrelevance, this module:
1. **Packages a general `Coherent2Groupoid` (bigroupoid presentation):** `Obj`, `Hom1`, `Hom2`,
   `id1`, `comp1`, `inv1`, `id2`, `vcomp`, `vinv`, `hcomp`, coherence 2-cells `assoc`, `lunitor`,
   `runitor`, `rightInv1`, `leftInv1`, vertical groupoid laws, horizontal functoriality and
   `interchange`, naturality of `lunitor`, `runitor`, and `assoc`, Mac Lane's `pentagon` and
   `triangle`, and agreement `lunitor_id1_eq_runitor_id1` on identity 1-cells.
2. **Establishes whiskering laws and general Eckmann-Hilton on 2-loops:** Derives whiskering
   functoriality, `hcomp` decomposition into left and right whiskers, `whisker_exchange`, equality
   of left and right whiskering on 2-loops at `id1 a` (`whiskerL_id1_eq_whiskerR_id1`), agreement
   between unitor-conjugated horizontal loop composition `hloop` and vertical composition `vcomp`
   (`eckmann_hilton_hcomp_eq_vcomp`), horizontal 2-loop commutativity (`eckmann_hilton_hcomp_comm`),
   and vertical 2-loop commutativity (`eckmann_hilton_vcomp_comm`) with zero host dependencies.
3. **Instantiates two contrasting models plus a non-abelian negative control:**
   - `int2Groupoid`: a non-0-truncated model (`Obj = Unit`, `Hom1 _ _ = Unit`, `Hom2 _ _ = Int`,
     `vcomp = +`, `hcomp = +`) with distinct parallel 2-loops `(1 : Int) ≠ 0`, confirming
     Eckmann-Hilton is non-vacuous when 2-cells are not subsingletons;
   - `pres2Groupoid`: bundled presentations `(Pres, WPath, WPath2)`, where strict `refl2`-level
     associators and unitors satisfy Mac Lane's pentagon and triangle across all presentations;
   - `nonAbelianInterchange_refuted`: the 6-element non-abelian permutation action on `Fin 3`
     admits no common-unit operation satisfying horizontal-vertical interchange with composition.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.CoherentPresentation2Groupoid

open WitnessedDifference.PresentationIdentity (Pres)
open WitnessedDifference.WitnessedIdentityGroupoid
  (WPath idPath invPath compPath WPath2 refl2 symm2 trans2 hcomp2
   wpath2_subsingleton compPath_assoc2 idPath_comp2 compPath_id2
   compPath_inv2 invPath_comp2 compPath_assoc idPath_comp compPath_id
   xorPres xorNegPath xorPres_paths_distinct)

universe u v w

/-! ## 1. General coherent 2-groupoid structure -/

set_option linter.checkUnivs false in
/-- A coherent 2-groupoid (bigroupoid presentation) with explicit associator, left/right unitors,
and 1-cell inverse witnesses obeying vertical groupoid laws, horizontal interchange, naturality,
Mac Lane's pentagon, Mac Lane's triangle, and unitor agreement at `id1 a`. -/
structure Coherent2Groupoid : Type (max (u + 1) (v + 1) (w + 1)) where
  Obj : Type u
  Hom1 : Obj → Obj → Type v
  Hom2 : {a b : Obj} → Hom1 a b → Hom1 a b → Type w
  id1 : (a : Obj) → Hom1 a a
  comp1 : {a b c : Obj} → Hom1 a b → Hom1 b c → Hom1 a c
  inv1 : {a b : Obj} → Hom1 a b → Hom1 b a
  id2 : {a b : Obj} → (f : Hom1 a b) → Hom2 f f
  vcomp : {a b : Obj} → {f g h : Hom1 a b} → Hom2 f g → Hom2 g h → Hom2 f h
  vinv : {a b : Obj} → {f g : Hom1 a b} → Hom2 f g → Hom2 g f
  hcomp : {a b c : Obj} → {f1 f2 : Hom1 a b} → {g1 g2 : Hom1 b c} →
    Hom2 f1 f2 → Hom2 g1 g2 → Hom2 (comp1 f1 g1) (comp1 f2 g2)
  assoc : {a b c d : Obj} → (f : Hom1 a b) → (g : Hom1 b c) → (h : Hom1 c d) →
    Hom2 (comp1 (comp1 f g) h) (comp1 f (comp1 g h))
  lunitor : {a b : Obj} → (f : Hom1 a b) → Hom2 (comp1 (id1 a) f) f
  runitor : {a b : Obj} → (f : Hom1 a b) → Hom2 (comp1 f (id1 b)) f
  rightInv1 : {a b : Obj} → (f : Hom1 a b) → Hom2 (comp1 f (inv1 f)) (id1 a)
  leftInv1 : {a b : Obj} → (f : Hom1 a b) → Hom2 (comp1 (inv1 f) f) (id1 b)
  vcomp_id2_left : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp (id2 f) α = α
  vcomp_id2_right : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp α (id2 g) = α
  vcomp_assoc : {a b : Obj} → {f g h k : Hom1 a b} →
    (α : Hom2 f g) → (β : Hom2 g h) → (γ : Hom2 h k) →
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  vcomp_vinv_right : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp α (vinv α) = id2 f
  vcomp_vinv_left : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp (vinv α) α = id2 g
  hcomp_id2 : {a b c : Obj} → (f : Hom1 a b) → (g : Hom1 b c) →
    hcomp (id2 f) (id2 g) = id2 (comp1 f g)
  interchange : {a b c : Obj} →
    {f1 f2 f3 : Hom1 a b} → {g1 g2 g3 : Hom1 b c} →
    (α1 : Hom2 f1 f2) → (α2 : Hom2 f2 f3) →
    (β1 : Hom2 g1 g2) → (β2 : Hom2 g2 g3) →
    vcomp (hcomp α1 β1) (hcomp α2 β2) = hcomp (vcomp α1 α2) (vcomp β1 β2)
  lunitor_natural : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp (hcomp (id2 (id1 a)) α) (lunitor g) = vcomp (lunitor f) α
  runitor_natural : {a b : Obj} → {f g : Hom1 a b} → (α : Hom2 f g) →
    vcomp (hcomp α (id2 (id1 b))) (runitor g) = vcomp (runitor f) α
  assoc_natural : {a b c d : Obj} →
    {f1 f2 : Hom1 a b} → {g1 g2 : Hom1 b c} → {h1 h2 : Hom1 c d} →
    (α : Hom2 f1 f2) → (β : Hom2 g1 g2) → (γ : Hom2 h1 h2) →
    vcomp (hcomp (hcomp α β) γ) (assoc f2 g2 h2) =
      vcomp (assoc f1 g1 h1) (hcomp α (hcomp β γ))
  pentagon : {a b c d e : Obj} →
    (f : Hom1 a b) → (g : Hom1 b c) → (h : Hom1 c d) → (k : Hom1 d e) →
    vcomp (assoc (comp1 f g) h k) (assoc f g (comp1 h k)) =
      vcomp (vcomp (hcomp (assoc f g h) (id2 k)) (assoc f (comp1 g h) k))
        (hcomp (id2 f) (assoc g h k))
  triangle : {a b c : Obj} → (f : Hom1 a b) → (g : Hom1 b c) →
    vcomp (assoc f (id1 b) g) (hcomp (id2 f) (lunitor g)) =
      hcomp (runitor f) (id2 g)
  lunitor_id1_eq_runitor_id1 : (a : Obj) →
    lunitor (id1 a) = runitor (id1 a)

namespace Coherent2Groupoid

variable (G : Coherent2Groupoid.{u, v, w})

/-! ## 2. Whiskering laws, exchange, and general Eckmann-Hilton on 2-loops -/

/-- Left whiskering of a 2-cell `β` by a 1-cell `f`. -/
def whiskerL {a b c : G.Obj} (f : G.Hom1 a b) {g1 g2 : G.Hom1 b c} (β : G.Hom2 g1 g2) :
    G.Hom2 (G.comp1 f g1) (G.comp1 f g2) :=
  G.hcomp (G.id2 f) β

/-- Right whiskering of a 2-cell `α` by a 1-cell `g`. -/
def whiskerR {a b c : G.Obj} {f1 f2 : G.Hom1 a b} (α : G.Hom2 f1 f2) (g : G.Hom1 b c) :
    G.Hom2 (G.comp1 f1 g) (G.comp1 f2 g) :=
  G.hcomp α (G.id2 g)

/-- Normalized horizontal product of 2-loops at `G.id1 a`, conjugated into `G.Hom2 (G.id1 a) (G.id1 a)`
by `G.lunitor (G.id1 a)`. -/
def hloop {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) : G.Hom2 (G.id1 a) (G.id1 a) :=
  G.vcomp (G.vinv (G.lunitor (G.id1 a)))
    (G.vcomp (G.hcomp α β) (G.lunitor (G.id1 a)))

theorem whiskerL_id2 {a b c : G.Obj} (f : G.Hom1 a b) (g : G.Hom1 b c) :
    G.whiskerL f (G.id2 g) = G.id2 (G.comp1 f g) :=
  G.hcomp_id2 f g

theorem whiskerR_id2 {a b c : G.Obj} (f : G.Hom1 a b) (g : G.Hom1 b c) :
    G.whiskerR (G.id2 f) g = G.id2 (G.comp1 f g) :=
  G.hcomp_id2 f g

theorem whiskerL_vcomp {a b c : G.Obj} (f : G.Hom1 a b) {g1 g2 g3 : G.Hom1 b c}
    (β1 : G.Hom2 g1 g2) (β2 : G.Hom2 g2 g3) :
    G.whiskerL f (G.vcomp β1 β2) = G.vcomp (G.whiskerL f β1) (G.whiskerL f β2) := by
  unfold whiskerL
  calc G.hcomp (G.id2 f) (G.vcomp β1 β2)
      = G.hcomp (G.vcomp (G.id2 f) (G.id2 f)) (G.vcomp β1 β2) := by
          rw [G.vcomp_id2_left]
    _ = G.vcomp (G.hcomp (G.id2 f) β1) (G.hcomp (G.id2 f) β2) :=
          (G.interchange (G.id2 f) (G.id2 f) β1 β2).symm

theorem whiskerR_vcomp {a b c : G.Obj} {f1 f2 f3 : G.Hom1 a b}
    (α1 : G.Hom2 f1 f2) (α2 : G.Hom2 f2 f3) (g : G.Hom1 b c) :
    G.whiskerR (G.vcomp α1 α2) g = G.vcomp (G.whiskerR α1 g) (G.whiskerR α2 g) := by
  unfold whiskerR
  calc G.hcomp (G.vcomp α1 α2) (G.id2 g)
      = G.hcomp (G.vcomp α1 α2) (G.vcomp (G.id2 g) (G.id2 g)) := by
          rw [G.vcomp_id2_left]
    _ = G.vcomp (G.hcomp α1 (G.id2 g)) (G.hcomp α2 (G.id2 g)) :=
          (G.interchange α1 α2 (G.id2 g) (G.id2 g)).symm

/-- Horizontal composition decomposes as right whiskering followed by left whiskering. -/
theorem hcomp_eq_whiskerR_whiskerL {a b c : G.Obj}
    {f1 f2 : G.Hom1 a b} {g1 g2 : G.Hom1 b c}
    (α : G.Hom2 f1 f2) (β : G.Hom2 g1 g2) :
    G.hcomp α β = G.vcomp (G.whiskerR α g1) (G.whiskerL f2 β) := by
  unfold whiskerR whiskerL
  calc G.hcomp α β
      = G.hcomp (G.vcomp α (G.id2 f2)) (G.vcomp (G.id2 g1) β) := by
          rw [G.vcomp_id2_right, G.vcomp_id2_left]
    _ = G.vcomp (G.hcomp α (G.id2 g1)) (G.hcomp (G.id2 f2) β) :=
          (G.interchange α (G.id2 f2) (G.id2 g1) β).symm

/-- Horizontal composition also decomposes as left whiskering followed by right whiskering. -/
theorem hcomp_eq_whiskerL_whiskerR {a b c : G.Obj}
    {f1 f2 : G.Hom1 a b} {g1 g2 : G.Hom1 b c}
    (α : G.Hom2 f1 f2) (β : G.Hom2 g1 g2) :
    G.hcomp α β = G.vcomp (G.whiskerL f1 β) (G.whiskerR α g2) := by
  unfold whiskerL whiskerR
  calc G.hcomp α β
      = G.hcomp (G.vcomp (G.id2 f1) α) (G.vcomp β (G.id2 g2)) := by
          rw [G.vcomp_id2_left, G.vcomp_id2_right]
    _ = G.vcomp (G.hcomp (G.id2 f1) β) (G.hcomp α (G.id2 g2)) :=
          (G.interchange (G.id2 f1) α β (G.id2 g2)).symm

/-- Whisker exchange: the two step orders around a 2-cell square coincide. -/
theorem whisker_exchange {a b c : G.Obj}
    {f1 f2 : G.Hom1 a b} {g1 g2 : G.Hom1 b c}
    (α : G.Hom2 f1 f2) (β : G.Hom2 g1 g2) :
    G.vcomp (G.whiskerR α g1) (G.whiskerL f2 β) =
      G.vcomp (G.whiskerL f1 β) (G.whiskerR α g2) :=
  (G.hcomp_eq_whiskerR_whiskerL α β).symm.trans (G.hcomp_eq_whiskerL_whiskerR α β)

/-- Left whiskering a 2-loop `α` at `id1 a` equals conjugation by `lunitor (id1 a)`. -/
theorem whiskerL_id1_conj {a : G.Obj} (α : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.whiskerL (G.id1 a) α =
      G.vcomp (G.lunitor (G.id1 a)) (G.vcomp α (G.vinv (G.lunitor (G.id1 a)))) := by
  let u := G.lunitor (G.id1 a)
  calc G.whiskerL (G.id1 a) α
      = G.vcomp (G.whiskerL (G.id1 a) α) (G.id2 (G.comp1 (G.id1 a) (G.id1 a))) :=
          (G.vcomp_id2_right _).symm
    _ = G.vcomp (G.whiskerL (G.id1 a) α) (G.vcomp u (G.vinv u)) := by
          rw [G.vcomp_vinv_right]
    _ = G.vcomp (G.vcomp (G.whiskerL (G.id1 a) α) u) (G.vinv u) :=
          (G.vcomp_assoc _ _ _).symm
    _ = G.vcomp (G.vcomp u α) (G.vinv u) := by
          unfold whiskerL
          rw [G.lunitor_natural α]
    _ = G.vcomp u (G.vcomp α (G.vinv u)) :=
          G.vcomp_assoc _ _ _

/-- Right whiskering a 2-loop `α` at `id1 a` equals the same conjugation by `lunitor (id1 a)`. -/
theorem whiskerR_id1_conj {a : G.Obj} (α : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.whiskerR α (G.id1 a) =
      G.vcomp (G.lunitor (G.id1 a)) (G.vcomp α (G.vinv (G.lunitor (G.id1 a)))) := by
  let u := G.lunitor (G.id1 a)
  have hrun : G.vcomp (G.whiskerR α (G.id1 a)) u = G.vcomp u α := by
    unfold u
    rw [G.lunitor_id1_eq_runitor_id1 a]
    exact G.runitor_natural α
  calc G.whiskerR α (G.id1 a)
      = G.vcomp (G.whiskerR α (G.id1 a)) (G.id2 (G.comp1 (G.id1 a) (G.id1 a))) :=
          (G.vcomp_id2_right _).symm
    _ = G.vcomp (G.whiskerR α (G.id1 a)) (G.vcomp u (G.vinv u)) := by
          rw [G.vcomp_vinv_right]
    _ = G.vcomp (G.vcomp (G.whiskerR α (G.id1 a)) u) (G.vinv u) :=
          (G.vcomp_assoc _ _ _).symm
    _ = G.vcomp (G.vcomp u α) (G.vinv u) := by
          rw [hrun]
    _ = G.vcomp u (G.vcomp α (G.vinv u)) :=
          G.vcomp_assoc _ _ _

/-- Left and right whiskering by `id1 a` agree on every 2-loop at `id1 a`. -/
theorem whiskerL_id1_eq_whiskerR_id1 {a : G.Obj} (α : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.whiskerL (G.id1 a) α = G.whiskerR α (G.id1 a) :=
  (G.whiskerL_id1_conj α).trans (G.whiskerR_id1_conj α).symm

/-- Horizontal composition of 2-loops at `id1 a` equals unitor-conjugated vertical composition. -/
theorem hcomp_id1_eq_conj_vcomp {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.hcomp α β =
      G.vcomp (G.lunitor (G.id1 a))
        (G.vcomp (G.vcomp α β) (G.vinv (G.lunitor (G.id1 a)))) := by
  let u := G.lunitor (G.id1 a)
  calc G.hcomp α β
      = G.vcomp (G.whiskerR α (G.id1 a)) (G.whiskerL (G.id1 a) β) :=
          G.hcomp_eq_whiskerR_whiskerL α β
    _ = G.vcomp (G.vcomp u (G.vcomp α (G.vinv u))) (G.vcomp u (G.vcomp β (G.vinv u))) := by
          rw [G.whiskerR_id1_conj α, G.whiskerL_id1_conj β]
    _ = G.vcomp u (G.vcomp (G.vcomp α (G.vinv u)) (G.vcomp u (G.vcomp β (G.vinv u)))) :=
          G.vcomp_assoc _ _ _
    _ = G.vcomp u (G.vcomp α (G.vcomp (G.vinv u) (G.vcomp u (G.vcomp β (G.vinv u))))) := by
          rw [G.vcomp_assoc α (G.vinv u) _]
    _ = G.vcomp u (G.vcomp α (G.vcomp (G.vcomp (G.vinv u) u) (G.vcomp β (G.vinv u)))) := by
          rw [← G.vcomp_assoc (G.vinv u) u _]
    _ = G.vcomp u (G.vcomp α (G.vcomp (G.id2 (G.id1 a)) (G.vcomp β (G.vinv u)))) := by
          rw [G.vcomp_vinv_left]
    _ = G.vcomp u (G.vcomp α (G.vcomp β (G.vinv u))) := by
          rw [G.vcomp_id2_left]
    _ = G.vcomp u (G.vcomp (G.vcomp α β) (G.vinv u)) := by
          rw [← G.vcomp_assoc α β (G.vinv u)]

/-- Eckmann-Hilton (horizontal = vertical): normalized horizontal composition `hloop` on 2-loops at
`id1 a` coincides with vertical composition `vcomp`. -/
theorem eckmann_hilton_hcomp_eq_vcomp {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.hloop α β = G.vcomp α β := by
  unfold hloop
  let u := G.lunitor (G.id1 a)
  rw [G.hcomp_id1_eq_conj_vcomp α β]
  calc G.vcomp (G.vinv u) (G.vcomp (G.vcomp u (G.vcomp (G.vcomp α β) (G.vinv u))) u)
      = G.vcomp (G.vinv u) (G.vcomp u (G.vcomp (G.vcomp (G.vcomp α β) (G.vinv u)) u)) := by
          rw [G.vcomp_assoc u _ u]
    _ = G.vcomp (G.vcomp (G.vinv u) u) (G.vcomp (G.vcomp α β) (G.vcomp (G.vinv u) u)) := by
          rw [← G.vcomp_assoc (G.vinv u) u _, G.vcomp_assoc (G.vcomp α β) (G.vinv u) u]
    _ = G.vcomp (G.id2 (G.id1 a)) (G.vcomp (G.vcomp α β) (G.id2 (G.id1 a))) := by
          rw [G.vcomp_vinv_left]
    _ = G.vcomp α β := by
          rw [G.vcomp_id2_left, G.vcomp_id2_right]

/-- Eckmann-Hilton (horizontal commutativity): horizontal composition of 2-loops at `id1 a` is
commutative. -/
theorem eckmann_hilton_hcomp_comm {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.hcomp α β = G.hcomp β α := by
  calc G.hcomp α β
      = G.vcomp (G.whiskerL (G.id1 a) β) (G.whiskerR α (G.id1 a)) :=
          G.hcomp_eq_whiskerL_whiskerR α β
    _ = G.vcomp (G.whiskerR β (G.id1 a)) (G.whiskerL (G.id1 a) α) := by
          rw [G.whiskerL_id1_eq_whiskerR_id1 β, G.whiskerL_id1_eq_whiskerR_id1 α]
    _ = G.hcomp β α :=
          (G.hcomp_eq_whiskerR_whiskerL β α).symm

/-- Eckmann-Hilton (vertical commutativity): vertical composition of 2-loops at `id1 a` is
commutative. -/
theorem eckmann_hilton_vcomp_comm {a : G.Obj} (α β : G.Hom2 (G.id1 a) (G.id1 a)) :
    G.vcomp α β = G.vcomp β α := by
  calc G.vcomp α β
      = G.hloop α β := (G.eckmann_hilton_hcomp_eq_vcomp α β).symm
    _ = G.hloop β α := by
          unfold hloop
          rw [G.eckmann_hilton_hcomp_comm α β]
    _ = G.vcomp β α := G.eckmann_hilton_hcomp_eq_vcomp β α

end Coherent2Groupoid

/-! ## 3. Non-0-truncated `Int` 2-loop model (`int2Groupoid`) -/

/-- Delooping of `(Int, +, 0)` at the 2-cell level (`B^2 Z`): one object, one 1-cell, and `Int`
2-cells under integer addition for both vertical and horizontal composition. -/
def int2Groupoid : Coherent2Groupoid.{0, 0, 0} where
  Obj := Unit
  Hom1 _ _ := Unit
  Hom2 _ _ := Int
  id1 _ := ()
  comp1 _ _ := ()
  inv1 _ := ()
  id2 _ := (0 : Int)
  vcomp α β := α + β
  vinv α := -α
  hcomp α β := α + β
  assoc _ _ _ := (0 : Int)
  lunitor _ := (0 : Int)
  runitor _ := (0 : Int)
  rightInv1 _ := (0 : Int)
  leftInv1 _ := (0 : Int)
  vcomp_id2_left := Int.zero_add
  vcomp_id2_right := Int.add_zero
  vcomp_assoc := Int.add_assoc
  vcomp_vinv_right := Int.add_right_neg
  vcomp_vinv_left := Int.add_left_neg
  hcomp_id2 _ _ := Int.zero_add 0
  interchange α1 α2 β1 β2 := by
    calc (α1 + β1) + (α2 + β2)
        = α1 + (β1 + (α2 + β2)) := Int.add_assoc α1 β1 (α2 + β2)
      _ = α1 + ((β1 + α2) + β2) := by rw [← Int.add_assoc β1 α2 β2]
      _ = α1 + ((α2 + β1) + β2) := by rw [Int.add_comm β1 α2]
      _ = α1 + (α2 + (β1 + β2)) := by rw [Int.add_assoc α2 β1 β2]
      _ = (α1 + α2) + (β1 + β2) := (Int.add_assoc α1 α2 (β1 + β2)).symm
  lunitor_natural α := by
    change (0 + α) + 0 = 0 + α
    exact Int.add_zero (0 + α)
  runitor_natural α := by
    change (α + 0) + 0 = 0 + α
    rw [Int.add_zero, Int.add_zero, Int.zero_add]
  assoc_natural α β γ := by
    change ((α + β) + γ) + 0 = 0 + (α + (β + γ))
    rw [Int.add_zero, Int.zero_add, Int.add_assoc]
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  lunitor_id1_eq_runitor_id1 _ := rfl

/-- `int2Groupoid` carries distinct parallel 2-loops (`(1 : Int) ≠ 0`), showing `Coherent2Groupoid`
and Eckmann-Hilton are non-vacuous outside 0-truncated 1-cell spaces. -/
theorem int2Groupoid_non_subsingleton_loops :
    (((1 : Int) : int2Groupoid.Hom2 (int2Groupoid.id1 ()) (int2Groupoid.id1 ())) ≠
      int2Groupoid.id2 (int2Groupoid.id1 ())) ∧
    (∀ α β : int2Groupoid.Hom2 (int2Groupoid.id1 ()) (int2Groupoid.id1 ()),
      int2Groupoid.hcomp α β = int2Groupoid.vcomp α β ∧
      int2Groupoid.vcomp α β = int2Groupoid.vcomp β α) := by
  refine ⟨fun h : (1 : Int) = 0 => absurd h (by decide),
    fun α β => ⟨rfl, int2Groupoid.eckmann_hilton_vcomp_comm α β⟩⟩

/-! ## 4. Non-abelian negative control: non-commuting 2-loops violate interchange -/

/-- If a binary operation `h : M → M → M` shares a two-sided unit `e` with a vertical operation
`v : M → M → M` and obeys horizontal-vertical interchange against `v`, then `v` is commutative. -/
theorem common_unit_interchange_forces_comm {M : Type u}
    (e : M) (v h : M → M → M)
    (hv_left : ∀ x : M, v e x = x)
    (hv_right : ∀ x : M, v x e = x)
    (hh_left : ∀ x : M, h e x = x)
    (hh_right : ∀ x : M, h x e = x)
    (hinterchange : ∀ a1 a2 b1 b2 : M, v (h a1 b1) (h a2 b2) = h (v a1 a2) (v b1 b2))
    (x y : M) :
    v x y = v y x := by
  have h1 : h x y = v x y := by
    calc h x y = h (v x e) (v e y) := by rw [hv_right x, hv_left y]
      _ = v (h x e) (h e y) := (hinterchange x e e y).symm
      _ = v x y := by rw [hh_right x, hh_left y]
  have h2 : h x y = v y x := by
    calc h x y = h (v e x) (v y e) := by rw [hv_left x, hv_right y]
      _ = v (h e y) (h x e) := (hinterchange e x y e).symm
      _ = v y x := by rw [hh_left y, hh_right x]
  exact h1.symm.trans h2

/-- Negative control on `Fin 3 → Fin 3`: function composition has two-sided unit `id` yet is
non-commutative (`swap01 ∘ swap12 ≠ swap12 ∘ swap01`), so no operation `h` with unit `id` can
satisfy interchange with function composition. -/
theorem nonAbelianInterchange_refuted :
    ¬ ∃ h : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3),
        (∀ f, h id f = f) ∧
        (∀ f, h f id = f) ∧
        (∀ a1 a2 b1 b2 : Fin 3 → Fin 3,
          (fun i => h a2 b2 (h a1 b1 i)) = h (fun i => a2 (a1 i)) (fun i => b2 (b1 i))) := by
  rintro ⟨h, hhl, hhr, hint⟩
  let s01 : Fin 3 → Fin 3 := fun i => if i.val = 0 then 1 else if i.val = 1 then 0 else i
  let s12 : Fin 3 → Fin 3 := fun i => if i.val = 1 then 2 else if i.val = 2 then 1 else i
  have hcomm :=
    common_unit_interchange_forces_comm
      (e := (id : Fin 3 → Fin 3))
      (v := fun f g i => g (f i))
      (h := h)
      (fun _ => rfl)
      (fun _ => rfl)
      hhl
      hhr
      hint
      s01 s12
  have h0 := congrFun hcomm ⟨0, by decide⟩
  exact absurd h0 (by decide)

/-! ## 5. Strict coherent 2-groupoid on ungraded presentations (`pres2Groupoid`) -/

/-- Bundled presentations `(Pres, WPath, WPath2)` form a coherent 2-groupoid in which strict
componentwise-reflexive associators (`compPath_assoc2`) and unitors (`idPath_comp2`, `compPath_id2`)
satisfy Mac Lane's pentagon and triangle across all presentations. -/
def pres2Groupoid : Coherent2Groupoid.{1, 0, 0} where
  Obj := Pres
  Hom1 := WPath
  Hom2 := WPath2
  id1 := idPath
  comp1 := compPath
  inv1 := invPath
  id2 := refl2
  vcomp := trans2
  vinv := symm2
  hcomp := hcomp2
  assoc := compPath_assoc2
  lunitor := idPath_comp2
  runitor := compPath_id2
  rightInv1 := compPath_inv2
  leftInv1 := invPath_comp2
  vcomp_id2_left _ := wpath2_subsingleton _ _
  vcomp_id2_right _ := wpath2_subsingleton _ _
  vcomp_assoc _ _ _ := wpath2_subsingleton _ _
  vcomp_vinv_right _ := wpath2_subsingleton _ _
  vcomp_vinv_left _ := wpath2_subsingleton _ _
  hcomp_id2 _ _ := wpath2_subsingleton _ _
  interchange _ _ _ _ := wpath2_subsingleton _ _
  lunitor_natural _ := wpath2_subsingleton _ _
  runitor_natural _ := wpath2_subsingleton _ _
  assoc_natural _ _ _ := wpath2_subsingleton _ _
  pentagon _ _ _ _ := wpath2_subsingleton _ _
  triangle _ _ := wpath2_subsingleton _ _
  lunitor_id1_eq_runitor_id1 _ := wpath2_subsingleton _ _

/-- On bare ungraded presentations, 1-cell composition is strictly associative and unital at record
level, 2-cells between parallel 1-paths are subsingletons, and 1-loops remain non-trivial on
`xorPres` (`xorNegPath ≠ idPath xorPres`). -/
theorem pres2Groupoid_strict_1cells_and_nontrivial_1loops :
    (∀ {A B C D : Pres} (K : WPath A B) (L : WPath B C) (M : WPath C D),
      pres2Groupoid.comp1 (pres2Groupoid.comp1 K L) M =
        pres2Groupoid.comp1 K (pres2Groupoid.comp1 L M)) ∧
    (∀ {A B : Pres} (K : WPath A B),
      pres2Groupoid.comp1 (pres2Groupoid.id1 A) K = K ∧
      pres2Groupoid.comp1 K (pres2Groupoid.id1 B) = K) ∧
    (∀ {A B : Pres} {K L : WPath A B} (α β : pres2Groupoid.Hom2 K L), α = β) ∧
    (xorNegPath ≠ pres2Groupoid.id1 xorPres) :=
  ⟨fun K L M => compPath_assoc K L M,
   fun K => ⟨idPath_comp K, compPath_id K⟩,
   fun α β => wpath2_subsingleton α β,
   xorPres_paths_distinct.1⟩

/-- Eckmann-Hilton specialized to `pres2Groupoid`: horizontal and vertical compositions of 2-loops
at `idPath A` commute and satisfy `pres2Groupoid.hloop α β = pres2Groupoid.vcomp α β`. -/
theorem pres2Groupoid_eckmann_hilton (A : Pres)
    (α β : pres2Groupoid.Hom2 (pres2Groupoid.id1 A) (pres2Groupoid.id1 A)) :
    pres2Groupoid.hloop α β = pres2Groupoid.vcomp α β ∧
    pres2Groupoid.vcomp α β = pres2Groupoid.vcomp β α ∧
    pres2Groupoid.hcomp α β = pres2Groupoid.hcomp β α :=
  ⟨pres2Groupoid.eckmann_hilton_hcomp_eq_vcomp α β,
   pres2Groupoid.eckmann_hilton_vcomp_comm α β,
   pres2Groupoid.eckmann_hilton_hcomp_comm α β⟩

end WitnessedDifference.CoherentPresentation2Groupoid
