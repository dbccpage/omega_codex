import WitnessedDifference.PresentationIdentity

/-!
# WitnessedIdentityGroupoid: witnessed presentation 1-paths, 2-path homotopies, and interchange (DER-14300, OWE-30)

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Context (`OWE-30` / Rung 6). `DER-130` (`FamilyClosureNaturality`) defines `DiffObs`, `Bij`, and
`PresIso` with `refl`, `symm`, `trans`, and `mapPair`, establishing laws on `mapPair` only. `DER-700`
(`PresentationIdentity` Section 1) establishes `Bij.ext` and `PresIso.ext` so `PresIso` satisfies
groupoid equations as record equalities, while `DER-701` (`PresentationIdentity` Section 2) shows
that quotienting bundled presentations `Pres` into `PresClass` forgets which isomorphism
connected two presentations.

Stage 3 replaces quotient-collapsed sameness with witnessed presentation paths:
1. **Witnessed 1-paths (`WPath A B := PresIso A.obs B.obs`):** Each identification between
   bundled presentations `A, B : Pres` carries its explicit two-sided carrier bijection `car`
   and readout bijection `res` preserving `delta` and `Zero`.
2. **Witnessed 2-paths (`WPath2 K L`):** Between parallel 1-paths `K, L : WPath A B`, a 2-path
   is a record of pointwise forward homotopies `car_htpy : ∀ x, K.car.fwd x = L.car.fwd x` and
   `res_htpy : ∀ r, K.res.fwd r = L.res.fwd r`, from which pointwise backward homotopies
   `bwd_car_htpy` and `bwd_res_htpy` follow equationally without `funext`.
3. **2-groupoid algebra and interchange:** Vertical operations (`refl2`, `symm2`, `trans2`),
   horizontal composition (`hcomp2`), whiskering (`whiskerL`, `whiskerR`), inverse congruence
   (`inv2`), and the 2-groupoid `interchange` law hold across all composable 1-paths and 2-paths,
   alongside explicit `WPath2` witnesses for the 1-path groupoid laws.
4. **0-truncation of 1-path spaces vs non-trivial 1-paths (`OWE-30`):** `PresIso.ext` yields an
   explicit two-sided bijection `Bij (WPath2 K L) (PLift (K = L))` (`wpath2EquivEq`), showing each
   hom carrier `WPath A B` is 0-truncated (`wpath2_subsingleton`), whereas `Pres` itself supports
   distinct parallel 1-paths (`xorPres` `idPath` vs `xorNegPath`, and `offImagePres` `idPath` vs
   `offImageSwapPath` sharing `mapPair` while admitting zero `WPath2` between them).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.WitnessedIdentityGroupoid

open WitnessedDifference.FamilyClosureNaturality
  (DiffObs ZeroRel NonZeroPair Bij PresIso)
open WitnessedDifference.PresentationIdentity
  (Pres offImageObs offImageSwap offImage_pair_maps_equal offImage_records_differ
   xorObs negIso_ne_refl)

/-! ## 1. Witnessed 1-paths and 2-paths on bundled presentations -/

/-- A witnessed 1-path between bundled presentations is an explicit presentation isomorphism. -/
abbrev WPath (A B : Pres) : Type := PresIso A.obs B.obs

/-- Identity 1-path on a bundled presentation. -/
def idPath (A : Pres) : WPath A A := PresIso.refl A.obs

/-- Inverse 1-path reversing carrier and readout bijections. -/
def invPath {A B : Pres} (K : WPath A B) : WPath B A := K.symm

/-- Composite 1-path, first `K` then `L`. -/
def compPath {A B C : Pres} (K : WPath A B) (L : WPath B C) : WPath A C := K.trans L

/-- A witnessed 2-path between parallel 1-paths `K, L : WPath A B` consists of pointwise
homotopies on the forward carrier map and forward readout map. -/
structure WPath2 {A B : Pres} (K L : WPath A B) : Type where
  car_htpy : ∀ x : A.X, K.car.fwd x = L.car.fwd x
  res_htpy : ∀ r : A.R, K.res.fwd r = L.res.fwd r

/-- Forward carrier homotopy determines backward carrier homotopy pointwise without `funext`. -/
theorem bwd_car_htpy {A B : Pres} {K L : WPath A B} (α : WPath2 K L) (y : B.X) :
    K.car.bwd y = L.car.bwd y := by
  calc K.car.bwd y = K.car.bwd (L.car.fwd (L.car.bwd y)) := by rw [L.car.fwd_bwd]
    _ = K.car.bwd (K.car.fwd (L.car.bwd y)) := by rw [← α.car_htpy (L.car.bwd y)]
    _ = L.car.bwd y := K.car.bwd_fwd _

/-- Forward readout homotopy determines backward readout homotopy pointwise without `funext`. -/
theorem bwd_res_htpy {A B : Pres} {K L : WPath A B} (α : WPath2 K L) (s : B.R) :
    K.res.bwd s = L.res.bwd s := by
  calc K.res.bwd s = K.res.bwd (L.res.fwd (L.res.bwd s)) := by rw [L.res.fwd_bwd]
    _ = K.res.bwd (K.res.fwd (L.res.bwd s)) := by rw [← α.res_htpy (L.res.bwd s)]
    _ = L.res.bwd s := K.res.bwd_fwd _

/-- Because each pointwise equality lives in `Prop`, any two 2-paths with the same endpoints
coincide (`WPath2 K L` has at most one inhabitant). -/
theorem wpath2_subsingleton {A B : Pres} {K L : WPath A B} (α β : WPath2 K L) :
    α = β := by
  cases α
  cases β
  rfl

/-! ## 2. Vertical 2-path groupoid operations and laws -/

/-- Reflexive 2-path on any 1-path `K`. -/
def refl2 {A B : Pres} (K : WPath A B) : WPath2 K K where
  car_htpy := fun _ => rfl
  res_htpy := fun _ => rfl

/-- Vertical inverse of a 2-path. -/
def symm2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) : WPath2 L K where
  car_htpy := fun x => (α.car_htpy x).symm
  res_htpy := fun r => (α.res_htpy r).symm

/-- Vertical composition of 2-paths. -/
def trans2 {A B : Pres} {K L M : WPath A B} (α : WPath2 K L) (β : WPath2 L M) :
    WPath2 K M where
  car_htpy := fun x => (α.car_htpy x).trans (β.car_htpy x)
  res_htpy := fun r => (α.res_htpy r).trans (β.res_htpy r)

theorem refl2_trans2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    trans2 (refl2 K) α = α :=
  wpath2_subsingleton _ _

theorem trans2_refl2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    trans2 α (refl2 L) = α :=
  wpath2_subsingleton _ _

theorem trans2_symm2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    trans2 α (symm2 α) = refl2 K :=
  wpath2_subsingleton _ _

theorem symm2_trans2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    trans2 (symm2 α) α = refl2 L :=
  wpath2_subsingleton _ _

theorem symm2_symm2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    symm2 (symm2 α) = α :=
  wpath2_subsingleton _ _

theorem trans2_assoc {A B : Pres} {K L M N : WPath A B}
    (α : WPath2 K L) (β : WPath2 L M) (γ : WPath2 M N) :
    trans2 (trans2 α β) γ = trans2 α (trans2 β γ) :=
  wpath2_subsingleton _ _

/-! ## 3. Horizontal composition, whiskering, inverse congruence, and interchange -/

/-- Horizontal composition of 2-paths across `compPath`. -/
def hcomp2 {A B C : Pres} {K1 K2 : WPath A B} {L1 L2 : WPath B C}
    (α : WPath2 K1 K2) (β : WPath2 L1 L2) :
    WPath2 (compPath K1 L1) (compPath K2 L2) where
  car_htpy := fun x => (congrArg L1.car.fwd (α.car_htpy x)).trans (β.car_htpy (K2.car.fwd x))
  res_htpy := fun r => (congrArg L1.res.fwd (α.res_htpy r)).trans (β.res_htpy (K2.res.fwd r))

/-- Left whiskering of a 2-path `β` by a 1-path `K`. -/
def whiskerL {A B C : Pres} (K : WPath A B) {L1 L2 : WPath B C}
    (β : WPath2 L1 L2) : WPath2 (compPath K L1) (compPath K L2) where
  car_htpy := fun x => β.car_htpy (K.car.fwd x)
  res_htpy := fun r => β.res_htpy (K.res.fwd r)

/-- Right whiskering of a 2-path `α` by a 1-path `L`. -/
def whiskerR {A B C : Pres} {K1 K2 : WPath A B}
    (α : WPath2 K1 K2) (L : WPath B C) : WPath2 (compPath K1 L) (compPath K2 L) where
  car_htpy := fun x => congrArg L.car.fwd (α.car_htpy x)
  res_htpy := fun r => congrArg L.res.fwd (α.res_htpy r)

/-- Action of 1-path inversion `invPath` on 2-paths via derived backward homotopies. -/
def inv2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    WPath2 (invPath K) (invPath L) where
  car_htpy := bwd_car_htpy α
  res_htpy := bwd_res_htpy α

theorem hcomp2_refl2 {A B C : Pres} (K : WPath A B) (L : WPath B C) :
    hcomp2 (refl2 K) (refl2 L) = refl2 (compPath K L) :=
  wpath2_subsingleton _ _

theorem whiskerL_eq_hcomp2 {A B C : Pres} (K : WPath A B) {L1 L2 : WPath B C}
    (β : WPath2 L1 L2) :
    whiskerL K β = hcomp2 (refl2 K) β :=
  wpath2_subsingleton _ _

theorem whiskerR_eq_hcomp2 {A B C : Pres} {K1 K2 : WPath A B}
    (α : WPath2 K1 K2) (L : WPath B C) :
    whiskerR α L = hcomp2 α (refl2 L) :=
  wpath2_subsingleton _ _

theorem hcomp2_eq_whisker_trans {A B C : Pres} {K1 K2 : WPath A B} {L1 L2 : WPath B C}
    (α : WPath2 K1 K2) (β : WPath2 L1 L2) :
    hcomp2 α β = trans2 (whiskerR α L1) (whiskerL K2 β) :=
  wpath2_subsingleton _ _

theorem whisker_exchange {A B C : Pres} {K1 K2 : WPath A B} {L1 L2 : WPath B C}
    (α : WPath2 K1 K2) (β : WPath2 L1 L2) :
    trans2 (whiskerR α L1) (whiskerL K2 β) = trans2 (whiskerL K1 β) (whiskerR α L2) :=
  wpath2_subsingleton _ _

/-- The 2-groupoid interchange law for vertical and horizontal 2-path composition. -/
theorem interchange {A B C : Pres}
    {K1 K2 K3 : WPath A B} {L1 L2 L3 : WPath B C}
    (α1 : WPath2 K1 K2) (α2 : WPath2 K2 K3)
    (β1 : WPath2 L1 L2) (β2 : WPath2 L2 L3) :
    trans2 (hcomp2 α1 β1) (hcomp2 α2 β2) =
      hcomp2 (trans2 α1 α2) (trans2 β1 β2) :=
  wpath2_subsingleton _ _

/-! ## 4. 1-path groupoid laws in `WPath2` and in `WPath` -/

/-- Associativity 2-path for `compPath`. -/
def compPath_assoc2 {A B C D : Pres}
    (K : WPath A B) (L : WPath B C) (M : WPath C D) :
    WPath2 (compPath (compPath K L) M) (compPath K (compPath L M)) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Left unit 2-path for `idPath`. -/
def idPath_comp2 {A B : Pres} (K : WPath A B) :
    WPath2 (compPath (idPath A) K) K :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Right unit 2-path for `idPath`. -/
def compPath_id2 {A B : Pres} (K : WPath A B) :
    WPath2 (compPath K (idPath B)) K :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Right inverse 2-path `compPath K (invPath K) -> idPath A` (built without `funext`). -/
def compPath_inv2 {A B : Pres} (K : WPath A B) :
    WPath2 (compPath K (invPath K)) (idPath A) :=
  ⟨K.car.bwd_fwd, K.res.bwd_fwd⟩

/-- Left inverse 2-path `compPath (invPath K) K -> idPath B` (built without `funext`). -/
def invPath_comp2 {A B : Pres} (K : WPath A B) :
    WPath2 (compPath (invPath K) K) (idPath B) :=
  ⟨K.car.fwd_bwd, K.res.fwd_bwd⟩

/-- Double-inverse 2-path `invPath (invPath K) -> K`. -/
def invPath_inv2 {A B : Pres} (K : WPath A B) :
    WPath2 (invPath (invPath K)) K :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem compPath_assoc {A B C D : Pres}
    (K : WPath A B) (L : WPath B C) (M : WPath C D) :
    compPath (compPath K L) M = compPath K (compPath L M) :=
  WitnessedDifference.PresentationIdentity.PresIso.trans_assoc K L M

theorem idPath_comp {A B : Pres} (K : WPath A B) :
    compPath (idPath A) K = K :=
  WitnessedDifference.PresentationIdentity.PresIso.refl_trans K

theorem compPath_id {A B : Pres} (K : WPath A B) :
    compPath K (idPath B) = K :=
  WitnessedDifference.PresentationIdentity.PresIso.trans_refl K

theorem compPath_inv {A B : Pres} (K : WPath A B) :
    compPath K (invPath K) = idPath A :=
  WitnessedDifference.PresentationIdentity.PresIso.trans_symm K

theorem invPath_comp {A B : Pres} (K : WPath A B) :
    compPath (invPath K) K = idPath B :=
  WitnessedDifference.PresentationIdentity.PresIso.symm_trans K

theorem invPath_inv {A B : Pres} (K : WPath A B) :
    invPath (invPath K) = K :=
  WitnessedDifference.PresentationIdentity.PresIso.symm_symm K

/-! ## 5. Equivalence `Bij (WPath2 K L) (PLift (K = L))` and 1-groupoid witnesses (`OWE-30`) -/

/-- Any witnessed 2-path collapses to equality of `PresIso` records via `PresIso.ext`. -/
theorem eq_of_wpath2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) : K = L :=
  WitnessedDifference.PresentationIdentity.PresIso.ext (funext α.car_htpy) (funext α.res_htpy)

/-- Transporting `refl2 K` turns a record equality `K = L` into a witnessed 2-path. -/
def wpath2_of_eq {A B : Pres} {K L : WPath A B} (h : K = L) : WPath2 K L :=
  h ▸ refl2 K

theorem eq_of_wpath2_of_eq {A B : Pres} {K L : WPath A B} (h : K = L) :
    eq_of_wpath2 (wpath2_of_eq h) = h :=
  rfl

theorem wpath2_of_eq_of_wpath2 {A B : Pres} {K L : WPath A B} (α : WPath2 K L) :
    wpath2_of_eq (eq_of_wpath2 α) = α :=
  wpath2_subsingleton _ _

/-- Explicit two-sided bijection between witnessed 2-paths `WPath2 K L` and `PLift (K = L)`
(`OWE-30`), confirming that every 1-path space `WPath A B` is 0-truncated. -/
def wpath2EquivEq {A B : Pres} (K L : WPath A B) : Bij (WPath2 K L) (PLift (K = L)) where
  fwd := fun α => PLift.up (eq_of_wpath2 α)
  bwd := fun h => wpath2_of_eq h.down
  fwd_bwd := fun ⟨_⟩ => rfl
  bwd_fwd := fun α => wpath2_subsingleton _ α

theorem wpath2_nonempty_iff_eq {A B : Pres} (K L : WPath A B) :
    Nonempty (WPath2 K L) ↔ K = L :=
  ⟨fun ⟨α⟩ => eq_of_wpath2 α, fun h => ⟨wpath2_of_eq h⟩⟩

/-- Bundled two-element `xor` presentation. -/
def xorPres : Pres := ⟨Bool, Bool, xorObs⟩

/-- Non-trivial carrier-negation 1-path on `xorPres`. -/
def xorNegPath : WPath xorPres xorPres :=
  WitnessedDifference.PresentationIdentity.negIso

/-- Bundled one-element four-readout off-image presentation. -/
def offImagePres : Pres := ⟨Unit, Bool × Bool, offImageObs⟩

/-- Non-trivial readout-swapping 1-path on `offImagePres`. -/
def offImageSwapPath : WPath offImagePres offImagePres := offImageSwap

/-- `xorPres` carries distinct parallel 1-paths, so `WPath2 xorNegPath (idPath xorPres)` is empty. -/
theorem xorPres_paths_distinct :
    xorNegPath ≠ idPath xorPres ∧ (WPath2 xorNegPath (idPath xorPres) → False) :=
  ⟨negIso_ne_refl, fun α => negIso_ne_refl (eq_of_wpath2 α)⟩

/-- `offImageSwapPath` and `idPath offImagePres` act identically on all `NonZeroPair` witnesses
while remaining distinct 1-paths with empty `WPath2` (`OWE-30`). -/
theorem offImagePres_same_pairs_no_wpath2 :
    (∀ u : NonZeroPair offImagePres.obs,
      offImageSwapPath.mapPair u = (idPath offImagePres).mapPair u) ∧
    offImageSwapPath ≠ idPath offImagePres ∧
    (WPath2 offImageSwapPath (idPath offImagePres) → False) :=
  ⟨offImage_pair_maps_equal,
   offImage_records_differ,
   fun α => offImage_records_differ (eq_of_wpath2 α)⟩

end WitnessedDifference.WitnessedIdentityGroupoid
