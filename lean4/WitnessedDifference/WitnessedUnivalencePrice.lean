import WitnessedDifference.WitnessedIdentityGroupoid

/-!
# WitnessedUnivalencePrice: witnessed h-levels, untruncated WPath univalence, and the host-Eq price (DER-14302, OWE-350)

Layer: formal distinction and structural obstruction. Nothing here is an operational
specification or performed witnessing.

Context (`OWE-350` / Rung 6). `DER-701` (`PresentationIdentity` Section 2) established truncated
identification in the quotient `PresClass` (`PresClass.mk A = PresClass.mk B ↔ Iso A B`) and
showed on fixed carriers `(X, R)` that `PresIso.ofEq : (P = Q) → PresIso P Q` is injective and
misses `negIso` on `xorObs`. `OWE-350` (`univalent_identity_host_terms`) asks for an untruncated
equivalence between identifications of presentations and `PresIso` records keeping every
automorphism, and asks what host terms that requires.

Main results in this module:
1. **Witnessed h-levels on `Pres`:** Defines `IsPropPath A B` (`∀ K L : WPath A B, Nonempty (WPath2 K L)`)
   and `IsSetPres A := IsPropPath A A`. Establishes `isSetPres_iff_aut_trivial`
   (`IsSetPres A ↔ ∀ K : PresIso A.obs A.obs, K = PresIso.refl A.obs`), invariance of `IsSetPres`
   along `WPath A B`, positive rigid witnesses (`unitPres` on size 1 and `asymTwoPres` on carrier
   size 2, readout size 2), and negative 1-groupoid witnesses (`¬ IsSetPres xorPres` and
   `¬ IsSetPres offImagePres`).
2. **Witnessed-identity untruncated univalence (zero extra host terms):** `WPath A B` carries an
   explicit two-sided bijection `wpathUnivalenceBij : Bij (WPath A B) (PresIso A.obs B.obs)`
   preserving identity, composition, and inverse (`wpathUnivalence_id`, `wpathUnivalence_comp`,
   `wpathUnivalence_inv`), and retaining the exact two-element automorphism group
   `{idPath xorPres, xorNegPath}` on `xorPres` (`xorPres_wpath_two_elements`) within
   `S0_lean_core_host` alone.
3. **Bundled host-`Eq` obstruction and exact price (`OWE-350`):** Defines
   `bundledOfEq {A B : Pres} (h : A = B) : WPath A B`, shows injectivity
   (`bundledOfEq_injective`), establishes `bundledOfEq_surjective_self_iff_isSetPres`
   (`HostEqUnivalentAt A A ↔ IsSetPres A`), refutes `HostEqUnivalentAt` at bundled `xorPres` and
   `offImagePres`, and characterizes `HostEqUnivalenceOnClass C` on diagonals as rigidity
   (`∀ A, C A → IsSetPres A`). Consequently, `univalent_identity_host_terms` (`OWE-350`) is
   `NEEDED` specifically if host `Eq` rather than witnessed `WPath` is required to carry
   untruncated `PresIso` paths on non-set presentations.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.WitnessedUnivalencePrice

open WitnessedDifference.FamilyClosureNaturality
  (DiffObs Bij PresIso)
open WitnessedDifference.PresentationIdentity
  (Pres xorObs offImageObs negIso_ne_refl offImage_records_differ)
open WitnessedDifference.WitnessedIdentityGroupoid
  (WPath idPath invPath compPath WPath2 refl2 eq_of_wpath2 wpath2_of_eq
   wpath2_nonempty_iff_eq compPath_assoc idPath_comp compPath_id compPath_inv invPath_comp
   xorPres xorNegPath offImagePres offImageSwapPath)

/-! ## 1. Witnessed h-levels on bundled presentations -/

/-- The 1-path space `WPath A B` is a witnessed proposition (-1-truncated) when any two parallel
1-paths are connected by a 2-path `WPath2`. -/
def IsPropPath (A B : Pres) : Prop :=
  ∀ K L : WPath A B, Nonempty (WPath2 K L)

/-- A bundled presentation `A : Pres` is a witnessed set (0-truncated object in the presentation
groupoid) when its loop space `WPath A A` is a witnessed proposition. -/
def IsSetPres (A : Pres) : Prop :=
  IsPropPath A A

theorem isPropPath_iff_subsingleton (A B : Pres) :
    IsPropPath A B ↔ ∀ K L : WPath A B, K = L := by
  constructor
  · intro h K L
    exact (wpath2_nonempty_iff_eq K L).mp (h K L)
  · intro h K L
    exact (wpath2_nonempty_iff_eq K L).mpr (h K L)

/-- `A : Pres` is a witnessed set iff `PresIso.refl A.obs` is its sole automorphism. -/
theorem isSetPres_iff_aut_trivial (A : Pres) :
    IsSetPres A ↔ ∀ K : PresIso A.obs A.obs, K = PresIso.refl A.obs := by
  constructor
  · intro h K
    exact (isPropPath_iff_subsingleton A A).mp h K (idPath A)
  · intro h K L
    exact ⟨wpath2_of_eq ((h K).trans (h L).symm)⟩

/-- If `A` is a witnessed set, every outgoing 1-path space `WPath A B` has at most one 1-path. -/
theorem isPropPath_of_isSetPres_left {A B : Pres} (hA : IsSetPres A) :
    IsPropPath A B := by
  rw [isPropPath_iff_subsingleton]
  intro K L
  have hloop : compPath K (invPath L) = idPath A :=
    (isSetPres_iff_aut_trivial A).mp hA (compPath K (invPath L))
  calc K = compPath K (idPath B) := (compPath_id K).symm
    _ = compPath K (compPath (invPath L) L) := by rw [invPath_comp]
    _ = compPath (compPath K (invPath L)) L := (compPath_assoc K (invPath L) L).symm
    _ = compPath (idPath A) L := by rw [hloop]
    _ = L := idPath_comp L

/-- `IsSetPres` is invariant along any witnessed 1-path `P : WPath A B`. -/
theorem isSetPres_iff_of_wpath {A B : Pres} (P : WPath A B) :
    IsSetPres A ↔ IsSetPres B := by
  rw [isSetPres_iff_aut_trivial, isSetPres_iff_aut_trivial]
  constructor
  · intro hA L
    have hconj : compPath P (compPath L (invPath P)) = idPath A :=
      hA (compPath P (compPath L (invPath P)))
    calc L = compPath (idPath B) (compPath L (idPath B)) := by rw [idPath_comp, compPath_id]
      _ = compPath (compPath (invPath P) P) (compPath L (compPath (invPath P) P)) := by
            rw [invPath_comp]
      _ = compPath (invPath P) (compPath (compPath P (compPath L (invPath P))) P) := by
            rw [compPath_assoc, compPath_assoc, compPath_assoc]
      _ = compPath (invPath P) (compPath (idPath A) P) := by rw [hconj]
      _ = idPath B := by rw [idPath_comp, invPath_comp]
  · intro hB K
    have hconj : compPath (invPath P) (compPath K P) = idPath B :=
      hB (compPath (invPath P) (compPath K P))
    calc K = compPath (idPath A) (compPath K (idPath A)) := by rw [idPath_comp, compPath_id]
      _ = compPath (compPath P (invPath P)) (compPath K (compPath P (invPath P))) := by
            rw [compPath_inv]
      _ = compPath P (compPath (compPath (invPath P) (compPath K P)) (invPath P)) := by
            rw [compPath_assoc, compPath_assoc, compPath_assoc]
      _ = compPath P (compPath (idPath B) (invPath P)) := by rw [hconj]
      _ = idPath A := by rw [idPath_comp, compPath_inv]

/-! ## 2. Positive rigid (`IsSetPres`) and negative 1-groupoid (`¬ IsSetPres`) witnesses -/

/-- One-carrier one-readout observer. -/
def unitObs : DiffObs Unit Unit where
  delta _ _ := ()
  Zero _ := True
  zero_refl _ := trivial
  zero_symm h := h
  zero_trans h _ := h

/-- Bundled one-element presentation. -/
def unitPres : Pres := ⟨Unit, Unit, unitObs⟩

theorem isSetPres_unitPres : IsSetPres unitPres := by
  rw [isSetPres_iff_aut_trivial]
  intro K
  apply WitnessedDifference.PresentationIdentity.PresIso.ext
  · funext x; cases x; rfl
  · funext r; cases r; rfl

/-- Asymmetric two-carrier two-readout observer: `Zero` holds on all of `Bool`, while `delta`
outputs `true` solely on `(true, true)` and `false` on the other three cells. -/
def asymTwoObs : DiffObs Bool Bool where
  delta x y := x && y
  Zero _ := True
  zero_refl _ := trivial
  zero_symm h := h
  zero_trans h _ := h

/-- Forward map of any two-sided bijection `Bij A B` is injective. -/
theorem bij_fwd_injective {A B : Type} (e : Bij A B) {x y : A} (h : e.fwd x = e.fwd y) :
    x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

/-- Bundled two-carrier rigid presentation (`|X| = 2, |R| = 2, |Aut| = 1`). -/
def asymTwoPres : Pres := ⟨Bool, Bool, asymTwoObs⟩

theorem isSetPres_asymTwoPres : IsSetPres asymTwoPres := by
  rw [isSetPres_iff_aut_trivial]
  intro (K : PresIso asymTwoObs asymTwoObs)
  have hcar_id : K.car.fwd = id := by
    funext (b : Bool)
    cases h0 : K.car.fwd false <;> cases h1 : K.car.fwd true
    · exact absurd (bij_fwd_injective K.car (h0.trans h1.symm)) Bool.noConfusion
    · cases b
      · exact h0
      · exact h1
    · have d00 := K.delta_transport false false
      have d01 := K.delta_transport false true
      rw [h0] at d00
      rw [h0, h1] at d01
      change K.res.fwd false = true at d00
      change K.res.fwd false = false at d01
      exact absurd (d00.symm.trans d01) Bool.noConfusion
    · exact absurd (bij_fwd_injective K.car (h0.trans h1.symm)) Bool.noConfusion
  have hres_id : K.res.fwd = id := by
    funext (r : Bool)
    have d00 := K.delta_transport false false
    have d11 := K.delta_transport true true
    rw [hcar_id] at d00 d11
    cases r
    · exact d00
    · exact d11
  exact WitnessedDifference.PresentationIdentity.PresIso.ext hcar_id hres_id

/-- `xorPres` is not a witnessed set (`|Aut(xorObs)| = 2`). -/
theorem not_isSetPres_xorPres : ¬ IsSetPres xorPres := by
  intro hSet
  exact negIso_ne_refl ((isSetPres_iff_aut_trivial xorPres).mp hSet xorNegPath)

/-- `offImagePres` is not a witnessed set (`offImageSwap ≠ refl`). -/
theorem not_isSetPres_offImagePres : ¬ IsSetPres offImagePres := by
  intro hSet
  exact offImage_records_differ ((isSetPres_iff_aut_trivial offImagePres).mp hSet offImageSwapPath)

/-! ## 3. Witnessed-identity untruncated univalence (`WPath` <-> `PresIso`, 0 extra host terms) -/

/-- Explicit two-sided bijection between witnessed identifications `WPath A B` and presentation
isomorphisms `PresIso A.obs B.obs`, keeping every isomorphism without quotient truncation. -/
def wpathUnivalenceBij (A B : Pres) : Bij (WPath A B) (PresIso A.obs B.obs) where
  fwd := fun K => K
  bwd := fun K => K
  fwd_bwd := fun _ => rfl
  bwd_fwd := fun _ => rfl

theorem wpathUnivalence_id (A : Pres) :
    (wpathUnivalenceBij A A).fwd (idPath A) = PresIso.refl A.obs :=
  rfl

theorem wpathUnivalence_comp {A B C : Pres} (K : WPath A B) (L : WPath B C) :
    (wpathUnivalenceBij A C).fwd (compPath K L) =
      ((wpathUnivalenceBij A B).fwd K).trans ((wpathUnivalenceBij B C).fwd L) :=
  rfl

theorem wpathUnivalence_inv {A B : Pres} (K : WPath A B) :
    (wpathUnivalenceBij B A).fwd (invPath K) =
      ((wpathUnivalenceBij A B).fwd K).symm :=
  rfl

/-- Untruncated classification of `WPath xorPres xorPres`: `idPath xorPres` and `xorNegPath` are
distinct and exhaust all witnessed self-identifications of `xorPres`. -/
theorem xorPres_wpath_two_elements :
    xorNegPath ≠ idPath xorPres ∧
    ∀ K : WPath xorPres xorPres, K = idPath xorPres ∨ K = xorNegPath := by
  refine ⟨negIso_ne_refl, ?_⟩
  intro (K : PresIso xorObs xorObs)
  have hres_false : K.res.fwd false = false :=
    (K.zero_transport false).mp rfl
  have hres_true : K.res.fwd true = true := by
    cases ht : K.res.fwd true
    · exact absurd (bij_fwd_injective K.res (ht.trans hres_false.symm)) Bool.noConfusion
    · rfl
  have hres_id : K.res.fwd = id := by
    funext (r : Bool)
    cases r
    · exact hres_false
    · exact hres_true
  cases h0 : K.car.fwd false
  · left
    have h1 : K.car.fwd true = true := by
      cases ht : K.car.fwd true
      · exact absurd (bij_fwd_injective K.car (ht.trans h0.symm)) Bool.noConfusion
      · rfl
    apply WitnessedDifference.PresentationIdentity.PresIso.ext _ hres_id
    funext (b : Bool)
    cases b
    · exact h0
    · exact h1
  · right
    have h1 : K.car.fwd true = false := by
      cases ht : K.car.fwd true
      · rfl
      · exact absurd (bij_fwd_injective K.car (h0.trans ht.symm)) Bool.noConfusion
    apply WitnessedDifference.PresentationIdentity.PresIso.ext _ hres_id
    funext (b : Bool)
    cases b
    · exact h0
    · exact h1

/-! ## 4. Bundled host-`Eq` obstruction and exact price (`OWE-350`) -/

/-- Canonical map sending a Lean propositional equality `A = B` of bundled presentations to a
witnessed 1-path `WPath A B`. -/
def bundledOfEq {A B : Pres} (h : A = B) : WPath A B :=
  h ▸ idPath A

theorem bundledOfEq_rfl (A : Pres) :
    bundledOfEq (rfl : A = A) = idPath A :=
  rfl

/-- Because Lean's `Eq` satisfies proof irrelevance, `bundledOfEq` is injective on every pair of
bundled presentations. -/
theorem bundledOfEq_injective {A B : Pres} (h1 h2 : A = B) :
    bundledOfEq h1 = bundledOfEq h2 → h1 = h2 :=
  fun _ => Subsingleton.elim h1 h2

/-- Untruncated host-`Eq` univalence at `(A, B)`: every witnessed 1-path in `WPath A B` arises
from some Lean equality `h : A = B` via `bundledOfEq`. -/
def HostEqUnivalentAt (A B : Pres) : Prop :=
  ∀ K : WPath A B, ∃ h : A = B, bundledOfEq h = K

/-- Untruncated host-`Eq` univalence across a presentation class `C : Pres → Prop`. -/
def HostEqUnivalenceOnClass (C : Pres → Prop) : Prop :=
  ∀ A B : Pres, C A → C B → HostEqUnivalentAt A B

/-- `bundledOfEq` surjects onto `WPath A A` if and only if `A` is a witnessed set (`IsSetPres A`). -/
theorem bundledOfEq_surjective_self_iff_isSetPres (A : Pres) :
    HostEqUnivalentAt A A ↔ IsSetPres A := by
  rw [isSetPres_iff_aut_trivial]
  constructor
  · intro hs K
    obtain ⟨h, hK⟩ := hs K
    have hrfl : h = rfl := Subsingleton.elim h rfl
    rw [hrfl] at hK
    exact hK.symm
  · intro htriv K
    exact ⟨rfl, (htriv K).symm⟩

/-- Bundled host-`Eq` univalence fails at `xorPres` (`OWE-350`). -/
theorem not_hostEqUnivalentAt_xorPres :
    ¬ HostEqUnivalentAt xorPres xorPres := by
  intro hU
  exact not_isSetPres_xorPres ((bundledOfEq_surjective_self_iff_isSetPres xorPres).mp hU)

/-- Bundled host-`Eq` univalence also fails at `offImagePres` (even on carrier `Unit`). -/
theorem not_hostEqUnivalentAt_offImagePres :
    ¬ HostEqUnivalentAt offImagePres offImagePres := by
  intro hU
  exact not_isSetPres_offImagePres
    ((bundledOfEq_surjective_self_iff_isSetPres offImagePres).mp hU)

/-- Diagonal host-`Eq` univalence across any class `C : Pres → Prop` is equivalent to every
member of `C` being rigid (`IsSetPres`). -/
theorem hostEqUnivalent_diag_iff_all_isSetPres (C : Pres → Prop) :
    (∀ A : Pres, C A → HostEqUnivalentAt A A) ↔ (∀ A : Pres, C A → IsSetPres A) := by
  constructor
  · intro h A hCA
    exact (bundledOfEq_surjective_self_iff_isSetPres A).mp (h A hCA)
  · intro h A hCA
    exact (bundledOfEq_surjective_self_iff_isSetPres A).mpr (h A hCA)

/-- Full `HostEqUnivalenceOnClass C` holds iff every presentation in `C` is `IsSetPres` and
isomorphic presentations in `C` are already equal in `Pres`. -/
theorem hostEqUnivalenceOnClass_iff_rigid_discrete (C : Pres → Prop) :
    HostEqUnivalenceOnClass C ↔
      (∀ A : Pres, C A → IsSetPres A) ∧
      (∀ A B : Pres, C A → C B → Nonempty (WPath A B) → A = B) := by
  constructor
  · intro hU
    refine ⟨?_, ?_⟩
    · intro A hCA
      exact (bundledOfEq_surjective_self_iff_isSetPres A).mp (hU A A hCA hCA)
    · intro A B hCA hCB ⟨K⟩
      obtain ⟨h, _⟩ := hU A B hCA hCB K
      exact h
  · rintro ⟨hSet, hEq⟩ A B hCA hCB K
    have hAB : A = B := hEq A B hCA hCB ⟨K⟩
    subst hAB
    exact (bundledOfEq_surjective_self_iff_isSetPres A).mpr (hSet A hCA) K

/-- Global host-`Eq` univalence across `Pres` is refuted in Lean 4.33.0 core, pricing
`univalent_identity_host_terms` (`OWE-350`) as `NEEDED` whenever host `Eq` rather than witnessed
`WPath` is required to carry untruncated `PresIso` paths. -/
theorem not_global_hostEqUnivalence :
    ¬ HostEqUnivalenceOnClass (fun _ => True) := by
  intro hU
  exact not_hostEqUnivalentAt_xorPres (hU xorPres xorPres trivial trivial)

end WitnessedDifference.WitnessedUnivalencePrice
