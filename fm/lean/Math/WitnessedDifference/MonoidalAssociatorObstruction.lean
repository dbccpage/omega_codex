import WitnessedDifference.Z2Associator
import WitnessedDifference.WitnessedIdentityGroupoid

/-!
# MonoidalAssociatorObstruction: Bool-graded monoidal presentation family over xorPres, Mac Lane pentagon and triangle laws, and readout-changing strictification obstruction (DER-14402)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (Rung 6 -> Stage 5 bridge, Stage 4 Problem 3). `DER-14400` (`CoherentPresentation2Groupoid`)
showed that ungraded presentations `(Pres, WPath, WPath2)` form a coherent 2-groupoid in which
strict `refl2` associators and unitors suffice. `DER-206` (`Z2Associator`) showed on `Bool` with
`xor` that the three-table `xyz` satisfies the five-term coherence equation at all 16 quadruples
yet equals no two-table coboundary `cob b`.

This module bridges Rung 6 presentation paths to `DER-206` by equipping a `Bool`-graded monoidal
family of presentations where every grade `x : Bool` carries `xorPres := ⟨Bool, Bool, xorObs⟩`,
tensor on grades is `xor`, unit grade is `false`, and each rebracketing `(x ^^ y) ^^ z -> x ^^ (y ^^ z)`
carries a witnessed presentation 1-path `α x y z : WPath xorPres xorPres`:

1. **Exhaustive automorphism group isomorphism `(Bool, xor) <-> (WPath xorPres xorPres, compPath)`:**
   `isoOfBit : Bool → WPath xorPres xorPres` (`false ↦ idPath xorPres`, `true ↦ negPath`) is an
   injective group homomorphism (`isoOfBit_false`, `isoOfBit_xor`, `isoOfBit_injective`), and every
   automorphism `K : WPath xorPres xorPres` equals `isoOfBit (K.car.fwd false)`
   (`every_wpath_xorPres_eq_isoOfBit`), packaging `xorPres_aut_bij_bool : Bij (WPath xorPres xorPres) Bool`.
2. **Mac Lane pentagon and normalized triangle correspondence (`DER-206`):**
   - `PentagonXor (isoAssociator a) ↔ Z2Associator.Coherent a` (`pentagonXor_isoAssociator_iff`,
     with `WPath2` counterpart `pentagonXor2_iff_pentagonXor`);
   - `TriangleXor (isoAssociator a) ↔ ∀ x z : Bool, a x false z = false`
     (`triangleXor_isoAssociator_iff`);
   - `xyzAssociator := isoAssociator Z2Associator.xyz` satisfies **both** `PentagonXor` and
     `TriangleXor` (`xyzAssociator_pentagon_and_triangle`).
3. **Monoidal rebracketing coboundary law and readout-changing strictification obstruction:**
   - Any monoidal equivalence `M : MonoidalRebracket α strictAssociator` forces
     `α x y z = isoOfBit (Z2Associator.cob b x y z)` for `b x y := (M.rebracket x y).car.fwd false`
     (`monoidalRebracket_to_strict_eq_cob`), so `Strictifiable (isoAssociator a) ↔ Z2Associator.IsCoboundary a`;
   - The carrier-action parity readout
     `monoidalParityReadout α := xor ((α true true true).car.fwd false) ((α true false true).car.fwd false)`
     evaluates to `false` on `strictAssociator`, is invariant under every `MonoidalRebracket`
     (`monoidalParityReadout_rebracket_eq`), and evaluates to `true` on `xyzAssociator`
     (`monoidalParityReadout_xyzAssociator`);
   - Consequently, `xyzAssociator` is not strictifiable (`xyzAssociator_not_strictifiable`), and any
     strictifiable associator must alter `monoidalParityReadout` (`strictification_must_change_readout`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.MonoidalAssociatorObstruction

open WitnessedDifference.FamilyClosureNaturality (Bij PresIso)
open WitnessedDifference.PresentationIdentity (xorObs negIso_ne_refl)
open WitnessedDifference.WitnessedIdentityGroupoid
  (WPath idPath invPath compPath WPath2 wpath2_nonempty_iff_eq
   compPath_assoc idPath_comp compPath_id xorPres xorNegPath)

/-! ## 1. Automorphism group classification on `xorPres` via `isoOfBit` -/

/-- Non-trivial carrier-negating self-path on `xorPres`. -/
abbrev negPath : WPath xorPres xorPres := xorNegPath

/-- Group homomorphism `(Bool, xor, false) → (WPath xorPres xorPres, compPath, idPath xorPres)`. -/
def isoOfBit : Bool → WPath xorPres xorPres
  | false => idPath xorPres
  | true => negPath

/-- Carrier-action bit readout at `false : Bool` on a self-path of `xorPres`. -/
def bitOfIso (K : WPath xorPres xorPres) : Bool :=
  K.car.fwd false

theorem isoOfBit_false : isoOfBit false = idPath xorPres :=
  rfl

theorem isoOfBit_true : isoOfBit true = negPath :=
  rfl

theorem bitOfIso_isoOfBit (u : Bool) : bitOfIso (isoOfBit u) = u := by
  cases u <;> rfl

/-- `isoOfBit` is injective on `Bool`. -/
theorem isoOfBit_injective {u v : Bool} (h : isoOfBit u = isoOfBit v) : u = v := by
  have hb := congrArg bitOfIso h
  rwa [bitOfIso_isoOfBit, bitOfIso_isoOfBit] at hb

/-- `isoOfBit` transports Boolean `xor` to `compPath` in `WPath xorPres xorPres`. -/
theorem isoOfBit_xor (u v : Bool) :
    isoOfBit (u ^^ v) = compPath (isoOfBit u) (isoOfBit v) := by
  cases u <;> cases v
  · exact (idPath_comp (idPath xorPres)).symm
  · exact (idPath_comp negPath).symm
  · exact (compPath_id negPath).symm
  · apply WitnessedDifference.PresentationIdentity.PresIso.ext
    · funext b; cases b <;> rfl
    · funext r; cases r <;> rfl

/-- Every `isoOfBit u` is self-inverse under `invPath`. -/
theorem isoOfBit_inv (u : Bool) : invPath (isoOfBit u) = isoOfBit u := by
  cases u
  · rfl
  · apply WitnessedDifference.PresentationIdentity.PresIso.ext
    · funext b; cases b <;> rfl
    · funext r; cases r <;> rfl

/-- Forward map of any two-sided bijection is injective. -/
theorem bij_fwd_injective {A B : Type} (e : Bij A B) {x y : A} (h : e.fwd x = e.fwd y) :
    x = y :=
  (e.bwd_fwd x).symm.trans ((congrArg e.bwd h).trans (e.bwd_fwd y))

/-- Exhaustive automorphism classification: every `K : WPath xorPres xorPres` is determined by its
carrier value at `false` via `isoOfBit (K.car.fwd false)`. -/
theorem every_wpath_xorPres_eq_isoOfBit (K : WPath xorPres xorPres) :
    K = isoOfBit (K.car.fwd false) := by
  have hres_false : K.res.fwd false = false :=
    (K.zero_transport false).mp rfl
  have hres_true : K.res.fwd true = true := by
    cases ht : K.res.fwd true
    · exact absurd (bij_fwd_injective K.res (ht.trans hres_false.symm)) Bool.noConfusion
    · rfl
  have hres_id : K.res.fwd = id := by
    funext r
    cases r
    · exact hres_false
    · exact hres_true
  cases h0 : K.car.fwd false
  · have h1 : K.car.fwd true = true := by
      cases ht : K.car.fwd true
      · exact absurd (bij_fwd_injective K.car (ht.trans h0.symm)) Bool.noConfusion
      · rfl
    apply WitnessedDifference.PresentationIdentity.PresIso.ext _ hres_id
    funext b
    cases b
    · exact h0
    · exact h1
  · have h1 : K.car.fwd true = false := by
      cases ht : K.car.fwd true
      · rfl
      · exact absurd (bij_fwd_injective K.car (h0.trans ht.symm)) Bool.noConfusion
    apply WitnessedDifference.PresentationIdentity.PresIso.ext _ hres_id
    funext b
    cases b
    · exact h0
    · exact h1

/-- `bitOfIso` is a group homomorphism from `(WPath xorPres xorPres, compPath)` to `(Bool, xor)`. -/
theorem bitOfIso_compPath (K L : WPath xorPres xorPres) :
    bitOfIso (compPath K L) = (bitOfIso K ^^ bitOfIso L) := by
  let u : Bool := bitOfIso K
  let v : Bool := bitOfIso L
  have hK : K = isoOfBit u := every_wpath_xorPres_eq_isoOfBit K
  have hL : L = isoOfBit v := every_wpath_xorPres_eq_isoOfBit L
  change bitOfIso (compPath K L) = (u ^^ v)
  rw [hK, hL, ← isoOfBit_xor, bitOfIso_isoOfBit]

/-- Composition in `WPath xorPres xorPres` is commutative and involutive. -/
theorem compPath_xorPres_comm_and_self_inv (K L : WPath xorPres xorPres) :
    compPath K L = compPath L K ∧ compPath K K = idPath xorPres := by
  let u : Bool := bitOfIso K
  let v : Bool := bitOfIso L
  have hK : K = isoOfBit u := every_wpath_xorPres_eq_isoOfBit K
  have hL : L = isoOfBit v := every_wpath_xorPres_eq_isoOfBit L
  refine ⟨?_, ?_⟩
  · rw [hK, hL, ← isoOfBit_xor, ← isoOfBit_xor]
    cases u <;> cases v <;> rfl
  · rw [hK, ← isoOfBit_xor]
    cases u <;> rfl

/-- Explicit two-sided bijection `Bij (WPath xorPres xorPres) Bool`. -/
def xorPres_aut_bij_bool : Bij (WPath xorPres xorPres) Bool where
  fwd := bitOfIso
  bwd := isoOfBit
  fwd_bwd := bitOfIso_isoOfBit
  bwd_fwd := fun K => (every_wpath_xorPres_eq_isoOfBit K).symm

/-! ## 2. `Bool`-graded monoidal associators, Mac Lane pentagon, and normalized triangle -/

/-- A `Bool`-graded monoidal associator assigning a presentation 1-path on `xorPres` to each grade
triple `(x, y, z : Bool)`. -/
abbrev MonoidalAssociator : Type := Bool → Bool → Bool → WPath xorPres xorPres

/-- Lift a Boolean three-table `a : Z2Associator.T3` to a `WPath xorPres xorPres`-valued associator. -/
def isoAssociator (a : Z2Associator.T3) : MonoidalAssociator :=
  fun x y z => isoOfBit (a x y z)

/-- Extract the underlying Boolean three-table from any `MonoidalAssociator`. -/
def tableOfAssociator (α : MonoidalAssociator) : Z2Associator.T3 :=
  fun x y z => (α x y z).car.fwd false

/-- Strict identity associator assigning `idPath xorPres` to every grade triple. -/
def strictAssociator : MonoidalAssociator :=
  fun _ _ _ => idPath xorPres

/-- Non-trivial coherent associator lifting `Z2Associator.xyz` (`true` solely at `(true, true, true)`). -/
def xyzAssociator : MonoidalAssociator :=
  isoAssociator Z2Associator.xyz

theorem every_associator_eq_isoAssociator (α : MonoidalAssociator) :
    α = isoAssociator (tableOfAssociator α) := by
  funext x y z
  exact every_wpath_xorPres_eq_isoOfBit (α x y z)

theorem tableOfAssociator_isoAssociator (a : Z2Associator.T3) :
    tableOfAssociator (isoAssociator a) = a := by
  funext x y z
  exact bitOfIso_isoOfBit (a x y z)

/-- Mac Lane's pentagon law in `WPath xorPres xorPres` across all 16 grade quadruples
`(w, x, y, z : Bool)`. -/
def PentagonXor (α : MonoidalAssociator) : Prop :=
  ∀ w x y z : Bool,
    compPath (α (w ^^ x) y z) (α w x (y ^^ z)) =
      compPath (compPath (α x y z) (α w (x ^^ y) z)) (α w x y)

/-- Witnessed 2-path (`WPath2`) formulation of Mac Lane's pentagon law on `xorPres`. -/
def PentagonXor2 (α : MonoidalAssociator) : Prop :=
  ∀ w x y z : Bool,
    Nonempty (WPath2
      (compPath (α (w ^^ x) y z) (α w x (y ^^ z)))
      (compPath (compPath (α x y z) (α w (x ^^ y) z)) (α w x y)))

/-- Normalized Mac Lane triangle law at middle unit grade `false : Bool` (with unitors `idPath xorPres`). -/
def TriangleXor (α : MonoidalAssociator) : Prop :=
  ∀ x z : Bool, α x false z = idPath xorPres

theorem pentagonXor2_iff_pentagonXor (α : MonoidalAssociator) :
    PentagonXor2 α ↔ PentagonXor α := by
  constructor
  · intro h w x y z
    exact (wpath2_nonempty_iff_eq _ _).mp (h w x y z)
  · intro h w x y z
    exact (wpath2_nonempty_iff_eq _ _).mpr (h w x y z)

/-- Diagram-order equivalence: writing the three-step side of Mac Lane's pentagon in categorical
composition order `α w x y` then `α w (x ^^ y) z` then `α x y z` is equivalent to `PentagonXor α`. -/
theorem pentagonXor_iff_diagram_order (α : MonoidalAssociator) :
    PentagonXor α ↔
      ∀ w x y z : Bool,
        compPath (α (w ^^ x) y z) (α w x (y ^^ z)) =
          compPath (compPath (α w x y) (α w (x ^^ y) z)) (α x y z) := by
  have hswap : ∀ A B C : WPath xorPres xorPres,
      compPath (compPath A B) C = compPath (compPath C B) A := by
    intro A B C
    let u : Bool := bitOfIso A
    let v : Bool := bitOfIso B
    let w : Bool := bitOfIso C
    have hA : A = isoOfBit u := every_wpath_xorPres_eq_isoOfBit A
    have hB : B = isoOfBit v := every_wpath_xorPres_eq_isoOfBit B
    have hC : C = isoOfBit w := every_wpath_xorPres_eq_isoOfBit C
    rw [hA, hB, hC, ← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor]
    cases u <;> cases v <;> cases w <;> rfl
  constructor
  · intro h w x y z
    exact (h w x y z).trans (hswap (α x y z) (α w (x ^^ y) z) (α w x y))
  · intro h w x y z
    exact (h w x y z).trans (hswap (α w x y) (α w (x ^^ y) z) (α x y z))

/-- `PentagonXor (isoAssociator a)` is equivalent to `Z2Associator.Coherent a` (`DER-206`). -/
theorem pentagonXor_isoAssociator_iff (a : Z2Associator.T3) :
    PentagonXor (isoAssociator a) ↔ Z2Associator.Coherent a := by
  constructor
  · intro hp w x y z
    have h := hp w x y z
    unfold isoAssociator at h
    rw [← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor] at h
    exact isoOfBit_injective h
  · intro hc w x y z
    unfold isoAssociator
    rw [← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor]
    exact congrArg isoOfBit (hc w x y z)

/-- `TriangleXor (isoAssociator a)` holds iff `a x false z = false` for all `x, z : Bool`. -/
theorem triangleXor_isoAssociator_iff (a : Z2Associator.T3) :
    TriangleXor (isoAssociator a) ↔ ∀ x z : Bool, a x false z = false := by
  constructor
  · intro ht x z
    exact isoOfBit_injective (ht x z)
  · intro ha x z
    unfold isoAssociator
    rw [ha x z]
    rfl

/-- `strictAssociator` satisfies both `PentagonXor` and `TriangleXor`. -/
theorem strictAssociator_pentagon_and_triangle :
    PentagonXor strictAssociator ∧ TriangleXor strictAssociator :=
  ⟨(pentagonXor_isoAssociator_iff Z2Associator.zeroTable).mpr
     Z2Associator.coherent_add_needs_hyps.1,
   fun _ _ => rfl⟩

/-- `xyzAssociator` satisfies **both** Mac Lane's `PentagonXor` and normalized `TriangleXor`. -/
theorem xyzAssociator_pentagon_and_triangle :
    PentagonXor xyzAssociator ∧ TriangleXor xyzAssociator := by
  refine ⟨(pentagonXor_isoAssociator_iff Z2Associator.xyz).mpr Z2Associator.xyz_coherent, ?_⟩
  refine (triangleXor_isoAssociator_iff Z2Associator.xyz).mpr ?_
  intro x z
  cases x <;> cases z <;> rfl

/-- Exhaustive finite core over all 256 Boolean three-tables: the sole tables satisfying both
five-term coherence and middle-unit normalization `a x false z = false` are `zeroTable` and `xyz`. -/
theorem coherent_and_normalized_vals (v0 v1 v2 v3 v4 v5 v6 v7 : Bool) :
    Z2Associator.Coherent (Z2Associator.ofVals3 v0 v1 v2 v3 v4 v5 v6 v7) →
    (∀ x z : Bool, Z2Associator.ofVals3 v0 v1 v2 v3 v4 v5 v6 v7 x false z = false) →
    (∀ x y z : Bool, Z2Associator.ofVals3 v0 v1 v2 v3 v4 v5 v6 v7 x y z = false) ∨
    (∀ x y z : Bool, Z2Associator.ofVals3 v0 v1 v2 v3 v4 v5 v6 v7 x y z = Z2Associator.xyz x y z) := by
  unfold Z2Associator.Coherent
  revert v0 v1 v2 v3 v4 v5 v6 v7
  decide

/-- Classification of normalized coherent `Bool`-graded associators: `α` satisfies both
`PentagonXor α` and `TriangleXor α` if and only if `α = strictAssociator` or `α = xyzAssociator`. -/
theorem pentagonXor_and_triangleXor_iff_strict_or_xyz (α : MonoidalAssociator) :
    (PentagonXor α ∧ TriangleXor α) ↔ (α = strictAssociator ∨ α = xyzAssociator) := by
  constructor
  · rintro ⟨hp, ht⟩
    let a := tableOfAssociator α
    have hα : α = isoAssociator a := every_associator_eq_isoAssociator α
    have hc : Z2Associator.Coherent a :=
      (pentagonXor_isoAssociator_iff a).mp (hα ▸ hp)
    have hn : ∀ x z : Bool, a x false z = false :=
      (triangleXor_isoAssociator_iff a).mp (hα ▸ ht)
    rw [Z2Associator.t3_eta a] at hc hn
    rcases coherent_and_normalized_vals _ _ _ _ _ _ _ _ hc hn with hzero | hxyz
    · left
      rw [hα]
      funext x y z
      have hz : a x y z = false := by
        have heta := congrFun (congrFun (congrFun (Z2Associator.t3_eta a) x) y) z
        exact heta.trans (hzero x y z)
      exact congrArg isoOfBit hz
    · right
      rw [hα]
      funext x y z
      have hx : a x y z = Z2Associator.xyz x y z := by
        have heta := congrFun (congrFun (congrFun (Z2Associator.t3_eta a) x) y) z
        exact heta.trans (hxyz x y z)
      exact congrArg isoOfBit hx
  · rintro (rfl | rfl)
    · exact strictAssociator_pentagon_and_triangle
    · exact xyzAssociator_pentagon_and_triangle

/-! ## 3. Monoidal rebracketing, `Z2Associator.cob`, and readout-changing strictification obstruction -/

/-- A monoidal rebracketing equivalence (tensorator `rebracket x y : WPath xorPres xorPres`) from
source associator `α` to target associator `β`, obeying Mac Lane's monoidal functor hexagon. -/
structure MonoidalRebracket (α β : MonoidalAssociator) : Type where
  rebracket : Bool → Bool → WPath xorPres xorPres
  hexagon : ∀ x y z : Bool,
    compPath (compPath (rebracket x y) (rebracket (x ^^ y) z)) (β x y z) =
      compPath (α x y z) (compPath (rebracket y z) (rebracket x (y ^^ z)))

/-- Action of a two-argument rebracketing table `rebracket : Bool → Bool → WPath xorPres xorPres`
on an associator `α`. -/
def rebracketAssociator (rebracket : Bool → Bool → WPath xorPres xorPres)
    (α : MonoidalAssociator) : MonoidalAssociator :=
  fun x y z =>
    compPath (α x y z)
      (compPath (compPath (compPath (rebracket y z) (rebracket (x ^^ y) z))
        (rebracket x (y ^^ z))) (rebracket x y))

/-- An associator `α` is strictifiable when some `MonoidalRebracket α strictAssociator` exists. -/
def Strictifiable (α : MonoidalAssociator) : Prop :=
  Nonempty (MonoidalRebracket α strictAssociator)

/-- Concrete carrier-action parity readout comparing the action of `α` on `false` at `(true, true, true)`
and `(true, false, true)`. -/
def monoidalParityReadout (α : MonoidalAssociator) : Bool :=
  xor ((α true true true).car.fwd false) ((α true false true).car.fwd false)

theorem monoidalParityReadout_eq_inv (α : MonoidalAssociator) :
    monoidalParityReadout α = Z2Associator.inv (tableOfAssociator α) :=
  rfl

/-- Boolean algebraic rearrangement solving the monoidal functor hexagon in `Z/2`. -/
theorem bool_hexagon_solve (p q r s a b : Bool)
    (h : ((s ^^ q) ^^ b) = (a ^^ (p ^^ r))) :
    a = (b ^^ (((p ^^ q) ^^ r) ^^ s)) := by
  revert h p q r s a b
  decide

/-- Any `M : MonoidalRebracket α β` relates the bit tables of `α` and `β` by `Z2Associator.cob b`
where `b x y := (M.rebracket x y).car.fwd false`. -/
theorem monoidalRebracket_table_eq_xor_cob {α β : MonoidalAssociator}
    (M : MonoidalRebracket α β) (x y z : Bool) :
    tableOfAssociator α x y z =
      xor (tableOfAssociator β x y z)
        (Z2Associator.cob (fun u v => (M.rebracket u v).car.fwd false) x y z) := by
  have hhex := congrArg bitOfIso (M.hexagon x y z)
  rw [bitOfIso_compPath, bitOfIso_compPath, bitOfIso_compPath, bitOfIso_compPath] at hhex
  exact bool_hexagon_solve
    ((M.rebracket y z).car.fwd false)
    ((M.rebracket (x ^^ y) z).car.fwd false)
    ((M.rebracket x (y ^^ z)).car.fwd false)
    ((M.rebracket x y).car.fwd false)
    (tableOfAssociator α x y z)
    (tableOfAssociator β x y z)
    hhex

/-- Any monoidal equivalence `M : MonoidalRebracket α strictAssociator` expresses `α` directly as
`isoOfBit (Z2Associator.cob b x y z)` for `b x y := (M.rebracket x y).car.fwd false`. -/
theorem monoidalRebracket_to_strict_eq_cob {α : MonoidalAssociator}
    (M : MonoidalRebracket α strictAssociator) (x y z : Bool) :
    α x y z = isoOfBit (Z2Associator.cob (fun u v => (M.rebracket u v).car.fwd false) x y z) := by
  have htab := monoidalRebracket_table_eq_xor_cob M x y z
  change (α x y z).car.fwd false =
    xor false (Z2Associator.cob (fun u v => (M.rebracket u v).car.fwd false) x y z) at htab
  rw [Bool.false_xor] at htab
  calc α x y z = isoOfBit ((α x y z).car.fwd false) := every_wpath_xorPres_eq_isoOfBit (α x y z)
    _ = isoOfBit (Z2Associator.cob (fun u v => (M.rebracket u v).car.fwd false) x y z) := by
          rw [htab]

/-- Every two-table `b : Z2Associator.T2` induces a `MonoidalRebracket` from
`isoAssociator (Z2Associator.cob b)` to `strictAssociator`. -/
def cobRebracketToStrict (b : Z2Associator.T2) :
    MonoidalRebracket (isoAssociator (Z2Associator.cob b)) strictAssociator where
  rebracket x y := isoOfBit (b x y)
  hexagon x y z := by
    change compPath (compPath (isoOfBit (b x y)) (isoOfBit (b (x ^^ y) z))) (isoOfBit false) =
      compPath (isoOfBit (Z2Associator.cob b x y z))
        (compPath (isoOfBit (b y z)) (isoOfBit (b x (y ^^ z))))
    rw [← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor]
    apply congrArg isoOfBit
    unfold Z2Associator.cob
    cases b x y <;> cases b (x ^^ y) z <;> cases b y z <;> cases b x (y ^^ z) <;> rfl

/-- `isoAssociator a` is strictifiable iff `a` is a coboundary in `Z2Associator`. -/
theorem strictifiable_isoAssociator_iff_isCoboundary (a : Z2Associator.T3) :
    Strictifiable (isoAssociator a) ↔ Z2Associator.IsCoboundary a := by
  constructor
  · rintro ⟨M⟩
    refine ⟨fun u v => (M.rebracket u v).car.fwd false, fun x y z => ?_⟩
    exact isoOfBit_injective (monoidalRebracket_to_strict_eq_cob M x y z)
  · rintro ⟨b, hb⟩
    have heq : isoAssociator a = isoAssociator (Z2Associator.cob b) := by
      funext x y z
      exact congrArg isoOfBit (hb x y z)
    rw [heq]
    exact ⟨cobRebracketToStrict b⟩

/-- `monoidalParityReadout` vanishes on `strictAssociator`. -/
theorem monoidalParityReadout_strictAssociator :
    monoidalParityReadout strictAssociator = false :=
  rfl

/-- `monoidalParityReadout` evaluates to `true` on `xyzAssociator`. -/
theorem monoidalParityReadout_xyzAssociator :
    monoidalParityReadout xyzAssociator = true :=
  rfl

/-- `monoidalParityReadout` is invariant under every `MonoidalRebracket α β`. -/
theorem monoidalParityReadout_rebracket_eq {α β : MonoidalAssociator}
    (M : MonoidalRebracket α β) :
    monoidalParityReadout α = monoidalParityReadout β := by
  let b : Z2Associator.T2 := fun u v => (M.rebracket u v).car.fwd false
  have htab : tableOfAssociator α = fun x y z => tableOfAssociator β x y z ^^ Z2Associator.cob b x y z := by
    funext x y z
    exact monoidalRebracket_table_eq_xor_cob M x y z
  rw [monoidalParityReadout_eq_inv α, monoidalParityReadout_eq_inv β, htab,
      Z2Associator.inv_add, Z2Associator.cob_inv b, Bool.xor_false]

/-- `monoidalParityReadout` is also invariant under `rebracketAssociator` for every two-argument
table `rebracket : Bool → Bool → WPath xorPres xorPres`. -/
theorem monoidalParityReadout_rebracketAssociator_eq
    (rebracket : Bool → Bool → WPath xorPres xorPres) (α : MonoidalAssociator) :
    monoidalParityReadout (rebracketAssociator rebracket α) = monoidalParityReadout α := by
  let b : Z2Associator.T2 := fun u v => (rebracket u v).car.fwd false
  have htab :
      tableOfAssociator (rebracketAssociator rebracket α) =
        fun x y z => tableOfAssociator α x y z ^^ Z2Associator.cob b x y z := by
    funext x y z
    change bitOfIso (rebracketAssociator rebracket α x y z) =
      (tableOfAssociator α x y z ^^ Z2Associator.cob b x y z)
    unfold rebracketAssociator
    rw [bitOfIso_compPath, bitOfIso_compPath, bitOfIso_compPath, bitOfIso_compPath]
    rfl
  rw [monoidalParityReadout_eq_inv (rebracketAssociator rebracket α),
      monoidalParityReadout_eq_inv α, htab, Z2Associator.inv_add,
      Z2Associator.cob_inv b, Bool.xor_false]

/-- `xyzAssociator` is not strictifiable by any monoidal rebracketing `b`. -/
theorem xyzAssociator_not_strictifiable :
    ¬ Strictifiable xyzAssociator := by
  rintro ⟨M⟩
  have heq := monoidalParityReadout_rebracket_eq M
  rw [monoidalParityReadout_xyzAssociator, monoidalParityReadout_strictAssociator] at heq
  exact Bool.noConfusion heq

/-- Any strictifiable associator `β` has `monoidalParityReadout β = false` and therefore differs in
`monoidalParityReadout` from `xyzAssociator`: no strictification of `xyzAssociator` exists without
changing `monoidalParityReadout`. -/
theorem strictification_must_change_readout (β : MonoidalAssociator)
    (hβ : Strictifiable β) :
    monoidalParityReadout β = false ∧
    monoidalParityReadout β ≠ monoidalParityReadout xyzAssociator := by
  obtain ⟨M⟩ := hβ
  have hfalse : monoidalParityReadout β = false :=
    (monoidalParityReadout_rebracket_eq M).trans monoidalParityReadout_strictAssociator
  refine ⟨hfalse, ?_⟩
  rw [hfalse, monoidalParityReadout_xyzAssociator]
  exact Bool.false_ne_true

/-- Coherent monoidal associator dichotomy (`DER-206` lifted to `WPath xorPres xorPres`): every
`PentagonXor` associator `α` is either strictifiable (`monoidalParityReadout α = false`) or
monoidally equivalent to `xyzAssociator` (`monoidalParityReadout α = true`). -/
theorem pentagonXor_dichotomy (α : MonoidalAssociator) (hα : PentagonXor α) :
    (monoidalParityReadout α = false ∧ Strictifiable α) ∨
    (monoidalParityReadout α = true ∧ Nonempty (MonoidalRebracket α xyzAssociator)) := by
  have ha : Z2Associator.Coherent (tableOfAssociator α) := by
    have hα' : PentagonXor (isoAssociator (tableOfAssociator α)) :=
      every_associator_eq_isoAssociator α ▸ hα
    exact (pentagonXor_isoAssociator_iff (tableOfAssociator α)).mp hα'
  cases hread : monoidalParityReadout α with
  | false =>
      left
      refine ⟨rfl, ?_⟩
      have hcob : Z2Associator.IsCoboundary (tableOfAssociator α) :=
        Z2Associator.coherent_inv_zero_coboundary (tableOfAssociator α) ha hread
      have hstr : Strictifiable (isoAssociator (tableOfAssociator α)) :=
        (strictifiable_isoAssociator_iff_isCoboundary (tableOfAssociator α)).mpr hcob
      exact (every_associator_eq_isoAssociator α).symm ▸ hstr
  | true =>
      right
      refine ⟨rfl, ?_⟩
      have hsum_coh : Z2Associator.Coherent (fun x y z => tableOfAssociator α x y z ^^ Z2Associator.xyz x y z) :=
        Z2Associator.coherent_add _ _ ha Z2Associator.xyz_coherent
      have hsum_inv : Z2Associator.inv (fun x y z => tableOfAssociator α x y z ^^ Z2Associator.xyz x y z) = false := by
        rw [Z2Associator.inv_add, ← monoidalParityReadout_eq_inv α, hread, Z2Associator.xyz_inv]
        rfl
      obtain ⟨b, hb⟩ := Z2Associator.coherent_inv_zero_coboundary _ hsum_coh hsum_inv
      refine ⟨{ rebracket := fun x y => isoOfBit (b x y), hexagon := ?_ }⟩
      intro x y z
      have hxyz := hb x y z
      rw [every_associator_eq_isoAssociator α]
      unfold xyzAssociator isoAssociator
      rw [← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor, ← isoOfBit_xor]
      apply congrArg isoOfBit
      have hsolve : ∀ t x0 p q r s : Bool,
          (t ^^ x0) = (((p ^^ q) ^^ r) ^^ s) →
          ((s ^^ q) ^^ x0) = (t ^^ (p ^^ r)) := by decide
      exact hsolve
        (tableOfAssociator α x y z)
        (Z2Associator.xyz x y z)
        (b y z) (b (x ^^ y) z) (b x (y ^^ z)) (b x y)
        hxyz

/-- Negative control (`ownNegAssociator`): vanishing `monoidalParityReadout` alone does not suffice
for strictifiability when `PentagonXor` fails. -/
theorem ownNegAssociator_readout_false_not_pentagon_not_strictifiable :
    monoidalParityReadout (isoAssociator Z2Associator.ownNeg) = false ∧
    ¬ PentagonXor (isoAssociator Z2Associator.ownNeg) ∧
    ¬ Strictifiable (isoAssociator Z2Associator.ownNeg) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hp
    exact Z2Associator.own_neg_not_coherent
      ((pentagonXor_isoAssociator_iff Z2Associator.ownNeg).mp hp)
  · intro hs
    exact Z2Associator.own_neg_not_coboundary.2
      ((strictifiable_isoAssociator_iff_isCoboundary Z2Associator.ownNeg).mp hs)

end WitnessedDifference.MonoidalAssociatorObstruction
