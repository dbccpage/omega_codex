import FamilyClosureNaturality

/-!
# Identity of presentations: record laws, and univalence relative to the host

New statements for rung 6 of the Codex spine ("Identity of presentations"; exit test: a
univalence statement for finite presentations, or a recorded obstruction to one). Nothing is
copied from a legacy repository. The objects are those of
`WitnessedDifference.FamilyClosureNaturality` (DER-130): `DiffObs`, `Bij`, `PresIso` with
`refl`, `symm`, `trans`, `mapPair`. The owed item OWE-30 (legacy `19L57G1@217130a`,
`research/closed_family/CLAIM_LEDGER.md`, row CF-18, first part) asks for the record-level laws
on `PresIso`; Section 1 states them.

Layer: formal distinction. Every statement is about Lean records; none is an operational
specification or a performed witnessing.

Section 1 (DER-700). A bijection is fixed by its forward map (`Bij.ext`); a presentation
isomorphism is fixed by its two forward maps (`PresIso.ext`). From this, as equalities of
records: `trans` is associative (`PresIso.trans_assoc`), `refl` is a unit on both sides
(`PresIso.refl_trans`, `PresIso.trans_refl`), `symm` is an inverse on both sides
(`PresIso.trans_symm`, `PresIso.symm_trans`), and `symm` is an involution
(`PresIso.symm_symm`). The pair map does not fix the record: `offImage_pair_maps_equal` and
`offImage_records_differ` give two automorphisms of one observer with equal pair maps that are
different records, because the readout bijection is free off the image of `delta`.

Section 2 (DER-701). Univalence, relative to the host's identity type. `PresIso.ofEq` turns
an equality of observers into an isomorphism. Lean's equality has at most one proof, so
`ofEq` is never more than one-to-one; it is onto the automorphisms of `P` exactly when `P`
has no automorphism but `refl` (`univalent_at_iff_rigid`). The observer `xorObs` on `Bool`
has the automorphism `negIso` (negate the carrier, keep the readout), which is not `refl`
(`negIso_ne_refl`), so not every automorphism there comes from a Lean equality
(`xorObs_aut_not_from_host_eq`). This is a limit of the host's identity type, not a statement
about the Codex: a host whose identity types are univalent (the planned Cubical Agda track,
OWE-350) is where the untruncated form is to be stated. The truncated form holds here:
bundled presentations `Pres` (carrier and readout types vary) under the relation "some
isomorphism exists" form a setoid (`isoSetoid`); in the quotient two presentations are equal
exactly when they are isomorphic (`identify_iff_iso`); any reading that takes equal values
on isomorphic presentations factors through the quotient (`reading_factors`), and uniquely
(`reading_factor_unique`). What the quotient keeps is whether an isomorphism exists; it
forgets which one, and `xorObs` shows there is a real choice to forget
(`truncation_forgets_choice`).

Admissions: Lean 4.33 core as host (S0). `funext` (via `Quot.sound`) is used in Section 1;
`propext` and `Quot.sound` in Section 2. Carriers are `Type` (monomorphic, as in DER-130);
bundled presentations live in `Type 1`. No decision procedure for "isomorphic" is stated
here; for finite carriers it is a search over bijections, carried by the Rust census in
`code/rust/src/presentation_identity.rs`.
-/

namespace WitnessedDifference.PresentationIdentity

open WitnessedDifference.FamilyClosureNaturality

variable {A B X R X' R' X'' R'' X''' R''' : Type}

/-! ## 1. Record laws (DER-700, discharging OWE-30) -/

/-- The backward map of a bijection is fixed by its forward map. -/
theorem Bij.bwd_eq_of_fwd_eq {e f : Bij A B} (h : e.fwd = f.fwd) : e.bwd = f.bwd := by
  funext j
  have h1 : e.fwd (f.bwd j) = j := by rw [h]; exact f.fwd_bwd j
  calc e.bwd j = e.bwd (e.fwd (f.bwd j)) := by rw [h1]
    _ = f.bwd j := e.bwd_fwd _

/-- Two bijections with the same forward map are the same record. -/
theorem Bij.ext {e f : Bij A B} (h : e.fwd = f.fwd) : e = f := by
  have hb := Bij.bwd_eq_of_fwd_eq h
  cases e; cases f
  cases h; cases hb
  rfl

/-- Two presentation isomorphisms with the same carrier map and the same readout map are the
same record. -/
theorem PresIso.ext {P : DiffObs X R} {Q : DiffObs X' R'} {K L : PresIso P Q}
    (hc : K.car.fwd = L.car.fwd) (hr : K.res.fwd = L.res.fwd) : K = L := by
  have hc' := Bij.ext hc
  have hr' := Bij.ext hr
  cases K; cases L
  cases hc'; cases hr'
  rfl

theorem PresIso.trans_assoc {P : DiffObs X R} {Q : DiffObs X' R'} {W : DiffObs X'' R''}
    {V : DiffObs X''' R'''} (K : PresIso P Q) (L : PresIso Q W) (M : PresIso W V) :
    (K.trans L).trans M = K.trans (L.trans M) :=
  PresIso.ext rfl rfl

theorem PresIso.refl_trans {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    (PresIso.refl P).trans K = K :=
  PresIso.ext rfl rfl

theorem PresIso.trans_refl {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    K.trans (PresIso.refl Q) = K :=
  PresIso.ext rfl rfl

theorem PresIso.trans_symm {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    K.trans K.symm = PresIso.refl P :=
  PresIso.ext (funext fun t => K.car.bwd_fwd t) (funext fun w => K.res.bwd_fwd w)

theorem PresIso.symm_trans {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    K.symm.trans K = PresIso.refl Q :=
  PresIso.ext (funext fun t => K.car.fwd_bwd t) (funext fun w => K.res.fwd_bwd w)

theorem PresIso.symm_symm {P : DiffObs X R} {Q : DiffObs X' R'} (K : PresIso P Q) :
    K.symm.symm = K :=
  PresIso.ext rfl rfl

/-! ### The pair map does not fix the record -/

/-- A readout with a value outside the image of `delta`: one carrier point, readouts
`Bool × Bool`, `delta` always `(false, false)`, zero means first component `false`. -/
def offImageObs : DiffObs Unit (Bool × Bool) where
  delta _ _ := (false, false)
  Zero v := v.1 = false
  zero_refl _ := rfl
  zero_symm h := h
  zero_trans h _ := h

/-- Swap `(true, false)` and `(true, true)`; fix the rest. -/
def swapHigh (v : Bool × Bool) : Bool × Bool := (v.1, if v.1 then !v.2 else v.2)

theorem swapHigh_swapHigh (v : Bool × Bool) : swapHigh (swapHigh v) = v := by
  cases v with | mk a b => cases a <;> cases b <;> rfl

/-- The automorphism of `offImageObs` that swaps the two readouts off the image. -/
def offImageSwap : PresIso offImageObs offImageObs where
  car := Bij.rfl' Unit
  res := ⟨swapHigh, swapHigh, swapHigh_swapHigh, swapHigh_swapHigh⟩
  delta_transport _ _ := rfl
  zero_transport w := by
    cases w with | mk a b => cases a <;> cases b <;> exact Iff.rfl

theorem offImage_pair_maps_equal (u : NonZeroPair offImageObs) :
    offImageSwap.mapPair u = (PresIso.refl offImageObs).mapPair u :=
  Subtype.ext rfl

theorem offImage_records_differ : offImageSwap ≠ PresIso.refl offImageObs := by
  intro h
  have h2 := congrArg (fun K : PresIso offImageObs offImageObs => K.res.fwd (true, false)) h
  exact absurd h2 (by decide)

/-- An active observer whose readout always has second coordinate `none`. -/
def activeOffImageObs : DiffObs Bool (Bool × Option Bool) where
  delta x y := (xor x y, none)
  Zero v := v.1 = false
  zero_refl := by decide
  zero_symm := by decide
  zero_trans := by decide

def flipUnused (v : Bool × Option Bool) : Bool × Option Bool :=
  (v.1, v.2.map Bool.not)

theorem flipUnused_twice (v : Bool × Option Bool) : flipUnused (flipUnused v) = v := by
  obtain ⟨b, _ | c⟩ := v
  · rfl
  · cases c <;> rfl

def activeOffImageSwap : PresIso activeOffImageObs activeOffImageObs where
  car := Bij.rfl' Bool
  res := ⟨flipUnused, flipUnused, flipUnused_twice, flipUnused_twice⟩
  delta_transport _ _ := rfl
  zero_transport _ := Iff.rfl

/-- An explicit admissible pair rules out vacuity. Every admissible pair has
the same image under the two automorphisms, although their residual maps differ. -/
theorem active_off_image_separation :
    Nonempty (NonZeroPair activeOffImageObs) ∧
    (∀ p : NonZeroPair activeOffImageObs,
      activeOffImageSwap.mapPair p = (PresIso.refl activeOffImageObs).mapPair p) ∧
    activeOffImageSwap ≠ PresIso.refl activeOffImageObs := by
  refine ⟨⟨⟨(false, true), by change (true : Bool) ≠ false; decide⟩⟩, fun _ => Subtype.ext rfl, ?_⟩
  intro h
  have eq := congrArg (fun F : PresIso activeOffImageObs activeOffImageObs =>
    F.res.fwd (true, some false)) h
  exact (by decide : (true, some true) ≠ (true, some false)) eq

/-! ## 2. Univalence relative to the host's identity type (DER-701) -/

/-- An equality of observers on the same types gives an isomorphism. -/
def PresIso.ofEq {P Q : DiffObs X R} (h : P = Q) : PresIso P Q := h ▸ PresIso.refl P

theorem PresIso.ofEq_rfl (P : DiffObs X R) : PresIso.ofEq (rfl : P = P) = PresIso.refl P := rfl

/-- `ofEq` is one-to-one: an equality has at most one proof. -/
theorem ofEq_injective {P Q : DiffObs X R} (h1 h2 : P = Q) :
    PresIso.ofEq h1 = PresIso.ofEq h2 → h1 = h2 :=
  fun _ => rfl

/-- Univalence at `P`, in its untruncated form: every automorphism of `P` comes from an
equality `P = P`. It holds exactly when `refl` is the only automorphism. -/
theorem univalent_at_iff_rigid (P : DiffObs X R) :
    (∀ K : PresIso P P, ∃ h : P = P, PresIso.ofEq h = K) ↔
      (∀ K : PresIso P P, K = PresIso.refl P) := by
  constructor
  · intro hs K
    obtain ⟨h, hK⟩ := hs K
    cases h
    exact hK.symm
  · intro hr K
    exact ⟨rfl, (hr K).symm⟩

/-- The observer `xor` on `Bool`, zero meaning `false`. -/
def xorObs : DiffObs Bool Bool where
  delta t k := xor t k
  Zero v := v = false
  zero_refl t := by cases t <;> rfl
  zero_symm {t k} h := by cases t <;> cases k <;> first | rfl | exact h
  zero_trans {t k z} h1 h2 := by
    cases t <;> cases k <;> cases z <;> first | rfl | exact h1 | exact h2

/-- Negate the carrier, keep the readout: an automorphism of `xorObs`. -/
def negIso : PresIso xorObs xorObs where
  car := ⟨fun b => !b, fun b => !b, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  res := Bij.rfl' Bool
  delta_transport t k := by cases t <;> cases k <;> rfl
  zero_transport _ := Iff.rfl

theorem negIso_ne_refl : negIso ≠ PresIso.refl xorObs := by
  intro h
  have h2 := congrArg (fun K : PresIso xorObs xorObs => K.car.fwd true) h
  exact absurd h2 (by decide)

/-- Not every automorphism of `xorObs` comes from a Lean equality. A limit of the host's
identity type (at most one proof of `xorObs = xorObs`); the untruncated form is owed to a
univalent host (OWE-350). -/
theorem xorObs_aut_not_from_host_eq :
    ¬ (∀ K : PresIso xorObs xorObs, ∃ h : xorObs = xorObs, PresIso.ofEq h = K) := by
  intro hs
  exact negIso_ne_refl (((univalent_at_iff_rigid xorObs).mp hs) negIso)

/-! ### The truncated form: identify isomorphic presentations -/

/-- A presentation with its carrier and readout types. -/
structure Pres : Type 1 where
  X : Type
  R : Type
  obs : DiffObs X R

/-- Two bundled presentations are isomorphic when some presentation isomorphism exists. -/
def Iso (A B : Pres) : Prop := Nonempty (PresIso A.obs B.obs)

theorem iso_refl (A : Pres) : Iso A A := ⟨PresIso.refl A.obs⟩

theorem iso_symm {A B : Pres} : Iso A B → Iso B A := fun ⟨K⟩ => ⟨K.symm⟩

theorem iso_trans {A B C : Pres} : Iso A B → Iso B C → Iso A C :=
  fun ⟨K⟩ ⟨L⟩ => ⟨K.trans L⟩

instance isoSetoid : Setoid Pres where
  r := Iso
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

/-- Presentations up to isomorphism. -/
def PresClass : Type 1 := Quotient isoSetoid

def PresClass.mk (A : Pres) : PresClass := Quotient.mk isoSetoid A

/-- Truncated univalence: in the quotient, equal is the same as isomorphic. -/
theorem identify_iff_iso (A B : Pres) : PresClass.mk A = PresClass.mk B ↔ Iso A B :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- A reading that agrees on isomorphic presentations factors through the quotient. -/
def readingOn {α : Sort _} (f : Pres → α) (hf : ∀ A B, Iso A B → f A = f B) :
    PresClass → α :=
  Quotient.lift f hf

theorem reading_factors {α : Sort _} (f : Pres → α) (hf : ∀ A B, Iso A B → f A = f B)
    (A : Pres) : readingOn f hf (PresClass.mk A) = f A := rfl

theorem reading_factor_unique {α : Sort _} (f : Pres → α) (hf : ∀ A B, Iso A B → f A = f B)
    (g : PresClass → α) (hg : ∀ A, g (PresClass.mk A) = f A) : g = readingOn f hf := by
  funext c
  induction c using Quotient.inductionOn with
  | h A => exact hg A

/-- The truncation forgets a real choice: `xorObs` has two different automorphisms, both
sent to the one fact `Iso ⟨Bool, Bool, xorObs⟩ ⟨Bool, Bool, xorObs⟩`. -/
theorem truncation_forgets_choice :
    ∃ K L : PresIso xorObs xorObs, K ≠ L :=
  ⟨negIso, PresIso.refl xorObs, negIso_ne_refl⟩

end WitnessedDifference.PresentationIdentity
