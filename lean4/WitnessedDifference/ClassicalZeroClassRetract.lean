import WitnessedDifference.CechContextCohomology
import WitnessedDifference.LocalGlobalObstructionSchema

/-!
# ClassicalZeroClassRetract: Contextuality as nonzero H1Z2 class and the classical sector as idempotent Z/2-linear zero-class retraction (DER-14603)

Layer: formal distinction and algebraic cochain decomposition over finite `Bool` (`xor`) systems.
Nothing here is a physical measurement claim or a continuum hidden-variable theorem.

Context (`R4`, Stage 6 Problem 4):
1. **Constructive `ClassicalRetraction sys` on `Z2CochainSystem`:**
   - Given `sys : Z2CochainSystem`, a `ClassicalRetraction sys` supplies a section map
     `sectionOf : (Fin sys.numCtxs → Bool) → (Fin sys.numVars → Bool)` such that
     `retractTarget t := sys.d0Mod2 (sectionOf t)` fixes every coboundary `sys.d0Mod2 x` and
     preserves bitwise `xor` (`retractTarget_xor`).
   - General properties established constructively in `S0_lean_core_host`:
     - `retractTarget_idem : R.retractTarget (R.retractTarget t) = R.retractTarget t`,
     - `retractTarget_glues : ∃ x, sys.d0Mod2 x = R.retractTarget t`,
     - `classZ2_retractTarget_zero : classZ2 sys (R.retractTarget t) = zeroClassZ2 sys`,
     - `retractTarget_eq_self_iff_class_zero : R.retractTarget t = t ↔ classZ2 sys t = zeroClassZ2 sys`,
     - `contextualDefect_nonzero_iff_contextual : (∃ i, (R.retractTarget t i ^^ t i) = true) ↔ classZ2 sys t ≠ zeroClassZ2 sys`,
     - `retractTarget_eq_self_iff_globalExists : R.retractTarget t = t ↔ (contextualityInstance sys t).GlobalExists`.
2. **Explicit `ClassicalRetraction` instances across all three `DER-116` / `DER-14501` benchmarks:**
   - `mpRetraction` on Mermin-Peres (`9` vars, `6` ctxs): single-context defect at `5` on `mpTarget`,
     zero defect on `mpEvenTarget`;
   - `ghzRetraction` on GHZ (`6` vars, `4` ctxs): single-context defect at `3` on `ghzTarget`,
     zero defect on `ghzFlippedTarget`;
   - `speckerRetraction` on 3-window Specker (`3` vars, `3` ctxs): single-context defect at `2` on
     `speckerTarget` and `speckerAllOddTarget`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.ClassicalZeroClassRetract

open WitnessedDifference.CechContextCohomology
open WitnessedDifference.LocalGlobalObstructionSchema

/-! ## 1. Constructive `ClassicalRetraction` and fixed-point classical characterization -/

/-- Constructive `Z/2`-linear zero-class retraction on a finite `Z2CochainSystem`. -/
structure ClassicalRetraction (sys : Z2CochainSystem) where
  sectionOf : (Fin sys.numCtxs → Bool) → (Fin sys.numVars → Bool)
  fixes_coboundary :
    ∀ x : Fin sys.numVars → Bool, sys.d0Mod2 (sectionOf (sys.d0Mod2 x)) = sys.d0Mod2 x
  retract_xor_law :
    ∀ (t1 t2 : Fin sys.numCtxs → Bool) (j : Fin sys.numCtxs),
      sys.d0Mod2 (sectionOf (fun k => t1 k ^^ t2 k)) j =
        (sys.d0Mod2 (sectionOf t1) j ^^ sys.d0Mod2 (sectionOf t2) j)

namespace ClassicalRetraction

/-- Retract any 1-cochain target `t` onto the coboundary subspace `im(sys.d0Mod2)`. -/
def retractTarget {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) : Fin sys.numCtxs → Bool :=
  sys.d0Mod2 (R.sectionOf t)

/-- Residual contextual defect 1-cochain `retractTarget t ^^ t`. -/
def contextualDefect {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) : Fin sys.numCtxs → Bool :=
  fun i => R.retractTarget t i ^^ t i

end ClassicalRetraction

theorem retractTarget_xor {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t1 t2 : Fin sys.numCtxs → Bool) (j : Fin sys.numCtxs) :
    R.retractTarget (fun k => t1 k ^^ t2 k) j =
      (R.retractTarget t1 j ^^ R.retractTarget t2 j) :=
  R.retract_xor_law t1 t2 j

theorem retractTarget_zero {sys : Z2CochainSystem} (R : ClassicalRetraction sys) :
    R.retractTarget (fun _ => false) = (fun _ => false) := by
  funext j
  have h := retractTarget_xor R (fun _ => false) (fun _ => false) j
  have hff : (fun _ : Fin sys.numCtxs => false ^^ false) = (fun _ => false) := rfl
  rw [hff] at h
  cases hb : R.retractTarget (fun _ => false) j with
  | false => rfl
  | true => rw [hb] at h; exact Bool.noConfusion h

/-- `retractTarget` is idempotent. -/
theorem retractTarget_idem {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) :
    R.retractTarget (R.retractTarget t) = R.retractTarget t :=
  R.fixes_coboundary (R.sectionOf t)

/-- Every retracted target admits the constructive global valuation `R.sectionOf t`. -/
theorem retractTarget_glues {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) :
    ∃ x : Fin sys.numVars → Bool, sys.d0Mod2 x = R.retractTarget t :=
  ⟨R.sectionOf t, rfl⟩

/-- Every retracted target lies in the zero cohomology class `zeroClassZ2 sys`. -/
theorem classZ2_retractTarget_zero {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) :
    classZ2 sys (R.retractTarget t) = zeroClassZ2 sys :=
  (glues_iff_class_zero sys (R.retractTarget t)).mp (retractTarget_glues R t)

/-- Classical targets (`classZ2 sys t = zeroClassZ2 sys`) are precisely the fixed points of
`retractTarget`. -/
theorem retractTarget_eq_self_iff_class_zero {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) :
    R.retractTarget t = t ↔ classZ2 sys t = zeroClassZ2 sys := by
  constructor
  · intro hfix
    rw [← hfix]
    exact classZ2_retractTarget_zero R t
  · intro hcls
    obtain ⟨x, hx⟩ := (glues_iff_class_zero sys t).mpr hcls
    rw [← hx]
    exact R.fixes_coboundary x

/-- Removing `retractTarget t` preserves the cohomology class `[t]` in `H1Z2 sys`. -/
theorem classZ2_contextualDefect_eq {sys : Z2CochainSystem} (R : ClassicalRetraction sys)
    (t : Fin sys.numCtxs → Bool) :
    classZ2 sys (R.contextualDefect t) = classZ2 sys t := by
  apply Quotient.sound
  refine ⟨R.sectionOf t, fun j => ?_⟩
  unfold ClassicalRetraction.contextualDefect ClassicalRetraction.retractTarget
  cases sys.d0Mod2 (R.sectionOf t) j <;> cases t j <;> rfl

private theorem fin_exists_true_or_all_false :
    ∀ {m : Nat} (p : Fin m → Bool),
      (∃ i : Fin m, p i = true) ∨ (∀ i : Fin m, p i = false)
  | 0, _ => Or.inr (fun i => Fin.elim0 i)
  | m + 1, p =>
      match hp0 : p ⟨0, Nat.zero_lt_succ m⟩ with
      | true => Or.inl ⟨⟨0, Nat.zero_lt_succ m⟩, hp0⟩
      | false =>
          match fin_exists_true_or_all_false (fun i : Fin m => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
          | Or.inl ⟨i, hi⟩ => Or.inl ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
          | Or.inr hall =>
              Or.inr fun ⟨val, isLt⟩ =>
                match val with
                | 0 => hp0
                | val' + 1 => hall ⟨val', Nat.lt_of_succ_lt_succ isLt⟩

/-- Constructive contextual-defect criterion: `retractTarget t ^^ t` has a `true` entry if and only
if `t` has nonzero cohomology class in `H1Z2 sys`. -/
theorem contextualDefect_nonzero_iff_contextual {sys : Z2CochainSystem}
    (R : ClassicalRetraction sys) (t : Fin sys.numCtxs → Bool) :
    (∃ i : Fin sys.numCtxs, (R.retractTarget t i ^^ t i) = true) ↔
      classZ2 sys t ≠ zeroClassZ2 sys := by
  constructor
  · rintro ⟨i, hi⟩ hzero
    have hfix : R.retractTarget t = t := (retractTarget_eq_self_iff_class_zero R t).mpr hzero
    rw [congrFun hfix i] at hi
    cases ht : t i <;> (rw [ht] at hi; exact Bool.noConfusion hi)
  · intro hnez
    rcases fin_exists_true_or_all_false (fun i => R.retractTarget t i ^^ t i) with hex | hall
    · exact hex
    · exfalso
      apply hnez
      apply (retractTarget_eq_self_iff_class_zero R t).mp
      funext i
      exact (xor_eq_false_iff _ _).mp (hall i)

/-- Bridge to Stage 5 `contextualityInstance`: `R.retractTarget t = t` iff `GlobalExists` holds. -/
theorem retractTarget_eq_self_iff_globalExists {sys : Z2CochainSystem}
    (R : ClassicalRetraction sys) (t : Fin sys.numCtxs → Bool) :
    R.retractTarget t = t ↔ (contextualityInstance sys t).GlobalExists := by
  rw [retractTarget_eq_self_iff_class_zero R, ← glues_iff_class_zero]
  exact ⟨fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩, fun ⟨⟨x, hx⟩⟩ => ⟨x, hx⟩⟩

/-! ## 2. Builder from `Z/2`-linear sections checked on variable basis coboundaries -/

/-- Construct a `ClassicalRetraction sys` from a bitwise `xor`-linear section map `sec` whose
induced retraction fixes `sys.d0Mod2 (basisVar i)` for every variable `i : Fin sys.numVars`. -/
def mkLinearClassicalRetraction (sys : Z2CochainSystem)
    (sec : (Fin sys.numCtxs → Bool) → (Fin sys.numVars → Bool))
    (sec_xor : ∀ (t1 t2 : Fin sys.numCtxs → Bool) (i : Fin sys.numVars),
      sec (fun k => t1 k ^^ t2 k) i = (sec t1 i ^^ sec t2 i))
    (fixes_basis : ∀ i : Fin sys.numVars,
      sys.d0Mod2 (sec (sys.d0Mod2 (basisVar i))) = sys.d0Mod2 (basisVar i)) :
    ClassicalRetraction sys where
  sectionOf := sec
  retract_xor_law := fun t1 t2 j => by
    have hsec : sec (fun k => t1 k ^^ t2 k) = (fun i => sec t1 i ^^ sec t2 i) :=
      funext (sec_xor t1 t2)
    rw [hsec, sys.d0Mod2_xor]
  fixes_coboundary := fun x => by
    have hsec0 : sec (fun _ => false) = (fun _ => false) := by
      funext i
      have h := sec_xor (fun _ => false) (fun _ => false) i
      have hff : (fun _ : Fin sys.numCtxs => false ^^ false) = (fun _ => false) := rfl
      rw [hff] at h
      cases hb : sec (fun _ => false) i with
      | false => rfl
      | true => rw [hb] at h; exact Bool.noConfusion h
    rw [← truncVars_full x]
    suffices ∀ k : Nat, sys.d0Mod2 (sec (sys.d0Mod2 (truncVars k x))) = sys.d0Mod2 (truncVars k x) from
      this sys.numVars
    intro k
    induction k with
    | zero =>
        dsimp only [truncVars]
        have hz : sys.d0Mod2 (fun _ => false) = (fun _ => false) := funext sys.d0Mod2_zero
        rw [hz, hsec0, hz]
    | succ k ih =>
        dsimp only [truncVars]
        by_cases hk : k < sys.numVars
        · rw [dif_pos hk]
          cases x ⟨k, hk⟩ with
          | false => exact ih
          | true =>
              dsimp only [cond]
              have hd1 : sys.d0Mod2 (fun i => truncVars k x i ^^ basisVar ⟨k, hk⟩ i) =
                  (fun j => sys.d0Mod2 (truncVars k x) j ^^ sys.d0Mod2 (basisVar ⟨k, hk⟩) j) :=
                funext (sys.d0Mod2_xor _ _)
              have hsec_add :
                  sec (fun j => sys.d0Mod2 (truncVars k x) j ^^ sys.d0Mod2 (basisVar ⟨k, hk⟩) j) =
                  (fun i => sec (sys.d0Mod2 (truncVars k x)) i ^^ sec (sys.d0Mod2 (basisVar ⟨k, hk⟩)) i) :=
                funext (sec_xor _ _)
              rw [hd1, hsec_add]
              funext j
              rw [sys.d0Mod2_xor, congrFun ih j, congrFun (fixes_basis ⟨k, hk⟩) j]
        · rw [dif_neg hk]
          exact ih

/-! ## 3. Explicit `ClassicalRetraction` instances for Mermin-Peres, GHZ, and Specker -/

private theorem xor_six_rearrange (a1 a2 a3 b1 b2 b3 : Bool) :
    ((a1 ^^ b1) ^^ (a2 ^^ b2) ^^ (a3 ^^ b3)) = ((a1 ^^ a2 ^^ a3) ^^ (b1 ^^ b2 ^^ b3)) := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- Explicit `Z/2`-linear section for Mermin-Peres (`9` variables, `6` contexts, `rank = 5`),
solving contexts `0, 1, 2, 3, 4` directly and concentrating any parity defect on context `5`. -/
def mpSection (t : Fin mpSys.numCtxs → Bool) : Fin mpSys.numVars → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => t ⟨0, by decide⟩
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => t ⟨1, by decide⟩
  | ⟨6, _⟩ => t ⟨3, by decide⟩
  | ⟨7, _⟩ => t ⟨4, by decide⟩
  | ⟨8, _⟩ => t ⟨2, by decide⟩ ^^ t ⟨3, by decide⟩ ^^ t ⟨4, by decide⟩
  | ⟨_ + 9, _⟩ => false

def mpRetraction : ClassicalRetraction mpSys :=
  mkLinearClassicalRetraction mpSys mpSection
    (fun t1 t2 i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨6, _⟩ => rfl
      | ⟨7, _⟩ => rfl
      | ⟨8, _⟩ =>
          dsimp only [mpSection]
          exact xor_six_rearrange _ _ _ _ _ _
      | ⟨q + 9, hlt⟩ =>
          change q + 9 < 9 at hlt
          exact False.elim (by omega))
    (fun i => by
      have hall : finAllZ2 9 (fun v =>
        finAllZ2 6 (fun j =>
          mpSys.d0Mod2 (mpSection (mpSys.d0Mod2 (basisVar v))) j ==
            mpSys.d0Mod2 (basisVar v) j)) = true := rfl
      have hv := (finAllZ2_eq_true_iff _).mp hall i
      exact funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hv j))

/-- On Mermin-Peres, `mpRetraction` leaves single-context defect `(j == 5)` on `mpTarget` and zero
defect on `mpEvenTarget`. -/
theorem mpRetraction_defect_and_control :
    (∀ j : Fin 6, mpRetraction.contextualDefect mpTarget j = (j.val == 5)) ∧
    mpRetraction.retractTarget mpEvenTarget = mpEvenTarget ∧
    (∀ j : Fin 6, mpRetraction.contextualDefect mpEvenTarget j = false) := by
  have h1 : finAllZ2 6 (fun j => mpRetraction.contextualDefect mpTarget j == (j.val == 5)) = true := rfl
  have h2 : finAllZ2 6 (fun j => mpRetraction.retractTarget mpEvenTarget j == mpEvenTarget j) = true := rfl
  have h3 : finAllZ2 6 (fun j => mpRetraction.contextualDefect mpEvenTarget j == false) = true := rfl
  exact ⟨fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h1 j),
    funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h2 j),
    fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h3 j)⟩

/-- Explicit `Z/2`-linear section for GHZ (`6` variables, `4` contexts, `rank = 3`),
solving contexts `0, 1, 2` directly and concentrating any parity defect on context `3`. -/
def ghzSection (t : Fin ghzSys.numCtxs → Bool) : Fin ghzSys.numVars → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => t ⟨2, by decide⟩
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => t ⟨1, by decide⟩
  | ⟨4, _⟩ => t ⟨0, by decide⟩
  | ⟨5, _⟩ => false
  | ⟨_ + 6, _⟩ => false

def ghzRetraction : ClassicalRetraction ghzSys :=
  mkLinearClassicalRetraction ghzSys ghzSection
    (fun t1 t2 i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨4, _⟩ => rfl
      | ⟨5, _⟩ => rfl
      | ⟨q + 6, hlt⟩ =>
          change q + 6 < 6 at hlt
          exact False.elim (by omega))
    (fun i => by
      have hall : finAllZ2 6 (fun v =>
        finAllZ2 4 (fun j =>
          ghzSys.d0Mod2 (ghzSection (ghzSys.d0Mod2 (basisVar v))) j ==
            ghzSys.d0Mod2 (basisVar v) j)) = true := rfl
      have hv := (finAllZ2_eq_true_iff _).mp hall i
      exact funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hv j))

/-- On GHZ, `ghzRetraction` leaves single-context defect `(j == 3)` on `ghzTarget` and zero defect
on `ghzFlippedTarget`. -/
theorem ghzRetraction_defect_and_control :
    (∀ j : Fin 4, ghzRetraction.contextualDefect ghzTarget j = (j.val == 3)) ∧
    ghzRetraction.retractTarget ghzFlippedTarget = ghzFlippedTarget ∧
    (∀ j : Fin 4, ghzRetraction.contextualDefect ghzFlippedTarget j = false) := by
  have h1 : finAllZ2 4 (fun j => ghzRetraction.contextualDefect ghzTarget j == (j.val == 3)) = true := rfl
  have h2 : finAllZ2 4 (fun j => ghzRetraction.retractTarget ghzFlippedTarget j == ghzFlippedTarget j) = true := rfl
  have h3 : finAllZ2 4 (fun j => ghzRetraction.contextualDefect ghzFlippedTarget j == false) = true := rfl
  exact ⟨fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h1 j),
    funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h2 j),
    fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h3 j)⟩

/-- Explicit `Z/2`-linear section for the 3-window Specker parity cover (`3` variables, `3` contexts,
`rank = 2`), solving contexts `0, 1` directly and concentrating any parity defect on context `2`. -/
def speckerSection (t : Fin speckerSys.numCtxs → Bool) : Fin speckerSys.numVars → Bool
  | ⟨0, _⟩ => t ⟨0, by decide⟩
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => t ⟨1, by decide⟩
  | ⟨_ + 3, _⟩ => false

def speckerRetraction : ClassicalRetraction speckerSys :=
  mkLinearClassicalRetraction speckerSys speckerSection
    (fun t1 t2 i => by
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨q + 3, hlt⟩ =>
          change q + 3 < 3 at hlt
          exact False.elim (by omega))
    (fun i => by
      have hall : finAllZ2 3 (fun v =>
        finAllZ2 3 (fun j =>
          speckerSys.d0Mod2 (speckerSection (speckerSys.d0Mod2 (basisVar v))) j ==
            speckerSys.d0Mod2 (basisVar v) j)) = true := rfl
      have hv := (finAllZ2_eq_true_iff _).mp hall i
      exact funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hv j))

/-- On 3-window Specker, `speckerRetraction` concentrates the contextual defect of both
`speckerTarget` (`DER-52`) and `speckerAllOddTarget` (`DER-116`) onto single context `2`. -/
theorem speckerRetraction_single_context_defect :
    (∀ j : Fin 3, speckerRetraction.contextualDefect speckerTarget j = (j.val == 2)) ∧
    (∀ j : Fin 3, speckerRetraction.contextualDefect speckerAllOddTarget j = (j.val == 2)) := by
  have h1 : finAllZ2 3 (fun j => speckerRetraction.contextualDefect speckerTarget j == (j.val == 2)) = true := rfl
  have h2 : finAllZ2 3 (fun j => speckerRetraction.contextualDefect speckerAllOddTarget j == (j.val == 2)) = true := rfl
  exact ⟨fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h1 j),
    fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp h2 j)⟩

end WitnessedDifference.ClassicalZeroClassRetract
