import WitnessedDifference.ContextParityCertificates
import WitnessedDifference.LocalCompatibility

/-!
# CechContextCohomology: Z/2 context-cover Cech cohomology, dual parity functionals, and Mermin-Peres, GHZ, Specker, and AllEven obstructions (DER-14501)

Layer: formal distinction and structural obstruction over finite `Bool` (`xor`) tables. Nothing here
is a statement about operator algebras, probabilities, or performed witnessing.

Context (Rung 4, Stage 5 Problem 2). `DER-116` (`ContextParityCertificates`) established the generic
`AllEven` odd-context parity certificate on `List (List Nat)` together with decided `Bool` / `Int`
non-assignment theorems for Mermin-Peres, GHZ, and the Specker marginal triangle, while `DER-52`
(`LocalCompatibility`) established 3-window `Bool` overlap frustration.

This module places finite `Z/2` context-cover compatibility into explicit degree-1 `Z/2` cohomology:

1. **Finite `Z/2` cochain systems and `H1Z2` quotient:**
   - `Z2CochainSystem` (`numVars`, `numCtxs`, `xor`-linear coboundary `d0Mod2`), hypergraph builder
     `mkIncidenceSystem`, equivalence `Z2Cohomologous`, and elementary abelian 2-group `H1Z2 S`;
   - `glues_iff_class_zero : (∃ x, S.d0Mod2 x = target) ↔ classZ2 S target = zeroClassZ2 S`.
2. **Dual parity functional obstruction:**
   - Context subset functionals `parityEval mask` vanishing on single-variable basis coboundaries
     `S.d0Mod2 (basisVar i)` vanish on all of `im(d0Mod2)` (`parityFunctional_vanishes_of_basis`),
     descend to `H1Z2 S → Bool`, and certify `classZ2 S target ≠ zeroClassZ2 S` whenever
     `parityEval mask target = true` (`parityFunctional_vanishes_on_coboundary`).
3. **Decided contextuality benchmarks and controls:**
   - **Mermin-Peres** (`9` variables, `6` contexts): inhabited local sections per context,
     `merminPeres_class_nonzero`, vs `merminPeres_evenControl_glues_and_class_zero`;
   - **GHZ** (`6` variables, `4` contexts): inhabited local sections per context, `sgn` product
     adapter `sgn_mul3_iff_xor`, `ghz_class_nonzero`, vs `ghz_flippedControl_glues_and_class_zero`;
   - **3-window Specker parity cover** (`3` variables, `3` contexts): single-window and pairwise
     compatibility, `speckerParity_class_nonzero`, cohomology identity
     `speckerTarget_eq_speckerAllOdd_class` identifying the `DER-52` `(false, false, true)` cover
     with the `DER-116` `(true, true, true)` anti-correlated cover in `H1Z2 speckerSys`, and bridge
     to `specker_no_global_table`;
   - **Generic `AllEven` odd-context lists (`DER-116` Part A):** every `AllEven` odd-context table
     induces a nonzero `H1Z2` class on the all-`true` target (`allEven_odd_class_nonzero`).

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.CechContextCohomology

open WitnessedDifference.ContextParityCertificates
  (ctxSum total AllEven total_even sgn
   MargAB MargBC MargCA specker_no_global_table)
open WitnessedDifference.LocalCompatibility
  (three_window_frustrated_parity_obstruction)

/-! ## 1. Boolean `xor` helpers, `Z2CochainSystem`, and quotient `H1Z2` -/

/-- Conjunction Boolean scan over `Fin k` (avoids needing a `Decidable (∀ i : Fin k, ...)` instance). -/
def finAllZ2 : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p ⟨0, Nat.zero_lt_succ k⟩ && finAllZ2 k (fun i => p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem finAllZ2_eq_true_iff :
    ∀ {k : Nat} (p : Fin k → Bool), finAllZ2 k p = true ↔ ∀ i : Fin k, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | k + 1, p => by
      simp only [finAllZ2, Bool.and_eq_true, finAllZ2_eq_true_iff]
      constructor
      · rintro ⟨h0, hs⟩ ⟨val, isLt⟩
        cases val with
        | zero => exact h0
        | succ val' => exact hs ⟨val', Nat.lt_of_succ_lt_succ isLt⟩
      · intro hall
        exact ⟨hall ⟨0, Nat.zero_lt_succ k⟩, fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩

/-- Fold `xor` across `L.map f`. -/
def listXorMap {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ listXorMap f as

theorem xor_four_rearrange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_cancel_middle (a b c : Bool) :
    ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_eq_false_iff (a b : Bool) :
    (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem listXorMap_false {α : Type} (L : List α) :
    listXorMap (fun _ => false) L = false := by
  induction L with
  | nil => rfl
  | cons _ as ih => simp [listXorMap, ih]

theorem listXorMap_xor {α : Type} (f g : α → Bool) (L : List α) :
    listXorMap (fun a => f a ^^ g a) L = (listXorMap f L ^^ listXorMap g L) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      simp only [listXorMap, ih]
      exact xor_four_rearrange (f a) (g a) (listXorMap f as) (listXorMap g as)

/-- Finite `Z/2` linear / Cech cochain system with `numVars` degree-0 bits and `numCtxs` degree-1
context parity equations. -/
structure Z2CochainSystem where
  numVars : Nat
  numCtxs : Nat
  d0Mod2 : (Fin numVars → Bool) → (Fin numCtxs → Bool)
  d0Mod2_zero : ∀ j : Fin numCtxs, d0Mod2 (fun _ => false) j = false
  d0Mod2_xor : ∀ (x y : Fin numVars → Bool) (j : Fin numCtxs),
    d0Mod2 (fun i => x i ^^ y i) j = (d0Mod2 x j ^^ d0Mod2 y j)

/-- Build a `Z2CochainSystem` from context variable-incidence lists. -/
def mkIncidenceSystem (numVars numCtxs : Nat)
    (inc : Fin numCtxs → List (Fin numVars)) : Z2CochainSystem where
  numVars := numVars
  numCtxs := numCtxs
  d0Mod2 := fun x j => listXorMap x (inc j)
  d0Mod2_zero := fun j => listXorMap_false (inc j)
  d0Mod2_xor := fun x y j => listXorMap_xor x y (inc j)

/-- Two context targets `c1, c2` are `Z/2`-cohomologous when `c1 ^^ c2` lies in `im(d0Mod2)`. -/
def Z2Cohomologous (S : Z2CochainSystem) (c1 c2 : Fin S.numCtxs → Bool) : Prop :=
  ∃ x : Fin S.numVars → Bool, ∀ j : Fin S.numCtxs, (c1 j ^^ c2 j) = S.d0Mod2 x j

theorem z2Cohomologous_refl (S : Z2CochainSystem) (c : Fin S.numCtxs → Bool) :
    Z2Cohomologous S c c :=
  ⟨fun _ => false, fun j => by rw [S.d0Mod2_zero j]; cases c j <;> rfl⟩

theorem z2Cohomologous_symm {S : Z2CochainSystem} {c1 c2 : Fin S.numCtxs → Bool}
    (h : Z2Cohomologous S c1 c2) : Z2Cohomologous S c2 c1 := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun j => ?_⟩
  have hj := hx j
  have hcomm : (c2 j ^^ c1 j) = (c1 j ^^ c2 j) := by cases c1 j <;> cases c2 j <;> rfl
  exact hcomm.trans hj

theorem z2Cohomologous_trans {S : Z2CochainSystem} {c1 c2 c3 : Fin S.numCtxs → Bool}
    (h12 : Z2Cohomologous S c1 c2) (h23 : Z2Cohomologous S c2 c3) :
    Z2Cohomologous S c1 c3 := by
  obtain ⟨x1, hx1⟩ := h12
  obtain ⟨x2, hx2⟩ := h23
  refine ⟨fun i => x1 i ^^ x2 i, fun j => ?_⟩
  rw [S.d0Mod2_xor x1 x2 j, ← hx1 j, ← hx2 j]
  exact (xor_cancel_middle (c1 j) (c2 j) (c3 j)).symm

/-- Setoid of `Z/2`-cohomologous context targets. -/
def z2CohomSetoid (S : Z2CochainSystem) : Setoid (Fin S.numCtxs → Bool) where
  r := Z2Cohomologous S
  iseqv := ⟨z2Cohomologous_refl S, z2Cohomologous_symm, z2Cohomologous_trans⟩

/-- First `Z/2` context-cover cohomology `H^1(S; Z/2)`. -/
def H1Z2 (S : Z2CochainSystem) : Type :=
  Quotient (z2CohomSetoid S)

/-- Cohomology class `[c]` in `H1Z2 S`. -/
def classZ2 (S : Z2CochainSystem) (c : Fin S.numCtxs → Bool) : H1Z2 S :=
  Quotient.mk (z2CohomSetoid S) c

/-- Zero class `[false]` in `H1Z2 S`. -/
def zeroClassZ2 (S : Z2CochainSystem) : H1Z2 S :=
  classZ2 S (fun _ => false)

/-- Addition (`xor`) of cohomology classes in `H1Z2 S`. -/
def addClassZ2 (S : Z2CochainSystem) : H1Z2 S → H1Z2 S → H1Z2 S :=
  Quotient.lift₂ (fun c1 c2 => classZ2 S (fun j => c1 j ^^ c2 j)) (by
    intro a1 a2 b1 b2 ⟨x1, hx1⟩ ⟨x2, hx2⟩
    apply Quotient.sound
    refine ⟨fun i => x1 i ^^ x2 i, fun j => ?_⟩
    dsimp only
    rw [S.d0Mod2_xor x1 x2 j, ← hx1 j, ← hx2 j]
    exact xor_four_rearrange (a1 j) (a2 j) (b1 j) (b2 j))

theorem addClassZ2_assoc (S : Z2CochainSystem) (a b c : H1Z2 S) :
    addClassZ2 S (addClassZ2 S a b) c = addClassZ2 S a (addClassZ2 S b c) := by
  refine Quotient.inductionOn₃ a b c fun c1 c2 c3 => ?_
  apply Quotient.sound
  refine ⟨fun _ => false, fun j => ?_⟩
  dsimp only
  rw [S.d0Mod2_zero j]
  cases c1 j <;> cases c2 j <;> cases c3 j <;> rfl

theorem addClassZ2_comm (S : Z2CochainSystem) (a b : H1Z2 S) :
    addClassZ2 S a b = addClassZ2 S b a := by
  refine Quotient.inductionOn₂ a b fun c1 c2 => ?_
  apply Quotient.sound
  refine ⟨fun _ => false, fun j => ?_⟩
  dsimp only
  rw [S.d0Mod2_zero j]
  cases c1 j <;> cases c2 j <;> rfl

theorem zeroClassZ2_add (S : Z2CochainSystem) (a : H1Z2 S) :
    addClassZ2 S (zeroClassZ2 S) a = a := by
  refine Quotient.inductionOn a fun c => ?_
  apply Quotient.sound
  refine ⟨fun _ => false, fun j => ?_⟩
  dsimp only
  rw [S.d0Mod2_zero j]
  cases c j <;> rfl

theorem self_addClassZ2_eq_zero (S : Z2CochainSystem) (a : H1Z2 S) :
    addClassZ2 S a a = zeroClassZ2 S := by
  refine Quotient.inductionOn a fun c => ?_
  apply Quotient.sound
  refine ⟨fun _ => false, fun j => ?_⟩
  dsimp only
  rw [S.d0Mod2_zero j]
  cases c j <;> rfl

/-- Gluing criterion: a global `Bool` valuation solves `S.d0Mod2 x = target` iff `[target] = 0`
in `H1Z2 S`. -/
theorem glues_iff_class_zero (S : Z2CochainSystem) (target : Fin S.numCtxs → Bool) :
    (∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target) ↔
      classZ2 S target = zeroClassZ2 S := by
  constructor
  · rintro ⟨x, hx⟩
    apply Quotient.sound
    refine ⟨x, fun j => ?_⟩
    dsimp only
    have hj := congrFun hx j
    rw [hj]
    cases target j <;> rfl
  · intro hcls
    have hcoh : Z2Cohomologous S target (fun _ => false) := Quotient.exact hcls
    obtain ⟨x, hx⟩ := hcoh
    refine ⟨x, funext fun j => ?_⟩
    have hj := hx j
    have hfalse : (target j ^^ false) = target j := by cases target j <;> rfl
    rw [hfalse] at hj
    exact hj.symm

/-! ## 2. Dual parity functionals and basis-vector check -/

/-- `xor` sum over `Fin m`. -/
def finXor : {m : Nat} → (Fin m → Bool) → Bool
  | 0, _ => false
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ ^^ finXor (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

theorem finXor_false : ∀ {m : Nat}, finXor (fun _ : Fin m => false) = false
  | 0 => rfl
  | m + 1 => by simp [finXor, finXor_false]

theorem finXor_xor :
    ∀ {m : Nat} (f g : Fin m → Bool),
      finXor (fun j => f j ^^ g j) = (finXor f ^^ finXor g)
  | 0, _, _ => rfl
  | m + 1, f, g => by
      simp only [finXor, finXor_xor]
      exact xor_four_rearrange _ _ _ _

/-- Dual parity functional associated to a subset `mask : Fin m → Bool` of contexts. -/
def parityEval {m : Nat} (mask : Fin m → Bool) (c : Fin m → Bool) : Bool :=
  finXor (fun j => mask j && c j)

theorem parityEval_false {m : Nat} (mask : Fin m → Bool) :
    parityEval mask (fun _ => false) = false := by
  unfold parityEval
  have h : (fun j : Fin m => mask j && false) = (fun _ => false) :=
    funext fun j => by cases mask j <;> rfl
  rw [h]
  exact finXor_false

theorem parityEval_xor {m : Nat} (mask : Fin m → Bool) (c1 c2 : Fin m → Bool) :
    parityEval mask (fun j => c1 j ^^ c2 j) = (parityEval mask c1 ^^ parityEval mask c2) := by
  unfold parityEval
  have hdist : (fun j : Fin m => mask j && (c1 j ^^ c2 j)) =
      (fun j : Fin m => (mask j && c1 j) ^^ (mask j && c2 j)) :=
    funext fun j => by cases mask j <;> cases c1 j <;> cases c2 j <;> rfl
  rw [hdist]
  exact finXor_xor _ _

/-- Single-variable basis 0-cochain at `i : Fin n`. -/
def basisVar {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun i' => i' == i

/-- Prefix reconstruction of `x : Fin n → Bool` across variables `< k`. -/
def truncVars {n : Nat} : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, _ => fun _ => false
  | k + 1, x =>
      if hk : k < n then
        cond (x ⟨k, hk⟩) (fun i => truncVars k x i ^^ basisVar ⟨k, hk⟩ i) (truncVars k x)
      else truncVars k x

theorem truncVars_zero_of_le {n : Nat} (x : Fin n → Bool) :
    ∀ (k : Nat) (i : Fin n), k ≤ i.val → truncVars k x i = false
  | 0, _, _ => rfl
  | k + 1, i, hle => by
      dsimp only [truncVars]
      have hk : k < n := by have := i.isLt; omega
      rw [dif_pos hk]
      have hne : (i == ⟨k, hk⟩) = false := by
        cases hbeq : (i == ⟨k, hk⟩) with
        | false => rfl
        | true =>
            have heq : i = ⟨k, hk⟩ := beq_iff_eq.mp hbeq
            have hv : i.val = k := congrArg Fin.val heq
            omega
      cases x ⟨k, hk⟩ with
      | false => exact truncVars_zero_of_le x k i (by omega)
      | true =>
          dsimp only [cond, basisVar]
          rw [truncVars_zero_of_le x k i (by omega), hne]
          rfl

theorem fin_beq_self_z2 {n : Nat} (u : Fin n) : (u == u) = true :=
  beq_iff_eq.mpr rfl

theorem truncVars_eq_of_lt {n : Nat} (x : Fin n → Bool) :
    ∀ (k : Nat) (i : Fin n), i.val < k → truncVars k x i = x i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
      dsimp only [truncVars]
      by_cases hk : k < n
      · rw [dif_pos hk]
        by_cases hik : i.val = k
        · have hieq : (⟨k, hk⟩ : Fin n) = i := Fin.ext hik.symm
          rw [hieq]
          have hzero : truncVars k x i = false :=
            truncVars_zero_of_le x k i (by omega)
          cases hx : x i with
          | false => exact hzero
          | true =>
              dsimp only [cond, basisVar]
              rw [hzero, fin_beq_self_z2 i]
              rfl
        · have hilt : i.val < k := by omega
          have hne : (i == ⟨k, hk⟩) = false := by
            cases hbeq : (i == ⟨k, hk⟩) with
            | false => rfl
            | true =>
                have heq : i = ⟨k, hk⟩ := beq_iff_eq.mp hbeq
                have hv : i.val = k := congrArg Fin.val heq
                omega
          cases x ⟨k, hk⟩ with
          | false => exact truncVars_eq_of_lt x k i hilt
          | true =>
              dsimp only [cond, basisVar]
              rw [truncVars_eq_of_lt x k i hilt, hne]
              cases x i <;> rfl
      · rw [dif_neg hk]
        have hilt : i.val < k := by have := i.isLt; omega
        exact truncVars_eq_of_lt x k i hilt

theorem truncVars_full {n : Nat} (x : Fin n → Bool) :
    truncVars n x = x :=
  funext fun i => truncVars_eq_of_lt x n i i.isLt

/-- Vanishing on the `numVars` single-variable coboundaries implies vanishing on all coboundaries. -/
theorem parityFunctional_vanishes_of_basis (S : Z2CochainSystem)
    (mask : Fin S.numCtxs → Bool)
    (hbasis : ∀ i : Fin S.numVars, parityEval mask (S.d0Mod2 (basisVar i)) = false)
    (x : Fin S.numVars → Bool) :
    parityEval mask (S.d0Mod2 x) = false := by
  rw [← truncVars_full x]
  suffices ∀ k : Nat, parityEval mask (S.d0Mod2 (truncVars k x)) = false from this S.numVars
  intro k
  induction k with
  | zero =>
      have hz : S.d0Mod2 (fun _ => false) = (fun _ => false) := funext S.d0Mod2_zero
      dsimp only [truncVars]
      rw [hz]
      exact parityEval_false mask
  | succ k ih =>
      dsimp only [truncVars]
      by_cases hk : k < S.numVars
      · rw [dif_pos hk]
        cases x ⟨k, hk⟩ with
        | false => exact ih
        | true =>
            dsimp only [cond]
            have hd : S.d0Mod2 (fun i => truncVars k x i ^^ basisVar ⟨k, hk⟩ i) =
                (fun j => S.d0Mod2 (truncVars k x) j ^^ S.d0Mod2 (basisVar ⟨k, hk⟩) j) :=
              funext (S.d0Mod2_xor _ _)
            rw [hd, parityEval_xor, ih, hbasis ⟨k, hk⟩]
            rfl
      · rw [dif_neg hk]
        exact ih

/-- Any coboundary-annihilating parity functional descends to `H1Z2 S → Bool`. -/
def parityFunctionalClass (S : Z2CochainSystem) (mask : Fin S.numCtxs → Bool)
    (hvanish : ∀ x : Fin S.numVars → Bool, parityEval mask (S.d0Mod2 x) = false) :
    H1Z2 S → Bool :=
  Quotient.lift (parityEval mask) (by
    intro c1 c2 ⟨x, hx⟩
    have hdiff : (fun j => c1 j ^^ c2 j) = S.d0Mod2 x := funext hx
    have hp := parityEval_xor mask c1 c2
    rw [hdiff, hvanish x] at hp
    exact (xor_eq_false_iff _ _).mp hp.symm)

/-- Dual parity obstruction: if `parityEval mask` vanishes on `im(d0Mod2)` and evaluates to `true`
on `target`, then `[target] ≠ 0` in `H1Z2 S` and no global valuation glues `target`. -/
theorem parityFunctional_vanishes_on_coboundary (S : Z2CochainSystem)
    (mask : Fin S.numCtxs → Bool)
    (hvanish : ∀ x : Fin S.numVars → Bool, parityEval mask (S.d0Mod2 x) = false)
    (target : Fin S.numCtxs → Bool)
    (htarget : parityEval mask target = true) :
    classZ2 S target ≠ zeroClassZ2 S ∧ ¬ (∃ x : Fin S.numVars → Bool, S.d0Mod2 x = target) := by
  have hnez : classZ2 S target ≠ zeroClassZ2 S := by
    intro heq
    have hf := congrArg (parityFunctionalClass S mask hvanish) heq
    change parityEval mask target = parityEval mask (fun _ => false) at hf
    rw [htarget, parityEval_false] at hf
    exact Bool.noConfusion hf
  exact ⟨hnez, fun hex => hnez ((glues_iff_class_zero S target).mp hex)⟩

/-! ## 3. Benchmark (a): Mermin-Peres (`9` variables, `6` contexts) -/

/-- Mermin-Peres 3x3 grid incidence: 3 rows followed by 3 columns. -/
def mpInc : Fin 6 → List (Fin 9)
  | ⟨0, _⟩ => [0, 1, 2]
  | ⟨1, _⟩ => [3, 4, 5]
  | ⟨2, _⟩ => [6, 7, 8]
  | ⟨3, _⟩ => [0, 3, 6]
  | ⟨4, _⟩ => [1, 4, 7]
  | ⟨5, _⟩ => [2, 5, 8]
  | ⟨_ + 6, _⟩ => []

def mpSys : Z2CochainSystem := mkIncidenceSystem 9 6 mpInc

def mpTarget : Fin 6 → Bool := fun j => j.val == 5

def mpEvenTarget : Fin 6 → Bool := fun _ => false

theorem merminPeres_local_sections_inhabited :
    ∀ j : Fin 6, ∃ xLoc : Fin 9 → Bool, mpSys.d0Mod2 xLoc j = mpTarget j := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨1, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨2, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨3, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨4, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨5, _⟩ => exact ⟨fun i => i.val == 2, rfl⟩
  | ⟨q + 6, hlt⟩ => exact False.elim (by omega)

theorem merminPeres_basis_parity_zero :
    ∀ i : Fin 9, parityEval (fun _ => true) (mpSys.d0Mod2 (basisVar i)) = false := by
  have hall : finAllZ2 9 (fun i => !parityEval (fun _ => true) (mpSys.d0Mod2 (basisVar i))) = true := rfl
  intro i
  have hi := (finAllZ2_eq_true_iff _).mp hall i
  cases h : parityEval (fun _ => true) (mpSys.d0Mod2 (basisVar i))
  · rfl
  · rw [h] at hi; exact Bool.noConfusion hi

theorem merminPeres_class_nonzero :
    classZ2 mpSys mpTarget ≠ zeroClassZ2 mpSys :=
  (parityFunctional_vanishes_on_coboundary mpSys (fun _ => true)
    (parityFunctional_vanishes_of_basis mpSys (fun _ => true) merminPeres_basis_parity_zero)
    mpTarget rfl).1

theorem merminPeres_no_global_section :
    ¬ ∃ x : Fin 9 → Bool, mpSys.d0Mod2 x = mpTarget :=
  (parityFunctional_vanishes_on_coboundary mpSys (fun _ => true)
    (parityFunctional_vanishes_of_basis mpSys (fun _ => true) merminPeres_basis_parity_zero)
    mpTarget rfl).2

/-- Non-zero `H^0` element witnessing `mermin_peres_even_control` (`DER-116`). -/
def mpEvenControlVal : Fin 9 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => true
  | ⟨5, _⟩ => false
  | _ => false

theorem merminPeres_evenControl_glues_and_class_zero :
    mpSys.d0Mod2 mpEvenControlVal = mpEvenTarget ∧
    classZ2 mpSys mpEvenTarget = zeroClassZ2 mpSys := by
  have hall : finAllZ2 6 (fun j => mpSys.d0Mod2 mpEvenControlVal j == mpEvenTarget j) = true := rfl
  have hg : mpSys.d0Mod2 mpEvenControlVal = mpEvenTarget :=
    funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hall j)
  exact ⟨hg, (glues_iff_class_zero mpSys mpEvenTarget).mp ⟨mpEvenControlVal, hg⟩⟩

/-! ## 4. Benchmark (b): GHZ (`6` variables, `4` contexts) -/

/-- GHZ 6-variable (`x1, y1, x2, y2, x3, y3`), 4-context incidence. -/
def ghzInc : Fin 4 → List (Fin 6)
  | ⟨0, _⟩ => [0, 2, 4]
  | ⟨1, _⟩ => [0, 3, 5]
  | ⟨2, _⟩ => [1, 2, 5]
  | ⟨3, _⟩ => [1, 3, 4]
  | ⟨_ + 4, _⟩ => []

def ghzSys : Z2CochainSystem := mkIncidenceSystem 6 4 ghzInc

def ghzTarget : Fin 4 → Bool := fun j => j.val != 0

def ghzFlippedTarget : Fin 4 → Bool := fun _ => true

/-- Multiplicative `sgn` triple products in `DER-116` match additive `Bool` `xor` targets. -/
theorem sgn_mul3_iff_xor (a b c t : Bool) :
    (sgn a * sgn b * sgn c = (if t then -1 else 1)) ↔ ((a ^^ b ^^ c) = t) := by
  cases a <;> cases b <;> cases c <;> cases t <;> decide

theorem ghz_local_sections_inhabited :
    ∀ j : Fin 4, ∃ xLoc : Fin 6 → Bool, ghzSys.d0Mod2 xLoc j = ghzTarget j := by
  intro j
  match j with
  | ⟨0, _⟩ => exact ⟨fun _ => false, rfl⟩
  | ⟨1, _⟩ => exact ⟨fun i => i.val == 0, rfl⟩
  | ⟨2, _⟩ => exact ⟨fun i => i.val == 1, rfl⟩
  | ⟨3, _⟩ => exact ⟨fun i => i.val == 1, rfl⟩
  | ⟨q + 4, hlt⟩ => exact False.elim (by omega)

theorem ghz_basis_parity_zero :
    ∀ i : Fin 6, parityEval (fun _ => true) (ghzSys.d0Mod2 (basisVar i)) = false := by
  have hall : finAllZ2 6 (fun i => !parityEval (fun _ => true) (ghzSys.d0Mod2 (basisVar i))) = true := rfl
  intro i
  have hi := (finAllZ2_eq_true_iff _).mp hall i
  cases h : parityEval (fun _ => true) (ghzSys.d0Mod2 (basisVar i))
  · rfl
  · rw [h] at hi; exact Bool.noConfusion hi

theorem ghz_class_nonzero :
    classZ2 ghzSys ghzTarget ≠ zeroClassZ2 ghzSys :=
  (parityFunctional_vanishes_on_coboundary ghzSys (fun _ => true)
    (parityFunctional_vanishes_of_basis ghzSys (fun _ => true) ghz_basis_parity_zero)
    ghzTarget rfl).1

theorem ghz_no_global_section :
    ¬ ∃ x : Fin 6 → Bool, ghzSys.d0Mod2 x = ghzTarget :=
  (parityFunctional_vanishes_on_coboundary ghzSys (fun _ => true)
    (parityFunctional_vanishes_of_basis ghzSys (fun _ => true) ghz_basis_parity_zero)
    ghzTarget rfl).2

def ghzFlippedControlVal : Fin 6 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true
  | _ => false

theorem ghz_flippedControl_glues_and_class_zero :
    ghzSys.d0Mod2 ghzFlippedControlVal = ghzFlippedTarget ∧
    classZ2 ghzSys ghzFlippedTarget = zeroClassZ2 ghzSys := by
  have hall : finAllZ2 4 (fun j => ghzSys.d0Mod2 ghzFlippedControlVal j == ghzFlippedTarget j) = true := rfl
  have hg : ghzSys.d0Mod2 ghzFlippedControlVal = ghzFlippedTarget :=
    funext fun j => beq_iff_eq.mp ((finAllZ2_eq_true_iff _).mp hall j)
  exact ⟨hg, (glues_iff_class_zero ghzSys ghzFlippedTarget).mp ⟨ghzFlippedControlVal, hg⟩⟩

/-! ## 5. Benchmark (c): 3-window Specker parity triangle (`DER-52` and `DER-116`) -/

/-- Three pairwise overlap windows `[0, 1], [1, 2], [2, 0]` on `3` variables. -/
def speckerInc : Fin 3 → List (Fin 3)
  | ⟨0, _⟩ => [0, 1]
  | ⟨1, _⟩ => [1, 2]
  | ⟨2, _⟩ => [2, 0]
  | ⟨_ + 3, _⟩ => []

def speckerSys : Z2CochainSystem := mkIncidenceSystem 3 3 speckerInc

/-- `DER-52` frustrated 3-window target `(false, false, true)` (`x0 = x1`, `x1 = x2`, `x2 ≠ x0`). -/
def speckerTarget : Fin 3 → Bool := fun j => j.val == 2

/-- `DER-116` anti-correlated Specker target `(true, true, true)` (`x0 ≠ x1`, `x1 ≠ x2`, `x2 ≠ x0`). -/
def speckerAllOddTarget : Fin 3 → Bool := fun _ => true

theorem speckerParity_local_and_pairwise_inhabited :
    (∀ j : Fin 3, ∃ xLoc : Fin 3 → Bool, speckerSys.d0Mod2 xLoc j = speckerTarget j) ∧
    (∀ j1 j2 : Fin 3, j1 ≠ j2 →
      ∃ xPair : Fin 3 → Bool,
        speckerSys.d0Mod2 xPair j1 = speckerTarget j1 ∧
        speckerSys.d0Mod2 xPair j2 = speckerTarget j2) := by
  refine ⟨?_, ?_⟩
  · intro j
    match j with
    | ⟨0, _⟩ => exact ⟨fun _ => false, rfl⟩
    | ⟨1, _⟩ => exact ⟨fun _ => false, rfl⟩
    | ⟨2, _⟩ => exact ⟨fun i => i.val == 2, rfl⟩
    | ⟨q + 3, hlt⟩ => exact False.elim (by omega)
  · intro j1 j2 hne
    match j1, j2 with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨fun _ => false, rfl, rfl⟩
    | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨fun i => i.val == 2, rfl, rfl⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨fun _ => false, rfl, rfl⟩
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
    | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨fun i => i.val != 0, rfl, rfl⟩
    | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨fun i => i.val == 2, rfl, rfl⟩
    | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨fun i => i.val != 0, rfl, rfl⟩
    | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hne
    | ⟨q + 3, hlt⟩, _ => exact False.elim (by omega)
    | _, ⟨q + 3, hlt⟩ => exact False.elim (by omega)

theorem specker_basis_parity_zero :
    ∀ i : Fin 3, parityEval (fun _ => true) (speckerSys.d0Mod2 (basisVar i)) = false := by
  have hall : finAllZ2 3 (fun i => !parityEval (fun _ => true) (speckerSys.d0Mod2 (basisVar i))) = true := rfl
  intro i
  have hi := (finAllZ2_eq_true_iff _).mp hall i
  cases h : parityEval (fun _ => true) (speckerSys.d0Mod2 (basisVar i))
  · rfl
  · rw [h] at hi; exact Bool.noConfusion hi

theorem speckerParity_class_nonzero :
    classZ2 speckerSys speckerTarget ≠ zeroClassZ2 speckerSys :=
  (parityFunctional_vanishes_on_coboundary speckerSys (fun _ => true)
    (parityFunctional_vanishes_of_basis speckerSys (fun _ => true) specker_basis_parity_zero)
    speckerTarget rfl).1

theorem speckerAllOdd_class_nonzero :
    classZ2 speckerSys speckerAllOddTarget ≠ zeroClassZ2 speckerSys :=
  (parityFunctional_vanishes_on_coboundary speckerSys (fun _ => true)
    (parityFunctional_vanishes_of_basis speckerSys (fun _ => true) specker_basis_parity_zero)
    speckerAllOddTarget rfl).1

/-- `DER-52` (`speckerTarget`) and `DER-116` (`speckerAllOddTarget`) represent the exact same
nonzero cohomology class in `H1Z2 speckerSys` via 0-cochain flip `(false, true, false)`. -/
theorem speckerTarget_eq_speckerAllOdd_class :
    classZ2 speckerSys speckerTarget = classZ2 speckerSys speckerAllOddTarget := by
  apply Quotient.sound
  refine ⟨fun i => i.val == 1, fun j => ?_⟩
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨q + 3, hlt⟩ => change q + 3 < 3 at hlt; exact False.elim (by omega)

/-- Joint bridge connecting `speckerSys` cohomology to `DER-52` (`three_window_frustrated_parity_obstruction`)
and `DER-116` (`specker_no_global_table`). -/
theorem specker_cohom_and_marginal_bridge :
    (¬ ∃ x : Fin 3 → Bool, speckerSys.d0Mod2 x = speckerTarget) ∧
    (¬ ∃ x0 x1 x2 : Bool, x0 = x1 ∧ x1 = x2 ∧ x2 ≠ x0) ∧
    (∀ d000 d001 d010 d011 d100 d101 d110 d111 : Int,
      0 ≤ d000 → 0 ≤ d111 →
      MargAB d000 d001 d010 d011 d100 d101 d110 d111 →
      MargBC d000 d001 d010 d011 d100 d101 d110 d111 →
      MargCA d000 d001 d010 d011 d100 d101 d110 d111 → False) :=
  ⟨fun hex => speckerParity_class_nonzero ((glues_iff_class_zero speckerSys speckerTarget).mp hex),
   three_window_frustrated_parity_obstruction.2.2.2,
   specker_no_global_table⟩

/-! ## 6. Benchmark (d): Generic `AllEven` odd-context family (`DER-116` Part A) over `Bool` -/

/-- Convert a `Bool` ray valuation into a `{0, 1}`-valued `Nat` ray valuation for `DER-116`. -/
def natValOfBool (b : Nat → Bool) (r : Nat) : Nat :=
  cond (b r) 1 0

theorem listXorMap_true_iff_ctxSum_odd (b : Nat → Bool) :
    ∀ c : List Nat, (listXorMap b c = true) ↔ (ctxSum (natValOfBool b) c % 2 = 1)
  | [] => ⟨fun h => Bool.noConfusion h, fun h => by simp [ctxSum] at h⟩
  | r :: rs => by
      have ih : (listXorMap b rs = true) ↔ ((List.map (natValOfBool b) rs).sum % 2 = 1) :=
        listXorMap_true_iff_ctxSum_odd b rs
      simp only [listXorMap, ctxSum, List.map_cons, List.sum_cons, natValOfBool]
      cases b r with
      | false =>
          dsimp only [cond]
          have hfalse_xor : ∀ u : Bool, (false ^^ u) = u := fun u => by cases u <;> rfl
          rw [hfalse_xor]
          constructor
          · intro h; have hm := ih.mp h; omega
          · intro h; exact ih.mpr (by omega)
      | true =>
          dsimp only [cond]
          constructor
          · intro h
            cases hsub : listXorMap b rs with
            | false =>
                have hnot : ¬ ((List.map (natValOfBool b) rs).sum % 2 = 1) :=
                  fun hm => Bool.noConfusion (hsub.symm.trans (ih.mpr hm))
                omega
            | true =>
                rw [hsub] at h
                exact Bool.noConfusion h
          · intro h
            cases hsub : listXorMap b rs with
            | false => rfl
            | true =>
                have hm := ih.mp hsub
                omega

theorem sum_mod2_of_all_odd (b : Nat → Bool) :
    ∀ cs : List (List Nat),
      (∀ c ∈ cs, listXorMap b c = true) → total (natValOfBool b) cs % 2 = cs.length % 2
  | [], _ => rfl
  | c :: cs, hall => by
      have hc : listXorMap b c = true := hall c List.mem_cons_self
      have hmod1 : ctxSum (natValOfBool b) c % 2 = 1 :=
        (listXorMap_true_iff_ctxSum_odd b c).mp hc
      have ih := sum_mod2_of_all_odd b cs (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
      simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Generic `Bool` `xor` soundness of `DER-116` Part A: if every ray has even incidence degree across
an odd number of contexts, no `Bool` valuation gives every context odd `xor` parity (`true`). -/
theorem allEven_odd_no_bool_valuation (cs : List (List Nat))
    (he : AllEven cs) (ho : cs.length % 2 = 1) :
    ¬ ∃ b : Nat → Bool, ∀ c ∈ cs, listXorMap b c = true := by
  rintro ⟨b, hb⟩
  have h1 := total_even (natValOfBool b) cs he
  have h2 := sum_mod2_of_all_odd b cs hb
  omega

/-- Map a `Nat` ray list into `List (Fin numVars)` by retaining indices `< numVars`. -/
def clipRays (numVars : Nat) : List Nat → List (Fin numVars)
  | [] => []
  | r :: rs =>
      if hr : r < numVars then ⟨r, hr⟩ :: clipRays numVars rs
      else clipRays numVars rs

theorem listXorMap_clipRays {numVars : Nat} (x : Fin numVars → Bool) :
    ∀ (c : List Nat),
      (∀ r ∈ c, r < numVars) →
      listXorMap x (clipRays numVars c) =
        listXorMap (fun r => if hr : r < numVars then x ⟨r, hr⟩ else false) c
  | [], _ => rfl
  | r :: rs, hbound => by
      have hr : r < numVars := hbound r List.mem_cons_self
      have hrs : ∀ r' ∈ rs, r' < numVars := fun r' hm => hbound r' (List.mem_cons_of_mem _ hm)
      simp only [clipRays, dif_pos hr, listXorMap, listXorMap_clipRays x rs hrs]

/-- `Z2CochainSystem` built from any bounded `List (List Nat)` context family from `DER-116`. -/
def sysOfContextList (numVars : Nat) (cs : List (List Nat)) : Z2CochainSystem :=
  mkIncidenceSystem numVars cs.length (fun j => clipRays numVars (cs[j.val]'j.isLt))

/-- Every bounded `AllEven` odd-context list from `DER-116` Part A induces a nonzero cohomology class
in `H1Z2 (sysOfContextList numVars cs)` on the all-`true` context target. -/
theorem allEven_odd_class_nonzero (numVars : Nat) (cs : List (List Nat))
    (hbound : ∀ r ∈ cs.flatten, r < numVars)
    (he : AllEven cs) (ho : cs.length % 2 = 1) :
    classZ2 (sysOfContextList numVars cs) (fun _ => true) ≠
      zeroClassZ2 (sysOfContextList numVars cs) := by
  intro heq
  obtain ⟨x, hx⟩ := (glues_iff_class_zero (sysOfContextList numVars cs) (fun _ => true)).mpr heq
  change Fin numVars → Bool at x
  apply allEven_odd_no_bool_valuation cs he ho
  refine ⟨fun r => if hr : r < numVars then x ⟨r, hr⟩ else false, ?_⟩
  intro c hc
  obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hc
  have hj := congrFun hx ⟨idx, hlt⟩
  change listXorMap x (clipRays numVars cs[idx]) = true at hj
  have hc_bound : ∀ r ∈ cs[idx], r < numVars := by
    intro r hr_mem
    exact hbound r (List.mem_flatten.mpr ⟨cs[idx], List.getElem_mem hlt, hr_mem⟩)
  rw [← listXorMap_clipRays x cs[idx] hc_bound]
  exact hj

end WitnessedDifference.CechContextCohomology
