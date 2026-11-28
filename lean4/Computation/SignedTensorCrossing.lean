/-
Copyright (c) 2026 Omega Codex. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Omega Codex Contributors
-/

import Computation.SignedSumCount
import Computation.CountDerivLowerBounds
import WitnessedDifference.ConstructiveRationalHost

set_option autoImplicit false

namespace OmegaCodex.Computation.SignedTensorCrossing

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost
open OmegaCodex.Computation.CountDerivLowerBounds

/-! ## Part 1. Common Tensor Mechanism, 3-Bit Crossing `2X = R + C`, and Qualifications (`FI-03`, `FI-04`, `FI-06`) -/

/-- `paper_(1).md` Definition 1: `F : α → β → Int` factors through `c` bits when
    `F z z' = ∑_{θ ∈ {0,1}^c} f(z, θ) * f'(z', θ)` for integer tables `f, f'`. -/
def FactorsThroughBits {α β : Type} (F : α → β → Int) (c : Nat) : Prop :=
  ∃ (f : α → (Fin c → Bool) → Int) (f' : β → (Fin c → Bool) → Int),
    ∀ z z', F z z' = finSum (fun θ : Fin (2 ^ c) => f z (bitsOfFin c θ) * f' z' (bitsOfFin c θ))

/-- Magnitude-bounded `c`-bit factorization (`|f|, |f'| ≤ B`) from `paper_(1).md` Lemma 2(b). -/
def FactorsThroughBitsBounded {α β : Type} (F : α → β → Int) (c B : Nat) : Prop :=
  ∃ (f : α → (Fin c → Bool) → Int) (f' : β → (Fin c → Bool) → Int),
    (∀ z θ, (f z θ).natAbs ≤ B) ∧
    (∀ z' θ, (f' z' θ).natAbs ≤ B) ∧
    ∀ z z', F z z' = finSum (fun θ : Fin (2 ^ c) => f z (bitsOfFin c θ) * f' z' (bitsOfFin c θ))

theorem finOfBits_bitsOfFin (c : Nat) (θ : Fin (2 ^ c)) :
    finOfBits c (bitsOfFin c θ) = θ :=
  bitsOfFin_injective c (bitsOfFin_finOfBits c (bitsOfFin c θ))

theorem factorsThroughBits_iff_hasFactorRank {α β : Type} (F : α → β → Int) (c : Nat) :
    FactorsThroughBits F c ↔ HasFactorRank F (2 ^ c) := by
  constructor
  · rintro ⟨f, f', hF⟩
    exact ⟨fun θ z => f z (bitsOfFin c θ), fun θ z' => f' z' (bitsOfFin c θ), hF⟩
  · rintro ⟨g, h, hF⟩
    refine ⟨fun z bits => g (finOfBits c bits) z, fun z' bits => h (finOfBits c bits) z', ?_⟩
    intro z z'
    rw [hF z z']
    apply finSum_congr
    intro θ
    dsimp only
    rw [finOfBits_bitsOfFin c θ]

theorem factorsThroughBits_mul {α β : Type} {F₁ F₂ : α → β → Int} {c₁ c₂ : Nat}
    (h₁ : FactorsThroughBits F₁ c₁) (h₂ : FactorsThroughBits F₂ c₂) :
    FactorsThroughBits (fun z z' => F₁ z z' * F₂ z z') (c₁ + c₂) := by
  rw [factorsThroughBits_iff_hasFactorRank] at h₁ h₂ ⊢
  rw [Nat.pow_add]
  exact hasFactorRank_mul h₁ h₂

theorem factorsThroughBits_eqAssign {α β : Type} (c : Nat)
    (π : α → (Fin c → Bool)) (π' : β → (Fin c → Bool)) :
    FactorsThroughBits (fun z z' => if eqAssign c (π z) (π' z') then 1 else 0) c := by
  refine ⟨fun z θ => if eqAssign c (π z) θ then 1 else 0,
          fun z' θ => if eqAssign c (π' z') θ then 1 else 0, ?_⟩
  intro z z'
  have hterm : ∀ θ : Fin (2 ^ c),
      (if eqAssign c (π z) (bitsOfFin c θ) then (1 : Int) else 0) *
      (if eqAssign c (π' z') (bitsOfFin c θ) then 1 else 0) =
      if θ = finOfBits c (π z) then (if eqAssign c (π z) (π' z') then 1 else 0) else 0 := by
    intro θ
    by_cases hθ : θ = finOfBits c (π z)
    · subst hθ
      rw [if_pos rfl, bitsOfFin_finOfBits]
      have hself : eqAssign c (π z) (π z) = true := (eqAssign_eq_true_iff c _ _).mpr rfl
      rw [if_pos hself, Int.one_mul]
      by_cases heq : eqAssign c (π z) (π' z') = true
      · have hp : π z = π' z' := (eqAssign_eq_true_iff c _ _).mp heq
        rw [← hp, if_pos hself]
      · have hne : eqAssign c (π' z') (π z) = false := by
          cases hsym : eqAssign c (π' z') (π z) with
          | false => rfl
          | true =>
            have hp : π' z' = π z := (eqAssign_eq_true_iff c _ _).mp hsym
            exact False.elim (heq ((eqAssign_eq_true_iff c _ _).mpr hp.symm))
        rw [if_neg heq, hne]
        rfl
    · rw [if_neg hθ]
      have hnot : ¬ (eqAssign c (π z) (bitsOfFin c θ) = true) := by
        intro heq
        have hp : π z = bitsOfFin c θ := (eqAssign_eq_true_iff c _ _).mp heq
        apply hθ
        rw [hp, finOfBits_bitsOfFin]
      rw [if_neg hnot, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta (finOfBits c (π z))]

/-- `paper.md` Lemma A.3 two-hub graph tensor `⟨r⟩_{o₁,o₂} ⊗ ⟨n₁⟩_{p,o₁} ⊗ ⟨n₂⟩_{q,o₂}`:
    hub `o₁` holds `(p', i₁) ∈ Fin n₁ × Fin r` and hub `o₂` holds `(q', i₂) ∈ Fin n₂ × Fin r`. -/
def twoHubWireTensor (n₁ n₂ r : Nat)
    (p : Fin n₁) (q : Fin n₂) (h₁ : Fin n₁ × Fin r) (h₂ : Fin n₂ × Fin r) : Int :=
  if p = h₁.1 ∧ q = h₂.1 ∧ h₁.2 = h₂.2 then 1 else 0

/-- Contracting local linear maps `A₁` at hub `o₁` and `A₂` at hub `o₂` against `twoHubWireTensor`. -/
def evalTwoHubRestriction {n₁ n₂ r : Nat}
    (A₁ : Fin n₁ → Fin r → Int) (A₂ : Fin n₂ → Fin r → Int)
    (p : Fin n₁) (q : Fin n₂) : Int :=
  finSum (fun p' : Fin n₁ =>
    finSum (fun i₁ : Fin r =>
      finSum (fun q' : Fin n₂ =>
        finSum (fun i₂ : Fin r =>
          A₁ p' i₁ * A₂ q' i₂ * twoHubWireTensor n₁ n₂ r p q (p', i₁) (q', i₂)))))

def IsTwoHubWireRestriction {n₁ n₂ : Nat} (F : Fin n₁ → Fin n₂ → Int) (r : Nat) : Prop :=
  ∃ (A₁ : Fin n₁ → Fin r → Int) (A₂ : Fin n₂ → Fin r → Int),
    ∀ p q, F p q = evalTwoHubRestriction A₁ A₂ p q

theorem evalTwoHubRestriction_eq_finSum {n₁ n₂ r : Nat}
    (A₁ : Fin n₁ → Fin r → Int) (A₂ : Fin n₂ → Fin r → Int)
    (p : Fin n₁) (q : Fin n₂) :
    evalTwoHubRestriction A₁ A₂ p q = finSum (fun i : Fin r => A₁ p i * A₂ q i) := by
  unfold evalTwoHubRestriction twoHubWireTensor
  have h1 : ∀ (p' : Fin n₁) (i₁ : Fin r) (q' : Fin n₂),
      finSum (fun i₂ : Fin r =>
        A₁ p' i₁ * A₂ q' i₂ * (if p = p' ∧ q = q' ∧ i₁ = i₂ then 1 else 0)) =
      if q' = q then (if p = p' then A₁ p' i₁ * A₂ q i₁ else 0) else 0 := by
    intro p' i₁ q'
    have hcongr : ∀ i₂ : Fin r,
        A₁ p' i₁ * A₂ q' i₂ * (if p = p' ∧ q = q' ∧ i₁ = i₂ then 1 else 0) =
        if i₂ = i₁ then (if q' = q then (if p = p' then A₁ p' i₁ * A₂ q i₁ else 0) else 0) else 0 := by
      intro i₂
      by_cases hi : i₂ = i₁
      · subst hi
        rw [if_pos rfl]
        by_cases hq : q' = q
        · subst hq
          rw [if_pos rfl]
          by_cases hp : p = p'
          · subst hp; simp
          · simp [hp]
        · have hne : ¬ (q = q') := fun h => hq h.symm
          simp [hq, hne]
      · have hne : ¬ (i₁ = i₂) := fun h => hi h.symm
        simp [hi, hne]
    rw [finSum_congr hcongr, finSum_delta i₁]
  have h2 : ∀ (p' : Fin n₁) (i₁ : Fin r),
      finSum (fun q' : Fin n₂ =>
        finSum (fun i₂ : Fin r =>
          A₁ p' i₁ * A₂ q' i₂ * (if p = p' ∧ q = q' ∧ i₁ = i₂ then 1 else 0))) =
      if p = p' then A₁ p' i₁ * A₂ q i₁ else 0 := by
    intro p' i₁
    rw [finSum_congr (h1 p' i₁), finSum_delta q]
  have h3 : ∀ p' : Fin n₁,
      finSum (fun i₁ : Fin r =>
        finSum (fun q' : Fin n₂ =>
          finSum (fun i₂ : Fin r =>
            A₁ p' i₁ * A₂ q' i₂ * (if p = p' ∧ q = q' ∧ i₁ = i₂ then 1 else 0)))) =
      if p' = p then finSum (fun i : Fin r => A₁ p i * A₂ q i) else 0 := by
    intro p'
    rw [finSum_congr (h2 p')]
    by_cases hp : p' = p
    · subst hp
      rw [if_pos rfl]
      exact finSum_congr fun i => if_pos rfl
    · rw [if_neg hp]
      have hne : ¬ (p = p') := fun h => hp h.symm
      rw [finSum_congr (fun _ => if_neg hne), finSum_zero]
  rw [finSum_congr h3, finSum_delta p]

theorem isTwoHubWireRestriction_iff_hasFactorRank {n₁ n₂ : Nat}
    (F : Fin n₁ → Fin n₂ → Int) (r : Nat) :
    IsTwoHubWireRestriction F r ↔ HasFactorRank F r := by
  constructor
  · rintro ⟨A₁, A₂, hF⟩
    refine ⟨fun i p => A₁ p i, fun i q => A₂ q i, ?_⟩
    intro p q
    rw [hF p q, evalTwoHubRestriction_eq_finSum]
  · rintro ⟨g, h, hF⟩
    refine ⟨fun p i => g i p, fun q i => h i q, ?_⟩
    intro p q
    rw [hF p q, evalTwoHubRestriction_eq_finSum]

theorem factorsThroughBits_iff_twoHubWireRestriction {n₁ n₂ : Nat}
    (F : Fin n₁ → Fin n₂ → Int) (c : Nat) :
    FactorsThroughBits F c ↔ IsTwoHubWireRestriction F (2 ^ c) :=
  (factorsThroughBits_iff_hasFactorRank F c).trans
    (isTwoHubWireRestriction_iff_hasFactorRank F (2 ^ c)).symm

/-- Equivalence between `paper_(1).md` Definition 3 two-party `(2, λ)`-clique copy-agreement sums
    and `paper.md` §2.3 shared-wire contraction on edge capacity `d = 2 ^ λ`. -/
def evalTwoNodeCliqueCopy {d : Nat} (W₁ W₂ : Fin d → Int) : Int :=
  finSum (fun z₁ : Fin d => finSum (fun z₂ : Fin d =>
    if z₁ = z₂ then W₁ z₁ * W₂ z₂ else 0))

def evalSharedWireEdge {d : Nat} (W₁ W₂ : Fin d → Int) : Int :=
  finSum (fun σ : Fin d => W₁ σ * W₂ σ)

theorem cliqueCopy_eq_sharedWireEdge {d : Nat} (W₁ W₂ : Fin d → Int) :
    evalTwoNodeCliqueCopy W₁ W₂ = evalSharedWireEdge W₁ W₂ := by
  unfold evalTwoNodeCliqueCopy evalSharedWireEdge
  apply finSum_congr
  intro z₁
  have hinner : ∀ z₂ : Fin d,
      (if z₁ = z₂ then W₁ z₁ * W₂ z₂ else 0) =
      (if z₂ = z₁ then W₁ z₁ * W₂ z₁ else 0) := by
    intro z₂
    by_cases h : z₂ = z₁
    · subst h; simp
    · have h' : ¬ (z₁ = z₂) := fun heq => h heq.symm
      simp [h, h']
  rw [finSum_congr hinner, finSum_delta z₁]

/-! ### 3-Bit Crossing Tensor & Asymmetric Octonion Decomposition (`2X = R + C`, `FI-04`) -/

abbrev Block3 := Bool × Bool × Bool

def zero3 : Block3 := (false, false, false)
def one3  : Block3 := (false, false, true)

def block3ToFin8 (p : Block3) : Fin 8 :=
  ⟨(if p.1 then 4 else 0) + (if p.2.1 then 2 else 0) + (if p.2.2 then 1 else 0),
   by rcases p with ⟨p1, p2, p3⟩; cases p1 <;> cases p2 <;> cases p3 <;> decide⟩

def natToBlock3 : Nat → Block3
  | 0 => (false, false, false)
  | 1 => (false, false, true)
  | 2 => (false, true, false)
  | 3 => (false, true, true)
  | 4 => (true, false, false)
  | 5 => (true, false, true)
  | 6 => (true, true, false)
  | _ => (true, true, true)

def fin8ToBlock3 (i : Fin 8) : Block3 := natToBlock3 i.val

theorem fin8ToBlock3_left_inv (p : Block3) : fin8ToBlock3 (block3ToFin8 p) = p := by
  rcases p with ⟨p1, p2, p3⟩
  cases p1 <;> cases p2 <;> cases p3 <;> decide

theorem fin8ToBlock3_right_inv (i : Fin 8) : block3ToFin8 (fin8ToBlock3 i) = i := by
  revert i; decide

def pairBlock3ToFin64 (p q : Block3) : Fin 64 :=
  ⟨8 * (block3ToFin8 p).val + (block3ToFin8 q).val,
   by have hp := (block3ToFin8 p).isLt; have hq := (block3ToFin8 q).isLt; omega⟩

def fin64ToPairBlock3 (a : Fin 64) : Block3 × Block3 :=
  (fin8ToBlock3 ⟨a.val / 8, by have := a.isLt; omega⟩,
   fin8ToBlock3 ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩)

theorem fin64ToPairBlock3_left_inv (p q : Block3) :
    fin64ToPairBlock3 (pairBlock3ToFin64 p q) = (p, q) := by
  unfold fin64ToPairBlock3 pairBlock3ToFin64
  have hp := (block3ToFin8 p).isLt
  have hq := (block3ToFin8 q).isLt
  have hdiv : (8 * (block3ToFin8 p).val + (block3ToFin8 q).val) / 8 = (block3ToFin8 p).val := by omega
  have hmod : (8 * (block3ToFin8 p).val + (block3ToFin8 q).val) % 8 = (block3ToFin8 q).val := by omega
  have hf1 : (⟨(8 * (block3ToFin8 p).val + (block3ToFin8 q).val) / 8, by omega⟩ : Fin 8) =
      block3ToFin8 p := Fin.ext hdiv
  have hf2 : (⟨(8 * (block3ToFin8 p).val + (block3ToFin8 q).val) % 8, by omega⟩ : Fin 8) =
      block3ToFin8 q := Fin.ext hmod
  dsimp only
  rw [hf1, hf2, fin8ToBlock3_left_inv, fin8ToBlock3_left_inv]

theorem fin64ToPairBlock3_right_inv (a : Fin 64) :
    pairBlock3ToFin64 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2 = a := by
  revert a; decide

def swapFin64 (a : Fin 64) : Fin 64 :=
  let pq := fin64ToPairBlock3 a
  pairBlock3ToFin64 pq.2 pq.1

theorem swapFin64_involutive (a : Fin 64) : swapFin64 (swapFin64 a) = a := by
  revert a; decide

def xor3 (p q : Block3) : Block3 :=
  (xor p.1 q.1, xor p.2.1 q.2.1, xor p.2.2 q.2.2)

theorem xor3_self (p : Block3) : xor3 p p = zero3 := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem xor3_zero_right (p : Block3) : xor3 p zero3 = p := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem xor3_zero_left (p : Block3) : xor3 zero3 p = p := by
  rcases p with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

theorem xor3_comm (p q : Block3) : xor3 p q = xor3 q p := by
  rcases p with ⟨a1, b1, c1⟩; rcases q with ⟨a2, b2, c2⟩
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> rfl

theorem xor3_assoc (p q r : Block3) : xor3 (xor3 p q) r = xor3 p (xor3 q r) := by
  rcases p with ⟨a1, b1, c1⟩; rcases q with ⟨a2, b2, c2⟩; rcases r with ⟨a3, b3, c3⟩
  cases a1 <;> cases b1 <;> cases c1 <;>
  cases a2 <;> cases b2 <;> cases c2 <;>
  cases a3 <;> cases b3 <;> cases c3 <;> rfl

theorem xor3_eq_zero_iff (p q : Block3) : xor3 p q = zero3 ↔ p = q := by
  rcases p with ⟨a1, b1, c1⟩; rcases q with ⟨a2, b2, c2⟩
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> decide

/-- Asymmetric octonion exponent `ϕ(p, q)` (`paper_(1).md` §4 Eq. 27):
    `p1*q1 ⊕ p1*q2 ⊕ p1*q3 ⊕ p2*q2 ⊕ p2*q3 ⊕ p3*q3 ⊕ q1*p2*p3 ⊕ p1*q2*p3 ⊕ p1*p2*q3`. -/
def phi3 (p q : Block3) : Bool :=
  let (p1, p2, p3) := p
  let (q1, q2, q3) := q
  xor (xor (xor (xor (xor (xor (xor (xor
    (p1 && q1) (p1 && q2)) (p1 && q3))
    (p2 && q2)) (p2 && q3)) (p3 && q3))
    (q1 && p2 && p3)) (p1 && q2 && p3)) (p1 && p2 && q3)

def sigma3 (p q : Block3) : Int :=
  if phi3 p q then -1 else 1

def psi3 (k p q : Block3) : Int :=
  if xor3 p q == k then sigma3 p q else 0

def crossing3 (x y u v : Block3) : Int :=
  if x == v && y == u then 1 else 0

def pieceR (x y u v : Block3) : Int :=
  if xor3 (xor3 x y) (xor3 u v) == zero3 then sigma3 x y * sigma3 v u else 0

def pieceC (x y u v : Block3) : Int :=
  if xor3 (xor3 x y) (xor3 u v) == zero3 then sigma3 x u * sigma3 v y else 0

theorem sigma3_asymmetric : ∃ p q : Block3, sigma3 p q ≠ sigma3 q p :=
  ⟨(true, false, false), (false, true, false), by decide⟩

theorem sigma3_sq (p q : Block3) : sigma3 p q * sigma3 p q = 1 := by
  unfold sigma3
  cases phi3 p q <;> rfl

private theorem phi3_cancel_core :
    ∀ (ip iq iq' : Fin 8),
      let p := fin8ToBlock3 ip
      let q := fin8ToBlock3 iq
      let q' := fin8ToBlock3 iq'
      let p' := xor3 (xor3 p q) q'
      iq = iq' ∨ xor (phi3 p q) (phi3 p' q') = !xor (phi3 p q') (phi3 p' q) := by
  decide

/-- Degen-Graves / octonion sign cancellation (`paper_(1).md` Eq. 28):
    when `p ⊕ q = p' ⊕ q'` and `q ≠ q'`, `sigma3 p q * sigma3 p' q' + sigma3 p q' * sigma3 p' q = 0`. -/
theorem sigma3_cancel (p q p' q' : Block3)
    (hxor : xor3 p q = xor3 p' q') (hne : q ≠ q') :
    sigma3 p q * sigma3 p' q' + sigma3 p q' * sigma3 p' q = 0 := by
  have hp' : p' = xor3 (xor3 p q) q' := by
    rw [hxor, xor3_assoc, xor3_self, xor3_zero_right]
  subst hp'
  have hcore := phi3_cancel_core (block3ToFin8 p) (block3ToFin8 q) (block3ToFin8 q')
  simp only [fin8ToBlock3_left_inv] at hcore
  rcases hcore with heq_idx | hbit
  · exfalso
    apply hne
    have := congrArg fin8ToBlock3 heq_idx
    rw [fin8ToBlock3_left_inv, fin8ToBlock3_left_inv] at this
    exact this
  · unfold sigma3
    cases h1 : phi3 p q <;>
    cases h2 : phi3 (xor3 (xor3 p q) q') q' <;>
    cases h3 : phi3 p q' <;>
    cases h4 : phi3 (xor3 (xor3 p q) q') q <;>
    (rw [h1, h2, h3, h4] at hbit; first | contradiction | decide)

theorem pieceR_eq_psi_sum (x y u v : Block3) :
    pieceR x y u v = finSum (fun ik : Fin 8 => psi3 (fin8ToBlock3 ik) x y * psi3 (fin8ToBlock3 ik) v u) := by
  let ik₀ := block3ToFin8 (xor3 x y)
  have hterm : ∀ ik : Fin 8,
      psi3 (fin8ToBlock3 ik) x y * psi3 (fin8ToBlock3 ik) v u =
      if ik = ik₀ then pieceR x y u v else 0 := by
    intro ik
    by_cases hik : ik = ik₀
    · subst hik
      rw [if_pos rfl]
      unfold psi3 pieceR ik₀
      rw [fin8ToBlock3_left_inv]
      have hself : (xor3 x y == xor3 x y) = true := beq_self_eq_true _
      rw [if_pos hself]
      have hiff : (xor3 v u == xor3 x y) = (xor3 (xor3 x y) (xor3 u v) == zero3) := by
        by_cases h1 : xor3 v u = xor3 x y
        · have h2 : xor3 (xor3 x y) (xor3 u v) = zero3 := by
            rw [xor3_comm u v, h1, xor3_self]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : xor3 (xor3 x y) (xor3 u v) ≠ zero3 := by
            intro hz
            have heq := (xor3_eq_zero_iff _ _).mp hz
            rw [xor3_comm u v] at heq
            exact h1 heq.symm
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      rw [hiff]
      cases (xor3 (xor3 x y) (xor3 u v) == zero3) <;> simp
    · rw [if_neg hik]
      unfold psi3
      have hne : ¬ ((xor3 x y == fin8ToBlock3 ik) = true) := by
        intro heq
        have hx := eq_of_beq heq
        apply hik
        have := congrArg block3ToFin8 hx.symm
        rw [fin8ToBlock3_right_inv] at this
        exact this
      rw [if_neg hne, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta ik₀]

theorem pieceC_eq_pieceR_swap (x y u v : Block3) :
    pieceC x y u v = pieceR x u y v := by
  unfold pieceC pieceR
  have hxor : xor3 (xor3 x y) (xor3 u v) = xor3 (xor3 x u) (xor3 y v) := by
    rw [xor3_assoc, ← xor3_assoc y u v, xor3_comm y u, xor3_assoc u y v, ← xor3_assoc]
  rw [hxor]

theorem pieceC_eq_psi_sum (x y u v : Block3) :
    pieceC x y u v = finSum (fun ik : Fin 8 => psi3 (fin8ToBlock3 ik) x u * psi3 (fin8ToBlock3 ik) v y) := by
  rw [pieceC_eq_pieceR_swap, pieceR_eq_psi_sum]

/-- Exact 4,096-input 3-bit crossing decomposition `2 * X(x,y,u,v) = R(x,y,u,v) + C(x,y,u,v)`. -/
theorem two_crossing3_eq_add (x y u v : Block3) :
    2 * crossing3 x y u v = pieceR x y u v + pieceC x y u v := by
  unfold crossing3 pieceR pieceC
  by_cases hpar : (xor3 (xor3 x y) (xor3 u v) == zero3) = true
  · rw [if_pos hpar, if_pos hpar]
    have hzero : xor3 (xor3 x y) (xor3 u v) = zero3 := eq_of_beq hpar
    have hxy_vu : xor3 x y = xor3 v u := by
      have heq := (xor3_eq_zero_iff _ _).mp hzero
      rw [heq, xor3_comm]
    by_cases hyu : y = u
    · subst hyu
      have hxv : x = v := by
        have h1 : xor3 (xor3 x y) y = xor3 (xor3 v y) y := congrArg (fun z => xor3 z y) hxy_vu
        rw [xor3_assoc, xor3_self, xor3_zero_right, xor3_assoc, xor3_self, xor3_zero_right] at h1
        exact h1
      subst hxv
      simp [sigma3_sq]
    · have hnot : (x == v && y == u) = false := by
        cases hxv : (x == v) <;> simp [hyu]
      rw [hnot]
      simp only [Bool.false_eq_true, ite_false, Int.mul_zero]
      exact (sigma3_cancel x y v u hxy_vu hyu).symm
  · rw [if_neg hpar, if_neg hpar]
    have hnot : (x == v && y == u) = false := by
      by_cases hxv : x = v
      · by_cases hyu : y = u
        · subst hxv; subst hyu
          exfalso
          apply hpar
          rw [xor3_comm y x, xor3_self]
          rfl
        · simp [hxv, hyu]
      · simp [hxv]
    rw [hnot]
    rfl

/-! ### Qualifications & Negative Controls (`FI-06`) -/

theorem abs_pieces_break_at_000_000_001_001 :
    crossing3 zero3 zero3 one3 one3 = 0 ∧
    pieceR zero3 zero3 one3 one3 = -1 ∧
    pieceC zero3 zero3 one3 one3 = 1 ∧
    2 * crossing3 zero3 zero3 one3 one3 ≠
      Int.ofNat (pieceR zero3 zero3 one3 one3).natAbs +
      Int.ofNat (pieceC zero3 zero3 one3 one3).natAbs := by
  decide

theorem abs_pieces_break_identity :
    ∃ x y u v : Block3,
      2 * crossing3 x y u v ≠
        Int.ofNat (pieceR x y u v).natAbs + Int.ofNat (pieceC x y u v).natAbs :=
  ⟨zero3, zero3, one3, one3, abs_pieces_break_at_000_000_001_001.2.2.2⟩

def sumBlock3 (f : Block3 → Nat) : Nat :=
  f (false, false, false) + f (false, false, true) +
  f (false, true, false)  + f (false, true, true) +
  f (true, false, false)  + f (true, false, true) +
  f (true, true, false)   + f (true, true, true)

def totalInputs4096 : Nat :=
  sumBlock3 fun _ => sumBlock3 fun _ => sumBlock3 fun _ => sumBlock3 fun _ => 1

theorem totalInputs4096_eq : totalInputs4096 = 4096 := by decide

def absPiecesBreakAt (x y u v : Block3) : Bool :=
  Int.ofNat (pieceR x y u v).natAbs + Int.ofNat (pieceC x y u v).natAbs != 2 * crossing3 x y u v

def absFailureCount : Nat :=
  sumBlock3 fun x => sumBlock3 fun y => sumBlock3 fun u => sumBlock3 fun v =>
    if absPiecesBreakAt x y u v then 1 else 0

private theorem sigma3_natAbs (p q : Block3) : (sigma3 p q).natAbs = 1 := by
  unfold sigma3; cases phi3 p q <;> rfl

private theorem absPiecesBreakAt_iff_parity_offdiag (x y u v : Block3) :
    absPiecesBreakAt x y u v = (xor3 (xor3 x y) (xor3 u v) == zero3 && !(y == u)) := by
  unfold absPiecesBreakAt pieceR pieceC crossing3
  by_cases hpar : (xor3 (xor3 x y) (xor3 u v) == zero3) = true
  · rw [if_pos hpar, if_pos hpar, hpar, Bool.true_and]
    rw [Int.natAbs_mul, sigma3_natAbs, sigma3_natAbs, Int.natAbs_mul, sigma3_natAbs, sigma3_natAbs]
    by_cases hyu : y = u
    · subst hyu
      have hzero : xor3 (xor3 x y) (xor3 y v) = zero3 := eq_of_beq hpar
      have hxv : x = v := by
        have heq := (xor3_eq_zero_iff _ _).mp hzero
        have h1 : xor3 y (xor3 x y) = xor3 y (xor3 y v) := congrArg (xor3 y) heq
        rw [← xor3_assoc, xor3_comm y x, xor3_assoc, xor3_self, xor3_zero_right,
            ← xor3_assoc, xor3_self, xor3_zero_left] at h1
        exact h1
      subst hxv
      simp
    · have hnyu : (y == u) = false := beq_eq_false_iff_ne.mpr hyu
      rw [hnyu, Bool.and_false]
      decide
  · have hparF : (xor3 (xor3 x y) (xor3 u v) == zero3) = false :=
      Bool.eq_false_iff.mpr hpar
    rw [if_neg hpar, if_neg hpar, hparF, Bool.false_and]
    have hnot : (x == v && y == u) = false := by
      by_cases hxv : x = v
      · by_cases hyu : y = u
        · subst hxv; subst hyu
          exfalso; apply hpar
          rw [xor3_comm y x, xor3_self]; rfl
        · simp [hxv, hyu]
      · simp [hxv]
    rw [hnot]
    decide

private theorem sumBlock3_congr {f g : Block3 → Nat} (h : ∀ b, f b = g b) :
    sumBlock3 f = sumBlock3 g := by
  unfold sumBlock3
  simp only [h]

private theorem inner_parityOffDiag_fin8 :
    ∀ (ix iy : Fin 8),
      let x := fin8ToBlock3 ix
      let y := fin8ToBlock3 iy
      (sumBlock3 fun u => sumBlock3 fun v =>
        if xor3 (xor3 x y) (xor3 u v) == zero3 && !(y == u) then 1 else 0) = 7 := by
  decide

/-- Replacing `R` and `C` by `|R|` and `|C|` fails on `448` of the `4,096` inputs (`64 × 7 = 448`). -/
theorem absFailureCount_eq_448 : absFailureCount = 448 := by
  unfold absFailureCount
  have h1 : ∀ x y : Block3,
      (sumBlock3 fun u => sumBlock3 fun v => if absPiecesBreakAt x y u v then 1 else 0) = 7 := by
    intro x y
    have hc : (sumBlock3 fun u => sumBlock3 fun v => if absPiecesBreakAt x y u v then 1 else 0) =
        (sumBlock3 fun u => sumBlock3 fun v =>
          if xor3 (xor3 x y) (xor3 u v) == zero3 && !(y == u) then 1 else 0) := by
      apply sumBlock3_congr; intro u; apply sumBlock3_congr; intro v
      rw [absPiecesBreakAt_iff_parity_offdiag]
    rw [hc]
    have hin := inner_parityOffDiag_fin8 (block3ToFin8 x) (block3ToFin8 y)
    simp only [fin8ToBlock3_left_inv] at hin
    exact hin
  have h2 : (sumBlock3 fun x => sumBlock3 fun y =>
      sumBlock3 fun u => sumBlock3 fun v => if absPiecesBreakAt x y u v then 1 else 0) =
      (sumBlock3 fun _ => sumBlock3 fun _ => 7) := by
    apply sumBlock3_congr; intro x; apply sumBlock3_congr; intro y
    exact h1 x y
  rw [h2]
  decide

/-- Single-piece and combination-rule insufficiency: neither `pieceR` nor `pieceC` alone
    determines `crossing3`, and replacing `+` by `-` fails to recover `2 * crossing3`. -/
theorem single_piece_insufficient :
    (¬ ∃ f : Int → Int, ∀ x y u v : Block3, f (pieceR x y u v) = crossing3 x y u v) ∧
    (¬ ∃ g : Int → Int, ∀ x y u v : Block3, g (pieceC x y u v) = crossing3 x y u v) ∧
    (∃ x y u v : Block3, pieceR x y u v - pieceC x y u v ≠ 2 * crossing3 x y u v) := by
  refine ⟨?_, ?_, ⟨zero3, zero3, zero3, zero3, by decide⟩⟩
  · rintro ⟨f, hf⟩
    have h1 := hf zero3 zero3 zero3 zero3
    have h2 := hf zero3 one3 zero3 one3
    have hr : pieceR zero3 zero3 zero3 zero3 = pieceR zero3 one3 zero3 one3 := by decide
    rw [hr] at h1
    have hx : crossing3 zero3 zero3 zero3 zero3 ≠ crossing3 zero3 one3 zero3 one3 := by decide
    exact hx (h1.symm.trans h2)
  · rintro ⟨g, hg⟩
    have h1 := hg zero3 zero3 zero3 zero3
    have h2 := hg zero3 zero3 one3 one3
    have hc : pieceC zero3 zero3 zero3 zero3 = pieceC zero3 zero3 one3 one3 := by decide
    rw [hc] at h1
    have hx : crossing3 zero3 zero3 zero3 zero3 ≠ crossing3 zero3 zero3 one3 one3 := by decide
    exact hx (h1.symm.trans h2)

/-- Characteristic-2 collapse: modulo `2`, `2 * crossing3 ≡ 0`, `R + C ≡ 0`, and `|R| = |C|`
    collapses to the unsigned parity indicator `[x ⊕ y ⊕ u ⊕ v = 000]`. -/
theorem mod2_collapse_witness (x y u v : Block3) :
    (2 * crossing3 x y u v) % 2 = 0 ∧
    (pieceR x y u v + pieceC x y u v) % 2 = 0 ∧
    (pieceR x y u v).natAbs = (if xor3 (xor3 x y) (xor3 u v) == zero3 then 1 else 0) ∧
    (pieceC x y u v).natAbs = (if xor3 (xor3 x y) (xor3 u v) == zero3 then 1 else 0) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [← two_crossing3_eq_add]; omega
  · unfold pieceR
    by_cases hp : (xor3 (xor3 x y) (xor3 u v) == zero3) = true
    · rw [if_pos hp, if_pos hp, Int.natAbs_mul, sigma3_natAbs, sigma3_natAbs]
    · rw [if_neg hp, if_neg hp]; rfl
  · unfold pieceC
    by_cases hp : (xor3 (xor3 x y) (xor3 u v) == zero3) = true
    · rw [if_pos hp, if_pos hp, Int.natAbs_mul, sigma3_natAbs, sigma3_natAbs]
    · rw [if_neg hp, if_neg hp]; rfl

/-! ## Part 2. Constructive `Q`-Rank Proofs (`FI-05`), Nonnegative Obstruction (`FI-06`) & Lemma 2 (`FI-07`) -/

def ratFinSum : {n : Nat} → (Fin n → Q) → Q
  | 0, _ => 0
  | _ + 1, f => ratFinSum (fun i => f i.castSucc) + f (Fin.last _)

theorem ratFinSum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    ratFinSum f = ratFinSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ratFinSum
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem ratFinSum_zero (n : Nat) : ratFinSum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ratFinSum
    rw [ih, Q.add_zero]

theorem ratFinSum_add {n : Nat} (f g : Fin n → Q) :
    ratFinSum (fun i => f i + g i) = ratFinSum f + ratFinSum g := by
  induction n with
  | zero => simp [ratFinSum, Q.add_zero]
  | succ n ih =>
    simp only [ratFinSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rat_ring

theorem ratFinSum_mul_left {n : Nat} (c : Q) (f : Fin n → Q) :
    ratFinSum (fun i => c * f i) = c * ratFinSum f := by
  induction n with
  | zero => simp [ratFinSum, Q.mul_zero]
  | succ n ih =>
    simp only [ratFinSum]
    rw [ih (fun i => f i.castSucc), Q.mul_add]

theorem ratFinSum_mul_right {n : Nat} (f : Fin n → Q) (c : Q) :
    ratFinSum (fun i => f i * c) = ratFinSum f * c := by
  induction n with
  | zero => simp [ratFinSum, Q.zero_mul]
  | succ n ih =>
    simp only [ratFinSum]
    rw [ih (fun i => f i.castSucc), Q.add_mul]

theorem ratFinSum_swap {m n : Nat} (f : Fin m → Fin n → Q) :
    ratFinSum (fun i => ratFinSum (fun j => f i j)) =
      ratFinSum (fun j => ratFinSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [ratFinSum]
    exact (ratFinSum_zero n).symm
  | succ m ih =>
    simp only [ratFinSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (ratFinSum_add (fun j => ratFinSum fun i => f i.castSucc j) (fun j => f (Fin.last m) j)).symm

theorem ratFinSum_delta {n : Nat} (j : Fin n) (c : Q) :
    ratFinSum (fun i : Fin n => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [ratFinSum]
    by_cases hlast : j = Fin.last n
    · subst hlast
      have h0 : ratFinSum (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        have hc : ∀ i : Fin n, (if i.castSucc = Fin.last n then c else 0) = 0 := by
          intro i; rw [if_neg]; intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        rw [ratFinSum_congr hc, ratFinSum_zero]
      rw [h0, if_pos rfl, Q.zero_add]
    · have hjlt : j.val < n := by
        have hlt := j.isLt
        have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j' : Fin n := ⟨j.val, hjlt⟩
      have hjeq : j = j'.castSucc := Fin.ext rfl
      have hlast_ne : Fin.last n ≠ j := fun h => hlast h.symm
      rw [if_neg hlast_ne, Q.add_zero]
      have hc : ∀ i : Fin n, (if i.castSucc = j then c else 0) = (if i = j' then c else 0) := by
        intro i; rw [hjeq]
        by_cases h : i = j'
        · subst h; rw [if_pos rfl, if_pos rfl]
        · have hcs : i.castSucc ≠ j'.castSucc := fun heq =>
            h (Fin.ext (by have hv : i.castSucc.val = j'.castSucc.val := congrArg Fin.val heq; simpa using hv))
          rw [if_neg hcs, if_neg h]
      rw [ratFinSum_congr hc]
      exact ih j'

theorem ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b :=
  Quotient.sound (by change a * b * (1 * 1) = a * b * 1; omega)

theorem ofInt_eq_zero_iff (n : Int) : Q.ofInt n = 0 ↔ n = 0 :=
  Q.mk_eq_zero_iff (RawRat.ofInt n)

theorem ratFinSum_ofInt {n : Nat} (f : Fin n → Int) :
    ratFinSum (fun i => Q.ofInt (f i)) = Q.ofInt (finSum f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratFinSum, finSum, ofInt_add, ih]

def HasRatFactorRank {α β : Type} (M : α → β → Q) (r : Nat) : Prop :=
  ∃ (g : Fin r → α → Q) (h : Fin r → β → Q),
    ∀ a b, M a b = ratFinSum (fun i : Fin r => g i a * h i b)

def ExactRatFactorRank {α β : Type} (M : α → β → Q) (r : Nat) : Prop :=
  HasRatFactorRank M r ∧ ∀ r' : Nat, HasRatFactorRank M r' → r ≤ r'

theorem hasFactorRank_to_rat {α β : Type} {f : α → β → Int} {r : Nat}
    (hf : HasFactorRank f r) :
    HasRatFactorRank (fun a b => Q.ofInt (f a b)) r := by
  obtain ⟨g, h, hfg⟩ := hf
  refine ⟨fun i a => Q.ofInt (g i a), fun i b => Q.ofInt (h i b), ?_⟩
  intro a b
  dsimp only
  rw [hfg a b, ← ratFinSum_ofInt]
  exact ratFinSum_congr fun i => ofInt_mul (g i a) (h i b)

/-- Zero-choice finite-table `Quotient.ind` lifting from `Fin m → Q` into `Prop`. -/
theorem lift_fin_rawRat :
    ∀ {m : Nat} {P : (Fin m → Q) → Prop},
      (∀ raw : Fin m → RawRat, P (fun i => Q.mk (raw i))) →
      ∀ f : Fin m → Q, P f
  | 0, P, hraw, f => by
    have hf : (fun i : Fin 0 => Q.mk (Fin.elim0 i)) = f := funext fun i => Fin.elim0 i
    rw [← hf]
    exact hraw (fun i => Fin.elim0 i)
  | m + 1, P, hraw, f => by
    let fLast := f (Fin.last m)
    have hlast : ∀ qLast : Q,
        (∀ fInit : Fin m → Q,
          P (fun i : Fin (m + 1) => if h : i.val < m then fInit ⟨i.val, h⟩ else qLast)) := by
      intro qLast
      induction qLast using Quotient.ind with
      | _ rawLast =>
        apply lift_fin_rawRat (P := fun fInit =>
          P (fun i : Fin (m + 1) => if h : i.val < m then fInit ⟨i.val, h⟩ else Q.mk rawLast))
        intro rawInit
        let rawComb : Fin (m + 1) → RawRat :=
          fun i => if h : i.val < m then rawInit ⟨i.val, h⟩ else rawLast
        have heq : (fun i : Fin (m + 1) => Q.mk (rawComb i)) =
            (fun i : Fin (m + 1) => if h : i.val < m then Q.mk (rawInit ⟨i.val, h⟩) else Q.mk rawLast) := by
          funext i
          unfold rawComb
          by_cases h : i.val < m
          · rw [dif_pos h, dif_pos h]
          · rw [dif_neg h, dif_neg h]
        have hp := hraw rawComb
        rw [heq] at hp
        exact hp
    have hspec := hlast fLast (fun j => f j.castSucc)
    have hfeq : (fun i : Fin (m + 1) =>
        if h : i.val < m then f (⟨i.val, h⟩ : Fin m).castSucc else fLast) = f := by
      funext i
      by_cases h : i.val < m
      · rw [dif_pos h]
        exact congrArg f (Fin.ext rfl)
      · rw [dif_neg h]
        have hi : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hi
        rfl
    rw [hfeq] at hspec
    exact hspec

/-- Zero-choice two-parameter finite-table `Quotient.ind` lifting from `Fin r → Fin N → Q` into `Prop`. -/
theorem lift_fin2_rawRat :
    ∀ {r N : Nat} {P : (Fin r → Fin N → Q) → Prop},
      (∀ raw : Fin r → Fin N → RawRat, P (fun i x => Q.mk (raw i x))) →
      ∀ g : Fin r → Fin N → Q, P g
  | 0, N, P, hraw, g => by
    have hg : (fun i : Fin 0 => fun x : Fin N => Q.mk (Fin.elim0 i)) = g :=
      funext fun i => Fin.elim0 i
    rw [← hg]
    exact hraw (fun i _ => Fin.elim0 i)
  | r + 1, N, P, hraw, g => by
    let gLast := g (Fin.last r)
    have hlast : ∀ rowLast : Fin N → Q,
        (∀ gInit : Fin r → Fin N → Q,
          P (fun i : Fin (r + 1) => if h : i.val < r then gInit ⟨i.val, h⟩ else rowLast)) := by
      intro rowLast
      apply lift_fin_rawRat (P := fun rL =>
        ∀ gInit : Fin r → Fin N → Q,
          P (fun i : Fin (r + 1) => if h : i.val < r then gInit ⟨i.val, h⟩ else rL))
      intro rawLast
      apply lift_fin2_rawRat (P := fun gInit =>
        P (fun i : Fin (r + 1) => if h : i.val < r then gInit ⟨i.val, h⟩ else fun x => Q.mk (rawLast x)))
      intro rawInit
      let rawComb : Fin (r + 1) → Fin N → RawRat :=
        fun i x => if h : i.val < r then rawInit ⟨i.val, h⟩ x else rawLast x
      have heq : (fun i x => Q.mk (rawComb i x)) =
          (fun (i : Fin (r + 1)) =>
            if h : i.val < r then fun x => Q.mk (rawInit ⟨i.val, h⟩ x)
            else fun x => Q.mk (rawLast x)) := by
        funext i x
        unfold rawComb
        by_cases h : i.val < r
        · rw [dif_pos h, dif_pos h]
        · rw [dif_neg h, dif_neg h]
      have hp := hraw rawComb
      rw [heq] at hp
      exact hp
    have hspec := hlast gLast (fun j => g j.castSucc)
    have hgeq : (fun (i : Fin (r + 1)) =>
        if h : i.val < r then g (⟨i.val, h⟩ : Fin r).castSucc else gLast) = g := by
      funext i
      by_cases h : i.val < r
      · rw [dif_pos h]
        exact congrArg g (Fin.ext rfl)
      · rw [dif_neg h]
        have hi : i = Fin.last r := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hi
        rfl
    rw [hgeq] at hspec
    exact hspec

private def finProdIntAux : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 1
  | _ + 1, f => finProdIntAux (fun i => f i.castSucc) * f (Fin.last _)

private theorem finProdIntAux_pos {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 < f i) :
    0 < finProdIntAux f := by
  induction n with
  | zero => simp [finProdIntAux]
  | succ n ih =>
    unfold finProdIntAux
    exact Int.mul_pos (ih (fun i => hf i.castSucc)) (hf (Fin.last n))

private def denAll {N : Nat} (rawRow : Fin N → RawRat) : Int :=
  finProdIntAux (fun x => (rawRow x).den)

private def denExcept {N : Nat} (rawRow : Fin N → RawRat) (x : Fin N) : Int :=
  finProdIntAux (fun x' => if x' = x then 1 else (rawRow x').den)

private theorem finProdIntAux_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finProdIntAux f = finProdIntAux g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finProdIntAux
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem den_mul_denExcept {N : Nat} (rawRow : Fin N → RawRat) (x : Fin N) :
    (rawRow x).den * denExcept rawRow x = denAll rawRow := by
  unfold denExcept denAll
  induction N with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    unfold finProdIntAux
    by_cases hlast : x = Fin.last n
    · subst hlast
      dsimp only
      rw [if_pos rfl, Int.mul_one]
      have hcongr : finProdIntAux (fun i : Fin n => if i.castSucc = Fin.last n then 1 else (rawRow i.castSucc).den) =
          finProdIntAux (fun i : Fin n => (rawRow i.castSucc).den) := by
        apply finProdIntAux_congr
        intro i
        rw [if_neg]
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      rw [hcongr, Int.mul_comm]
    · have hxlt : x.val < n := by
        have := x.isLt
        have hne : x.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let x' : Fin n := ⟨x.val, hxlt⟩
      have hxeq : x = x'.castSucc := Fin.ext rfl
      have hlast_ne : Fin.last n ≠ x := fun h => hlast h.symm
      dsimp only
      rw [if_neg hlast_ne]
      have hcongr : finProdIntAux (fun i : Fin n => if i.castSucc = x then 1 else (rawRow i.castSucc).den) =
          finProdIntAux (fun i : Fin n => if i = x' then 1 else (rawRow i.castSucc).den) := by
        apply finProdIntAux_congr
        intro i
        rw [hxeq]
        by_cases hi : i = x'
        · subst hi; rw [if_pos rfl, if_pos rfl]
        · have hcs : i.castSucc ≠ x'.castSucc := fun heq => hi (Fin.ext (by have hv : i.castSucc.val = x'.castSucc.val := congrArg Fin.val heq; simpa using hv))
          rw [if_neg hcs, if_neg hi]
      rw [hcongr, ← Int.mul_assoc, hxeq]
      rw [ih (fun i => rawRow i.castSucc) x']

private theorem clear_row_rawRat {N : Nat} (rawRow : Fin N → RawRat) (x : Fin N) :
    Q.ofInt (denAll rawRow) * Q.mk (rawRow x) =
      Q.ofInt ((rawRow x).num * denExcept rawRow x) := by
  unfold Q.ofInt
  rw [Q.mk_mul]
  apply Quotient.sound
  change RawRat.equiv _ _
  dsimp [RawRat.equiv, RawRat.mul, RawRat.ofInt]
  have hd := den_mul_denExcept rawRow x
  calc
    denAll rawRow * (rawRow x).num * 1
      = (rawRow x).num * denAll rawRow := by int_ring
    _ = (rawRow x).num * ((rawRow x).den * denExcept rawRow x) := by rw [← hd]
    _ = (rawRow x).num * denExcept rawRow x * (1 * (rawRow x).den) := by int_ring

/-- Constructive `Q` row-dependence from `r < N` via denominator clearing into
    `CountDerivLowerBounds.int_linear_dep_of_lt` (constructive quotient lifting). -/
theorem rat_row_dep_of_factorRank_lt {β : Type} {N r : Nat}
    (M : Fin N → β → Q) (hlt : r < N) (hrk : HasRatFactorRank M r) :
    ∃ c : Fin N → Int, (∃ x₀ : Fin N, c x₀ ≠ 0) ∧
      ∀ b : β, ratFinSum (fun x : Fin N => Q.ofInt (c x) * M x b) = 0 := by
  obtain ⟨g, h, hM⟩ := hrk
  have hg_dep : ∀ g' : Fin r → Fin N → Q,
      ∃ c : Fin N → Int, (∃ x₀ : Fin N, c x₀ ≠ 0) ∧
        ∀ i : Fin r, ratFinSum (fun x : Fin N => Q.ofInt (c x) * g' i x) = 0 := by
    apply lift_fin2_rawRat
    intro raw
    let v : Fin N → Fin r → Int := fun x i => (raw i x).num * denExcept (raw i) x
    obtain ⟨c, hcnz, hcz⟩ := int_linear_dep_of_lt r N hlt v
    refine ⟨c, hcnz, fun i => ?_⟩
    have hden_pos : 0 < denAll (raw i) := finProdIntAux_pos (fun x => (raw i x).den_pos)
    have hden_ne : Q.ofInt (denAll (raw i)) ≠ 0 := by
      intro hz
      have h0 := (ofInt_eq_zero_iff _).mp hz
      omega
    have hscaled : Q.ofInt (denAll (raw i)) *
        ratFinSum (fun x : Fin N => Q.ofInt (c x) * Q.mk (raw i x)) = 0 := by
      rw [← ratFinSum_mul_left]
      have hterm : ∀ x : Fin N,
          Q.ofInt (denAll (raw i)) * (Q.ofInt (c x) * Q.mk (raw i x)) =
          Q.ofInt (c x * v x i) := by
        intro x
        calc
          Q.ofInt (denAll (raw i)) * (Q.ofInt (c x) * Q.mk (raw i x))
            = Q.ofInt (c x) * (Q.ofInt (denAll (raw i)) * Q.mk (raw i x)) := by rat_ring
          _ = Q.ofInt (c x) * Q.ofInt (v x i) := by rw [clear_row_rawRat (raw i) x]
          _ = Q.ofInt (c x * v x i) := (ofInt_mul _ _).symm
      rw [ratFinSum_congr hterm, ratFinSum_ofInt, hcz i]
      rfl
    rcases Q.mul_eq_zero.mp hscaled with hd0 | hs0
    · exact False.elim (hden_ne hd0)
    · exact hs0
  obtain ⟨c, hcnz, hcg⟩ := hg_dep g
  refine ⟨c, hcnz, fun b => ?_⟩
  have hsub : ∀ x : Fin N,
      Q.ofInt (c x) * M x b =
      ratFinSum (fun i : Fin r => (Q.ofInt (c x) * g i x) * h i b) := by
    intro x
    rw [hM x b, ← ratFinSum_mul_left]
    exact ratFinSum_congr fun i => (Q.mul_assoc _ _ _).symm
  rw [ratFinSum_congr hsub, ratFinSum_swap]
  have hz : ∀ i : Fin r,
      ratFinSum (fun x : Fin N => (Q.ofInt (c x) * g i x) * h i b) = 0 := by
    intro i
    rw [ratFinSum_mul_right, hcg i, Q.zero_mul]
  rw [ratFinSum_congr hz, ratFinSum_zero]

/-- Master `Q`-factor-rank lower bound (`task`: exact bilinear factorization of `M` over `Q`;
    `comparisonClass`: rank-`r` factorizations `HasRatFactorRank M r`; `costMeasure`: inner
    dimension `r`): if `N` rows `rowEmb` have a right quasi-inverse `W` over `K` columns `colEmb`
    with nonzero diagonal scalar `d ≠ 0`, then `N ≤ r`. -/
theorem rat_right_inv_factor_rank_ge {α β : Type} {N K r : Nat}
    (M : α → β → Q) (rowEmb : Fin N → α) (colEmb : Fin K → β)
    (W : Fin K → Fin N → Q) (d : Q) (hd : d ≠ 0)
    (hinv : ∀ x y : Fin N,
      ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * W z y) = if x = y then d else 0)
    (hrk : HasRatFactorRank M r) :
    N ≤ r := by
  by_cases hle : N ≤ r
  · exact hle
  · exfalso
    have hsub_rk : HasRatFactorRank (fun (x : Fin N) (b : β) => M (rowEmb x) b) r := by
      obtain ⟨g, h, hM⟩ := hrk
      exact ⟨fun i x => g i (rowEmb x), h, fun x b => hM (rowEmb x) b⟩
    obtain ⟨c, ⟨x₀, hcx₀⟩, hcz⟩ := rat_row_dep_of_factorRank_lt _ (by omega) hsub_rk
    have hcx₀_q : Q.ofInt (c x₀) ≠ 0 := fun hz => hcx₀ ((ofInt_eq_zero_iff _).mp hz)
    have h1 : ratFinSum (fun x : Fin N =>
        Q.ofInt (c x) * ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * W z x₀)) =
        Q.ofInt (c x₀) * d := by
      have hterm : ∀ x : Fin N,
          Q.ofInt (c x) * ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * W z x₀) =
          if x = x₀ then Q.ofInt (c x₀) * d else 0 := by
        intro x
        rw [hinv x x₀]
        by_cases hx : x = x₀
        · subst hx; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hx, if_neg hx, Q.mul_zero]
      rw [ratFinSum_congr hterm, ratFinSum_delta x₀]
    have h2 : ratFinSum (fun x : Fin N =>
        Q.ofInt (c x) * ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * W z x₀)) = 0 := by
      have hpull : ∀ x : Fin N,
          Q.ofInt (c x) * ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * W z x₀) =
          ratFinSum (fun z : Fin K => (Q.ofInt (c x) * M (rowEmb x) (colEmb z)) * W z x₀) := by
        intro x
        rw [← ratFinSum_mul_left]
        exact ratFinSum_congr fun z => (Q.mul_assoc _ _ _).symm
      rw [ratFinSum_congr hpull, ratFinSum_swap]
      have hz : ∀ z : Fin K,
          ratFinSum (fun x : Fin N => (Q.ofInt (c x) * M (rowEmb x) (colEmb z)) * W z x₀) = 0 := by
        intro z
        rw [ratFinSum_mul_right, hcz (colEmb z), Q.zero_mul]
      rw [ratFinSum_congr hz, ratFinSum_zero]
    exact Q.mul_ne_zero hcx₀_q hd (h1.symm.trans h2)

/-- Orthogonal Gram specialization of `rat_right_inv_factor_rank_ge` (`M * M^T = d * I_N`). -/
theorem rat_orthogonal_factor_rank_ge {α β : Type} {N K r : Nat}
    (M : α → β → Q) (rowEmb : Fin N → α) (colEmb : Fin K → β)
    (d : Q) (hd : d ≠ 0)
    (horth : ∀ x y : Fin N,
      ratFinSum (fun z : Fin K => M (rowEmb x) (colEmb z) * M (rowEmb y) (colEmb z)) =
        if x = y then d else 0)
    (hrk : HasRatFactorRank M r) :
    N ≤ r :=
  rat_right_inv_factor_rank_ge M rowEmb colEmb
    (fun z y => M (rowEmb y) (colEmb z)) d hd horth hrk

/-- Nonzero-diagonal submatrix specialization of `rat_right_inv_factor_rank_ge`. -/
theorem rat_diag_embed_factor_rank_ge {α β : Type} {N r : Nat}
    (M : α → β → Q) (rowEmb : Fin N → α) (colEmb : Fin N → β)
    (hdiag : ∀ x : Fin N, M (rowEmb x) (colEmb x) ≠ 0)
    (hoff : ∀ x y : Fin N, x ≠ y → M (rowEmb x) (colEmb y) = 0)
    (hrk : HasRatFactorRank M r) :
    N ≤ r := by
  apply rat_right_inv_factor_rank_ge M rowEmb colEmb
    (fun z y => if z = y then (M (rowEmb y) (colEmb y))⁻¹ else 0) 1 zero_ne_one.symm _ hrk
  intro x y
  have hterm : ∀ z : Fin N,
      M (rowEmb x) (colEmb z) * (if z = y then (M (rowEmb y) (colEmb y))⁻¹ else 0) =
      if z = y then M (rowEmb x) (colEmb y) * (M (rowEmb y) (colEmb y))⁻¹ else 0 := by
    intro z
    by_cases hz : z = y
    · subst hz; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hz, if_neg hz, Q.mul_zero]
  rw [ratFinSum_congr hterm, ratFinSum_delta y]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, Q.mul_inv_cancel _ (hdiag x)]
  · rw [if_neg hxy, hoff x y hxy, Q.zero_mul]

/-- Integer right quasi-inverse specialization of `rat_right_inv_factor_rank_ge`. -/
theorem rat_int_right_inv_factor_rank_ge {α β : Type} {N K r : Nat}
    (M_int : α → β → Int) (rowEmb : Fin N → α) (colEmb : Fin K → β)
    (W_int : Fin K → Fin N → Int) (d_int : Int) (hd : d_int ≠ 0)
    (hinv : ∀ x y : Fin N,
      finSum (fun z : Fin K => M_int (rowEmb x) (colEmb z) * W_int z y) =
        if x = y then d_int else 0)
    (hrk : HasRatFactorRank (fun a b => Q.ofInt (M_int a b)) r) :
    N ≤ r := by
  apply rat_right_inv_factor_rank_ge (fun a b => Q.ofInt (M_int a b)) rowEmb colEmb
    (fun z y => Q.ofInt (W_int z y)) (Q.ofInt d_int)
    (fun hz => hd ((ofInt_eq_zero_iff d_int).mp hz)) _ hrk
  intro x y
  have hterm : ∀ z : Fin K,
      Q.ofInt (M_int (rowEmb x) (colEmb z)) * Q.ofInt (W_int z y) =
      Q.ofInt (M_int (rowEmb x) (colEmb z) * W_int z y) :=
    fun z => (ofInt_mul _ _).symm
  rw [ratFinSum_congr hterm, ratFinSum_ofInt, hinv x y]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg hxy, if_neg hxy]; rfl

/-! ### Matricization Axis Splits & Nonnegative Rank-Sum Obstruction (`FI-05`, `FI-06`) -/

def rowSplitTensorQ (T : Block3 → Block3 → Block3 → Block3 → Q) (a b : Fin 64) : Q :=
  let (x, y) := fin64ToPairBlock3 a
  let (u, v) := fin64ToPairBlock3 b
  T x y u v

def colSplitTensorQ (T : Block3 → Block3 → Block3 → Block3 → Q) (a b : Fin 64) : Q :=
  let (x, u) := fin64ToPairBlock3 a
  let (y, v) := fin64ToPairBlock3 b
  T x y u v

def diagSplitTensorQ (T : Block3 → Block3 → Block3 → Block3 → Q) (a b : Fin 64) : Q :=
  let (x, v) := fin64ToPairBlock3 a
  let (y, u) := fin64ToPairBlock3 b
  T x y u v

def ofIntTensor4 (T : Block3 → Block3 → Block3 → Block3 → Int) :
    Block3 → Block3 → Block3 → Block3 → Q :=
  fun x y u v => Q.ofInt (T x y u v)

/-- Unsigned parity 4-tensor `[x ⊕ y ⊕ u ⊕ v = 000]` over `Q` has factor-rank `8` across both
    row and column splits (witnessing characteristic-2 / `natAbs` rank collapse `64 → 8`). -/
def parityTensorQ (x y u v : Block3) : Q :=
  if xor3 (xor3 x y) (xor3 u v) == zero3 then 1 else 0

theorem parityTensor_row_and_col_rank_8 :
    HasRatFactorRank (rowSplitTensorQ parityTensorQ) 8 ∧
    HasRatFactorRank (colSplitTensorQ parityTensorQ) 8 := by
  have hind : ∀ p q r s : Block3,
      (if xor3 (xor3 p q) (xor3 r s) == zero3 then (1 : Int) else 0) =
      finSum (fun ik : Fin 8 =>
        (if xor3 p q == fin8ToBlock3 ik then (1 : Int) else 0) *
        (if xor3 r s == fin8ToBlock3 ik then 1 else 0)) := by
    intro p q r s
    let ik₀ := block3ToFin8 (xor3 p q)
    have hterm : ∀ ik : Fin 8,
        (if xor3 p q == fin8ToBlock3 ik then (1 : Int) else 0) *
        (if xor3 r s == fin8ToBlock3 ik then 1 else 0) =
        if ik = ik₀ then (if xor3 (xor3 p q) (xor3 r s) == zero3 then 1 else 0) else 0 := by
      intro ik
      by_cases hik : ik = ik₀
      · subst hik
        rw [if_pos rfl]
        unfold ik₀
        rw [fin8ToBlock3_left_inv, if_pos (beq_self_eq_true _), Int.one_mul]
        have hiff : (xor3 r s == xor3 p q) = (xor3 (xor3 p q) (xor3 r s) == zero3) := by
          by_cases h1 : xor3 r s = xor3 p q
          · have h2 : xor3 (xor3 p q) (xor3 r s) = zero3 := by rw [h1, xor3_self]
            rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
          · have h2 : xor3 (xor3 p q) (xor3 r s) ≠ zero3 := by
              intro hz; exact h1 ((xor3_eq_zero_iff _ _).mp hz).symm
            rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
        rw [hiff]
      · rw [if_neg hik]
        have hnot : ¬ ((xor3 p q == fin8ToBlock3 ik) = true) := by
          intro heq
          apply hik
          have := congrArg block3ToFin8 (eq_of_beq heq).symm
          rw [fin8ToBlock3_right_inv] at this
          exact this
        rw [if_neg hnot, Int.zero_mul]
    rw [finSum_congr hterm, finSum_delta ik₀]
  refine ⟨?_, ?_⟩
  · have hInt : HasFactorRank
        (fun a b : Fin 64 =>
          let (x, y) := fin64ToPairBlock3 a
          let (u, v) := fin64ToPairBlock3 b
          if xor3 (xor3 x y) (xor3 u v) == zero3 then (1 : Int) else 0) 8 :=
      ⟨fun ik a => let (x, y) := fin64ToPairBlock3 a; if xor3 x y == fin8ToBlock3 ik then 1 else 0,
       fun ik b => let (u, v) := fin64ToPairBlock3 b; if xor3 u v == fin8ToBlock3 ik then 1 else 0,
       fun a b => hind _ _ _ _⟩
    have hRat := hasFactorRank_to_rat hInt
    have heq : (fun a b : Fin 64 =>
        Q.ofInt (let (x, y) := fin64ToPairBlock3 a; let (u, v) := fin64ToPairBlock3 b
          if xor3 (xor3 x y) (xor3 u v) == zero3 then (1 : Int) else 0)) =
        rowSplitTensorQ parityTensorQ := by
      funext a b
      unfold rowSplitTensorQ parityTensorQ
      dsimp only
      cases (xor3 (xor3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2)
        (xor3 (fin64ToPairBlock3 b).1 (fin64ToPairBlock3 b).2) == zero3) <;> rfl
    rw [← heq]
    exact hRat
  · have hInt : HasFactorRank
        (fun a b : Fin 64 =>
          let (x, u) := fin64ToPairBlock3 a
          let (y, v) := fin64ToPairBlock3 b
          if xor3 (xor3 x y) (xor3 u v) == zero3 then (1 : Int) else 0) 8 :=
      ⟨fun ik a => let (x, u) := fin64ToPairBlock3 a; if xor3 x u == fin8ToBlock3 ik then 1 else 0,
       fun ik b => let (y, v) := fin64ToPairBlock3 b; if xor3 y v == fin8ToBlock3 ik then 1 else 0,
       fun a b => by
         dsimp only
         have hxor : xor3 (xor3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 b).1)
             (xor3 (fin64ToPairBlock3 a).2 (fin64ToPairBlock3 b).2) =
             xor3 (xor3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2)
             (xor3 (fin64ToPairBlock3 b).1 (fin64ToPairBlock3 b).2) := by
           rw [xor3_assoc, ← xor3_assoc (fin64ToPairBlock3 b).1,
               xor3_comm (fin64ToPairBlock3 b).1 (fin64ToPairBlock3 a).2,
               xor3_assoc (fin64ToPairBlock3 a).2, ← xor3_assoc]
         rw [hxor]
         exact hind _ _ _ _⟩
    have hRat := hasFactorRank_to_rat hInt
    have heq : (fun a b : Fin 64 =>
        Q.ofInt (let (x, u) := fin64ToPairBlock3 a; let (y, v) := fin64ToPairBlock3 b
          if xor3 (xor3 x y) (xor3 u v) == zero3 then (1 : Int) else 0)) =
        colSplitTensorQ parityTensorQ := by
      funext a b
      unfold colSplitTensorQ parityTensorQ
      dsimp only
      cases (xor3 (xor3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 b).1)
        (xor3 (fin64ToPairBlock3 a).2 (fin64ToPairBlock3 b).2) == zero3) <;> rfl
    rw [← heq]
    exact hRat

/-- Mandatory `(task, comparisonClass, costMeasure)` triple (`AGENTS.md`). -/
structure LowerBoundScope where
  task            : String
  comparisonClass : String
  costMeasure     : String
deriving DecidableEq, Repr

def nonnegDecompScope : LowerBoundScope where
  task := "Exact positive-scale decomposition R' + C' = alpha * crossing3 on Block3^4 (alpha > 0)"
  comparisonClass := "Entrywise nonnegative Q-valued 4-tensor pairs (R', C' >= 0) with row/column factorizations"
  costMeasure := "Directional factor-rank sum rRow + rCol over Q"

private theorem nonneg_add_eq_zero_iff {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  induction a using Quotient.ind with
  | _ ra =>
    induction b using Quotient.ind with
    | _ rb =>
      change 0 * ra.den ≤ ra.num * 1 at ha
      change 0 * rb.den ≤ rb.num * 1 at hb
      have heq := Quotient.exact hab
      change (ra.num * rb.den + rb.num * ra.den) * 1 = 0 * (ra.den * rb.den) at heq
      have had := ra.den_pos
      have hbd := rb.den_pos
      have h1 : 0 ≤ ra.num * rb.den := Int.mul_nonneg (by omega) (Int.le_of_lt hbd)
      have h2 : 0 ≤ rb.num * ra.den := Int.mul_nonneg (by omega) (Int.le_of_lt had)
      have hnum_a : ra.num = 0 := by
        by_cases hza : ra.num = 0
        · exact hza
        · exfalso
          have hp : 0 < ra.num * rb.den := Int.mul_pos (by omega) hbd
          omega
      have hnum_b : rb.num = 0 := by
        by_cases hzb : rb.num = 0
        · exact hzb
        · exfalso
          have hp : 0 < rb.num * ra.den := Int.mul_pos (by omega) had
          omega
      exact ⟨(Q.mk_eq_zero_iff ra).mpr hnum_a, (Q.mk_eq_zero_iff rb).mpr hnum_b⟩

private theorem pos_or_pos_of_add_pos {a b α : Q} (hα : 0 < α) (hab : a + b = α) :
    0 < a ∨ 0 < b := by
  subst hab
  induction a using Quotient.ind with
  | _ ra =>
    induction b using Quotient.ind with
    | _ rb =>
      change 0 * (ra.den * rb.den) < (ra.num * rb.den + rb.num * ra.den) * 1 at hα
      change (0 * ra.den < ra.num * 1) ∨ (0 * rb.den < rb.num * 1)
      have had := ra.den_pos
      have hbd := rb.den_pos
      by_cases ha : 0 < ra.num
      · exact Or.inl (by omega)
      · right
        by_cases hb : 0 < rb.num
        · omega
        · exfalso
          have h1 : ra.num * rb.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hbd)
          have h2 : rb.num * ra.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt had)
          omega

/-- Support confinement for nonnegative crossing decompositions (`FI-06`):
    if `R', C' ≥ 0` and `R' + C' = α * crossing3`, then `R'` and `C'` vanish off `{(x,y,y,x)}`. -/
theorem nonneg_decomp_offdiag_zero
    (R' C' : Block3 → Block3 → Block3 → Block3 → Q) (α : Q)
    (hnonneg : ∀ x y u v, 0 ≤ R' x y u v ∧ 0 ≤ C' x y u v)
    (hsum : ∀ x y u v, R' x y u v + C' x y u v = α * Q.ofInt (crossing3 x y u v)) :
    (∀ x y u v, (u ≠ y ∨ v ≠ x) → R' x y u v = 0 ∧ C' x y u v = 0) ∧
    (∀ x y u v, 0 < R' x y u v → u = y ∧ v = x) ∧
    (∀ x y u v, 0 < C' x y u v → u = y ∧ v = x) := by
  have hoff : ∀ x y u v, (u ≠ y ∨ v ≠ x) → R' x y u v = 0 ∧ C' x y u v = 0 := by
    intro x y u v hne
    have hx0 : crossing3 x y u v = 0 := by
      unfold crossing3
      rcases hne with huy | hvx
      · have hyu : (y == u) = false := beq_eq_false_iff_ne.mpr (fun h => huy h.symm)
        rw [hyu, Bool.and_false]; rfl
      · have hxv : (x == v) = false := beq_eq_false_iff_ne.mpr (fun h => hvx h.symm)
        rw [hxv, Bool.false_and]; rfl
    have hs := hsum x y u v
    rw [hx0] at hs
    have hz : α * Q.ofInt 0 = 0 := Q.mul_zero α
    rw [hz] at hs
    exact nonneg_add_eq_zero_iff (hnonneg x y u v).1 (hnonneg x y u v).2 hs
  refine ⟨hoff, ?_, ?_⟩
  · intro x y u v hpos
    constructor
    · by_cases huy : u = y
      · exact huy
      · exfalso
        have hr0 := (hoff x y u v (Or.inl huy)).1
        exact Q.ne_of_gt hpos hr0
    · by_cases hvx : v = x
      · exact hvx
      · exfalso
        have hr0 := (hoff x y u v (Or.inr hvx)).1
        exact Q.ne_of_gt hpos hr0
  · intro x y u v hpos
    constructor
    · by_cases huy : u = y
      · exact huy
      · exfalso
        have hc0 := (hoff x y u v (Or.inl huy)).2
        exact Q.ne_of_gt hpos hc0
    · by_cases hvx : v = x
      · exact hvx
      · exfalso
        have hc0 := (hoff x y u v (Or.inr hvx)).2
        exact Q.ne_of_gt hpos hc0

private theorem filter_or_length_ge {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ a ∈ L, p a = true ∨ q a = true) :
    L.length ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have ha := h a (List.mem_cons_self ..)
    have hrest := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hp : p a <;> cases hq : q a
    · rcases ha with hp' | hq' <;> simp_all
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega
    · simp [hp, hq]; omega

private theorem nodup_range_nat : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ, List.nodup_append]
    refine ⟨nodup_range_nat n, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨List.not_mem_nil, List.nodup_nil⟩
    · intro x hx y hy heq
      rw [List.mem_singleton] at hy
      subst hy; subst heq
      exact Nat.lt_irrefl x (List.mem_range.mp hx)

private theorem nodup_filter_bool {α : Type} {L : List α} (p : α → Bool)
    (hnd : L.Nodup) : (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases hp : p a with
    | false => simpa [List.filter_cons, hp] using ih hnd.2
    | true =>
      simp only [List.filter_cons, hp, ite_true, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

private theorem nodup_getElem_ne {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Fin L.length}, i ≠ j → L[i.val]'i.isLt ≠ L[j.val]'j.isLt
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xr, hnd, i, j, hne => by
    rw [List.nodup_cons] at hnd
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq
        have hx : x = xr[j'.val]'j'.isLt := heq
        exact hnd.1 (hx ▸ List.getElem_mem j'.isLt)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        intro heq
        have hx : x = xr[i'.val]'i'.isLt := heq.symm
        exact hnd.1 (hx ▸ List.getElem_mem i'.isLt)
      | succ j' =>
        exact nodup_getElem_ne hnd.2 (fun h => hne (congrArg Fin.succ h))

/-- Nonnegative Rank-Sum Obstruction (`FI-06`, scoped by `nonnegDecompScope`):
    for any entrywise nonnegative `Q`-valued 4-tensors `R', C' ≥ 0` with `R' + C' = α * crossing3`
    (`0 < α`), if `rowSplitTensorQ R'` has `Q`-factor-rank `rRow` and `colSplitTensorQ C'` has
    `Q`-factor-rank `rCol`, then `64 ≤ rRow + rCol` (contrasting with signed `8 + 8 = 16`). -/
theorem nonneg_rank_sum_ge_64
    (R' C' : Block3 → Block3 → Block3 → Block3 → Q)
    (α : Q) (hα : 0 < α)
    (hnonneg : ∀ x y u v, 0 ≤ R' x y u v ∧ 0 ≤ C' x y u v)
    (hsum : ∀ x y u v, R' x y u v + C' x y u v = α * Q.ofInt (crossing3 x y u v))
    {rRow rCol : Nat}
    (hRow : HasRatFactorRank (rowSplitTensorQ R') rRow)
    (hCol : HasRatFactorRank (colSplitTensorQ C') rCol) :
    nonnegDecompScope.costMeasure ≠ "" ∧ 64 ≤ rRow + rCol := by
  have hoff := (nonneg_decomp_offdiag_zero R' C' α hnonneg hsum).1
  let L64 : List (Fin 64) := List.finRange 64
  have hL64_nd : L64.Nodup := by decide
  have hL64_len : L64.length = 64 := by decide
  let pR : Fin 64 → Bool := fun a => decide (0 < rowSplitTensorQ R' a (swapFin64 a))
  let pC : Fin 64 → Bool := fun a => decide (0 < colSplitTensorQ C' a (swapFin64 a))
  have hdiag_sum : ∀ a : Fin 64,
      rowSplitTensorQ R' a (swapFin64 a) + colSplitTensorQ C' a (swapFin64 a) = α := by
    intro a
    unfold rowSplitTensorQ colSplitTensorQ swapFin64
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
    dsimp only
    have hs := hsum (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2
      (fin64ToPairBlock3 a).2 (fin64ToPairBlock3 a).1
    have hx1 : crossing3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2
        (fin64ToPairBlock3 a).2 (fin64ToPairBlock3 a).1 = 1 := by
      unfold crossing3; simp
    rw [hx1] at hs
    have h1 : α * Q.ofInt 1 = α := Q.mul_one α
    rw [h1] at hs
    exact hs
  have hcov : ∀ a ∈ L64, pR a = true ∨ pC a = true := by
    intro a _
    rcases pos_or_pos_of_add_pos hα (hdiag_sum a) with hr | hc
    · exact Or.inl (decide_eq_true hr)
    · exact Or.inr (decide_eq_true hc)
  let suppR := L64.filter pR
  let suppC := L64.filter pC
  have hlen64 : 64 ≤ suppR.length + suppC.length := by
    have h := filter_or_length_ge L64 pR pC hcov
    rw [hL64_len] at h
    exact h
  have hndR : suppR.Nodup := nodup_filter_bool pR hL64_nd
  have hndC : suppC.Nodup := nodup_filter_bool pC hL64_nd
  have hr_ge : suppR.length ≤ rRow := by
    apply rat_diag_embed_factor_rank_ge (rowSplitTensorQ R')
      (fun i : Fin suppR.length => suppR[i.val]'i.isLt)
      (fun j : Fin suppR.length => swapFin64 (suppR[j.val]'j.isLt))
    · intro i
      have hmem : suppR[i.val]'i.isLt ∈ suppR := List.getElem_mem i.isLt
      have hp : 0 < rowSplitTensorQ R' (suppR[i.val]'i.isLt) (swapFin64 (suppR[i.val]'i.isLt)) :=
        of_decide_eq_true (List.mem_filter.mp hmem).2
      exact Q.ne_of_gt hp
    · intro i j hij
      have hne_idx : suppR[i.val]'i.isLt ≠ suppR[j.val]'j.isLt := nodup_getElem_ne hndR hij
      let a := suppR[i.val]'i.isLt
      let b := suppR[j.val]'j.isLt
      unfold rowSplitTensorQ swapFin64
      dsimp only
      rw [fin64ToPairBlock3_left_inv]
      dsimp only
      have hpair_ne : (fin64ToPairBlock3 b).2 ≠ (fin64ToPairBlock3 a).2 ∨
          (fin64ToPairBlock3 b).1 ≠ (fin64ToPairBlock3 a).1 := by
        by_cases h2 : (fin64ToPairBlock3 b).2 = (fin64ToPairBlock3 a).2
        · right
          intro h1
          apply hne_idx
          have ha := fin64ToPairBlock3_right_inv a
          have hb := fin64ToPairBlock3_right_inv b
          rw [h1, h2, ha] at hb
          exact hb
        · exact Or.inl h2
      exact (hoff _ _ _ _ hpair_ne).1
    · exact hRow
  have hc_ge : suppC.length ≤ rCol := by
    apply rat_diag_embed_factor_rank_ge (colSplitTensorQ C')
      (fun i : Fin suppC.length => suppC[i.val]'i.isLt)
      (fun j : Fin suppC.length => swapFin64 (suppC[j.val]'j.isLt))
    · intro i
      have hmem : suppC[i.val]'i.isLt ∈ suppC := List.getElem_mem i.isLt
      have hp : 0 < colSplitTensorQ C' (suppC[i.val]'i.isLt) (swapFin64 (suppC[i.val]'i.isLt)) :=
        of_decide_eq_true (List.mem_filter.mp hmem).2
      exact Q.ne_of_gt hp
    · intro i j hij
      have hne_idx : suppC[i.val]'i.isLt ≠ suppC[j.val]'j.isLt := nodup_getElem_ne hndC hij
      let a := suppC[i.val]'i.isLt
      let b := suppC[j.val]'j.isLt
      unfold colSplitTensorQ swapFin64
      dsimp only
      rw [fin64ToPairBlock3_left_inv]
      dsimp only
      have hpair_ne : (fin64ToPairBlock3 a).2 ≠ (fin64ToPairBlock3 b).2 ∨
          (fin64ToPairBlock3 b).1 ≠ (fin64ToPairBlock3 a).1 := by
        by_cases h2 : (fin64ToPairBlock3 a).2 = (fin64ToPairBlock3 b).2
        · right
          intro h1
          apply hne_idx
          have ha := fin64ToPairBlock3_right_inv a
          have hb := fin64ToPairBlock3_right_inv b
          rw [h1, ← h2, ha] at hb
          exact hb
        · exact Or.inl h2
      exact (hoff _ _ _ _ hpair_ne).2
    · exact hCol
  exact ⟨by decide, by omega⟩

/-- Integer specialization of `nonneg_rank_sum_ge_64`. -/
theorem nonneg_int_rank_sum_ge_64
    (R' C' : Block3 → Block3 → Block3 → Block3 → Int)
    (α : Int) (hα : 0 < α)
    (hnonneg : ∀ x y u v, 0 ≤ R' x y u v ∧ 0 ≤ C' x y u v)
    (hsum : ∀ x y u v, R' x y u v + C' x y u v = α * crossing3 x y u v)
    {rRow rCol : Nat}
    (hRow : HasFactorRank (fun a b : Fin 64 =>
      let (x, y) := fin64ToPairBlock3 a; let (u, v) := fin64ToPairBlock3 b; R' x y u v) rRow)
    (hCol : HasFactorRank (fun a b : Fin 64 =>
      let (x, u) := fin64ToPairBlock3 a; let (y, v) := fin64ToPairBlock3 b; C' x y u v) rCol) :
    64 ≤ rRow + rCol := by
  have hαQ : (0 : Q) < Q.ofInt α := by
    change 0 * 1 < α * 1
    omega
  have hnonnegQ : ∀ x y u v, 0 ≤ Q.ofInt (R' x y u v) ∧ 0 ≤ Q.ofInt (C' x y u v) := by
    intro x y u v
    have hn := hnonneg x y u v
    constructor
    · change 0 * 1 ≤ R' x y u v * 1; omega
    · change 0 * 1 ≤ C' x y u v * 1; omega
  have hsumQ : ∀ x y u v,
      Q.ofInt (R' x y u v) + Q.ofInt (C' x y u v) = Q.ofInt α * Q.ofInt (crossing3 x y u v) := by
    intro x y u v
    rw [← ofInt_add, ← ofInt_mul, hsum x y u v]
  exact (nonneg_rank_sum_ge_64 (ofIntTensor4 R') (ofIntTensor4 C') (Q.ofInt α)
    hαQ hnonnegQ hsumQ (hasFactorRank_to_rat hRow) (hasFactorRank_to_rat hCol)).2

/-! ### All NINE Exact `Q`-Ranks Across Row, Column & Diagonal Splits (`FI-05`) -/

private theorem trivial_rank_64 (M : Fin 64 → Fin 64 → Q) : HasRatFactorRank M 64 := by
  refine ⟨fun i a => if i = a then 1 else 0, fun i b => M i b, ?_⟩
  intro a b
  have hterm : ∀ i : Fin 64, (if i = a then (1 : Q) else 0) * M i b = if i = a then M a b else 0 := by
    intro i
    by_cases hi : i = a
    · subst hi; rw [if_pos rfl, if_pos rfl, Q.one_mul]
    · rw [if_neg hi, if_neg hi, Q.zero_mul]
  rw [ratFinSum_congr hterm, ratFinSum_delta a]

theorem crossing3_row_exact_rank_64 :
    ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 crossing3)) 64 := by
  refine ⟨trivial_rank_64 _, fun r' hr' => ?_⟩
  apply rat_diag_embed_factor_rank_ge (rowSplitTensorQ (ofIntTensor4 crossing3)) id swapFin64
  · intro a
    unfold rowSplitTensorQ ofIntTensor4 swapFin64 crossing3 id
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
    dsimp only
    simp only [beq_self_eq_true, Bool.and_self, ite_true]
    exact zero_ne_one.symm
  · intro a b hab
    unfold rowSplitTensorQ ofIntTensor4 swapFin64 crossing3 id
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
    dsimp only
    have hfalse : ((fin64ToPairBlock3 a).1 == (fin64ToPairBlock3 b).1 &&
        (fin64ToPairBlock3 a).2 == (fin64ToPairBlock3 b).2) = false := by
      by_cases h1 : (fin64ToPairBlock3 a).1 = (fin64ToPairBlock3 b).1
      · by_cases h2 : (fin64ToPairBlock3 a).2 = (fin64ToPairBlock3 b).2
        · exfalso
          apply hab
          have ha := fin64ToPairBlock3_right_inv a
          have hb := fin64ToPairBlock3_right_inv b
          rw [h1, h2, hb] at ha
          exact ha.symm
        · simp [h1, h2]
      · simp [h1]
    rw [hfalse]; rfl
  · exact hr'

theorem crossing3_col_exact_rank_64 :
    ExactRatFactorRank (colSplitTensorQ (ofIntTensor4 crossing3)) 64 := by
  refine ⟨trivial_rank_64 _, fun r' hr' => ?_⟩
  apply rat_diag_embed_factor_rank_ge (colSplitTensorQ (ofIntTensor4 crossing3)) id swapFin64
  · intro a
    unfold colSplitTensorQ ofIntTensor4 swapFin64 crossing3 id
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
    dsimp only
    simp only [beq_self_eq_true, Bool.and_self, ite_true]
    exact zero_ne_one.symm
  · intro a b hab
    unfold colSplitTensorQ ofIntTensor4 swapFin64 crossing3 id
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
    dsimp only
    have hfalse : ((fin64ToPairBlock3 a).1 == (fin64ToPairBlock3 b).1 &&
        (fin64ToPairBlock3 b).2 == (fin64ToPairBlock3 a).2) = false := by
      by_cases h1 : (fin64ToPairBlock3 a).1 = (fin64ToPairBlock3 b).1
      · by_cases h2 : (fin64ToPairBlock3 a).2 = (fin64ToPairBlock3 b).2
        · exfalso
          apply hab
          have ha := fin64ToPairBlock3_right_inv a
          have hb := fin64ToPairBlock3_right_inv b
          rw [h1, h2, hb] at ha
          exact ha.symm
        · have h2' : (fin64ToPairBlock3 b).2 ≠ (fin64ToPairBlock3 a).2 := fun h => h2 h.symm
          simp [h1, h2']
      · simp [h1]
    rw [hfalse]; rfl
  · exact hr'

theorem pieceR_row_exact_rank_8 :
    ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceR)) 8 := by
  have hup : HasRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceR)) 8 := by
    apply hasFactorRank_to_rat
    refine ⟨fun ik a => let (x, y) := fin64ToPairBlock3 a; psi3 (fin8ToBlock3 ik) x y,
            fun ik b => let (u, v) := fin64ToPairBlock3 b; psi3 (fin8ToBlock3 ik) v u, ?_⟩
    intro a b
    exact pieceR_eq_psi_sum _ _ _ _
  refine ⟨hup, fun r' hr' => ?_⟩
  apply rat_diag_embed_factor_rank_ge (rowSplitTensorQ (ofIntTensor4 pieceR))
    (fun k : Fin 8 => pairBlock3ToFin64 (fin8ToBlock3 k) zero3)
    (fun k : Fin 8 => pairBlock3ToFin64 zero3 (fin8ToBlock3 k))
  · intro k
    unfold rowSplitTensorQ ofIntTensor4 pieceR
    dsimp only
    rw [fin64ToPairBlock3_left_inv, fin64ToPairBlock3_left_inv]
    dsimp only
    have hzb : (zero3 == zero3) = true := rfl
    rw [xor3_zero_right, xor3_zero_left, xor3_self, if_pos hzb, sigma3_sq]
    exact zero_ne_one.symm
  · intro k₁ k₂ hne
    unfold rowSplitTensorQ ofIntTensor4 pieceR
    dsimp only
    rw [fin64ToPairBlock3_left_inv, fin64ToPairBlock3_left_inv]
    dsimp only
    rw [xor3_zero_right, xor3_zero_left]
    have hnot : ¬ ((xor3 (fin8ToBlock3 k₁) (fin8ToBlock3 k₂) == zero3) = true) := by
      intro heq
      have hbk := (xor3_eq_zero_iff _ _).mp (eq_of_beq heq)
      have := congrArg block3ToFin8 hbk
      rw [fin8ToBlock3_right_inv, fin8ToBlock3_right_inv] at this
      exact hne this
    rw [if_neg hnot]; rfl
  · exact hr'

private theorem div_lt_of_lt_mul_right' {a b c : Nat} (h : a < b * c) : a / c < b := by
  have hdm := Nat.div_add_mod a c
  by_cases hge : b ≤ a / c
  · have hm : c * b ≤ c * (a / c) := Nat.mul_le_mul_left c hge
    rw [Nat.mul_comm c b] at hm; omega
  · exact Nat.lt_of_not_ge hge

private theorem finSum_prod_split {r₁ r₂ : Nat} (hpos : 0 < r₂) (F : Fin r₁ → Fin r₂ → Int) :
    finSum (fun k : Fin (r₁ * r₂) =>
      F ⟨k.val / r₂, div_lt_of_lt_mul_right' k.isLt⟩ ⟨k.val % r₂, Nat.mod_lt _ hpos⟩) =
    finSum (fun i : Fin r₁ => finSum (fun j : Fin r₂ => F i j)) := by
  induction r₁ with
  | zero =>
    have hz : ∀ (m : Nat) (hm : m = 0) (g : Fin m → Int), finSum g = 0 := by
      intro m hm; subst hm; intro _; rfl
    exact hz (0 * r₂) (Nat.zero_mul r₂) _
  | succ r₁ ih =>
    have hsplit : ∀ (m k : Nat) (G : Fin (m + k) → Int),
        finSum G = finSum (fun i : Fin m => G ⟨i.val, by omega⟩) +
                   finSum (fun j : Fin k => G ⟨m + j.val, by omega⟩) := by
      intro m k
      induction k with
      | zero =>
        intro G
        change finSum G = finSum (fun i : Fin m => G ⟨i.val, by omega⟩) + 0
        rw [Int.add_zero]
        exact finSum_congr fun _ => rfl
      | succ k ihk =>
        intro G
        change finSum (fun i : Fin (m + k) => G i.castSucc) + G (Fin.last (m + k)) =
          finSum (fun i : Fin m => G ⟨i.val, by omega⟩) +
            (finSum (fun j : Fin k => G ⟨m + j.val, by omega⟩) + G ⟨m + k, by omega⟩)
        rw [ihk (fun i => G i.castSucc), Int.add_assoc]
        rfl
    have hmul : (r₁ + 1) * r₂ = r₁ * r₂ + r₂ := Nat.succ_mul r₁ r₂
    have hreindex : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (G₁ : Fin n₁ → Int) (G₂ : Fin n₂ → Int),
        (∀ i : Fin n₁, G₁ i = G₂ ⟨i.val, heq ▸ i.isLt⟩) → finSum G₁ = finSum G₂ := by
      intro n₁ n₂ heq; subst heq; intro G₁ G₂ h; exact finSum_congr h
    rw [hreindex _ _ hmul _ (fun k : Fin (r₁ * r₂ + r₂) =>
      F ⟨k.val / r₂, div_lt_of_lt_mul_right' (by rw [hmul]; exact k.isLt)⟩
        ⟨k.val % r₂, Nat.mod_lt _ hpos⟩) (fun _ => rfl)]
    rw [hsplit (r₁ * r₂) r₂]
    have hleft : finSum (fun i : Fin (r₁ * r₂) =>
        F ⟨i.val / r₂, div_lt_of_lt_mul_right' (by rw [hmul]; have := i.isLt; omega)⟩
          ⟨i.val % r₂, Nat.mod_lt _ hpos⟩) =
        finSum (fun i : Fin r₁ => finSum (fun j : Fin r₂ => F i.castSucc j)) := by
      rw [← ih (fun i j => F i.castSucc j)]
      exact finSum_congr fun _ => rfl
    have hright : finSum (fun j : Fin r₂ =>
        F ⟨(r₁ * r₂ + j.val) / r₂, div_lt_of_lt_mul_right' (by rw [hmul]; have := j.isLt; omega)⟩
          ⟨(r₁ * r₂ + j.val) % r₂, Nat.mod_lt _ hpos⟩) =
        finSum (fun j : Fin r₂ => F (Fin.last r₁) j) := by
      apply finSum_congr; intro j
      have hdiv : (r₁ * r₂ + j.val) / r₂ = r₁ := by
        rw [Nat.mul_comm r₁ r₂, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (r₁ * r₂ + j.val) % r₂ = j.val := by
        rw [Nat.mul_comm r₁ r₂, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hf1 : (⟨(r₁ * r₂ + j.val) / r₂, div_lt_of_lt_mul_right' (by rw [hmul]; have := j.isLt; omega)⟩ : Fin (r₁ + 1)) = Fin.last r₁ := Fin.ext hdiv
      have hf2 : (⟨(r₁ * r₂ + j.val) % r₂, Nat.mod_lt _ hpos⟩ : Fin r₂) = j := Fin.ext hmod
      rw [hf1, hf2]
    rw [hleft, hright]; rfl

private theorem finSum_split64 (F : Fin 8 → Fin 8 → Int) :
    finSum (fun b64 : Fin 64 =>
      F ⟨b64.val / 8, by have := b64.isLt; omega⟩
        ⟨b64.val % 8, Nat.mod_lt _ (by decide)⟩) =
    finSum (fun iy : Fin 8 => finSum (fun iu : Fin 8 => F iy iu)) :=
  finSum_prod_split (r₁ := 8) (r₂ := 8) (by decide) F

private theorem psi3_orth_core :
    ∀ (ik ik' : Fin 8),
      finSum (fun ip : Fin 8 =>
        let p := fin8ToBlock3 ip
        let q := xor3 p (fin8ToBlock3 ik)
        psi3 (fin8ToBlock3 ik) p q * psi3 (fin8ToBlock3 ik') p q) =
      if ik = ik' then 8 else 0 := by
  decide

private theorem psi3_orth_fin8 (ik ik' : Fin 8) :
    finSum (fun a : Fin 64 =>
      let (p, q) := fin64ToPairBlock3 a
      psi3 (fin8ToBlock3 ik) p q * psi3 (fin8ToBlock3 ik') p q) =
    if ik = ik' then 8 else 0 := by
  change finSum (fun a : Fin 64 =>
    psi3 (fin8ToBlock3 ik) (fin8ToBlock3 ⟨a.val / 8, _⟩) (fin8ToBlock3 ⟨a.val % 8, _⟩) *
    psi3 (fin8ToBlock3 ik') (fin8ToBlock3 ⟨a.val / 8, _⟩) (fin8ToBlock3 ⟨a.val % 8, _⟩)) = _
  rw [finSum_split64 (fun ip iq =>
    psi3 (fin8ToBlock3 ik) (fin8ToBlock3 ip) (fin8ToBlock3 iq) *
    psi3 (fin8ToBlock3 ik') (fin8ToBlock3 ip) (fin8ToBlock3 iq))]
  have hinner : ∀ ip : Fin 8,
      finSum (fun iq : Fin 8 =>
        psi3 (fin8ToBlock3 ik) (fin8ToBlock3 ip) (fin8ToBlock3 iq) *
        psi3 (fin8ToBlock3 ik') (fin8ToBlock3 ip) (fin8ToBlock3 iq)) =
      let p := fin8ToBlock3 ip
      let q := xor3 p (fin8ToBlock3 ik)
      psi3 (fin8ToBlock3 ik) p q * psi3 (fin8ToBlock3 ik') p q := by
    intro ip
    let p := fin8ToBlock3 ip
    let q₀ := xor3 p (fin8ToBlock3 ik)
    let iq₀ := block3ToFin8 q₀
    have hterm : ∀ iq : Fin 8,
        psi3 (fin8ToBlock3 ik) p (fin8ToBlock3 iq) * psi3 (fin8ToBlock3 ik') p (fin8ToBlock3 iq) =
        if iq = iq₀ then psi3 (fin8ToBlock3 ik) p q₀ * psi3 (fin8ToBlock3 ik') p q₀ else 0 := by
      intro iq
      by_cases hiq : iq = iq₀
      · subst hiq; rw [if_pos rfl]; unfold iq₀; rw [fin8ToBlock3_left_inv]
      · rw [if_neg hiq]
        have hz : psi3 (fin8ToBlock3 ik) p (fin8ToBlock3 iq) = 0 := by
          unfold psi3
          have hnot : ¬ ((xor3 p (fin8ToBlock3 iq) == fin8ToBlock3 ik) = true) := by
            intro heq
            have h1 := eq_of_beq heq
            have hq : fin8ToBlock3 iq = q₀ := by
              unfold q₀
              have h2 := congrArg (xor3 p) h1
              rw [← xor3_assoc, xor3_self, xor3_zero_left] at h2
              exact h2
            apply hiq
            have := congrArg block3ToFin8 hq
            rw [fin8ToBlock3_right_inv] at this
            exact this
          rw [if_neg hnot]
        rw [hz, Int.zero_mul]
    rw [finSum_congr hterm, finSum_delta iq₀]
  rw [finSum_congr hinner]
  exact psi3_orth_core ik ik'

private def symRInt (a b : Fin 64) : Int :=
  let (x, y) := fin64ToPairBlock3 a
  let (v, u) := fin64ToPairBlock3 b
  pieceR x y u v

private def symCInt (a b : Fin 64) : Int :=
  let (x, y) := fin64ToPairBlock3 a
  let (v, u) := fin64ToPairBlock3 b
  pieceC x y u v

private theorem symRInt_sq (x y : Fin 64) :
    finSum (fun z : Fin 64 => symRInt x z * symRInt z y) = 8 * symRInt x y := by
  have hr1 : ∀ a b : Fin 64,
      symRInt a b = finSum (fun ik : Fin 8 =>
        psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2 *
        psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 b).1 (fin64ToPairBlock3 b).2) :=
    fun a b => pieceR_eq_psi_sum _ _ _ _
  have hprod : ∀ z : Fin 64,
      symRInt x z * symRInt z y =
      finSum (fun ik : Fin 8 => finSum (fun ik' : Fin 8 =>
        (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 x).1 (fin64ToPairBlock3 x).2 *
         psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 y).1 (fin64ToPairBlock3 y).2) *
        (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2 *
         psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2))) := by
    intro z
    rw [hr1 x z, hr1 z y, ← finSum_mul_right]
    apply finSum_congr; intro ik
    rw [← finSum_mul_left]
    apply finSum_congr; intro ik'
    int_ring
  rw [finSum_congr hprod, finSum_swap]
  have hswap2 : ∀ ik : Fin 8,
      finSum (fun z : Fin 64 => finSum (fun ik' : Fin 8 =>
        (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 x).1 (fin64ToPairBlock3 x).2 *
         psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 y).1 (fin64ToPairBlock3 y).2) *
        (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2 *
         psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2))) =
      8 * (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 x).1 (fin64ToPairBlock3 x).2 *
           psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 y).1 (fin64ToPairBlock3 y).2) := by
    intro ik
    rw [finSum_swap]
    have hinner : ∀ ik' : Fin 8,
        finSum (fun z : Fin 64 =>
          (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 x).1 (fin64ToPairBlock3 x).2 *
           psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 y).1 (fin64ToPairBlock3 y).2) *
          (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2 *
           psi3 (fin8ToBlock3 ik') (fin64ToPairBlock3 z).1 (fin64ToPairBlock3 z).2)) =
        if ik' = ik then
          8 * (psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 x).1 (fin64ToPairBlock3 x).2 *
               psi3 (fin8ToBlock3 ik) (fin64ToPairBlock3 y).1 (fin64ToPairBlock3 y).2)
        else 0 := by
      intro ik'
      rw [finSum_mul_left, psi3_orth_fin8 ik ik']
      by_cases h : ik' = ik
      · subst h; rw [if_pos rfl, if_pos rfl]; int_ring
      · have h' : ik ≠ ik' := fun heq => h heq.symm
        rw [if_neg h', if_neg h, Int.mul_zero]
    rw [finSum_congr hinner, finSum_delta ik]
  rw [finSum_congr hswap2, finSum_mul_left, ← hr1 x y]

private theorem symCInt_eq_two_id_sub_symR (a b : Fin 64) :
    symCInt a b = 2 * (if a = b then 1 else 0) - symRInt a b := by
  unfold symCInt symRInt
  dsimp only
  have h2 := two_crossing3_eq_add (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2
    (fin64ToPairBlock3 b).2 (fin64ToPairBlock3 b).1
  have hcr : crossing3 (fin64ToPairBlock3 a).1 (fin64ToPairBlock3 a).2
      (fin64ToPairBlock3 b).2 (fin64ToPairBlock3 b).1 = if a = b then 1 else 0 := by
    unfold crossing3
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      have hfalse : ((fin64ToPairBlock3 a).1 == (fin64ToPairBlock3 b).1 &&
          (fin64ToPairBlock3 a).2 == (fin64ToPairBlock3 b).2) = false := by
        by_cases h1 : (fin64ToPairBlock3 a).1 = (fin64ToPairBlock3 b).1
        · by_cases h2' : (fin64ToPairBlock3 a).2 = (fin64ToPairBlock3 b).2
          · exfalso; apply hab
            have ha := fin64ToPairBlock3_right_inv a
            have hb := fin64ToPairBlock3_right_inv b
            rw [h1, h2', hb] at ha; exact ha.symm
          · simp [h1, h2']
        · simp [h1]
      rw [hfalse]; rfl
  rw [hcr] at h2
  omega

/-- Exact integer right quasi-inverse `(2 * I_64 - R_sym) * (6 * I_64 - R_sym) = 12 * I_64`
    giving `ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceC)) 64`. -/
theorem pieceC_row_exact_rank_64 :
    ExactRatFactorRank (rowSplitTensorQ (ofIntTensor4 pieceC)) 64 := by
  refine ⟨trivial_rank_64 _, fun r' hr' => ?_⟩
  let M_int : Fin 64 → Fin 64 → Int := fun a b =>
    let (x, y) := fin64ToPairBlock3 a
    let (u, v) := fin64ToPairBlock3 b
    pieceC x y u v
  let W_int : Fin 64 → Fin 64 → Int := fun z y =>
    6 * (if z = y then 1 else 0) - symRInt z y
  apply rat_int_right_inv_factor_rank_ge M_int id swapFin64 W_int 12 (by decide) _ hr'
  intro x y
  have hMswap : ∀ z : Fin 64, M_int x (swapFin64 z) = symCInt x z := by
    intro z
    unfold M_int symCInt swapFin64
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
  have hterm : ∀ z : Fin 64,
      M_int x (swapFin64 z) * W_int z y =
      12 * (if z = x then (if x = y then 1 else 0) else 0) +
      (-2 * (if z = x then symRInt x y else 0) +
       (-6 * (if z = y then symRInt x y else 0) +
        symRInt x z * symRInt z y)) := by
    intro z
    rw [hMswap z, symCInt_eq_two_id_sub_symR x z]
    unfold W_int
    by_cases hzx : z = x
    · subst hzx
      by_cases hxy : z = y
      · subst hxy; simp; int_ring
      · simp [hxy]; int_ring
    · have hxz : ¬ (x = z) := fun h => hzx h.symm
      by_cases hzy : z = y
      · subst hzy; simp [hzx, hxz]; int_ring
      · simp [hzx, hxz, hzy]; int_ring
  dsimp only [id]
  rw [finSum_congr hterm, finSum_add, finSum_add, finSum_add,
      finSum_mul_left, finSum_delta x,
      finSum_mul_left, finSum_delta x,
      finSum_mul_left, finSum_delta y,
      symRInt_sq x y]
  by_cases hxy : x = y
  · subst hxy; simp; omega
  · simp [hxy]; omega

theorem pieceR_col_exact_rank_64 :
    ExactRatFactorRank (colSplitTensorQ (ofIntTensor4 pieceR)) 64 := by
  have heq : colSplitTensorQ (ofIntTensor4 pieceR) = rowSplitTensorQ (ofIntTensor4 pieceC) := by
    funext a b
    unfold colSplitTensorQ rowSplitTensorQ ofIntTensor4
    dsimp only
    rw [pieceC_eq_pieceR_swap]
  rw [heq]
  exact pieceC_row_exact_rank_64

theorem pieceC_col_exact_rank_8 :
    ExactRatFactorRank (colSplitTensorQ (ofIntTensor4 pieceC)) 8 := by
  have heq : colSplitTensorQ (ofIntTensor4 pieceC) = rowSplitTensorQ (ofIntTensor4 pieceR) := by
    funext a b
    unfold colSplitTensorQ rowSplitTensorQ ofIntTensor4
    dsimp only
    rw [pieceC_eq_pieceR_swap]
  rw [heq]
  exact pieceR_row_exact_rank_8

theorem crossing3_diag_exact_rank_1 :
    ExactRatFactorRank (diagSplitTensorQ (ofIntTensor4 crossing3)) 1 := by
  have hup : HasRatFactorRank (diagSplitTensorQ (ofIntTensor4 crossing3)) 1 := by
    apply hasFactorRank_to_rat
    refine ⟨fun _ a => let (x, v) := fin64ToPairBlock3 a; if x == v then 1 else 0,
            fun _ b => let (y, u) := fin64ToPairBlock3 b; if y == u then 1 else 0, ?_⟩
    intro a b
    simp only [finSum, crossing3]
    rw [Int.zero_add]
    let p1 := (fin64ToPairBlock3 a).1 == (fin64ToPairBlock3 a).2
    let p2 := (fin64ToPairBlock3 b).1 == (fin64ToPairBlock3 b).2
    change (if (p1 && p2) = true then (1 : Int) else 0) =
      (if p1 = true then 1 else 0) * (if p2 = true then 1 else 0)
    cases p1 <;> cases p2 <;> rfl
  refine ⟨hup, fun r' hr' => ?_⟩
  exact rat_diag_embed_factor_rank_ge (diagSplitTensorQ (ofIntTensor4 crossing3))
    (fun _ : Fin 1 => pairBlock3ToFin64 zero3 zero3)
    (fun _ : Fin 1 => pairBlock3ToFin64 zero3 zero3)
    (fun _ => by
      unfold diagSplitTensorQ ofIntTensor4 crossing3
      dsimp only
      rw [fin64ToPairBlock3_left_inv]
      dsimp only
      simp only [beq_self_eq_true, Bool.and_self, ite_true]
      exact zero_ne_one.symm)
    (fun i j hij => False.elim (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))))
    hr'

/-- Explicit 29 coset representatives `(a, a ⊕ k)` indexing the 29-dimensional diagonal rank
    of `pieceR`: index `0` is `(000, 000)` (`k = 000`), and indices `1..28` group `k = 1..7`
    with 4 coset representatives of `{0, k}` in `𝔽_2^3`. -/
def diagBasisRep29 (idx : Fin 29) : Block3 × Block3 :=
  if idx.val = 0 then (zero3, zero3)
  else
    let kVal := (idx.val - 1) / 4 + 1
    let rVal := (idx.val - 1) % 4
    let aIdx : Nat :=
      if kVal = 1 then 2 * rVal
      else if kVal ≤ 3 then (if rVal < 2 then rVal else rVal + 2)
      else rVal
    let a := natToBlock3 aIdx
    let k := natToBlock3 kVal
    (a, xor3 a k)

def diagBasisLeft29 (idx : Fin 29) (a64 : Fin 64) : Int :=
  if idx.val = 0 then
    let (x, v) := fin64ToPairBlock3 a64
    if x == v then 1 else 0
  else
    let (a, vRep) := diagBasisRep29 idx
    let (x, v) := fin64ToPairBlock3 a64
    if x == a && v == vRep then 1
    else if x == vRep && v == a then -1
    else 0

def diagBasisRight29 (idx : Fin 29) (b64 : Fin 64) : Int :=
  if idx.val = 0 then
    let (y, u) := fin64ToPairBlock3 b64
    if y == u then 1 else 0
  else
    let (a, vRep) := diagBasisRep29 idx
    let (y, u) := fin64ToPairBlock3 b64
    pieceR a y u vRep

def findDiagClassAux (a64 : Fin 64) : Nat → Fin 29 × Int
  | 0 => (⟨0, by decide⟩, 0)
  | k + 1 =>
    if h : k < 29 then
      let idx : Fin 29 := ⟨k, h⟩
      let v := diagBasisLeft29 idx a64
      if v != 0 then (idx, v) else findDiagClassAux a64 k
    else findDiagClassAux a64 k

def classifyDiagLeft (a64 : Fin 64) : Fin 29 × Int :=
  findDiagClassAux a64 29

private theorem diagBasisLeft29_eq_delta :
    ∀ (idx : Fin 29) (a64 : Fin 64),
      diagBasisLeft29 idx a64 =
      if idx = (classifyDiagLeft a64).1 then (classifyDiagLeft a64).2 else 0 := by
  decide

private theorem classifyDiagLeft_spec :
    ∀ a64 : Fin 64,
      let (x, v) := fin64ToPairBlock3 a64
      let (idx, s) := classifyDiagLeft a64
      (idx.val = 0 ∧ s = 1 ∧ x = v) ∨
      (idx.val ≠ 0 ∧ x ≠ v ∧
        ((s = 1 ∧ (x, v) = diagBasisRep29 idx) ∨
         (s = -1 ∧ (v, x) = diagBasisRep29 idx))) := by
  decide

private theorem pieceR_anti_diag {x y u v : Block3} (hne : x ≠ v) :
    pieceR v y u x = - pieceR x y u v := by
  have hsym : pieceR v u y x = pieceR x y u v := by
    unfold pieceR
    have hxor : xor3 (xor3 v u) (xor3 y x) = xor3 (xor3 x y) (xor3 u v) := by
      rw [xor3_comm v u, xor3_comm y x, xor3_comm (xor3 u v) (xor3 x y)]
    rw [hxor, Int.mul_comm]
  have hswap : pieceC v u y x = pieceR v y u x := pieceC_eq_pieceR_swap v u y x
  have h2 := two_crossing3_eq_add v u y x
  have hcr0 : crossing3 v u y x = 0 := by
    unfold crossing3
    have hvx : (v == x) = false := beq_eq_false_iff_ne.mpr hne.symm
    rw [hvx, Bool.false_and]; rfl
  rw [hcr0, hsym, hswap] at h2
  omega

private theorem diag_pieceR_decomp_fin64 (a64 b64 : Fin 64) :
    let (x, v) := fin64ToPairBlock3 a64
    let (y, u) := fin64ToPairBlock3 b64
    pieceR x y u v = finSum (fun idx : Fin 29 => diagBasisLeft29 idx a64 * diagBasisRight29 idx b64) := by
  dsimp only
  let cls := classifyDiagLeft a64
  have hterm : ∀ idx : Fin 29,
      diagBasisLeft29 idx a64 * diagBasisRight29 idx b64 =
      if idx = cls.1 then cls.2 * diagBasisRight29 cls.1 b64 else 0 := by
    intro idx
    rw [diagBasisLeft29_eq_delta idx a64]
    by_cases h : idx = cls.1
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg h, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta cls.1]
  have hspec := classifyDiagLeft_spec a64
  dsimp only at hspec
  rcases hspec with ⟨hidx0, hs1, hxv⟩ | ⟨hidx_nz, hxv_ne, hcases⟩
  · change pieceR (fin64ToPairBlock3 a64).1 (fin64ToPairBlock3 b64).1
        (fin64ToPairBlock3 b64).2 (fin64ToPairBlock3 a64).2 =
      cls.2 * diagBasisRight29 cls.1 b64
    rw [hs1, Int.one_mul, ← hxv]
    unfold diagBasisRight29
    rw [if_pos hidx0]
    change pieceR (fin64ToPairBlock3 a64).1 (fin64ToPairBlock3 b64).1
        (fin64ToPairBlock3 b64).2 (fin64ToPairBlock3 a64).1 =
      if ((fin64ToPairBlock3 b64).1 == (fin64ToPairBlock3 b64).2) = true then 1 else 0
    unfold pieceR
    by_cases hyu : (fin64ToPairBlock3 b64).1 = (fin64ToPairBlock3 b64).2
    · rw [← hyu]
      have hpar : xor3 (xor3 (fin64ToPairBlock3 a64).1 (fin64ToPairBlock3 b64).1)
          (xor3 (fin64ToPairBlock3 b64).1 (fin64ToPairBlock3 a64).1) = zero3 := by
        rw [xor3_comm (fin64ToPairBlock3 b64).1 (fin64ToPairBlock3 a64).1, xor3_self]
      have hzb : (zero3 == zero3) = true := rfl
      have hself : ((fin64ToPairBlock3 b64).1 == (fin64ToPairBlock3 b64).1) = true := beq_self_eq_true _
      rw [hpar, if_pos hzb, sigma3_sq, if_pos hself]
    · have hnot : ¬ ((xor3 (xor3 (fin64ToPairBlock3 a64).1 (fin64ToPairBlock3 b64).1)
          (xor3 (fin64ToPairBlock3 b64).2 (fin64ToPairBlock3 a64).1) == zero3) = true) := by
        intro heq
        have hz := (xor3_eq_zero_iff _ _).mp (eq_of_beq heq)
        rw [xor3_comm (fin64ToPairBlock3 b64).2 (fin64ToPairBlock3 a64).1] at hz
        have h1 := congrArg (xor3 (fin64ToPairBlock3 a64).1) hz
        rw [← xor3_assoc, xor3_self, xor3_zero_left,
            ← xor3_assoc, xor3_self, xor3_zero_left] at h1
        exact hyu h1
      have hnyu : ((fin64ToPairBlock3 b64).1 == (fin64ToPairBlock3 b64).2) = false :=
        beq_eq_false_iff_ne.mpr hyu
      rw [if_neg hnot, hnyu]
      rfl
  · rcases hcases with ⟨hs1, hrep⟩ | ⟨hsm1, hrep⟩
    · change pieceR _ _ _ _ = cls.2 * diagBasisRight29 cls.1 b64
      rw [hs1, Int.one_mul]
      unfold diagBasisRight29
      rw [if_neg hidx_nz, ← hrep]
    · change pieceR _ _ _ _ = cls.2 * diagBasisRight29 cls.1 b64
      rw [hsm1]
      unfold diagBasisRight29
      rw [if_neg hidx_nz, ← hrep]
      dsimp only
      have hanti := pieceR_anti_diag (y := (fin64ToPairBlock3 b64).1)
        (u := (fin64ToPairBlock3 b64).2) (fun h => hxv_ne h.symm)
      omega

private theorem diagBasis29_gram_core :
    ∀ (i j : Fin 29),
      let (x1, v1) := diagBasisRep29 i
      let (x2, v2) := diagBasisRep29 j
      finSum (fun iy : Fin 8 =>
        let y := fin8ToBlock3 iy
        let u := xor3 y (xor3 x1 v1)
        pieceR x1 y u v1 * pieceR x2 y u v2) =
      if i = j then 8 else 0 := by
  decide

private theorem diagBasis29_gram_fin64 (i j : Fin 29) :
    finSum (fun b64 : Fin 64 =>
      let (x1, v1) := diagBasisRep29 i
      let (x2, v2) := diagBasisRep29 j
      let (y, u) := fin64ToPairBlock3 b64
      pieceR x1 y u v1 * pieceR x2 y u v2) =
    if i = j then 8 else 0 := by
  let x1 := (diagBasisRep29 i).1
  let v1 := (diagBasisRep29 i).2
  let x2 := (diagBasisRep29 j).1
  let v2 := (diagBasisRep29 j).2
  change finSum (fun b64 : Fin 64 =>
      pieceR x1 (fin8ToBlock3 ⟨b64.val / 8, _⟩) (fin8ToBlock3 ⟨b64.val % 8, _⟩) v1 *
      pieceR x2 (fin8ToBlock3 ⟨b64.val / 8, _⟩) (fin8ToBlock3 ⟨b64.val % 8, _⟩) v2) =
    if i = j then 8 else 0
  rw [finSum_split64 (fun iy iu =>
    pieceR x1 (fin8ToBlock3 iy) (fin8ToBlock3 iu) v1 *
    pieceR x2 (fin8ToBlock3 iy) (fin8ToBlock3 iu) v2)]
  have hinner : ∀ iy : Fin 8,
      finSum (fun iu : Fin 8 =>
        pieceR x1 (fin8ToBlock3 iy) (fin8ToBlock3 iu) v1 *
        pieceR x2 (fin8ToBlock3 iy) (fin8ToBlock3 iu) v2) =
      let y := fin8ToBlock3 iy
      let u := xor3 y (xor3 x1 v1)
      pieceR x1 y u v1 * pieceR x2 y u v2 := by
    intro iy
    let y := fin8ToBlock3 iy
    let u₀ := xor3 y (xor3 x1 v1)
    let iu₀ := block3ToFin8 u₀
    have hterm : ∀ iu : Fin 8,
        pieceR x1 y (fin8ToBlock3 iu) v1 * pieceR x2 y (fin8ToBlock3 iu) v2 =
        if iu = iu₀ then pieceR x1 y u₀ v1 * pieceR x2 y u₀ v2 else 0 := by
      intro iu
      by_cases hiu : iu = iu₀
      · subst hiu
        rw [if_pos rfl]
        unfold iu₀
        rw [fin8ToBlock3_left_inv]
      · rw [if_neg hiu]
        have hzero : pieceR x1 y (fin8ToBlock3 iu) v1 = 0 := by
          unfold pieceR
          have hnot : ¬ ((xor3 (xor3 x1 y) (xor3 (fin8ToBlock3 iu) v1) == zero3) = true) := by
            intro heq
            have hz := (xor3_eq_zero_iff _ _).mp (eq_of_beq heq)
            have hu_eq : fin8ToBlock3 iu = u₀ := by
              unfold u₀
              have h1 : xor3 (xor3 (fin8ToBlock3 iu) v1) v1 = xor3 (xor3 x1 y) v1 :=
                congrArg (fun z => xor3 z v1) hz.symm
              rw [xor3_assoc, xor3_self, xor3_zero_right,
                  xor3_comm x1 y, xor3_assoc] at h1
              exact h1
            apply hiu
            have := congrArg block3ToFin8 hu_eq
            rw [fin8ToBlock3_right_inv] at this
            exact this
          rw [if_neg hnot]
        rw [hzero, Int.zero_mul]
    rw [finSum_congr hterm, finSum_delta iu₀]
  rw [finSum_congr hinner]
  exact diagBasis29_gram_core i j

/-- Exact diagonal-split `Q`-rank `29` for `pieceR` (`(x,v) | (y,u)`):
    derived constructively via the explicit 29-coset factorization and `29 × 29` Gram `8 * I_29`. -/
theorem pieceR_diag_exact_rank_29 :
    ExactRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceR)) 29 := by
  have hup : HasRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceR)) 29 := by
    apply hasFactorRank_to_rat
    exact ⟨diagBasisLeft29, diagBasisRight29, diag_pieceR_decomp_fin64⟩
  refine ⟨hup, fun r' hr' => ?_⟩
  let M_int : Fin 64 → Fin 64 → Int := fun a b =>
    let (x, v) := fin64ToPairBlock3 a
    let (y, u) := fin64ToPairBlock3 b
    pieceR x y u v
  let rowEmb : Fin 29 → Fin 64 := fun i =>
    let (x, v) := diagBasisRep29 i
    pairBlock3ToFin64 x v
  apply rat_int_right_inv_factor_rank_ge M_int rowEmb id
    (fun z j => M_int (rowEmb j) z) 8 (by decide) _ hr'
  intro i j
  have hrow : ∀ k : Fin 29, ∀ z : Fin 64,
      M_int (rowEmb k) z =
      let (xk, vk) := diagBasisRep29 k
      let (y, u) := fin64ToPairBlock3 z
      pieceR xk y u vk := by
    intro k z
    unfold M_int rowEmb
    dsimp only
    rw [fin64ToPairBlock3_left_inv]
  dsimp only [id]
  rw [finSum_congr (fun z => by rw [hrow i z, hrow j z])]
  exact diagBasis29_gram_fin64 i j

/-- Exact diagonal-split `Q`-rank `29` for `pieceC` (`(x,v) | (y,u)`):
    obtained from `pieceR_diag_exact_rank_29` via the involutive column permutation `swapFin64`. -/
theorem pieceC_diag_exact_rank_29 :
    ExactRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceC)) 29 := by
  have hrel : ∀ a b : Fin 64,
      diagSplitTensorQ (ofIntTensor4 pieceC) a b =
      diagSplitTensorQ (ofIntTensor4 pieceR) a (swapFin64 b) := by
    intro a b
    unfold diagSplitTensorQ ofIntTensor4 swapFin64
    dsimp only
    rw [fin64ToPairBlock3_left_inv, pieceC_eq_pieceR_swap]
  obtain ⟨⟨gR, hR, hR_eq⟩, hR_lb⟩ := pieceR_diag_exact_rank_29
  refine ⟨⟨gR, fun i b => hR i (swapFin64 b), fun a b => by rw [hrel a b, hR_eq a (swapFin64 b)]⟩,
          fun r' ⟨gC, hC, hC_eq⟩ => hR_lb r' ⟨gC, fun i b => hC i (swapFin64 b), fun a b => ?_⟩⟩
  have h1 := hC_eq a (swapFin64 b)
  rw [hrel a (swapFin64 b), swapFin64_involutive b] at h1
  exact h1

/-- Both `pieceR` and `pieceC` inflate diagonal-split `Q`-rank from `1` (`crossing3`) to `29 > 1`. -/
theorem pieceR_pieceC_diag_rank_gt_one :
    (∀ r : Nat, HasRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceR)) r → 1 < r) ∧
    (∀ r : Nat, HasRatFactorRank (diagSplitTensorQ (ofIntTensor4 pieceC)) r → 1 < r) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h29 := pieceR_diag_exact_rank_29.2 r hr; omega
  · have h29 := pieceC_diag_exact_rank_29.2 r hr; omega

/-! ### Lemma 2 `t`-Block Polynomial Expansion (`FI-07`) -/

def numBlocks3 (lam : Nat) : Nat := (lam + 2) / 3

def padCutBlocks3 (lam : Nat) (z : Fin lam → Bool) (s : Fin (numBlocks3 lam)) : Block3 :=
  let getBit (idx : Nat) : Bool := if h : idx < lam then z ⟨idx, h⟩ else false
  (getBit (3 * s.val), getBit (3 * s.val + 1), getBit (3 * s.val + 2))

theorem padCutBlocks3_injective (lam : Nat) {z₁ z₂ : Fin lam → Bool}
    (heq : padCutBlocks3 lam z₁ = padCutBlocks3 lam z₂) : z₁ = z₂ := by
  funext k
  have hs_lt : k.val / 3 < numBlocks3 lam := by
    unfold numBlocks3; have := k.isLt; omega
  let s : Fin (numBlocks3 lam) := ⟨k.val / 3, hs_lt⟩
  have hs := congrFun heq s
  unfold padCutBlocks3 at hs
  dsimp only at hs
  have hrem : k.val % 3 = 0 ∨ k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
  rcases hrem with hr0 | hr1 | hr2
  · have hk : 3 * s.val = k.val := by dsimp [s]; omega
    have h1 := congrArg Prod.fst hs
    dsimp only at h1
    simp only [hk, k.isLt, dif_pos] at h1
    exact h1
  · have hk : 3 * s.val + 1 = k.val := by dsimp [s]; omega
    have h1 := congrArg (fun p => p.2.1) hs
    dsimp only at h1
    simp only [hk, k.isLt, dif_pos] at h1
    exact h1
  · have hk : 3 * s.val + 2 = k.val := by dsimp [s]; omega
    have h1 := congrArg (fun p => p.2.2) hs
    dsimp only at h1
    simp only [hk, k.isLt, dif_pos] at h1
    exact h1

/-- Coefficient of `T ^ i` in `∏_{s : Fin t} (rVec s + T * cVec s)` via Pascal recurrence. -/
def polyExpandRC : (t : Nat) → (Fin t → Int) → (Fin t → Int) → Nat → Int
  | 0, _, _, 0 => 1
  | 0, _, _, _ + 1 => 0
  | t + 1, rVec, cVec, 0 =>
      rVec (Fin.last t) * polyExpandRC t (fun s => rVec s.castSucc) (fun s => cVec s.castSucc) 0
  | t + 1, rVec, cVec, i + 1 =>
      rVec (Fin.last t) * polyExpandRC t (fun s => rVec s.castSucc) (fun s => cVec s.castSucc) (i + 1) +
      cVec (Fin.last t) * polyExpandRC t (fun s => rVec s.castSucc) (fun s => cVec s.castSucc) i

def finProdInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 1
  | _ + 1, f => finProdInt (fun i => f i.castSucc) * f (Fin.last _)

theorem polyExpandRC_gt_zero :
    ∀ (t : Nat) (rVec cVec : Fin t → Int) (i : Nat),
      t < i → polyExpandRC t rVec cVec i = 0
  | 0, _, _, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _, _, _ + 1, _ => rfl
  | _ + 1, _, _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | t + 1, rVec, cVec, i + 1, h => by
    unfold polyExpandRC
    rw [polyExpandRC_gt_zero t _ _ (i + 1) (by omega),
        polyExpandRC_gt_zero t _ _ i (by omega)]
    simp

/-- Univariate polynomial identity `∑_{i=0}^t polyExpandRC t rVec cVec i * T^i = ∏_s (rVec s + T * cVec s)`. -/
theorem polyExpandRC_eval :
    ∀ (t : Nat) (rVec cVec : Fin t → Int) (T : Int),
      finSum (n := t + 1) (fun i => polyExpandRC t rVec cVec i.val * (T ^ i.val)) =
        finProdInt (fun s => rVec s + T * cVec s)
  | 0, _, _, _ => by
    unfold finSum finProdInt
    dsimp only
    have hv0 : (Fin.last 0).val = 0 := rfl
    rw [hv0, Int.pow_zero]
    rfl
  | t + 1, rVec, cVec, T => by
    let rInit : Fin t → Int := fun s => rVec s.castSucc
    let cInit : Fin t → Int := fun s => cVec s.castSucc
    have ih := polyExpandRC_eval t rInit cInit T
    unfold finProdInt
    rw [← ih]
    -- Split `finSum (n := t + 2)` into index `0` and shifted `j + 1` for `j : Fin (t + 1)`
    have hpeel0 : ∀ {m : Nat} (G : Fin (m + 1) → Int),
        finSum G = G 0 + finSum (fun j : Fin m => G j.succ) := by
      intro m
      induction m with
      | zero =>
        intro G
        change (0 + G (Fin.last 0)) = G 0 + 0
        have h0 : Fin.last 0 = (0 : Fin 1) := rfl
        rw [h0]; omega
      | succ m ihm =>
        intro G
        change finSum (fun i : Fin (m + 1) => G i.castSucc) + G (Fin.last (m + 1)) =
          G 0 + (finSum (fun j : Fin m => G j.castSucc.succ) + G (Fin.last m).succ)
        rw [ihm (fun i => G i.castSucc)]
        have hcs0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        have hcsl : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
        have hmid : finSum (fun j : Fin m => G j.succ.castSucc) =
            finSum (fun j : Fin m => G j.castSucc.succ) :=
          finSum_congr fun j => congrArg G (Fin.ext rfl)
        rw [hcs0, hcsl, hmid]
        omega
    rw [hpeel0 (m := t + 1)]
    have h0 : polyExpandRC (t + 1) rVec cVec (0 : Fin (t + 2)).val * (T ^ (0 : Fin (t + 2)).val) =
        rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1) := by
      have hv0 : (0 : Fin (t + 2)).val = 0 := rfl
      rw [hv0, Int.pow_zero]
      change (rVec (Fin.last t) * polyExpandRC t rInit cInit 0) * 1 =
        rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1)
      int_ring
    have hsucc : ∀ j : Fin (t + 1),
        polyExpandRC (t + 1) rVec cVec j.succ.val * (T ^ j.succ.val) =
        rVec (Fin.last t) * (polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val)) +
        (cVec (Fin.last t) * T) * (polyExpandRC t rInit cInit j.val * (T ^ j.val)) := by
      intro j
      have hv : j.succ.val = j.val + 1 := rfl
      rw [hv]
      change (rVec (Fin.last t) * polyExpandRC t rInit cInit (j.val + 1) +
          cVec (Fin.last t) * polyExpandRC t rInit cInit j.val) * (T ^ (j.val + 1)) = _
      rw [Int.pow_succ]
      int_ring
    rw [h0, finSum_congr hsucc, finSum_add,
        finSum_mul_left (rVec (Fin.last t)),
        finSum_mul_left (cVec (Fin.last t) * T)]
    have hshiftR : polyExpandRC t rInit cInit 0 * 1 +
        finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val)) =
        finSum (fun i : Fin (t + 1) => polyExpandRC t rInit cInit i.val * (T ^ i.val)) := by
      have hpeelR := hpeel0 (m := t) (fun i : Fin (t + 1) => polyExpandRC t rInit cInit i.val * (T ^ i.val))
      rw [hpeelR]
      have h0pow : polyExpandRC t rInit cInit (0 : Fin (t + 1)).val * (T ^ (0 : Fin (t + 1)).val) =
          polyExpandRC t rInit cInit 0 * 1 := by
        have hv : (0 : Fin (t + 1)).val = 0 := rfl
        rw [hv, Int.pow_zero]
      rw [h0pow]
      congr 1
      change (finSum fun j : Fin t =>
          polyExpandRC t rInit cInit j.castSucc.succ.val * (T ^ j.castSucc.succ.val)) +
        polyExpandRC t rInit cInit (Fin.last t).succ.val * (T ^ (Fin.last t).succ.val) =
        finSum (fun j : Fin t => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val))
      have hlast0 : polyExpandRC t rInit cInit (Fin.last t).succ.val = 0 :=
        polyExpandRC_gt_zero t rInit cInit (t + 1) (by simp)
      rw [hlast0, Int.zero_mul, Int.add_zero]
      rfl
    have hmul_add : rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1) +
        rVec (Fin.last t) * finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val)) =
        rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1 +
          finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val))) :=
      (Int.mul_add _ _ _).symm
    have hassoc : rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1) +
        (rVec (Fin.last t) * finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val)) +
         cVec (Fin.last t) * T * finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.val * (T ^ j.val))) =
        (rVec (Fin.last t) * (polyExpandRC t rInit cInit 0 * 1) +
         rVec (Fin.last t) * finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.succ.val * (T ^ j.succ.val))) +
        cVec (Fin.last t) * T * finSum (fun j : Fin (t + 1) => polyExpandRC t rInit cInit j.val * (T ^ j.val)) := by
      omega
    rw [hassoc, hmul_add, hshiftR]
    int_ring

def crossingBlocks (t : Nat) (x y u v : Fin t → Block3) : Int :=
  finProdInt (fun s : Fin t => crossing3 (x s) (y s) (u s) (v s))

def crossingLambda (lam : Nat) (x y u v : Fin lam → Bool) : Int :=
  if eqAssign lam x v && eqAssign lam y u then 1 else 0

def pieceABlocks (t i : Nat) (x y u v : Fin t → Block3) : Int :=
  polyExpandRC t
    (fun s => pieceR (x s) (y s) (u s) (v s))
    (fun s => pieceC (x s) (y s) (u s) (v s))
    i

def pieceALambda (lam i : Nat) (x y u v : Fin lam → Bool) : Int :=
  pieceABlocks (numBlocks3 lam) i
    (padCutBlocks3 lam x) (padCutBlocks3 lam y) (padCutBlocks3 lam u) (padCutBlocks3 lam v)

def cRowBits (lam i : Nat) : Nat := min (2 * lam) (4 * numBlocks3 lam + 3 * i)
def cColBits (lam i : Nat) : Nat := min (2 * lam) (7 * numBlocks3 lam - 3 * i)

private theorem finProdInt_scale_two :
    ∀ (t : Nat) (f : Fin t → Int),
      finProdInt (fun s : Fin t => 2 * f s) = (2 ^ t : Int) * finProdInt f
  | 0, _ => by simp [finProdInt]
  | t + 1, f => by
    unfold finProdInt
    rw [finProdInt_scale_two t (fun s => f s.castSucc), Int.pow_succ]
    int_ring

/-- Lemma 2(a) on `t` 3-bit blocks: `∑_{i=0}^t A_i = 2^t * crossingBlocks t`. -/
theorem sum_pieceABlocks_eq_two_pow_crossing (t : Nat) (x y u v : Fin t → Block3) :
    finSum (n := t + 1) (fun i => pieceABlocks t i.val x y u v) =
      (2 ^ t : Int) * crossingBlocks t x y u v := by
  have heval := polyExpandRC_eval t
    (fun s => pieceR (x s) (y s) (u s) (v s))
    (fun s => pieceC (x s) (y s) (u s) (v s)) 1
  have h1 : ∀ i : Fin (t + 1),
      pieceABlocks t i.val x y u v =
      polyExpandRC t (fun s => pieceR (x s) (y s) (u s) (v s))
        (fun s => pieceC (x s) (y s) (u s) (v s)) i.val * (1 ^ i.val) := by
    intro i
    have h1pow : ∀ k : Nat, (1 : Int) ^ k = 1 := fun k => by
      induction k with
      | zero => rfl
      | succ k ihk => rw [Int.pow_succ, ihk, Int.mul_one]
    rw [h1pow i.val, Int.mul_one]; rfl
  have hprod : finProdInt (fun s : Fin t =>
      pieceR (x s) (y s) (u s) (v s) + 1 * pieceC (x s) (y s) (u s) (v s)) =
      (2 ^ t : Int) * crossingBlocks t x y u v := by
    have h2 : ∀ s : Fin t,
        pieceR (x s) (y s) (u s) (v s) + 1 * pieceC (x s) (y s) (u s) (v s) =
        2 * crossing3 (x s) (y s) (u s) (v s) := by
      intro s; rw [Int.one_mul, ← two_crossing3_eq_add]
    have hcongr : ∀ {n : Nat} {f g : Fin n → Int}, (∀ s, f s = g s) → finProdInt f = finProdInt g := by
      intro n f g hfg
      induction n with
      | zero => rfl
      | succ n ihn => unfold finProdInt; rw [ihn (fun s => hfg s.castSucc), hfg (Fin.last n)]
    rw [hcongr h2, finProdInt_scale_two]
    rfl
  rw [finSum_congr h1, heval, hprod]

private theorem crossingBlocks_eq_one_iff :
    ∀ {t : Nat} (x y u v : Fin t → Block3),
      (∀ s, x s = v s ∧ y s = u s) → crossingBlocks t x y u v = 1
  | 0, _, _, _, _, _ => rfl
  | t + 1, x, y, u, v, hall => by
    unfold crossingBlocks finProdInt
    have ih := crossingBlocks_eq_one_iff (fun s => x s.castSucc) (fun s => y s.castSucc)
      (fun s => u s.castSucc) (fun s => v s.castSucc) (fun s => hall s.castSucc)
    unfold crossingBlocks at ih
    obtain ⟨hxl, hyl⟩ := hall (Fin.last t)
    have hlast : crossing3 (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t)) = 1 := by
      unfold crossing3; rw [hxl, hyl]; simp
    dsimp only; rw [ih, hlast, Int.mul_one]

private theorem crossingBlocks_eq_zero_of_ne :
    ∀ {t : Nat} (x y u v : Fin t → Block3) (s₀ : Fin t),
      (x s₀ ≠ v s₀ ∨ y s₀ ≠ u s₀) → crossingBlocks t x y u v = 0
  | 0, _, _, _, _, s₀, _ => Fin.elim0 s₀
  | t + 1, x, y, u, v, s₀, hne => by
    unfold crossingBlocks finProdInt
    by_cases hlast : s₀ = Fin.last t
    · subst hlast
      have h0 : crossing3 (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t)) = 0 := by
        unfold crossing3
        rcases hne with hx | hy
        · simp [hx]
        · simp [hy]
      dsimp only; rw [h0, Int.mul_zero]
    · have hslt : s₀.val < t := by
        have := s₀.isLt
        have hne_val : s₀.val ≠ t := fun hv => hlast (Fin.ext hv)
        omega
      let s' : Fin t := ⟨s₀.val, hslt⟩
      have hseq : s₀ = s'.castSucc := Fin.ext rfl
      rw [hseq] at hne
      have ih := crossingBlocks_eq_zero_of_ne
        (fun s => x s.castSucc) (fun s => y s.castSucc)
        (fun s => u s.castSucc) (fun s => v s.castSucc) s' hne
      unfold crossingBlocks at ih
      rw [ih, Int.zero_mul]

/-- Lemma 2(a) on arbitrary `λ`-bit strings: `∑_{i=0}^{numBlocks3 λ} A_i = 2^{numBlocks3 λ} * X_λ`. -/
theorem sum_pieceALambda_eq_two_pow_crossing (lam : Nat) (x y u v : Fin lam → Bool) :
    finSum (n := numBlocks3 lam + 1) (fun i => pieceALambda lam i.val x y u v) =
      (2 ^ numBlocks3 lam : Int) * crossingLambda lam x y u v := by
  unfold pieceALambda
  rw [sum_pieceABlocks_eq_two_pow_crossing]
  congr 1
  unfold crossingLambda
  by_cases hxv : eqAssign lam x v = true
  · by_cases hyu : eqAssign lam y u = true
    · have exv : x = v := (eqAssign_eq_true_iff lam x v).mp hxv
      have eyu : y = u := (eqAssign_eq_true_iff lam y u).mp hyu
      subst exv; subst eyu
      have hxx : eqAssign lam x x = true := (eqAssign_eq_true_iff lam x x).mpr rfl
      have hyy : eqAssign lam y y = true := (eqAssign_eq_true_iff lam y y).mpr rfl
      rw [hxx, hyy]
      simp only [Bool.and_self, ite_true]
      exact crossingBlocks_eq_one_iff _ _ _ _ (fun _ => ⟨rfl, rfl⟩)
    · have hfalse : (eqAssign lam x v && eqAssign lam y u) = false := by simp [hxv, hyu]
      rw [hfalse]
      simp only [Bool.false_eq_true, ite_false]
      have hne_yu : y ≠ u := fun h => hyu ((eqAssign_eq_true_iff lam y u).mpr h)
      -- Since padCutBlocks3 is injective, `padCutBlocks3 lam y ≠ padCutBlocks3 lam u`
      have hexists : ∀ {m : Nat} (f g : Fin m → Block3), (∃ s, f s ≠ g s) ∨ (∀ s, f s = g s) := by
        intro m
        induction m with
        | zero => intro _ _; exact Or.inr (fun s => Fin.elim0 s)
        | succ m ihm =>
          intro f g
          by_cases hl : f (Fin.last m) = g (Fin.last m)
          · rcases ihm (fun s => f s.castSucc) (fun s => g s.castSucc) with ⟨s', hs'⟩ | hall
            · exact Or.inl ⟨s'.castSucc, hs'⟩
            · right; intro s
              by_cases hs : s = Fin.last m
              · subst hs; exact hl
              · have hslt : s.val < m := by
                  have := s.isLt
                  have hne_v : s.val ≠ m := fun hv => hs (Fin.ext hv)
                  omega
                exact hall ⟨s.val, hslt⟩
          · exact Or.inl ⟨Fin.last m, hl⟩
      rcases hexists (padCutBlocks3 lam y) (padCutBlocks3 lam u) with ⟨s₀, hs₀⟩ | hall
      · exact crossingBlocks_eq_zero_of_ne _ _ _ _ s₀ (Or.inr hs₀)
      · exact False.elim (hne_yu (padCutBlocks3_injective lam (funext hall)))
  · have hfalse : (eqAssign lam x v && eqAssign lam y u) = false := by simp [hxv]
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    have hne_xv : x ≠ v := fun h => hxv ((eqAssign_eq_true_iff lam x v).mpr h)
    have hexists : ∀ {m : Nat} (f g : Fin m → Block3), (∃ s, f s ≠ g s) ∨ (∀ s, f s = g s) := by
      intro m
      induction m with
      | zero => intro _ _; exact Or.inr (fun s => Fin.elim0 s)
      | succ m ihm =>
        intro f g
        by_cases hl : f (Fin.last m) = g (Fin.last m)
        · rcases ihm (fun s => f s.castSucc) (fun s => g s.castSucc) with ⟨s', hs'⟩ | hall
          · exact Or.inl ⟨s'.castSucc, hs'⟩
          · right; intro s
            by_cases hs : s = Fin.last m
            · subst hs; exact hl
            · have hslt : s.val < m := by
                have := s.isLt
                have hne_v : s.val ≠ m := fun hv => hs (Fin.ext hv)
                omega
              exact hall ⟨s.val, hslt⟩
        · exact Or.inl ⟨Fin.last m, hl⟩
    rcases hexists (padCutBlocks3 lam x) (padCutBlocks3 lam v) with ⟨s₀, hs₀⟩ | hall
    · exact crossingBlocks_eq_zero_of_ne _ _ _ _ s₀ (Or.inl hs₀)
    · exact False.elim (hne_xv (padCutBlocks3_injective lam (funext hall)))

private theorem pieceR_natAbs_le_one (p q r s : Block3) : (pieceR p q r s).natAbs ≤ 1 := by
  unfold pieceR
  by_cases h : (xor3 (xor3 p q) (xor3 r s) == zero3) = true
  · rw [if_pos h, Int.natAbs_mul, sigma3_natAbs, sigma3_natAbs]; decide
  · rw [if_neg h]; decide

private theorem pieceC_natAbs_le_one (p q r s : Block3) : (pieceC p q r s).natAbs ≤ 1 := by
  rw [pieceC_eq_pieceR_swap]
  exact pieceR_natAbs_le_one p r q s

/-- Exact Pascal binomial coefficient `binom t i` (`C(t, i)`). -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | t + 1, i + 1 => binom t (i + 1) + binom t i

/-- Binomial magnitude bound `|A_i| ≤ binom t i` (`paper_(1).md` Lemma 2). -/
theorem pieceABlocks_natAbs_le_choose :
    ∀ (t i : Nat) (x y u v : Fin t → Block3),
      (pieceABlocks t i x y u v).natAbs ≤ binom t i
  | 0, 0, _, _, _, _ => by simp [pieceABlocks, polyExpandRC, binom]
  | 0, _ + 1, _, _, _, _ => by simp [pieceABlocks, polyExpandRC, binom]
  | t + 1, 0, x, y, u, v => by
    unfold pieceABlocks polyExpandRC binom
    dsimp only
    rw [Int.natAbs_mul]
    have hr := pieceR_natAbs_le_one (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t))
    have ih := pieceABlocks_natAbs_le_choose t 0
      (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc)
    have hb0 : binom t 0 = 1 := by cases t <;> rfl
    rw [hb0] at ih
    unfold pieceABlocks at ih
    exact Nat.mul_le_mul hr ih
  | t + 1, i + 1, x, y, u, v => by
    unfold pieceABlocks polyExpandRC binom
    dsimp only
    have htri := Int.natAbs_add_le
      (pieceR (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t)) *
       pieceABlocks t (i + 1) (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc))
      (pieceC (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t)) *
       pieceABlocks t i (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc))
    rw [Int.natAbs_mul, Int.natAbs_mul] at htri
    have hr := pieceR_natAbs_le_one (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t))
    have hc := pieceC_natAbs_le_one (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t))
    have ih1 := pieceABlocks_natAbs_le_choose t (i + 1)
      (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc)
    have ih0 := pieceABlocks_natAbs_le_choose t i
      (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc)
    have hm1 : (pieceR (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t))).natAbs *
        (pieceABlocks t (i + 1) (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc)).natAbs ≤
        binom t (i + 1) := by
      have := Nat.mul_le_mul hr ih1; omega
    have hm0 : (pieceC (x (Fin.last t)) (y (Fin.last t)) (u (Fin.last t)) (v (Fin.last t))).natAbs *
        (pieceABlocks t i (fun s => x s.castSucc) (fun s => y s.castSucc) (fun s => u s.castSucc) (fun s => v s.castSucc)).natAbs ≤
        binom t i := by
      have := Nat.mul_le_mul hc ih0; omega
    exact Nat.le_trans htri (Nat.add_le_add hm1 hm0)

private theorem choose_le_two_pow : ∀ (t i : Nat), binom t i ≤ 2 ^ t
  | 0, 0 => by decide
  | 0, _ + 1 => by simp [binom]
  | t + 1, 0 => by simp only [binom]; exact @Nat.one_le_two_pow (t + 1)
  | t + 1, i + 1 => by
    unfold binom
    rw [Nat.pow_succ]
    have h1 := choose_le_two_pow t i
    have h2 := choose_le_two_pow t (i + 1)
    omega

theorem pieceABlocks_natAbs_le_two_pow (t i : Nat) (x y u v : Fin t → Block3) :
    (pieceABlocks t i x y u v).natAbs ≤ 2 ^ t :=
  Nat.le_trans (pieceABlocks_natAbs_le_choose t i x y u v) (choose_le_two_pow t i)

/-! ### Constructive `FactorsThroughBitsBounded` Combinators for Lemma 2(b) -/



private theorem factorsBounded_mul {α β : Type} {F₁ F₂ : α → β → Int} {c₁ c₂ B₁ B₂ : Nat}
    (h₁ : FactorsThroughBitsBounded F₁ c₁ B₁) (h₂ : FactorsThroughBitsBounded F₂ c₂ B₂) :
    FactorsThroughBitsBounded (fun a b => F₁ a b * F₂ a b) (c₁ + c₂) (B₁ * B₂) := by
  obtain ⟨f₁, f₁', hb₁, hb₁', heq₁⟩ := h₁
  obtain ⟨f₂, f₂', hb₂, hb₂', heq₂⟩ := h₂
  let splitL (θ : Fin (c₁ + c₂) → Bool) : Fin c₁ → Bool := fun i => θ ⟨i.val, by omega⟩
  let splitR (θ : Fin (c₁ + c₂) → Bool) : Fin c₂ → Bool := fun j => θ ⟨c₁ + j.val, by omega⟩
  refine ⟨fun a θ => f₁ a (splitL θ) * f₂ a (splitR θ),
          fun b θ => f₁' b (splitL θ) * f₂' b (splitR θ),
          fun a θ => by dsimp only; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hb₁ a _) (hb₂ a _),
          fun b θ => by dsimp only; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hb₁' b _) (hb₂' b _),
          fun a b => ?_⟩
  dsimp only
  rw [heq₁ a b, heq₂ a b]
  have hprod : finSum (fun θ₁ : Fin (2 ^ c₁) => f₁ a (bitsOfFin c₁ θ₁) * f₁' b (bitsOfFin c₁ θ₁)) *
      finSum (fun θ₂ : Fin (2 ^ c₂) => f₂ a (bitsOfFin c₂ θ₂) * f₂' b (bitsOfFin c₂ θ₂)) =
      finSum (fun θ₂ : Fin (2 ^ c₂) => finSum (fun θ₁ : Fin (2 ^ c₁) =>
        (f₁ a (bitsOfFin c₁ θ₁) * f₂ a (bitsOfFin c₂ θ₂)) *
        (f₁' b (bitsOfFin c₁ θ₁) * f₂' b (bitsOfFin c₂ θ₂)))) := by
    rw [← finSum_mul_left]
    apply finSum_congr; intro θ₂
    rw [← finSum_mul_right]
    apply finSum_congr; intro θ₁
    int_ring
  rw [hprod]
  have hpow : 2 ^ (c₁ + c₂) = 2 ^ c₂ * 2 ^ c₁ := by rw [Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ c₁ := Nat.pow_pos (by decide)
  rw [← finSum_prod_split hpos]
  have hreindex : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (G₁ : Fin n₁ → Int) (G₂ : Fin n₂ → Int),
      (∀ k : Fin n₁, G₁ k = G₂ ⟨k.val, heq ▸ k.isLt⟩) → finSum G₁ = finSum G₂ := by
    intro n₁ n₂ heq; subst heq; intro G₁ G₂ h; exact finSum_congr h
  symm
  apply hreindex (2 ^ (c₁ + c₂)) (2 ^ c₂ * 2 ^ c₁) hpow
  intro θ
  have hL : splitL (bitsOfFin (c₁ + c₂) θ) = bitsOfFin c₁ ⟨θ.val % 2 ^ c₁, Nat.mod_lt _ hpos⟩ := by
    funext i
    unfold splitL bitsOfFin
    dsimp only
    rw [Nat.testBit_mod_two_pow]
    simp [i.isLt]
  have hR : splitR (bitsOfFin (c₁ + c₂) θ) =
      bitsOfFin c₂ ⟨θ.val / 2 ^ c₁, div_lt_of_lt_mul_right' (hpow ▸ θ.isLt)⟩ := by
    funext j
    unfold splitR bitsOfFin
    dsimp only
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [hL, hR]

private theorem factorsBounded_add {α β : Type} {F₁ F₂ : α → β → Int} {c B : Nat}
    (h₁ : FactorsThroughBitsBounded F₁ c B) (h₂ : FactorsThroughBitsBounded F₂ c B) :
    FactorsThroughBitsBounded (fun a b => F₁ a b + F₂ a b) (c + 1) B := by
  obtain ⟨f₁, f₁', hb₁, hb₁', heq₁⟩ := h₁
  obtain ⟨f₂, f₂', hb₂, hb₂', heq₂⟩ := h₂
  let initBits (θ : Fin (c + 1) → Bool) : Fin c → Bool := fun i => θ i.castSucc
  refine ⟨fun a θ => if θ (Fin.last c) then f₂ a (initBits θ) else f₁ a (initBits θ),
          fun b θ => if θ (Fin.last c) then f₂' b (initBits θ) else f₁' b (initBits θ),
          fun a θ => by
            cases hbit : θ (Fin.last c) with
            | false => simp only [hbit, Bool.false_eq_true, ite_false]; exact hb₁ a _
            | true => simp only [hbit, ite_true]; exact hb₂ a _,
          fun b θ => by
            cases hbit : θ (Fin.last c) with
            | false => simp only [hbit, Bool.false_eq_true, ite_false]; exact hb₁' b _
            | true => simp only [hbit, ite_true]; exact hb₂' b _,
          fun a b => ?_⟩
  dsimp only
  rw [heq₁ a b, heq₂ a b]
  have hsplit : ∀ (m : Nat) (G : Fin (m + m) → Int),
      finSum G = finSum (fun i : Fin m => G ⟨i.val, by omega⟩) +
                 finSum (fun j : Fin m => G ⟨m + j.val, by omega⟩) := by
    intro m
    induction m with
    | zero => intro G; simp [finSum]
    | succ m _ =>
      intro G
      -- Derive general `m + k` split inside
      have hgen : ∀ (p q : Nat) (H : Fin (p + q) → Int),
          finSum H = finSum (fun i : Fin p => H ⟨i.val, by omega⟩) +
                     finSum (fun j : Fin q => H ⟨p + j.val, by omega⟩) := by
        intro p q
        induction q with
        | zero =>
          intro H; change finSum H = finSum (fun i : Fin p => H ⟨i.val, by omega⟩) + 0
          rw [Int.add_zero]; exact finSum_congr fun _ => rfl
        | succ q ihq =>
          intro H
          change finSum (fun i : Fin (p + q) => H i.castSucc) + H (Fin.last (p + q)) =
            finSum (fun i : Fin p => H ⟨i.val, by omega⟩) +
              (finSum (fun j : Fin q => H ⟨p + j.val, by omega⟩) + H ⟨p + q, by omega⟩)
          rw [ihq (fun i => H i.castSucc), Int.add_assoc]; rfl
      exact hgen (m + 1) (m + 1) G
  have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
  have hreindex : ∀ (n₁ n₂ : Nat) (heq : n₁ = n₂) (G₁ : Fin n₁ → Int) (G₂ : Fin n₂ → Int),
      (∀ k : Fin n₁, G₁ k = G₂ ⟨k.val, heq ▸ k.isLt⟩) → finSum G₁ = finSum G₂ := by
    intro n₁ n₂ heq; subst heq; intro G₁ G₂ h; exact finSum_congr h
  symm
  rw [hreindex (2 ^ (c + 1)) (2 ^ c + 2 ^ c) hpow _ (fun θ : Fin (2 ^ c + 2 ^ c) =>
    let θ' : Fin (2 ^ (c + 1)) := ⟨θ.val, by rw [hpow]; exact θ.isLt⟩
    (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂ a (initBits (bitsOfFin (c + 1) θ'))
     else f₁ a (initBits (bitsOfFin (c + 1) θ'))) *
    (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂' b (initBits (bitsOfFin (c + 1) θ'))
     else f₁' b (initBits (bitsOfFin (c + 1) θ')))) (fun _ => rfl)]
  rw [hsplit (2 ^ c)]
  have hL : finSum (fun θ₀ : Fin (2 ^ c) =>
      let θ' : Fin (2 ^ (c + 1)) := ⟨θ₀.val, by rw [hpow]; omega⟩
      (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂ a (initBits (bitsOfFin (c + 1) θ'))
       else f₁ a (initBits (bitsOfFin (c + 1) θ'))) *
      (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂' b (initBits (bitsOfFin (c + 1) θ'))
       else f₁' b (initBits (bitsOfFin (c + 1) θ')))) =
      finSum (fun θ₀ : Fin (2 ^ c) => f₁ a (bitsOfFin c θ₀) * f₁' b (bitsOfFin c θ₀)) := by
    apply finSum_congr; intro θ₀
    have hlastF : bitsOfFin (c + 1) ⟨θ₀.val, by rw [hpow]; omega⟩ (Fin.last c) = false := by
      unfold bitsOfFin; simp only [Fin.val_last]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt θ₀.isLt]; rfl
    have hinit : initBits (bitsOfFin (c + 1) ⟨θ₀.val, by rw [hpow]; omega⟩) = bitsOfFin c θ₀ := rfl
    dsimp only
    rw [hlastF, hinit]
    rfl
  have hR : finSum (fun θ₁ : Fin (2 ^ c) =>
      let θ' : Fin (2 ^ (c + 1)) := ⟨2 ^ c + θ₁.val, by rw [hpow]; omega⟩
      (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂ a (initBits (bitsOfFin (c + 1) θ'))
       else f₁ a (initBits (bitsOfFin (c + 1) θ'))) *
      (if bitsOfFin (c + 1) θ' (Fin.last c) then f₂' b (initBits (bitsOfFin (c + 1) θ'))
       else f₁' b (initBits (bitsOfFin (c + 1) θ')))) =
      finSum (fun θ₁ : Fin (2 ^ c) => f₂ a (bitsOfFin c θ₁) * f₂' b (bitsOfFin c θ₁)) := by
    apply finSum_congr; intro θ₁
    have hlastT : bitsOfFin (c + 1) ⟨2 ^ c + θ₁.val, by rw [hpow]; omega⟩ (Fin.last c) = true := by
      unfold bitsOfFin; simp only [Fin.val_last]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_comm (2 ^ c) θ₁.val,
          Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt θ₁.isLt]; rfl
    have hinit : initBits (bitsOfFin (c + 1) ⟨2 ^ c + θ₁.val, by rw [hpow]; omega⟩) = bitsOfFin c θ₁ := by
      funext i
      unfold initBits bitsOfFin; simp only [Fin.val_castSucc]
      have hmod : (2 ^ c + θ₁.val) % 2 ^ c = θ₁.val := by
        rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt θ₁.isLt]
      have h1 : (2 ^ c + θ₁.val).testBit i.val = ((2 ^ c + θ₁.val) % 2 ^ c).testBit i.val := by
        rw [Nat.testBit_mod_two_pow]; simp [i.isLt]
      rw [h1, hmod]
    dsimp only
    rw [hlastT, hinit]
    rfl
  rw [hL, hR]

private theorem factorsBounded_succ_bits {α β : Type} {F : α → β → Int} {c B : Nat}
    (h : FactorsThroughBitsBounded F c B) :
    FactorsThroughBitsBounded F (c + 1) B := by
  have hzero : FactorsThroughBitsBounded (fun (_ : α) (_ : β) => (0 : Int)) c B :=
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => Nat.zero_le B, fun _ _ => Nat.zero_le B,
     fun _ _ => by simp [finSum_zero]⟩
  have hsum := factorsBounded_add h hzero
  have heq : (fun a b => F a b + 0) = F := funext fun a => funext fun b => Int.add_zero (F a b)
  rw [heq] at hsum
  exact hsum

private theorem factorsBounded_mono {α β : Type} {F : α → β → Int} {c₁ c₂ B₁ B₂ : Nat}
    (hc : c₁ ≤ c₂) (hB : B₁ ≤ B₂) (h : FactorsThroughBitsBounded F c₁ B₁) :
    FactorsThroughBitsBounded F c₂ B₂ := by
  obtain ⟨f, f', hb, hb', heq⟩ := h
  have hb₂ : FactorsThroughBitsBounded F c₁ B₂ :=
    ⟨f, f', fun a θ => Nat.le_trans (hb a θ) hB, fun b θ => Nat.le_trans (hb' b θ) hB, heq⟩
  have hpad : ∀ d : Nat, FactorsThroughBitsBounded F (c₁ + d) B₂ := by
    intro d
    induction d with
    | zero => exact hb₂
    | succ d ih => exact factorsBounded_succ_bits ih
  have hc_eq : c₁ + (c₂ - c₁) = c₂ := by omega
  rw [← hc_eq]
  exact hpad (c₂ - c₁)

private def block3OfBits3 (θ : Fin 3 → Bool) : Block3 :=
  (θ ⟨0, by decide⟩, θ ⟨1, by decide⟩, θ ⟨2, by decide⟩)

private def pairBlock3OfBits6 (θ : Fin 6 → Bool) : Block3 × Block3 :=
  ((θ ⟨0, by decide⟩, θ ⟨1, by decide⟩, θ ⟨2, by decide⟩),
   (θ ⟨3, by decide⟩, θ ⟨4, by decide⟩, θ ⟨5, by decide⟩))

private theorem pieceR_row_factors_3 :
    FactorsThroughBitsBounded
      (fun (xy uv : Block3 × Block3) => pieceR xy.1 xy.2 uv.1 uv.2) 3 1 := by
  refine ⟨fun xy θ => psi3 (block3OfBits3 θ) xy.1 xy.2,
          fun uv θ => psi3 (block3OfBits3 θ) uv.2 uv.1,
          fun xy θ => by
            dsimp only; unfold psi3
            by_cases h : (xor3 xy.1 xy.2 == block3OfBits3 θ) = true
            · rw [if_pos h, sigma3_natAbs]; exact Nat.le_refl 1
            · rw [if_neg h]; decide,
          fun uv θ => by
            dsimp only; unfold psi3
            by_cases h : (xor3 uv.2 uv.1 == block3OfBits3 θ) = true
            · rw [if_pos h, sigma3_natAbs]; exact Nat.le_refl 1
            · rw [if_neg h]; decide,
          fun xy uv => ?_⟩
  -- Both `fin8ToBlock3` and `block3OfBits3 ∘ bitsOfFin 3` enumerate all 8 `Block3` triples!
  let k₀ := xor3 xy.1 xy.2
  let θ₀ : Fin 8 := finOfBits 3 (fun j : Fin 3 =>
    match j.val with | 0 => k₀.1 | 1 => k₀.2.1 | _ => k₀.2.2)
  have hb0 : block3OfBits3 (bitsOfFin 3 θ₀) = k₀ := by
    unfold θ₀
    rw [bitsOfFin_finOfBits]
    rfl
  have hterm : ∀ θ : Fin 8,
      psi3 (block3OfBits3 (bitsOfFin 3 θ)) xy.1 xy.2 *
      psi3 (block3OfBits3 (bitsOfFin 3 θ)) uv.2 uv.1 =
      if θ = θ₀ then pieceR xy.1 xy.2 uv.1 uv.2 else 0 := by
    intro θ
    by_cases hθ : θ = θ₀
    · subst hθ
      rw [if_pos rfl, hb0]
      unfold psi3 pieceR k₀
      rw [if_pos (beq_self_eq_true _)]
      have hiff : (xor3 uv.2 uv.1 == xor3 xy.1 xy.2) =
          (xor3 (xor3 xy.1 xy.2) (xor3 uv.1 uv.2) == zero3) := by
        by_cases h1 : xor3 uv.2 uv.1 = xor3 xy.1 xy.2
        · have h2 : xor3 (xor3 xy.1 xy.2) (xor3 uv.1 uv.2) = zero3 := by
            rw [xor3_comm uv.1 uv.2, h1, xor3_self]
          rw [beq_iff_eq.mpr h1, beq_iff_eq.mpr h2]
        · have h2 : xor3 (xor3 xy.1 xy.2) (xor3 uv.1 uv.2) ≠ zero3 := by
            intro hz
            have heq := (xor3_eq_zero_iff _ _).mp hz
            rw [xor3_comm uv.1 uv.2] at heq
            exact h1 heq.symm
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      rw [hiff]
      cases (xor3 (xor3 xy.1 xy.2) (xor3 uv.1 uv.2) == zero3) <;> simp
    · rw [if_neg hθ]
      unfold psi3
      have hnot : ¬ ((xor3 xy.1 xy.2 == block3OfBits3 (bitsOfFin 3 θ)) = true) := by
        intro heq
        have hk : block3OfBits3 (bitsOfFin 3 θ) = k₀ := (eq_of_beq heq).symm
        apply hθ
        apply bitsOfFin_injective 3
        unfold θ₀
        rw [bitsOfFin_finOfBits, ← hk]
        funext j
        match j with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      rw [if_neg hnot, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta θ₀]

private theorem any_6bit_left_factors (F : Block3 × Block3 → Block3 × Block3 → Int)
    (hB : ∀ pq rs, (F pq rs).natAbs ≤ 1) :
    FactorsThroughBitsBounded F 6 1 := by
  refine ⟨fun pq θ => if pq == pairBlock3OfBits6 θ then 1 else 0,
          fun rs θ => F (pairBlock3OfBits6 θ) rs,
          fun pq θ => by dsimp only; cases (pq == pairBlock3OfBits6 θ) <;> decide,
          fun rs θ => hB _ rs,
          fun pq rs => ?_⟩
  let θ₀ : Fin 64 := finOfBits 6 (fun j : Fin 6 =>
    match j.val with
    | 0 => pq.1.1 | 1 => pq.1.2.1 | 2 => pq.1.2.2
    | 3 => pq.2.1 | 4 => pq.2.2.1 | _ => pq.2.2.2)
  have hb0 : pairBlock3OfBits6 (bitsOfFin 6 θ₀) = pq := by
    unfold θ₀
    rw [bitsOfFin_finOfBits]
    rcases pq with ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    rfl
  have hterm : ∀ θ : Fin 64,
      (if pq == pairBlock3OfBits6 (bitsOfFin 6 θ) then (1 : Int) else 0) *
      F (pairBlock3OfBits6 (bitsOfFin 6 θ)) rs =
      if θ = θ₀ then F pq rs else 0 := by
    intro θ
    by_cases hθ : θ = θ₀
    · subst hθ
      rw [if_pos rfl, hb0, if_pos (beq_self_eq_true _), Int.one_mul]
    · rw [if_neg hθ]
      have hnot : ¬ ((pq == pairBlock3OfBits6 (bitsOfFin 6 θ)) = true) := by
        intro heq
        have hp : pairBlock3OfBits6 (bitsOfFin 6 θ) = pq := (eq_of_beq heq).symm
        apply hθ
        apply bitsOfFin_injective 6
        unfold θ₀
        rw [bitsOfFin_finOfBits, ← hp]
        funext j
        match j with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
      rw [if_neg hnot, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta θ₀]

private theorem pieceC_col_factors_3 :
    FactorsThroughBitsBounded
      (fun (xu yv : Block3 × Block3) => pieceC xu.1 yv.1 xu.2 yv.2) 3 1 := by
  have heq : (fun (xu yv : Block3 × Block3) => pieceC xu.1 yv.1 xu.2 yv.2) =
      (fun (xu yv : Block3 × Block3) => pieceR xu.1 xu.2 yv.1 yv.2) := by
    funext xu yv; exact pieceC_eq_pieceR_swap xu.1 yv.1 xu.2 yv.2
  rw [heq]
  exact pieceR_row_factors_3

private theorem pieceC_row_factors_6 :
    FactorsThroughBitsBounded
      (fun (xy uv : Block3 × Block3) => pieceC xy.1 xy.2 uv.1 uv.2) 6 1 :=
  any_6bit_left_factors _ (fun xy uv => pieceC_natAbs_le_one xy.1 xy.2 uv.1 uv.2)

private theorem pieceR_col_factors_6 :
    FactorsThroughBitsBounded
      (fun (xu yv : Block3 × Block3) => pieceR xu.1 yv.1 xu.2 yv.2) 6 1 :=
  any_6bit_left_factors _ (fun xu yv => pieceR_natAbs_le_one xu.1 yv.1 xu.2 yv.2)

private theorem factorsBounded_pullback {α α' β β' : Type} {F : α' → β' → Int} {c B : Nat}
    (πL : α → α') (πR : β → β') (h : FactorsThroughBitsBounded F c B) :
    FactorsThroughBitsBounded (fun a b => F (πL a) (πR b)) c B := by
  obtain ⟨f, f', hb, hb', heq⟩ := h
  exact ⟨fun a θ => f (πL a) θ, fun b θ => f' (πR b) θ,
    fun a θ => hb (πL a) θ, fun b θ => hb' (πR b) θ, fun a b => heq (πL a) (πR b)⟩

theorem pieceABlocks_row_factors (t : Nat) :
    ∀ (i : Nat), i ≤ t →
      FactorsThroughBitsBounded
        (fun (xy uv : (Fin t → Block3) × (Fin t → Block3)) =>
          pieceABlocks t i xy.1 xy.2 uv.1 uv.2)
        (4 * t + 3 * i) 1 := by
  induction t with
  | zero =>
    intro i hi
    cases i with
    | zero =>
      refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide, ?_⟩
      intro _ _; rfl
    | succ i => exact False.elim (Nat.not_succ_le_zero i hi)
  | succ t ih =>
    intro i hi
    cases i with
    | zero =>
      have hR := factorsBounded_pullback
        (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xy.1 (Fin.last t), xy.2 (Fin.last t)))
        (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (uv.1 (Fin.last t), uv.2 (Fin.last t)))
        pieceR_row_factors_3
      have hA := factorsBounded_pullback
        (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xy.1 s.castSucc, fun s => xy.2 s.castSucc))
        (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => uv.1 s.castSucc, fun s => uv.2 s.castSucc))
        (ih 0 (Nat.zero_le t))
      exact factorsBounded_mono (by omega) (by decide) (factorsBounded_mul hR hA)
    | succ i =>
      by_cases hit : i + 1 ≤ t
      · have hR := factorsBounded_pullback
          (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xy.1 (Fin.last t), xy.2 (Fin.last t)))
          (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (uv.1 (Fin.last t), uv.2 (Fin.last t)))
          pieceR_row_factors_3
        have hC := factorsBounded_pullback
          (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xy.1 (Fin.last t), xy.2 (Fin.last t)))
          (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (uv.1 (Fin.last t), uv.2 (Fin.last t)))
          pieceC_row_factors_6
        have hAi1 := factorsBounded_pullback
          (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xy.1 s.castSucc, fun s => xy.2 s.castSucc))
          (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => uv.1 s.castSucc, fun s => uv.2 s.castSucc))
          (ih (i + 1) hit)
        have hAi := factorsBounded_pullback
          (fun (xy : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xy.1 s.castSucc, fun s => xy.2 s.castSucc))
          (fun (uv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => uv.1 s.castSucc, fun s => uv.2 s.castSucc))
          (ih i (by omega))
        have hm1 := factorsBounded_mono (c₂ := 4 * t + 3 * i + 6) (B₂ := 1) (by omega) (by decide)
          (factorsBounded_mul hR hAi1)
        have hm2 := factorsBounded_mono (c₂ := 4 * t + 3 * i + 6) (B₂ := 1) (by omega) (by decide)
          (factorsBounded_mul hC hAi)
        exact factorsBounded_mono (by omega) (by decide) (factorsBounded_add hm1 hm2)
      · have hieq : i = t := by omega
        subst hieq
        have hC := factorsBounded_pullback
          (fun (xy : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (xy.1 (Fin.last i), xy.2 (Fin.last i)))
          (fun (uv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (uv.1 (Fin.last i), uv.2 (Fin.last i)))
          pieceC_row_factors_6
        have hAt := factorsBounded_pullback
          (fun (xy : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (fun s => xy.1 s.castSucc, fun s => xy.2 s.castSucc))
          (fun (uv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (fun s => uv.1 s.castSucc, fun s => uv.2 s.castSucc))
          (ih i (Nat.le_refl i))
        have hmul := factorsBounded_mono (c₂ := 4 * (i + 1) + 3 * (i + 1)) (B₂ := 1)
          (by omega) (by decide) (factorsBounded_mul hC hAt)
        have heqF : (fun (xy uv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) =>
            pieceC (xy.1 (Fin.last i)) (xy.2 (Fin.last i)) (uv.1 (Fin.last i)) (uv.2 (Fin.last i)) *
            pieceABlocks i i (fun s => xy.1 s.castSucc) (fun s => xy.2 s.castSucc)
              (fun s => uv.1 s.castSucc) (fun s => uv.2 s.castSucc)) =
            (fun (xy uv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) =>
              pieceABlocks (i + 1) (i + 1) xy.1 xy.2 uv.1 uv.2) := by
          funext xy uv
          change pieceC (xy.1 (Fin.last i)) (xy.2 (Fin.last i)) (uv.1 (Fin.last i)) (uv.2 (Fin.last i)) *
              polyExpandRC i _ _ i =
            pieceR (xy.1 (Fin.last i)) (xy.2 (Fin.last i)) (uv.1 (Fin.last i)) (uv.2 (Fin.last i)) *
              polyExpandRC i _ _ (i + 1) +
            pieceC (xy.1 (Fin.last i)) (xy.2 (Fin.last i)) (uv.1 (Fin.last i)) (uv.2 (Fin.last i)) *
              polyExpandRC i _ _ i
          rw [polyExpandRC_gt_zero i _ _ (i + 1) (Nat.lt_succ_self i), Int.mul_zero, Int.zero_add]
        rw [heqF] at hmul
        exact hmul

theorem pieceABlocks_col_factors (t : Nat) :
    ∀ (i : Nat), i ≤ t →
      FactorsThroughBitsBounded
        (fun (xu yv : (Fin t → Block3) × (Fin t → Block3)) =>
          pieceABlocks t i xu.1 yv.1 xu.2 yv.2)
        (7 * t - 3 * i) 1 := by
  induction t with
  | zero =>
    intro i hi
    cases i with
    | zero =>
      refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => by dsimp only; decide, fun _ _ => by dsimp only; decide, ?_⟩
      intro _ _; rfl
    | succ i => exact False.elim (Nat.not_succ_le_zero i hi)
  | succ t ih =>
    intro i hi
    cases i with
    | zero =>
      have hR := factorsBounded_pullback
        (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xu.1 (Fin.last t), xu.2 (Fin.last t)))
        (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (yv.1 (Fin.last t), yv.2 (Fin.last t)))
        pieceR_col_factors_6
      have hA := factorsBounded_pullback
        (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xu.1 s.castSucc, fun s => xu.2 s.castSucc))
        (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => yv.1 s.castSucc, fun s => yv.2 s.castSucc))
        (ih 0 (Nat.zero_le t))
      exact factorsBounded_mono (by omega) (by decide) (factorsBounded_mul hR hA)
    | succ i =>
      by_cases hit : i + 1 ≤ t
      · have hR := factorsBounded_pullback
          (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xu.1 (Fin.last t), xu.2 (Fin.last t)))
          (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (yv.1 (Fin.last t), yv.2 (Fin.last t)))
          pieceR_col_factors_6
        have hC := factorsBounded_pullback
          (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (xu.1 (Fin.last t), xu.2 (Fin.last t)))
          (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (yv.1 (Fin.last t), yv.2 (Fin.last t)))
          pieceC_col_factors_3
        have hAi1 := factorsBounded_pullback
          (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xu.1 s.castSucc, fun s => xu.2 s.castSucc))
          (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => yv.1 s.castSucc, fun s => yv.2 s.castSucc))
          (ih (i + 1) hit)
        have hAi := factorsBounded_pullback
          (fun (xu : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => xu.1 s.castSucc, fun s => xu.2 s.castSucc))
          (fun (yv : (Fin (t + 1) → Block3) × (Fin (t + 1) → Block3)) => (fun s => yv.1 s.castSucc, fun s => yv.2 s.castSucc))
          (ih i (by omega))
        have hm1 := factorsBounded_mono (c₂ := 7 * t - 3 * i + 3) (B₂ := 1) (by omega) (by decide)
          (factorsBounded_mul hR hAi1)
        have hm2 := factorsBounded_mono (c₂ := 7 * t - 3 * i + 3) (B₂ := 1) (by omega) (by decide)
          (factorsBounded_mul hC hAi)
        exact factorsBounded_mono (by omega) (by decide) (factorsBounded_add hm1 hm2)
      · have hieq : i = t := by omega
        subst hieq
        have hC := factorsBounded_pullback
          (fun (xu : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (xu.1 (Fin.last i), xu.2 (Fin.last i)))
          (fun (yv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (yv.1 (Fin.last i), yv.2 (Fin.last i)))
          pieceC_col_factors_3
        have hAt := factorsBounded_pullback
          (fun (xu : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (fun s => xu.1 s.castSucc, fun s => xu.2 s.castSucc))
          (fun (yv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) => (fun s => yv.1 s.castSucc, fun s => yv.2 s.castSucc))
          (ih i (Nat.le_refl i))
        have hmul := factorsBounded_mono (c₂ := 7 * (i + 1) - 3 * (i + 1)) (B₂ := 1)
          (by omega) (by decide) (factorsBounded_mul hC hAt)
        have heqF : (fun (xu yv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) =>
            pieceC (xu.1 (Fin.last i)) (yv.1 (Fin.last i)) (xu.2 (Fin.last i)) (yv.2 (Fin.last i)) *
            pieceABlocks i i (fun s => xu.1 s.castSucc) (fun s => yv.1 s.castSucc)
              (fun s => xu.2 s.castSucc) (fun s => yv.2 s.castSucc)) =
            (fun (xu yv : (Fin (i + 1) → Block3) × (Fin (i + 1) → Block3)) =>
              pieceABlocks (i + 1) (i + 1) xu.1 yv.1 xu.2 yv.2) := by
          funext xu yv
          change pieceC (xu.1 (Fin.last i)) (yv.1 (Fin.last i)) (xu.2 (Fin.last i)) (yv.2 (Fin.last i)) *
              polyExpandRC i _ _ i =
            pieceR (xu.1 (Fin.last i)) (yv.1 (Fin.last i)) (xu.2 (Fin.last i)) (yv.2 (Fin.last i)) *
              polyExpandRC i _ _ (i + 1) +
            pieceC (xu.1 (Fin.last i)) (yv.1 (Fin.last i)) (xu.2 (Fin.last i)) (yv.2 (Fin.last i)) *
              polyExpandRC i _ _ i
          rw [polyExpandRC_gt_zero i _ _ (i + 1) (Nat.lt_succ_self i), Int.mul_zero, Int.zero_add]
        rw [heqF] at hmul
        exact hmul

private theorem trivial_two_lam_factors {β : Type} (lam B : Nat) (hB1 : 1 ≤ B)
    (F : ((Fin lam → Bool) × (Fin lam → Bool)) → β → Int)
    (hB : ∀ pq w, (F pq w).natAbs ≤ B) :
    FactorsThroughBitsBounded F (2 * lam) B := by
  let pack (pq : (Fin lam → Bool) × (Fin lam → Bool)) (j : Fin (2 * lam)) : Bool :=
    if h : j.val < lam then pq.1 ⟨j.val, h⟩
    else pq.2 ⟨j.val - lam, by have := j.isLt; omega⟩
  let unpack (θ : Fin (2 * lam) → Bool) : (Fin lam → Bool) × (Fin lam → Bool) :=
    (fun k => θ ⟨k.val, by have := k.isLt; omega⟩,
     fun k => θ ⟨lam + k.val, by have := k.isLt; omega⟩)
  have hunpack_pack : ∀ pq, unpack (pack pq) = pq := by
    rintro ⟨p, q⟩
    apply Prod.ext
    · funext k; unfold unpack pack; dsimp only; rw [dif_pos k.isLt]
    · funext k; unfold unpack pack; dsimp only
      have hnot : ¬ (lam + k.val < lam) := by omega
      rw [dif_neg hnot]
      exact congrArg q (Fin.ext (by dsimp only; omega))
  have hpack_unpack : ∀ θ, pack (unpack θ) = θ := by
    intro θ; funext j; unfold pack unpack; dsimp only
    by_cases h : j.val < lam
    · rw [dif_pos h]
    · rw [dif_neg h]; exact congrArg θ (Fin.ext (by dsimp only; omega))
  refine ⟨fun pq θ => if eqAssign (2 * lam) (pack pq) θ then 1 else 0,
          fun w θ => F (unpack θ) w,
          fun pq θ => by
            cases heq : eqAssign (2 * lam) (pack pq) θ with
            | false => simp only [heq, Bool.false_eq_true, ite_false]; exact Nat.zero_le B
            | true => simp only [heq, ite_true]; exact hB1,
          fun w θ => hB _ w,
          fun pq w => ?_⟩
  let θ₀ := finOfBits (2 * lam) (pack pq)
  have hterm : ∀ θ : Fin (2 ^ (2 * lam)),
      (if eqAssign (2 * lam) (pack pq) (bitsOfFin (2 * lam) θ) then (1 : Int) else 0) *
      F (unpack (bitsOfFin (2 * lam) θ)) w =
      if θ = θ₀ then F pq w else 0 := by
    intro θ
    by_cases hθ : θ = θ₀
    · subst hθ
      rw [if_pos rfl]
      unfold θ₀
      rw [bitsOfFin_finOfBits, if_pos ((eqAssign_eq_true_iff _ _ _).mpr rfl), Int.one_mul, hunpack_pack]
    · rw [if_neg hθ]
      have hnot : ¬ (eqAssign (2 * lam) (pack pq) (bitsOfFin (2 * lam) θ) = true) := by
        intro heq
        have hp := (eqAssign_eq_true_iff _ _ _).mp heq
        apply hθ
        unfold θ₀
        rw [hp, finOfBits_bitsOfFin]
      rw [if_neg hnot, Int.zero_mul]
  rw [finSum_congr hterm, finSum_delta θ₀]

/-- Lemma 2(b) row-wise `cRowBits lam i` factorization of `pieceALambda`. -/
theorem pieceALambda_row_factors_cRow (lam i : Nat) (hi : i ≤ numBlocks3 lam) :
    FactorsThroughBitsBounded
      (fun (xy uv : (Fin lam → Bool) × (Fin lam → Bool)) =>
        pieceALambda lam i xy.1 xy.2 uv.1 uv.2)
      (cRowBits lam i) (2 ^ numBlocks3 lam) := by
  unfold cRowBits
  by_cases hle : 2 * lam ≤ 4 * numBlocks3 lam + 3 * i
  · have hmin : min (2 * lam) (4 * numBlocks3 lam + 3 * i) = 2 * lam := Nat.min_eq_left hle
    rw [hmin]
    exact trivial_two_lam_factors lam (2 ^ numBlocks3 lam) Nat.one_le_two_pow _
      (fun xy uv => pieceABlocks_natAbs_le_two_pow (numBlocks3 lam) i _ _ _ _)
  · have hmin : min (2 * lam) (4 * numBlocks3 lam + 3 * i) = 4 * numBlocks3 lam + 3 * i :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    have hpb := factorsBounded_pullback
      (fun (xy : (Fin lam → Bool) × (Fin lam → Bool)) => (padCutBlocks3 lam xy.1, padCutBlocks3 lam xy.2))
      (fun (uv : (Fin lam → Bool) × (Fin lam → Bool)) => (padCutBlocks3 lam uv.1, padCutBlocks3 lam uv.2))
      (pieceABlocks_row_factors (numBlocks3 lam) i hi)
    exact factorsBounded_mono (Nat.le_refl _) Nat.one_le_two_pow hpb

/-- Lemma 2(b) column-wise `cColBits lam i` factorization of `pieceALambda`. -/
theorem pieceALambda_col_factors_cCol (lam i : Nat) (hi : i ≤ numBlocks3 lam) :
    FactorsThroughBitsBounded
      (fun (xu yv : (Fin lam → Bool) × (Fin lam → Bool)) =>
        pieceALambda lam i xu.1 yv.1 xu.2 yv.2)
      (cColBits lam i) (2 ^ numBlocks3 lam) := by
  unfold cColBits
  by_cases hle : 2 * lam ≤ 7 * numBlocks3 lam - 3 * i
  · have hmin : min (2 * lam) (7 * numBlocks3 lam - 3 * i) = 2 * lam := Nat.min_eq_left hle
    rw [hmin]
    exact trivial_two_lam_factors lam (2 ^ numBlocks3 lam) Nat.one_le_two_pow _
      (fun xu yv => pieceABlocks_natAbs_le_two_pow (numBlocks3 lam) i _ _ _ _)
  · have hmin : min (2 * lam) (7 * numBlocks3 lam - 3 * i) = 7 * numBlocks3 lam - 3 * i :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    have hpb := factorsBounded_pullback
      (fun (xu : (Fin lam → Bool) × (Fin lam → Bool)) => (padCutBlocks3 lam xu.1, padCutBlocks3 lam xu.2))
      (fun (yv : (Fin lam → Bool) × (Fin lam → Bool)) => (padCutBlocks3 lam yv.1, padCutBlocks3 lam yv.2))
      (pieceABlocks_col_factors (numBlocks3 lam) i hi)
    exact factorsBounded_mono (Nat.le_refl _) Nat.one_le_two_pow hpb

/-- Lemma 2(c) subadditive exponent bound (`ρ = 11 / 12` vs `1`):
    `cRowBits + cColBits ≤ 11 * numBlocks3 lam` and `≤ (11 * lam) / 3 + 8`. -/
theorem cRow_cCol_bounds (lam i : Nat) (hi : i ≤ numBlocks3 lam) :
    cRowBits lam i ≤ 2 * lam ∧
    cColBits lam i ≤ 2 * lam ∧
    cRowBits lam i + cColBits lam i ≤ 11 * numBlocks3 lam ∧
    cRowBits lam i + cColBits lam i ≤ (11 * lam) / 3 + 8 := by
  unfold cRowBits cColBits numBlocks3 at *
  refine ⟨by omega, by omega, by omega, by omega⟩


/-! ## Part 3. Surrounding Tensor-Network Preservation, Cost Ledger & Subset-DP Families (`FI-08..FI-10`) -/

/-- Factor tensor on wire indices `scope`, evaluated by looking up local wire values. -/
structure TensorFactor where
  scope : List Nat
  table : List Nat → Int

/-- Finite tensor network over `wireDims.length` wires (`w` ranges over `0 ..< wireDims[w]`). -/
structure TensorNet where
  wireDims : List Nat
  factors  : List TensorFactor

def readWire (assign : List Nat) (w : Nat) : Nat :=
  assign[w]?.getD 0

def evalFactor (f : TensorFactor) (assign : List Nat) : Int :=
  f.table (f.scope.map (readWire assign))

def evalFactorProd : List TensorFactor → List Nat → Int
  | [], _ => 1
  | f :: fs, assign => evalFactor f assign * evalFactorProd fs assign

def allDomainVecs : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds =>
    let tail := allDomainVecs ds
    (List.range d).flatMap (fun v => tail.map (v :: ·))

def evalTensorNet (net : TensorNet) : Int :=
  ((allDomainVecs net.wireDims).map (evalFactorProd net.factors)).sum

theorem evalFactor_congr {f : TensorFactor} {a₁ a₂ : List Nat}
    (h : ∀ w ∈ f.scope, readWire a₁ w = readWire a₂ w) :
    evalFactor f a₁ = evalFactor f a₂ := by
  unfold evalFactor
  exact congrArg f.table (List.map_congr_left h)

theorem evalFactorProd_congr {fs : List TensorFactor} {a₁ a₂ : List Nat}
    (h : ∀ f ∈ fs, ∀ w ∈ f.scope, readWire a₁ w = readWire a₂ w) :
    evalFactorProd fs a₁ = evalFactorProd fs a₂ := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    unfold evalFactorProd
    rw [evalFactor_congr (fun w hw => h f (List.mem_cons_self ..) w hw),
        ih (fun g hg w hw => h g (List.mem_cons_of_mem _ hg) w hw)]

/-- Binary contraction / elimination expression over a `TensorNet`. -/
inductive PlanExpr : Type where
  | unit    : PlanExpr
  | leaf    : Nat → PlanExpr
  | mul     : PlanExpr → PlanExpr → PlanExpr
  | sumWire : PlanExpr → Nat → PlanExpr
deriving DecidableEq, Repr

def setWire : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, w + 1, v => x :: setWire xs w v

theorem setWire_length : ∀ (a : List Nat) (w v : Nat), (setWire a w v).length = a.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, w + 1, v => by simp [setWire, setWire_length xs w v]

theorem readWire_setWire_eq : ∀ (a : List Nat) (w v : Nat), w < a.length →
    readWire (setWire a w v) w = v
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, w + 1, v, h => readWire_setWire_eq xs w v (Nat.lt_of_succ_lt_succ h)

theorem readWire_setWire_ne : ∀ (a : List Nat) (w w' v : Nat), w ≠ w' →
    readWire (setWire a w v) w' = readWire a w'
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, w + 1, w' + 1, v, hne =>
    readWire_setWire_ne xs w w' v (fun h => hne (congrArg Nat.succ h))

theorem setWire_comm : ∀ (a : List Nat) (w₁ v₁ w₂ v₂ : Nat), w₁ ≠ w₂ →
    setWire (setWire a w₁ v₁) w₂ v₂ = setWire (setWire a w₂ v₂) w₁ v₁
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, _, 0, _, hne => False.elim (hne rfl)
  | _ :: _, 0, _, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, _, 0, _, _ => rfl
  | x :: xs, w₁ + 1, v₁, w₂ + 1, v₂, hne =>
    congrArg (x :: ·) (setWire_comm xs w₁ v₁ w₂ v₂ (fun h => hne (congrArg Nat.succ h)))

def evalPlanAt (wireDims : List Nat) (factors : List TensorFactor) : PlanExpr → List Nat → Int
  | .unit, _ => 1
  | .leaf idx, assign =>
    match factors[idx]? with
    | some f => evalFactor f assign
    | none => 1
  | .mul e₁ e₂, assign =>
    evalPlanAt wireDims factors e₁ assign * evalPlanAt wireDims factors e₂ assign
  | .sumWire e w, assign =>
    let d := wireDims[w]?.getD 0
    ((List.range d).map (fun v => evalPlanAt wireDims factors e (setWire assign w v))).sum

def evalPlan (net : TensorNet) (plan : PlanExpr) : Int :=
  evalPlanAt net.wireDims net.factors plan (List.replicate net.wireDims.length 0)

def disjointNatList (xs ys : List Nat) : Bool :=
  xs.all (fun x => !ys.contains x)

def factorFreeOfWires (factors : List TensorFactor) (idx : Nat) (wires : List Nat) : Bool :=
  match factors[idx]? with
  | some f => f.scope.all (fun w => !wires.contains w)
  | none => true

def planTrack (net : TensorNet) : PlanExpr → Option (List Nat × List Nat)
  | .unit => some ([], [])
  | .leaf idx =>
    if idx < net.factors.length then some ([idx], []) else none
  | .mul e₁ e₂ =>
    match planTrack net e₁, planTrack net e₂ with
    | some (c₁, s₁), some (c₂, s₂) =>
      if disjointNatList c₁ c₂ && disjointNatList s₁ s₂ &&
         c₁.all (fun idx => factorFreeOfWires net.factors idx s₂) &&
         c₂.all (fun idx => factorFreeOfWires net.factors idx s₁) then
        some (c₁ ++ c₂, s₁ ++ s₂)
      else none
    | _, _ => none
  | .sumWire e w =>
    match planTrack net e with
    | some (c, s) =>
      if w < net.wireDims.length && !s.contains w then
        some (c, w :: s)
      else none
    | none => none

def checkCompleteContractionPlan (net : TensorNet) (plan : PlanExpr) : Bool :=
  match planTrack net plan with
  | some (c, s) =>
    (List.range net.factors.length).all (fun i => c.contains i) &&
    (List.range net.wireDims.length).all (fun w => s.contains w)
  | none => false

/-- Iterated marginalization along `summedWires`. -/
def fibreSum (wireDims : List Nat) : List Nat → List Nat → (List Nat → Int) → Int
  | [], assign, g => g assign
  | w :: ws, assign, g =>
    let d := wireDims[w]?.getD 0
    ((List.range d).map (fun v => fibreSum wireDims ws (setWire assign w v) g)).sum

def evalIndexedFactors (factors : List TensorFactor) : List Nat → List Nat → Int
  | [], _ => 1
  | idx :: rest, assign =>
    (match factors[idx]? with | some f => evalFactor f assign | none => 1) *
    evalIndexedFactors factors rest assign

private theorem list_sum_int_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xr ih => simp only [List.cons_append, List.sum_cons, ih]; omega

private theorem list_sum_map_mul_left {α : Type} (c : Int) (xs : List α) (f : α → Int) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xr ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem list_sum_map_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xr ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

private theorem list_sum_add_pointwise {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xr ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (F : α → β → Int) :
    (xs.map (fun x => (ys.map (fun y => F x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => F x y)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons _ yr ihy => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact ihy
  | cons x xr ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (list_sum_add_pointwise ys (fun y => F x y) (fun y => (xr.map (fun x' => F x' y)).sum)).symm

private theorem evalIndexedFactors_append (factors : List TensorFactor) (c₁ c₂ assign : List Nat) :
    evalIndexedFactors factors (c₁ ++ c₂) assign =
      evalIndexedFactors factors c₁ assign * evalIndexedFactors factors c₂ assign := by
  induction c₁ with
  | nil => simp [evalIndexedFactors]
  | cons idx rest ih =>
    simp only [List.cons_append, evalIndexedFactors, ih, Int.mul_assoc]

private theorem fibreSum_congr (wireDims ws : List Nat) {g₁ g₂ : List Nat → Int}
    (h : ∀ a, g₁ a = g₂ a) (assign : List Nat) :
    fibreSum wireDims ws assign g₁ = fibreSum wireDims ws assign g₂ := by
  induction ws generalizing assign with
  | nil => exact h assign
  | cons w rest ih =>
    unfold fibreSum
    exact congrArg List.sum (List.map_congr_left fun v _ => ih (setWire assign w v))

private theorem fibreSum_const_mul_left (wireDims : List Nat) :
    ∀ (ws : List Nat) (assign : List Nat) (g₁ g₂ : List Nat → Int),
      (∀ a w v, w ∈ ws → g₁ (setWire a w v) = g₁ a) →
      fibreSum wireDims ws assign (fun a => g₁ a * g₂ a) =
        g₁ assign * fibreSum wireDims ws assign g₂
  | [], assign, g₁, g₂, _ => rfl
  | w :: ws, assign, g₁, g₂, hinv => by
    unfold fibreSum
    dsimp only
    have hstep : ∀ v ∈ List.range (wireDims[w]?.getD 0),
        fibreSum wireDims ws (setWire assign w v) (fun a => g₁ a * g₂ a) =
          g₁ assign * fibreSum wireDims ws (setWire assign w v) g₂ := by
      intro v _
      rw [fibreSum_const_mul_left wireDims ws (setWire assign w v) g₁ g₂
            (fun a w' v' hw' => hinv a w' v' (List.mem_cons_of_mem _ hw')),
          hinv assign w v (List.mem_cons_self ..)]
    rw [List.map_congr_left hstep, list_sum_map_mul_left]

private theorem fibreSum_setWire_irrel (wireDims : List Nat) :
    ∀ (ws : List Nat) (assign : List Nat) (w₀ v₀ : Nat) (g : List Nat → Int),
      w₀ ∉ ws →
      (∀ a, g (setWire a w₀ v₀) = g a) →
      fibreSum wireDims ws (setWire assign w₀ v₀) g = fibreSum wireDims ws assign g
  | [], assign, w₀, v₀, g, _, hg => hg assign
  | w :: ws, assign, w₀, v₀, g, hnot, hg => by
    have hne : w₀ ≠ w := fun h => hnot (List.mem_cons.mpr (Or.inl h))
    have hnot_rest : w₀ ∉ ws := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    unfold fibreSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    rw [setWire_comm assign w₀ v₀ w v hne]
    exact fibreSum_setWire_irrel wireDims ws (setWire assign w v) w₀ v₀ g hnot_rest hg

private theorem fibreSum_mul_disjoint (wireDims : List Nat) :
    ∀ (s₁ s₂ : List Nat) (assign : List Nat) (g₁ g₂ : List Nat → Int),
      (∀ w₁ ∈ s₁, ∀ w₂ ∈ s₂, w₁ ≠ w₂) →
      (∀ a w v, w ∈ s₂ → g₁ (setWire a w v) = g₁ a) →
      (∀ a w v, w ∈ s₁ → g₂ (setWire a w v) = g₂ a) →
      fibreSum wireDims (s₁ ++ s₂) assign (fun a => g₁ a * g₂ a) =
        fibreSum wireDims s₁ assign g₁ * fibreSum wireDims s₂ assign g₂
  | [], s₂, assign, g₁, g₂, _, hinv₁, _ =>
    fibreSum_const_mul_left wireDims s₂ assign g₁ g₂ hinv₁
  | w :: ws, s₂, assign, g₁, g₂, hdisj, hinv₁, hinv₂ => by
    simp only [List.cons_append, fibreSum]
    have hwnot : w ∉ s₂ := fun hm => hdisj w (List.mem_cons_self ..) w hm rfl
    have hstep : ∀ v ∈ List.range (wireDims[w]?.getD 0),
        fibreSum wireDims (ws ++ s₂) (setWire assign w v) (fun a => g₁ a * g₂ a) =
        fibreSum wireDims ws (setWire assign w v) g₁ * fibreSum wireDims s₂ assign g₂ := by
      intro v _
      rw [fibreSum_mul_disjoint wireDims ws s₂ (setWire assign w v) g₁ g₂
            (fun u₁ hu₁ u₂ hu₂ => hdisj u₁ (List.mem_cons_of_mem _ hu₁) u₂ hu₂)
            hinv₁
            (fun a u v' hu => hinv₂ a u v' (List.mem_cons_of_mem _ hu))]
      rw [fibreSum_setWire_irrel wireDims s₂ assign w v g₂ hwnot
            (fun a => hinv₂ a w v (List.mem_cons_self ..))]
    rw [List.map_congr_left hstep, list_sum_map_mul_right]

private theorem evalIndexedFactors_free_setWire (factors : List TensorFactor) :
    ∀ (c s : List Nat),
      c.all (fun idx => factorFreeOfWires factors idx s) = true →
      ∀ (a : List Nat) (w v : Nat), w ∈ s →
        evalIndexedFactors factors c (setWire a w v) = evalIndexedFactors factors c a
  | [], _, _, _, _, _, _ => rfl
  | idx :: cr, s, hall, a, w, v, hw => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold evalIndexedFactors
    rw [evalIndexedFactors_free_setWire factors cr s hall.2 a w v hw]
    congr 1
    unfold factorFreeOfWires at hall
    cases hf : factors[idx]? with
    | none => rfl
    | some f =>
      rw [hf] at hall
      apply evalFactor_congr
      intro w' hw'
      have hnb : (!s.contains w') = true := List.all_eq_true.mp hall.1 w' hw'
      have hne : w ≠ w' := by
        intro heq; subst heq
        have hc : s.contains w = true := List.contains_iff_mem.mpr hw
        rw [hc] at hnb; cases hnb
      exact readWire_setWire_ne a w w' v hne

private theorem disjointNatList_sound {xs ys : List Nat}
    (h : disjointNatList xs ys = true) :
    ∀ x ∈ xs, ∀ y ∈ ys, x ≠ y := by
  intro x hx y hy heq
  subst heq
  unfold disjointNatList at h
  have hnb : (!ys.contains x) = true := List.all_eq_true.mp h x hx
  have hc : ys.contains x = true := List.contains_iff_mem.mpr hy
  rw [hc] at hnb; cases hnb

private theorem planTrack_eval (net : TensorNet) :
    ∀ (e : PlanExpr) {c s : List Nat},
      planTrack net e = some (c, s) →
      c.Nodup ∧ (∀ i ∈ c, i < net.factors.length) ∧
      s.Nodup ∧ (∀ w ∈ s, w < net.wireDims.length) ∧
      (∀ assign : List Nat,
        evalPlanAt net.wireDims net.factors e assign =
          fibreSum net.wireDims s assign (evalIndexedFactors net.factors c))
  | .unit, c, s, h => by
    simp only [planTrack, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨List.nodup_nil, (fun _ (hm : _ ∈ ([] : List Nat)) => nomatch hm), List.nodup_nil, (fun _ (hm : _ ∈ ([] : List Nat)) => nomatch hm), fun _ => rfl⟩
  | .leaf idx, c, s, h => by
    unfold planTrack at h
    by_cases hlt : idx < net.factors.length
    · rw [if_pos hlt] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp, fun i hi => by simp at hi; omega, List.nodup_nil, (fun _ (hm : _ ∈ ([] : List Nat)) => nomatch hm), fun assign => ?_⟩
      simp [evalPlanAt, fibreSum, evalIndexedFactors]
    · rw [if_neg hlt] at h; cases h
  | .mul e₁ e₂, c, s, h => by
    unfold planTrack at h
    cases ht1 : planTrack net e₁ with
    | none => rw [ht1] at h; cases h
    | some cs1 =>
      cases ht2 : planTrack net e₂ with
      | none => rw [ht1, ht2] at h; cases h
      | some cs2 =>
        rcases cs1 with ⟨c₁, s₁⟩
        rcases cs2 with ⟨c₂, s₂⟩
        rw [ht1, ht2] at h
        dsimp only at h
        by_cases hguards :
            (disjointNatList c₁ c₂ && disjointNatList s₁ s₂ &&
             c₁.all (fun idx => factorFreeOfWires net.factors idx s₂) &&
             c₂.all (fun idx => factorFreeOfWires net.factors idx s₁)) = true
        · rw [if_pos hguards] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true] at hguards
          rcases hguards with ⟨⟨⟨hdc, hds⟩, hf1⟩, hf2⟩
          obtain ⟨hnd_c1, hlt_c1, hnd_s1, hlt_s1, hev1⟩ := planTrack_eval net e₁ ht1
          obtain ⟨hnd_c2, hlt_c2, hnd_s2, hlt_s2, hev2⟩ := planTrack_eval net e₂ ht2
          have hdisj_c := disjointNatList_sound hdc
          have hdisj_s := disjointNatList_sound hds
          refine ⟨List.nodup_append.mpr ⟨hnd_c1, hnd_c2, hdisj_c⟩,
                  fun i hi => ?_,
                  List.nodup_append.mpr ⟨hnd_s1, hnd_s2, hdisj_s⟩,
                  fun w hw => ?_,
                  fun assign => ?_⟩
          · rcases List.mem_append.mp hi with h1 | h2
            · exact hlt_c1 i h1
            · exact hlt_c2 i h2
          · rcases List.mem_append.mp hw with h1 | h2
            · exact hlt_s1 w h1
            · exact hlt_s2 w h2
          · simp only [evalPlanAt, hev1 assign, hev2 assign]
            rw [← fibreSum_mul_disjoint net.wireDims s₁ s₂ assign _ _
                  hdisj_s
                  (evalIndexedFactors_free_setWire net.factors c₁ s₂ hf1)
                  (evalIndexedFactors_free_setWire net.factors c₂ s₁ hf2)]
            exact fibreSum_congr net.wireDims (s₁ ++ s₂)
              (fun a => (evalIndexedFactors_append net.factors c₁ c₂ a).symm) assign
        · rw [if_neg hguards] at h; cases h
  | .sumWire e w, c, s, h => by
    unfold planTrack at h
    cases hte : planTrack net e with
    | none => rw [hte] at h; cases h
    | some cs =>
      rcases cs with ⟨c', s'⟩
      rw [hte] at h
      dsimp only at h
      by_cases hwg : (w < net.wireDims.length && !s'.contains w) = true
      · rw [if_pos hwg] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwg
        rcases hwg with ⟨hwlt, hwnot⟩
        obtain ⟨hnd_c, hlt_c, hnd_s, hlt_s, hev⟩ := planTrack_eval net e hte
        have hwnm : w ∉ s' := by
          intro hm
          have hc : s'.contains w = true := List.contains_iff_mem.mpr hm
          rw [hc] at hwnot; cases hwnot
        refine ⟨hnd_c, hlt_c, List.nodup_cons.mpr ⟨hwnm, hnd_s⟩, fun u hu => ?_, fun assign => ?_⟩
        · rcases List.mem_cons.mp hu with rfl | hur
          · exact hwlt
          · exact hlt_s u hur
        · unfold evalPlanAt fibreSum
          exact congrArg List.sum (List.map_congr_left fun v _ => hev (setWire assign w v))
      · rw [if_neg hwg] at h; cases h

private def eraseFirstNat : Nat → List Nat → List Nat
  | _, [] => []
  | x, y :: ys => if x = y then ys else y :: eraseFirstNat x ys

private theorem eraseFirstNat_mem_iff {x y : Nat} :
    ∀ {ys : List Nat}, ys.Nodup → (y ∈ eraseFirstNat x ys ↔ y ∈ ys ∧ y ≠ x)
  | [], _ => by simp [eraseFirstNat]
  | z :: zs, hnd => by
    rw [List.nodup_cons] at hnd
    unfold eraseFirstNat
    by_cases hxz : x = z
    · subst hxz
      rw [if_pos rfl]
      constructor
      · intro hy
        exact ⟨List.mem_cons_of_mem _ hy, fun hyx => hnd.1 (hyx ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact False.elim (hne rfl)
        · exact hyr
    · rw [if_neg hxz, List.mem_cons, eraseFirstNat_mem_iff hnd.2]
      constructor
      · rintro (rfl | ⟨hyr, hne⟩)
        · exact ⟨List.mem_cons_self .., fun h => hxz h.symm⟩
        · exact ⟨List.mem_cons_of_mem _ hyr, hne⟩
      · rintro ⟨hy, hne⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact Or.inl rfl
        · exact Or.inr ⟨hyr, hne⟩

private theorem eraseFirstNat_nodup (x : Nat) :
    ∀ {ys : List Nat}, ys.Nodup → (eraseFirstNat x ys).Nodup
  | [], _ => List.nodup_nil
  | z :: zs, hnd => by
    rw [List.nodup_cons] at hnd
    unfold eraseFirstNat
    by_cases hxz : x = z
    · rw [if_pos hxz]; exact hnd.2
    · rw [if_neg hxz, List.nodup_cons]
      exact ⟨fun hm => hnd.1 ((eraseFirstNat_mem_iff hnd.2).mp hm).1, eraseFirstNat_nodup x hnd.2⟩

private theorem evalIndexedFactors_extract (factors : List TensorFactor) (x : Nat) :
    ∀ {ys : List Nat} (assign : List Nat),
      x ∈ ys →
      evalIndexedFactors factors ys assign =
        (match factors[x]? with | some f => evalFactor f assign | none => 1) *
        evalIndexedFactors factors (eraseFirstNat x ys) assign
  | [], _, hm => nomatch hm
  | z :: zs, assign, hm => by
    unfold eraseFirstNat
    by_cases hxz : x = z
    · subst hxz; rw [if_pos rfl]; rfl
    · rw [if_neg hxz]
      have hmr : x ∈ zs := by
        rcases List.mem_cons.mp hm with rfl | hr
        · exact False.elim (hxz rfl)
        · exact hr
      simp only [evalIndexedFactors]
      rw [evalIndexedFactors_extract factors x assign hmr]
      int_ring

private theorem evalIndexedFactors_perm_eq (factors : List TensorFactor) :
    ∀ (xs ys : List Nat) (assign : List Nat),
      xs.Nodup → ys.Nodup → (∀ k, k ∈ xs ↔ k ∈ ys) →
      evalIndexedFactors factors xs assign = evalIndexedFactors factors ys assign
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, hiff => False.elim (by have := (hiff y).mpr (List.mem_cons_self ..); cases this)
  | x :: xr, ys, assign, hnx, hny, hiff => by
    rw [List.nodup_cons] at hnx
    have hx_in_y : x ∈ ys := (hiff x).mp (List.mem_cons_self ..)
    rw [evalIndexedFactors_extract factors x assign hx_in_y]
    simp only [evalIndexedFactors]
    congr 1
    apply evalIndexedFactors_perm_eq factors xr (eraseFirstNat x ys) assign hnx.2 (eraseFirstNat_nodup x hny)
    intro k
    rw [eraseFirstNat_mem_iff hny]
    constructor
    · intro hk
      exact ⟨(hiff k).mp (List.mem_cons_of_mem _ hk), fun hkx => hnx.1 (hkx ▸ hk)⟩
    · rintro ⟨hky, hne⟩
      rcases List.mem_cons.mp ((hiff k).mpr hky) with rfl | hkr
      · exact False.elim (hne rfl)
      · exact hkr

private theorem evalIndexedFactors_range (factors : List TensorFactor) :
    ∀ (m : Nat) (assign : List Nat), m ≤ factors.length →
      evalIndexedFactors factors (List.range m) assign = evalFactorProd (factors.take m) assign
  | 0, _, _ => rfl
  | m + 1, assign, hle => by
    rw [List.range_succ, evalIndexedFactors_append, evalIndexedFactors_range factors m assign (by omega)]
    have htake : factors.take (m + 1) = factors.take m ++ [factors[m]'hle] := List.take_succ_eq_append_getElem hle
    have hprod_app : ∀ (fs₁ fs₂ : List TensorFactor),
        evalFactorProd (fs₁ ++ fs₂) assign = evalFactorProd fs₁ assign * evalFactorProd fs₂ assign := by
      intro fs₁ fs₂
      induction fs₁ with
      | nil => simp [evalFactorProd]
      | cons f fr ih => simp only [List.cons_append, evalFactorProd, ih, Int.mul_assoc]
    rw [htake, hprod_app]
    simp [evalIndexedFactors, evalFactorProd, List.getElem?_eq_getElem hle]

private theorem fibreSum_swap_head (wireDims : List Nat) (w₁ w₂ : Nat) (ws : List Nat)
    (hle : w₁ ≠ w₂) (assign : List Nat) (g : List Nat → Int) :
    fibreSum wireDims (w₁ :: w₂ :: ws) assign g =
      fibreSum wireDims (w₂ :: w₁ :: ws) assign g := by
  simp only [fibreSum]
  rw [list_sum_swap (List.range (wireDims[w₁]?.getD 0)) (List.range (wireDims[w₂]?.getD 0))]
  apply congrArg List.sum
  apply List.map_congr_left; intro v₂ _
  apply congrArg List.sum
  apply List.map_congr_left; intro v₁ _
  rw [setWire_comm assign w₁ v₁ w₂ v₂ hle]

private theorem fibreSum_extract (wireDims : List Nat) (x : Nat) :
    ∀ {ys : List Nat} (assign : List Nat) (g : List Nat → Int),
      ys.Nodup → x ∈ ys →
      fibreSum wireDims ys assign g = fibreSum wireDims (x :: eraseFirstNat x ys) assign g
  | [], _, _, _, hm => nomatch hm
  | z :: zs, assign, g, hnd, hm => by
    rw [List.nodup_cons] at hnd
    unfold eraseFirstNat
    by_cases hxz : x = z
    · subst hxz; rw [if_pos rfl]
    · rw [if_neg hxz]
      have hmr : x ∈ zs := by
        rcases List.mem_cons.mp hm with rfl | hr
        · exact False.elim (hxz rfl)
        · exact hr
      have hrec : ∀ v, fibreSum wireDims zs (setWire assign z v) g =
          fibreSum wireDims (x :: eraseFirstNat x zs) (setWire assign z v) g :=
        fun v => fibreSum_extract wireDims x (setWire assign z v) g hnd.2 hmr
      have hlhs : fibreSum wireDims (z :: zs) assign g =
          fibreSum wireDims (z :: x :: eraseFirstNat x zs) assign g := by
        unfold fibreSum
        exact congrArg List.sum (List.map_congr_left fun v _ => hrec v)
      rw [hlhs]
      exact fibreSum_swap_head wireDims z x (eraseFirstNat x zs) (fun h => hxz h.symm) assign g

private theorem fibreSum_perm_eq (wireDims : List Nat) :
    ∀ (xs ys : List Nat) (assign : List Nat) (g : List Nat → Int),
      xs.Nodup → ys.Nodup → (∀ w, w ∈ xs ↔ w ∈ ys) →
      fibreSum wireDims xs assign g = fibreSum wireDims ys assign g
  | [], [], _, _, _, _, _ => rfl
  | [], y :: _, _, _, _, _, hiff => False.elim (by have := (hiff y).mpr (List.mem_cons_self ..); cases this)
  | x :: xr, ys, assign, g, hnx, hny, hiff => by
    rw [List.nodup_cons] at hnx
    have hx_in_y : x ∈ ys := (hiff x).mp (List.mem_cons_self ..)
    rw [fibreSum_extract wireDims x assign g hny hx_in_y]
    unfold fibreSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    apply fibreSum_perm_eq wireDims xr (eraseFirstNat x ys) (setWire assign x v) g
      hnx.2 (eraseFirstNat_nodup x hny)
    intro w
    rw [eraseFirstNat_mem_iff hny]
    constructor
    · intro hw
      exact ⟨(hiff w).mp (List.mem_cons_of_mem _ hw), fun hwx => hnx.1 (hwx ▸ hw)⟩
    · rintro ⟨hwy, hne⟩
      rcases List.mem_cons.mp ((hiff w).mpr hwy) with rfl | hwr
      · exact False.elim (hne rfl)
      · exact hwr

private theorem sum_flatMap_int {α β : Type} (xs : List α) (f : α → List β) (g : β → Int) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xr ih =>
    simp only [List.flatMap_cons, List.map_append, list_sum_int_append, List.map_cons, List.sum_cons, ih]

private theorem fibreSum_range_eq_allDomainVecs :
    ∀ (ds : List Nat) (g : List Nat → Int),
      fibreSum ds (List.range ds.length) (List.replicate ds.length 0) g =
        ((allDomainVecs ds).map g).sum
  | [], g => by simp [fibreSum, allDomainVecs]
  | d :: ds, g => by
    have hr : List.range (d :: ds).length = 0 :: (List.range ds.length).map Nat.succ :=
      @List.range_succ_eq_map ds.length
    rw [hr]
    unfold fibreSum allDomainVecs
    rw [sum_flatMap_int]
    have hd : (d :: ds)[0]?.getD 0 = d := rfl
    rw [hd]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    rw [List.map_map, Function.comp_def]
    have hshift : ∀ (ws : List Nat) (a : List Nat) (h : List Nat → Int),
        fibreSum (d :: ds) (ws.map Nat.succ) (v :: a) h =
          fibreSum ds ws a (fun tail => h (v :: tail)) := by
      intro ws
      induction ws with
      | nil => intros; rfl
      | cons w wr ihw =>
        intro a h
        simp only [List.map_cons, fibreSum]
        have hdw : (d :: ds)[w + 1]?.getD 0 = ds[w]?.getD 0 := rfl
        rw [hdw]
        apply congrArg List.sum
        apply List.map_congr_left
        intro u _
        exact ihw (setWire a w u) h
    have hset0 : setWire (List.replicate (d :: ds).length 0) 0 v = v :: List.replicate ds.length 0 := rfl
    rw [hset0, hshift (List.range ds.length) (List.replicate ds.length 0) g]
    exact fibreSum_range_eq_allDomainVecs ds (fun tail => g (v :: tail))

/-- Any structurally valid complete contraction plan computes the exact global contraction `evalTensorNet net`. -/
theorem plan_preserves_contraction (net : TensorNet) (plan : PlanExpr)
    (hvalid : checkCompleteContractionPlan net plan = true) :
    evalPlan net plan = evalTensorNet net := by
  unfold checkCompleteContractionPlan at hvalid
  cases htr : planTrack net plan with
  | none => rw [htr] at hvalid; cases hvalid
  | some cs =>
    rcases cs with ⟨c, s⟩
    rw [htr] at hvalid
    simp only [Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hcov_c, hcov_s⟩
    obtain ⟨hnd_c, hlt_c, hnd_s, hlt_s, hev⟩ := planTrack_eval net plan htr
    unfold evalPlan
    rw [hev (List.replicate net.wireDims.length 0)]
    have hc_iff : ∀ k, k ∈ c ↔ k ∈ List.range net.factors.length := by
      intro k
      constructor
      · intro hk; exact List.mem_range.mpr (hlt_c k hk)
      · intro hk; exact List.contains_iff_mem.mp (List.all_eq_true.mp hcov_c k hk)
    have hs_iff : ∀ w, w ∈ s ↔ w ∈ List.range net.wireDims.length := by
      intro w
      constructor
      · intro hw; exact List.mem_range.mpr (hlt_s w hw)
      · intro hw; exact List.contains_iff_mem.mp (List.all_eq_true.mp hcov_s w hw)
    rw [fibreSum_congr net.wireDims s
          (fun a => by
            rw [evalIndexedFactors_perm_eq net.factors c (List.range net.factors.length) a
                  hnd_c (nodup_range_nat _) hc_iff,
                evalIndexedFactors_range net.factors net.factors.length a (Nat.le_refl _),
                List.take_length]),
        fibreSum_perm_eq net.wireDims s (List.range net.wireDims.length)
          (List.replicate net.wireDims.length 0) (evalFactorProd net.factors)
          hnd_s (nodup_range_nat _) hs_iff,
        fibreSum_range_eq_allDomainVecs net.wireDims (evalFactorProd net.factors)]
    rfl

/-! ### Surrounding-Network Signed Crossing Expansion (`FI-08`) -/

def crossingFactor (wx wy wu wv : Nat) : TensorFactor where
  scope := [wx, wy, wu, wv]
  table
    | [x, y, u, v] => crossing3 (natToBlock3 x) (natToBlock3 y) (natToBlock3 u) (natToBlock3 v)
    | _ => 0

def pieceRFactor (wx wy wu wv : Nat) : TensorFactor where
  scope := [wx, wy, wu, wv]
  table
    | [x, y, u, v] => pieceR (natToBlock3 x) (natToBlock3 y) (natToBlock3 u) (natToBlock3 v)
    | _ => 0

def pieceCFactor (wx wy wu wv : Nat) : TensorFactor where
  scope := [wx, wy, wu, wv]
  table
    | [x, y, u, v] => pieceC (natToBlock3 x) (natToBlock3 y) (natToBlock3 u) (natToBlock3 v)
    | _ => 0

def psiTopRFactor (wx wy wk : Nat) : TensorFactor where
  scope := [wx, wy, wk]
  table
    | [x, y, k] => psi3 (natToBlock3 k) (natToBlock3 x) (natToBlock3 y)
    | _ => 0

def psiBotRFactor (wv wu wk : Nat) : TensorFactor where
  scope := [wv, wu, wk]
  table
    | [v, u, k] => psi3 (natToBlock3 k) (natToBlock3 v) (natToBlock3 u)
    | _ => 0

def psiLeftCFactor (wx wu wk : Nat) : TensorFactor where
  scope := [wx, wu, wk]
  table
    | [x, u, k] => psi3 (natToBlock3 k) (natToBlock3 x) (natToBlock3 u)
    | _ => 0

def psiRightCFactor (wv wy wk : Nat) : TensorFactor where
  scope := [wv, wy, wk]
  table
    | [v, y, k] => psi3 (natToBlock3 k) (natToBlock3 v) (natToBlock3 y)
    | _ => 0

def buildCrossingFactors : List (Nat × Nat × Nat × Nat) → List TensorFactor
  | [] => []
  | (wx, wy, wu, wv) :: rest => crossingFactor wx wy wu wv :: buildCrossingFactors rest

def buildBranch4LegFactors : List (Nat × Nat × Nat × Nat) → List Bool → List TensorFactor
  | [], _ => []
  | (wx, wy, wu, wv) :: rest, false :: σ => pieceRFactor wx wy wu wv :: buildBranch4LegFactors rest σ
  | (wx, wy, wu, wv) :: rest, true :: σ => pieceCFactor wx wy wu wv :: buildBranch4LegFactors rest σ
  | (wx, wy, wu, wv) :: rest, [] => pieceRFactor wx wy wu wv :: buildBranch4LegFactors rest []

def buildBranchMediatorFactors (baseWire : Nat) :
    List (Nat × Nat × Nat × Nat) → List Bool → List TensorFactor
  | [], _ => []
  | (wx, wy, wu, wv) :: rest, false :: σ =>
      psiTopRFactor wx wy baseWire :: psiBotRFactor wv wu baseWire ::
      buildBranchMediatorFactors (baseWire + 1) rest σ
  | (wx, wy, wu, wv) :: rest, true :: σ =>
      psiLeftCFactor wx wu baseWire :: psiRightCFactor wv wy baseWire ::
      buildBranchMediatorFactors (baseWire + 1) rest σ
  | (wx, wy, wu, wv) :: rest, [] =>
      psiTopRFactor wx wy baseWire :: psiBotRFactor wv wu baseWire ::
      buildBranchMediatorFactors (baseWire + 1) rest []

def unsplitCrossingNet (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat)) : TensorNet where
  wireDims := wireDims
  factors  := buildCrossingFactors crossings ++ restFactors

def branch4LegNet (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat)) (σ : List Bool) : TensorNet where
  wireDims := wireDims
  factors  := buildBranch4LegFactors crossings σ ++ restFactors

def branchFactoredNet (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat)) (σ : List Bool) : TensorNet where
  wireDims := wireDims ++ List.replicate crossings.length 8
  factors  := buildBranchMediatorFactors wireDims.length crossings σ ++ restFactors

private theorem evalFactorProd_append (fs₁ fs₂ : List TensorFactor) (assign : List Nat) :
    evalFactorProd (fs₁ ++ fs₂) assign = evalFactorProd fs₁ assign * evalFactorProd fs₂ assign := by
  induction fs₁ with
  | nil => simp [evalFactorProd]
  | cons f fr ih => simp only [List.cons_append, evalFactorProd, ih, Int.mul_assoc]

theorem signed4Leg_preserves_contraction
    (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat)) :
    (2 ^ crossings.length : Int) * evalTensorNet (unsplitCrossingNet wireDims restFactors crossings) =
      ((OmegaCodex.Computation.SignedSumCount.allVecs crossings.length).map (fun σ =>
        evalTensorNet (branch4LegNet wireDims restFactors crossings σ))).sum := by
  unfold evalTensorNet unsplitCrossingNet branch4LegNet
  dsimp only
  have hpointwise : ∀ (cs : List (Nat × Nat × Nat × Nat)) (assign : List Nat),
      (2 ^ cs.length : Int) * evalFactorProd (buildCrossingFactors cs ++ restFactors) assign =
        ((OmegaCodex.Computation.SignedSumCount.allVecs cs.length).map (fun σ =>
          evalFactorProd (buildBranch4LegFactors cs σ ++ restFactors) assign)).sum := by
    intro cs
    induction cs with
    | nil =>
      intro assign
      simp [OmegaCodex.Computation.SignedSumCount.allVecs, buildCrossingFactors, buildBranch4LegFactors]
    | cons cr rest ih =>
      intro assign
      rcases cr with ⟨wx, wy, wu, wv⟩
      simp only [List.length_cons, OmegaCodex.Computation.SignedSumCount.allVecs,
        List.map_append, list_sum_int_append, List.map_map, Function.comp_def]
      have hL : ∀ σ, evalFactorProd (buildBranch4LegFactors ((wx, wy, wu, wv) :: rest) (false :: σ) ++ restFactors) assign =
          evalFactor (pieceRFactor wx wy wu wv) assign * evalFactorProd (buildBranch4LegFactors rest σ ++ restFactors) assign :=
        fun _ => rfl
      have hR : ∀ σ, evalFactorProd (buildBranch4LegFactors ((wx, wy, wu, wv) :: rest) (true :: σ) ++ restFactors) assign =
          evalFactor (pieceCFactor wx wy wu wv) assign * evalFactorProd (buildBranch4LegFactors rest σ ++ restFactors) assign :=
        fun _ => rfl
      simp only [hL, hR]
      rw [list_sum_map_mul_left, list_sum_map_mul_left, ← Int.add_mul, ← ih assign]
      have hcr_eq : 2 * evalFactor (crossingFactor wx wy wu wv) assign =
          evalFactor (pieceRFactor wx wy wu wv) assign + evalFactor (pieceCFactor wx wy wu wv) assign :=
        two_crossing3_eq_add _ _ _ _
      rw [← hcr_eq, Int.pow_succ]
      change ((2 ^ rest.length : Int) * 2) *
          (evalFactor (crossingFactor wx wy wu wv) assign *
           evalFactorProd (buildCrossingFactors rest ++ restFactors) assign) =
        (2 * evalFactor (crossingFactor wx wy wu wv) assign) *
          ((2 ^ rest.length : Int) * evalFactorProd (buildCrossingFactors rest ++ restFactors) assign)
      int_ring
  rw [← list_sum_map_mul_left (2 ^ crossings.length : Int) (allDomainVecs wireDims)
        (evalFactorProd (buildCrossingFactors crossings ++ restFactors))]
  rw [List.map_congr_left (fun assign _ => hpointwise crossings assign)]
  rw [list_sum_swap]

private theorem allDomainVecs_append :
    ∀ (ds₁ ds₂ : List Nat) (g : List Nat → Int),
      ((allDomainVecs (ds₁ ++ ds₂)).map g).sum =
        ((allDomainVecs ds₁).map (fun a₁ => ((allDomainVecs ds₂).map (fun a₂ => g (a₁ ++ a₂))).sum)).sum
  | [], ds₂, g => by simp [allDomainVecs]
  | d :: ds₁, ds₂, g => by
    simp only [List.cons_append, allDomainVecs, sum_flatMap_int]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    simp only [List.map_map, Function.comp_def]
    exact allDomainVecs_append ds₁ ds₂ (fun tail => g (v :: tail))

private theorem length_mem_allDomainVecs :
    ∀ {ds : List Nat} {a : List Nat}, a ∈ allDomainVecs ds → a.length = ds.length
  | [], a, h => by simp [allDomainVecs] at h; simp [h]
  | d :: ds, a, h => by
    simp only [allDomainVecs, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨v, _, tail, htail, rfl⟩
    simp [length_mem_allDomainVecs htail]

private theorem readWire_append_left {a₁ a₂ : List Nat} {w : Nat} (hlt : w < a₁.length) :
    readWire (a₁ ++ a₂) w = readWire a₁ w := by
  unfold readWire
  rw [List.getElem?_append_left hlt]

private theorem readWire_append_right {a₁ a₂ : List Nat} {j : Nat} :
    readWire (a₁ ++ a₂) (a₁.length + j) = readWire a₂ j := by
  unfold readWire
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  have hsub : a₁.length + j - a₁.length = j := by omega
  rw [hsub]

private theorem sum_range8_eq_finSum (f : Nat → Int) :
    ((List.range 8).map f).sum = finSum (fun ik : Fin 8 => f ik.val) := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]
  simp only [List.map, List.sum_cons, List.sum_nil, finSum]
  dsimp only [Fin.val_castSucc, Fin.val_last]
  omega

private theorem natToBlock3_fin8 (ik : Fin 8) : natToBlock3 ik.val = fin8ToBlock3 ik := rfl

theorem branchFactored_eq_branch4Leg
    (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat)) (σ : List Bool)
    (hrest_wf : ∀ f ∈ restFactors, ∀ w ∈ f.scope, w < wireDims.length)
    (hcr_wf : ∀ cr ∈ crossings,
      cr.1 < wireDims.length ∧ cr.2.1 < wireDims.length ∧
      cr.2.2.1 < wireDims.length ∧ cr.2.2.2 < wireDims.length) :
    evalTensorNet (branchFactoredNet wireDims restFactors crossings σ) =
      evalTensorNet (branch4LegNet wireDims restFactors crossings σ) := by
  unfold evalTensorNet branchFactoredNet branch4LegNet
  dsimp only
  rw [allDomainVecs_append]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a₁ ha₁
  have hlen₁ : a₁.length = wireDims.length := length_mem_allDomainVecs ha₁
  -- Pull `evalFactorProd restFactors` out on the right since `restFactors` only read `< wireDims.length`
  have hrest_eq : ∀ a₂ : List Nat,
      evalFactorProd restFactors (a₁ ++ a₂) = evalFactorProd restFactors a₁ := by
    intro a₂
    apply evalFactorProd_congr
    intro f hf w hw
    exact readWire_append_left (hlen₁ ▸ hrest_wf f hf w hw)
  have hsplit_prod : ∀ a₂ : List Nat,
      evalFactorProd (buildBranchMediatorFactors wireDims.length crossings σ ++ restFactors) (a₁ ++ a₂) =
      evalFactorProd (buildBranchMediatorFactors a₁.length crossings σ) (a₁ ++ a₂) *
        evalFactorProd restFactors a₁ := by
    intro a₂
    rw [evalFactorProd_append, hlen₁, hrest_eq a₂]
  rw [List.map_congr_left (fun a₂ _ => hsplit_prod a₂), list_sum_map_mul_right]
  rw [evalFactorProd_append]
  congr 1
  -- Induction on `crossings` generalizing `a₁` and `σ`!
  have hind : ∀ (cs : List (Nat × Nat × Nat × Nat)) (b : List Nat) (sig : List Bool),
      (∀ cr ∈ cs, cr.1 < b.length ∧ cr.2.1 < b.length ∧ cr.2.2.1 < b.length ∧ cr.2.2.2 < b.length) →
      ((allDomainVecs (List.replicate cs.length 8)).map (fun a₂ =>
        evalFactorProd (buildBranchMediatorFactors b.length cs sig) (b ++ a₂))).sum =
      evalFactorProd (buildBranch4LegFactors cs sig) b := by
    intro cs
    induction cs with
    | nil =>
      intro b sig _
      simp [allDomainVecs, buildBranchMediatorFactors, buildBranch4LegFactors, evalFactorProd]
    | cons cr rest ih =>
      intro b sig hwf
      rcases cr with ⟨wx, wy, wu, wv⟩
      obtain ⟨hwx, hwy, hwu, hwv⟩ := hwf (wx, wy, wu, wv) (List.mem_cons_self ..)
      dsimp only at hwx hwy hwu hwv
      have hwf_rest : ∀ c' ∈ rest, c'.1 < b.length ∧ c'.2.1 < b.length ∧ c'.2.2.1 < b.length ∧ c'.2.2.2 < b.length :=
        fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')
      simp only [List.length_cons, List.replicate_succ, allDomainVecs, sum_flatMap_int]
      -- Normalize `sig` head (`false` when `[]` or `false :: _`, `true` when `true :: _`)
      cases sig with
      | nil =>
        have hstep : ∀ k ∈ List.range 8,
            (((allDomainVecs (List.replicate rest.length 8)).map (fun tail => k :: tail)).map (fun a₂ =>
              evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) []) (b ++ a₂))).sum =
            (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) *
             psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu))) *
            evalFactorProd (buildBranch4LegFactors rest []) b := by
          intro k _
          rw [List.map_map, Function.comp_def]
          have hcons : ∀ tail : List Nat,
              evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) []) (b ++ (k :: tail)) =
              (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) *
               psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu))) *
              evalFactorProd (buildBranchMediatorFactors (b ++ [k]).length rest []) ((b ++ [k]) ++ tail) := by
            intro tail
            have happ : b ++ (k :: tail) = (b ++ [k]) ++ tail := by simp
            have hlen_bk : (b ++ [k]).length = b.length + 1 := by simp
            simp only [buildBranchMediatorFactors, evalFactorProd]
            have htop : evalFactor (psiTopRFactor wx wy b.length) (b ++ (k :: tail)) =
                psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) := by
              unfold evalFactor psiTopRFactor; dsimp only
              have h1 := readWire_append_left (a₂ := k :: tail) hwx
              have h2 := readWire_append_left (a₂ := k :: tail) hwy
              have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
              simp only [Nat.add_zero] at h3
              simp only [List.map]; rw [h1, h2, h3]; rfl
            have hbot : evalFactor (psiBotRFactor wv wu b.length) (b ++ (k :: tail)) =
                psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu)) := by
              unfold evalFactor psiBotRFactor; dsimp only
              have h1 := readWire_append_left (a₂ := k :: tail) hwv
              have h2 := readWire_append_left (a₂ := k :: tail) hwu
              have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
              simp only [Nat.add_zero] at h3
              simp only [List.map]; rw [h1, h2, h3]; rfl
            rw [htop, hbot, happ, ← hlen_bk, Int.mul_assoc]
          rw [List.map_congr_left (fun tail _ => hcons tail), list_sum_map_mul_left]
          congr 1
          have hwf_bk : ∀ c' ∈ rest, c'.1 < (b ++ [k]).length ∧ c'.2.1 < (b ++ [k]).length ∧
              c'.2.2.1 < (b ++ [k]).length ∧ c'.2.2.2 < (b ++ [k]).length := by
            intro c' hc'; obtain ⟨h1, h2, h3, h4⟩ := hwf_rest c' hc'
            simp only [List.length_append, List.length_singleton]
            exact ⟨by omega, by omega, by omega, by omega⟩
          rw [ih (b ++ [k]) [] hwf_bk]
          apply evalFactorProd_congr
          intro f hf w hw
          -- Every factor in `buildBranch4LegFactors rest []` only reads wires in `rest` (`< b.length`)
          have hscope : ∀ (rs : List (Nat × Nat × Nat × Nat)) (sg : List Bool) (g : TensorFactor),
              g ∈ buildBranch4LegFactors rs sg →
              (∀ c' ∈ rs, c'.1 < b.length ∧ c'.2.1 < b.length ∧ c'.2.2.1 < b.length ∧ c'.2.2.2 < b.length) →
              ∀ u ∈ g.scope, u < b.length := by
            intro rs
            induction rs with
            | nil => intro _ _ hg; cases hg
            | cons r' rrest ihr =>
              intro sg g hg hwfr u hu
              rcases r' with ⟨x', y', u', v'⟩
              obtain ⟨hx', hy', hu', hv'⟩ := hwfr (x', y', u', v') (List.mem_cons_self ..)
              cases sg with
              | nil =>
                rcases List.mem_cons.mp hg with rfl | hgr
                · simp [pieceRFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                · exact ihr [] g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu
              | cons sb srest =>
                cases sb <;>
                (rcases List.mem_cons.mp hg with rfl | hgr
                 · simp [pieceRFactor, pieceCFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                 · exact ihr srest g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu)
          exact readWire_append_left (hscope rest [] f hf hwf_rest w hw)
        rw [List.map_congr_left hstep, list_sum_map_mul_right, sum_range8_eq_finSum]
        simp only [natToBlock3_fin8, ← pieceR_eq_psi_sum]
        rfl
      | cons sb srest =>
        cases sb with
        | false =>
          have hstep : ∀ k ∈ List.range 8,
              (((allDomainVecs (List.replicate rest.length 8)).map (fun tail => k :: tail)).map (fun a₂ =>
                evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) (false :: srest)) (b ++ a₂))).sum =
              (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) *
               psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu))) *
              evalFactorProd (buildBranch4LegFactors rest srest) b := by
            intro k _
            rw [List.map_map, Function.comp_def]
            have hcons : ∀ tail : List Nat,
                evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) (false :: srest)) (b ++ (k :: tail)) =
                (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) *
                 psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu))) *
                evalFactorProd (buildBranchMediatorFactors (b ++ [k]).length rest srest) ((b ++ [k]) ++ tail) := by
              intro tail
              have happ : b ++ (k :: tail) = (b ++ [k]) ++ tail := by simp
              have hlen_bk : (b ++ [k]).length = b.length + 1 := by simp
              simp only [buildBranchMediatorFactors, evalFactorProd]
              have htop : evalFactor (psiTopRFactor wx wy b.length) (b ++ (k :: tail)) =
                  psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wy)) := by
                unfold evalFactor psiTopRFactor; dsimp only
                have h1 := readWire_append_left (a₂ := k :: tail) hwx
                have h2 := readWire_append_left (a₂ := k :: tail) hwy
                have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
                simp only [Nat.add_zero] at h3
                simp only [List.map]; rw [h1, h2, h3]; rfl
              have hbot : evalFactor (psiBotRFactor wv wu b.length) (b ++ (k :: tail)) =
                  psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wu)) := by
                unfold evalFactor psiBotRFactor; dsimp only
                have h1 := readWire_append_left (a₂ := k :: tail) hwv
                have h2 := readWire_append_left (a₂ := k :: tail) hwu
                have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
                simp only [Nat.add_zero] at h3
                simp only [List.map]; rw [h1, h2, h3]; rfl
              rw [htop, hbot, happ, ← hlen_bk, Int.mul_assoc]
            rw [List.map_congr_left (fun tail _ => hcons tail), list_sum_map_mul_left]
            congr 1
            have hwf_bk : ∀ c' ∈ rest, c'.1 < (b ++ [k]).length ∧ c'.2.1 < (b ++ [k]).length ∧
                c'.2.2.1 < (b ++ [k]).length ∧ c'.2.2.2 < (b ++ [k]).length := by
              intro c' hc'; obtain ⟨h1, h2, h3, h4⟩ := hwf_rest c' hc'
              simp only [List.length_append, List.length_singleton]
              exact ⟨by omega, by omega, by omega, by omega⟩
            rw [ih (b ++ [k]) srest hwf_bk]
            apply evalFactorProd_congr
            intro f hf w hw
            have hscope : ∀ (rs : List (Nat × Nat × Nat × Nat)) (sg : List Bool) (g : TensorFactor),
                g ∈ buildBranch4LegFactors rs sg →
                (∀ c' ∈ rs, c'.1 < b.length ∧ c'.2.1 < b.length ∧ c'.2.2.1 < b.length ∧ c'.2.2.2 < b.length) →
                ∀ u ∈ g.scope, u < b.length := by
              intro rs
              induction rs with
              | nil => intro _ _ hg; cases hg
              | cons r' rrest ihr =>
                intro sg g hg hwfr u hu
                rcases r' with ⟨x', y', u', v'⟩
                obtain ⟨hx', hy', hu', hv'⟩ := hwfr (x', y', u', v') (List.mem_cons_self ..)
                cases sg with
                | nil =>
                  rcases List.mem_cons.mp hg with rfl | hgr
                  · simp [pieceRFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                  · exact ihr [] g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu
                | cons sb' srest' =>
                  cases sb' <;>
                  (rcases List.mem_cons.mp hg with rfl | hgr
                   · simp [pieceRFactor, pieceCFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                   · exact ihr srest' g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu)
            exact readWire_append_left (hscope rest srest f hf hwf_rest w hw)
          rw [List.map_congr_left hstep, list_sum_map_mul_right, sum_range8_eq_finSum]
          simp only [natToBlock3_fin8, ← pieceR_eq_psi_sum]
          rfl
        | true =>
          have hstep : ∀ k ∈ List.range 8,
              (((allDomainVecs (List.replicate rest.length 8)).map (fun tail => k :: tail)).map (fun a₂ =>
                evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) (true :: srest)) (b ++ a₂))).sum =
              (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wu)) *
               psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wy))) *
              evalFactorProd (buildBranch4LegFactors rest srest) b := by
            intro k _
            rw [List.map_map, Function.comp_def]
            have hcons : ∀ tail : List Nat,
                evalFactorProd (buildBranchMediatorFactors b.length ((wx, wy, wu, wv) :: rest) (true :: srest)) (b ++ (k :: tail)) =
                (psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wu)) *
                 psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wy))) *
                evalFactorProd (buildBranchMediatorFactors (b ++ [k]).length rest srest) ((b ++ [k]) ++ tail) := by
              intro tail
              have happ : b ++ (k :: tail) = (b ++ [k]) ++ tail := by simp
              have hlen_bk : (b ++ [k]).length = b.length + 1 := by simp
              simp only [buildBranchMediatorFactors, evalFactorProd]
              have hleft : evalFactor (psiLeftCFactor wx wu b.length) (b ++ (k :: tail)) =
                  psi3 (natToBlock3 k) (natToBlock3 (readWire b wx)) (natToBlock3 (readWire b wu)) := by
                unfold evalFactor psiLeftCFactor; dsimp only
                have h1 := readWire_append_left (a₂ := k :: tail) hwx
                have h2 := readWire_append_left (a₂ := k :: tail) hwu
                have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
                simp only [Nat.add_zero] at h3
                simp only [List.map]; rw [h1, h2, h3]; rfl
              have hright : evalFactor (psiRightCFactor wv wy b.length) (b ++ (k :: tail)) =
                  psi3 (natToBlock3 k) (natToBlock3 (readWire b wv)) (natToBlock3 (readWire b wy)) := by
                unfold evalFactor psiRightCFactor; dsimp only
                have h1 := readWire_append_left (a₂ := k :: tail) hwv
                have h2 := readWire_append_left (a₂ := k :: tail) hwy
                have h3 := readWire_append_right (a₁ := b) (a₂ := k :: tail) (j := 0)
                simp only [Nat.add_zero] at h3
                simp only [List.map]; rw [h1, h2, h3]; rfl
              rw [hleft, hright, happ, ← hlen_bk, Int.mul_assoc]
            rw [List.map_congr_left (fun tail _ => hcons tail), list_sum_map_mul_left]
            congr 1
            have hwf_bk : ∀ c' ∈ rest, c'.1 < (b ++ [k]).length ∧ c'.2.1 < (b ++ [k]).length ∧
                c'.2.2.1 < (b ++ [k]).length ∧ c'.2.2.2 < (b ++ [k]).length := by
              intro c' hc'; obtain ⟨h1, h2, h3, h4⟩ := hwf_rest c' hc'
              simp only [List.length_append, List.length_singleton]
              exact ⟨by omega, by omega, by omega, by omega⟩
            rw [ih (b ++ [k]) srest hwf_bk]
            apply evalFactorProd_congr
            intro f hf w hw
            have hscope : ∀ (rs : List (Nat × Nat × Nat × Nat)) (sg : List Bool) (g : TensorFactor),
                g ∈ buildBranch4LegFactors rs sg →
                (∀ c' ∈ rs, c'.1 < b.length ∧ c'.2.1 < b.length ∧ c'.2.2.1 < b.length ∧ c'.2.2.2 < b.length) →
                ∀ u ∈ g.scope, u < b.length := by
              intro rs
              induction rs with
              | nil => intro _ _ hg; cases hg
              | cons r' rrest ihr =>
                intro sg g hg hwfr u hu
                rcases r' with ⟨x', y', u', v'⟩
                obtain ⟨hx', hy', hu', hv'⟩ := hwfr (x', y', u', v') (List.mem_cons_self ..)
                cases sg with
                | nil =>
                  rcases List.mem_cons.mp hg with rfl | hgr
                  · simp [pieceRFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                  · exact ihr [] g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu
                | cons sb' srest' =>
                  cases sb' <;>
                  (rcases List.mem_cons.mp hg with rfl | hgr
                   · simp [pieceRFactor, pieceCFactor] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
                   · exact ihr srest' g hgr (fun c' hc' => hwfr c' (List.mem_cons_of_mem _ hc')) u hu)
            exact readWire_append_left (hscope rest srest f hf hwf_rest w hw)
          rw [List.map_congr_left hstep, list_sum_map_mul_right, sum_range8_eq_finSum]
          simp only [natToBlock3_fin8, ← pieceC_eq_psi_sum]
          rfl
  exact hind crossings a₁ σ (fun cr hcr => hlen₁ ▸ hcr_wf cr hcr)

/-- Master Surrounding-Network Contraction Preservation Theorem (`FI-08`):
    replacing `k` 3-bit crossings inside ANY surrounding finite tensor network by their signed
    `2^k` mediator-factored branches and contracting each branch `σ` along its own independent
    contraction plan `branchPlans σ` recovers `2^k * evalTensorNet (unsplitCrossingNet ...)`! -/
theorem signedDecomp_preserves_contraction
    (wireDims : List Nat) (restFactors : List TensorFactor)
    (crossings : List (Nat × Nat × Nat × Nat))
    (branchPlans : List Bool → PlanExpr)
    (hrest_wf : ∀ f ∈ restFactors, ∀ w ∈ f.scope, w < wireDims.length)
    (hcr_wf : ∀ cr ∈ crossings,
      cr.1 < wireDims.length ∧ cr.2.1 < wireDims.length ∧
      cr.2.2.1 < wireDims.length ∧ cr.2.2.2 < wireDims.length)
    (hplans : ∀ σ ∈ OmegaCodex.Computation.SignedSumCount.allVecs crossings.length,
      checkCompleteContractionPlan (branchFactoredNet wireDims restFactors crossings σ) (branchPlans σ) = true) :
    (2 ^ crossings.length : Int) * evalTensorNet (unsplitCrossingNet wireDims restFactors crossings) =
      ((OmegaCodex.Computation.SignedSumCount.allVecs crossings.length).map (fun σ =>
        evalPlan (branchFactoredNet wireDims restFactors crossings σ) (branchPlans σ))).sum := by
  rw [signed4Leg_preserves_contraction]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ hσ
  rw [plan_preserves_contraction _ _ (hplans σ hσ),
      branchFactored_eq_branch4Leg wireDims restFactors crossings σ hrest_wf hcr_wf]

/-- Concrete small-parameter crossed-wire surrounding network (`FI-08`) contracted along
    distinct row-first (`concretePlanRow`) vs column-first (`concretePlanCol`) elimination trees. -/
def concreteCornerFactors : List TensorFactor :=
  [ { scope := [0], table := fun vs => Int.ofNat (vs[0]?.getD 0) + 1 },
    { scope := [1], table := fun vs => 2 * Int.ofNat (vs[0]?.getD 0) - 5 },
    { scope := [2], table := fun vs => 4 - Int.ofNat (vs[0]?.getD 0) },
    { scope := [3], table := fun vs => let v := Int.ofNat (vs[0]?.getD 0); v * v - 2 } ]

def concreteUnsplitNet : TensorNet :=
  unsplitCrossingNet [8, 8, 8, 8] concreteCornerFactors [(0, 1, 2, 3)]

def concreteBranchNetR : TensorNet :=
  branchFactoredNet [8, 8, 8, 8] concreteCornerFactors [(0, 1, 2, 3)] [false]

def concreteBranchNetC : TensorNet :=
  branchFactoredNet [8, 8, 8, 8] concreteCornerFactors [(0, 1, 2, 3)] [true]

/-- Row-first plan: eliminate `(x=0, y=1)` on `(psiTopR=0, W0=2, W1=3)` and `(u=2, v=3)` on
    `(psiBotR=1, W2=4, W3=5)`, then contract over mediator wire `k=4`. -/
def concretePlanRow : PlanExpr :=
  .sumWire
    (.mul
      (.sumWire (.sumWire (.mul (.leaf 0) (.mul (.leaf 2) (.leaf 3))) 0) 1)
      (.sumWire (.sumWire (.mul (.leaf 1) (.mul (.leaf 4) (.leaf 5))) 2) 3))
    4

/-- Column-first plan: eliminate `(x=0, u=2)` on `(psiLeftC=0, W0=2, W2=4)` and `(y=1, v=3)` on
    `(psiRightC=1, W1=3, W3=5)`, then contract over mediator wire `k=4`. -/
def concretePlanCol : PlanExpr :=
  .sumWire
    (.mul
      (.sumWire (.sumWire (.mul (.leaf 0) (.mul (.leaf 2) (.leaf 4))) 0) 2)
      (.sumWire (.sumWire (.mul (.leaf 1) (.mul (.leaf 3) (.leaf 5))) 1) 3))
    4

theorem concrete_crossed_net_contraction_eq :
    concretePlanRow ≠ concretePlanCol ∧
    checkCompleteContractionPlan concreteBranchNetR concretePlanRow = true ∧
    checkCompleteContractionPlan concreteBranchNetC concretePlanCol = true ∧
    2 * evalTensorNet concreteUnsplitNet =
      evalPlan concreteBranchNetR concretePlanRow +
      evalPlan concreteBranchNetC concretePlanCol := by
  have hneq : concretePlanRow ≠ concretePlanCol := by decide
  have hvR : checkCompleteContractionPlan concreteBranchNetR concretePlanRow = true := by decide
  have hvC : checkCompleteContractionPlan concreteBranchNetC concretePlanCol = true := by decide
  refine ⟨hneq, hvR, hvC, ?_⟩
  have hgen := signedDecomp_preserves_contraction [8, 8, 8, 8] concreteCornerFactors [(0, 1, 2, 3)]
    (fun σ => if σ == [false] then concretePlanRow else concretePlanCol)
    (by simp [concreteCornerFactors])
    (by simp)
    (fun σ hσ => by
      simp [OmegaCodex.Computation.SignedSumCount.allVecs] at hσ
      rcases hσ with rfl | rfl
      · exact hvR
      · exact hvC)
  simpa [OmegaCodex.Computation.SignedSumCount.allVecs, concreteUnsplitNet,
    concreteBranchNetR, concreteBranchNetC] using hgen

/-! ### Cost Accounting Ledger, `MaskTrie` Subset-DP Certifier & Benchmark Families (`FI-09`, `FI-10`) -/

/-- Weighted contraction-graph edge `(u, v, dim)` between tensor nodes `u` and `v`. -/
structure WEdge where
  u   : Nat
  v   : Nat
  dim : Nat
deriving DecidableEq, Repr

/-- Binary tensor contraction tree over `numNodes` factors. -/
inductive ContractionTree : Type where
  | leaf  : Nat → ContractionTree
  | merge : ContractionTree → ContractionTree → ContractionTree
deriving DecidableEq, Repr

def treeMask (numNodes : Nat) : ContractionTree → List Bool
  | .leaf i => (List.range numNodes).map (fun j => Nat.beq j i)
  | .merge l r => List.zipWith or (treeMask numNodes l) (treeMask numNodes r)

def maskDisjoint : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => (!(a && b)) && maskDisjoint as bs

def maskAllTrue : List Bool → Bool
  | [] => true
  | b :: bs => b && maskAllTrue bs

def validTreeSubsets (numNodes : Nat) : ContractionTree → Bool
  | .leaf i => decide (i < numNodes)
  | .merge l r =>
    validTreeSubsets numNodes l &&
    validTreeSubsets numNodes r &&
    maskDisjoint (treeMask numNodes l) (treeMask numNodes r)

def validContractionTree (numNodes : Nat) (t : ContractionTree) : Bool :=
  validTreeSubsets numNodes t && maskAllTrue (treeMask numNodes t)

def maskTest : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => maskTest bs k

def extDimLoop : List WEdge → List Bool → Nat → Nat
  | [], _, acc => acc
  | e :: es, m, acc =>
    extDimLoop es m (if xor (maskTest m e.u) (maskTest m e.v) then acc * e.dim else acc)

def extDimEdges (edges : List WEdge) (m : List Bool) : Nat :=
  extDimLoop edges m 1

def crossDimLoop : List WEdge → List Bool → List Bool → Nat → Nat
  | [], _, _, acc => acc
  | e :: es, m₁, m₂, acc =>
    let hit := (maskTest m₁ e.u && maskTest m₂ e.v) || (maskTest m₁ e.v && maskTest m₂ e.u)
    crossDimLoop es m₁ m₂ (if hit then acc * e.dim else acc)

def crossDimEdges (edges : List WEdge) (m₁ m₂ : List Bool) : Nat :=
  crossDimLoop edges m₁ m₂ 1

private theorem crossDimEdges_symm (edges : List WEdge) (m₁ m₂ : List Bool) :
    crossDimEdges edges m₁ m₂ = crossDimEdges edges m₂ m₁ := by
  unfold crossDimEdges
  have hloop : ∀ (es : List WEdge) (acc : Nat),
      crossDimLoop es m₁ m₂ acc = crossDimLoop es m₂ m₁ acc := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e er ih =>
      intro acc
      unfold crossDimLoop
      have hhit : ((maskTest m₁ e.u && maskTest m₂ e.v) || (maskTest m₁ e.v && maskTest m₂ e.u)) =
          ((maskTest m₂ e.u && maskTest m₁ e.v) || (maskTest m₂ e.v && maskTest m₁ e.u)) := by
        cases maskTest m₁ e.u <;> cases maskTest m₂ e.v <;>
        cases maskTest m₁ e.v <;> cases maskTest m₂ e.u <;> rfl
      rw [hhit, ih]
  exact hloop edges 1

def treeOps (numNodes : Nat) (edges : List WEdge) : ContractionTree → Nat
  | .leaf _ => 0
  | .merge l r =>
    let m₁ := treeMask numNodes l
    let m₂ := treeMask numNodes r
    let m  := List.zipWith or m₁ m₂
    treeOps numNodes edges l + treeOps numNodes edges r +
      extDimEdges edges m * crossDimEdges edges m₁ m₂

def treePeak (numNodes : Nat) (edges : List WEdge) : ContractionTree → Nat
  | .leaf _ => 0
  | .merge l r =>
    let m := treeMask numNodes (.merge l r)
    max (max (treePeak numNodes edges l) (treePeak numNodes edges r)) (extDimEdges edges m)

/-- Full 5-component decomposition cost ledger (`FI-09`). -/
structure DecompCostLedger where
  branchCount       : Nat
  maxCoeffAbs       : Nat
  branchArithOps    : Nat
  peakMemoryEntries : Nat
  reconstructionOps : Nat
deriving DecidableEq, Repr

def DecompCostLedger.totalArithOps (L : DecompCostLedger) : Nat :=
  L.branchArithOps + L.reconstructionOps

/-- MSB-first compressed binary trie over `2^n` node-subset masks (`FI-10`):
    `.const v` represents a constant subtree where `lo = hi = v`. -/
inductive MaskTrie : Type where
  | const  : Nat → MaskTrie
  | branch : Nat → Nat → MaskTrie → MaskTrie → MaskTrie
deriving DecidableEq, Repr

def trieLo : MaskTrie → Nat
  | .const v => v
  | .branch lo _ _ _ => lo

def trieHi : MaskTrie → Nat
  | .const v => v
  | .branch _ hi _ _ => hi

def trieLeft : MaskTrie → MaskTrie
  | .const v => .const v
  | .branch _ _ l _ => l

def trieRight : MaskTrie → MaskTrie
  | .const v => .const v
  | .branch _ _ _ r => r

def trieLookupRev : MaskTrie → List Bool → Nat
  | tr, [] => trieLo tr
  | tr, b :: bs => if b then trieLookupRev (trieRight tr) bs else trieLookupRev (trieLeft tr) bs

def trieLookup (tr : MaskTrie) (m : List Bool) : Nat :=
  trieLookupRev tr m.reverse

def validTrieBounds : MaskTrie → Nat → Bool
  | .const _, _ => true
  | .branch _ _ _ _, 0 => false
  | .branch lo hi l r, d + 1 =>
    validTrieBounds l d &&
    validTrieBounds r d &&
    Nat.ble lo (trieLo l) && Nat.ble lo (trieLo r) &&
    Nat.ble (trieHi l) hi && Nat.ble (trieHi r) hi

private theorem validTrieBounds_left {tr : MaskTrie} {d : Nat}
    (h : validTrieBounds tr (d + 1) = true) : validTrieBounds (trieLeft tr) d = true := by
  cases tr with
  | const _ => rfl
  | branch _ _ l _ =>
    simp only [validTrieBounds, Bool.and_eq_true] at h
    exact h.1.1.1.1.1

private theorem validTrieBounds_right {tr : MaskTrie} {d : Nat}
    (h : validTrieBounds tr (d + 1) = true) : validTrieBounds (trieRight tr) d = true := by
  cases tr with
  | const _ => rfl
  | branch _ _ _ r =>
    simp only [validTrieBounds, Bool.and_eq_true] at h
    exact h.1.1.1.1.2

private theorem trieLookupRev_bounds :
    ∀ (d : Nat) (tr : MaskTrie) (r : List Bool),
      validTrieBounds tr d = true → r.length = d →
      trieLo tr ≤ trieLookupRev tr r ∧ trieLookupRev tr r ≤ trieHi tr
  | 0, .const v, [], _, _ => ⟨Nat.le_refl v, Nat.le_refl v⟩
  | 0, .const _, _ :: _, _, hlen => by cases hlen
  | 0, .branch _ _ _ _, _, hv, _ => by cases hv
  | _ + 1, _, [], _, hlen => by cases hlen
  | d + 1, .const v, b :: bs, _, hlen => by
    have ih := trieLookupRev_bounds d (.const v) bs rfl (Nat.succ.inj hlen)
    cases b <;> exact ih
  | d + 1, .branch lo hi l r, b :: bs, hv, hlen => by
    have hv' := hv
    simp only [validTrieBounds, Bool.and_eq_true, Nat.ble_eq] at hv'
    have hbs : bs.length = d := Nat.succ.inj hlen
    cases b with
    | false =>
      have ih := trieLookupRev_bounds d l bs hv'.1.1.1.1.1 hbs
      exact ⟨Nat.le_trans hv'.1.1.1.2 ih.1, Nat.le_trans ih.2 hv'.1.2⟩
    | true =>
      have ih := trieLookupRev_bounds d r bs hv'.1.1.1.1.2 hbs
      exact ⟨Nat.le_trans hv'.1.1.2 ih.1, Nat.le_trans ih.2 hv'.2⟩

def checkSingletonsZero (n : Nat) (lb : MaskTrie) : Bool :=
  (List.range n).all (fun i =>
    Nat.beq (trieLookup lb ((List.range n).map (fun j => Nat.beq j i))) 0)

def checkOpsRec (edges : List WEdge) :
    Nat → List Bool → List Bool → List Bool → Bool → Bool → MaskTrie → MaskTrie → MaskTrie → Bool
  | 0, m1, m2, mU, nz1, nz2, t1, t2, tU =>
    if nz1 && nz2 then
      Nat.ble (trieHi tU) (trieLo t1 + trieLo t2 + extDimEdges edges mU * crossDimEdges edges m1 m2)
    else true
  | d + 1, m1, m2, mU, nz1, nz2, t1, t2, tU =>
    if nz1 && nz2 && Nat.ble (trieHi tU) (trieLo t1 + trieLo t2) then true
    else
      let l1 := trieLeft t1; let r1 := trieRight t1
      let l2 := trieLeft t2; let r2 := trieRight t2
      let lU := trieLeft tU; let rU := trieRight tU
      checkOpsRec edges d (false :: m1) (false :: m2) (false :: mU) nz1 nz2 l1 l2 lU &&
      checkOpsRec edges d (true  :: m1) (false :: m2) (true  :: mU) true nz2 r1 l2 rU &&
      (if !nz1 && !nz2 then true
       else checkOpsRec edges d (false :: m1) (true :: m2) (true :: mU) nz1 true l1 r2 rU)

def checkOpsTrie (n : Nat) (edges : List WEdge) (lb : MaskTrie) : Bool :=
  validTrieBounds lb n &&
  checkSingletonsZero n lb &&
  checkOpsRec edges n [] [] [] false false lb lb lb

def checkPeakRec (edges : List WEdge) :
    Nat → List Bool → Bool → Bool → MaskTrie → MaskTrie → MaskTrie → Bool
  | 0, mU, nz1, nz2, t1, t2, tU =>
    if nz1 && nz2 then
      Nat.ble (trieHi tU) (max (max (trieLo t1) (trieLo t2)) (extDimEdges edges mU))
    else true
  | d + 1, mU, nz1, nz2, t1, t2, tU =>
    if nz1 && nz2 && Nat.ble (trieHi tU) (max (trieLo t1) (trieLo t2)) then true
    else
      let l1 := trieLeft t1; let r1 := trieRight t1
      let l2 := trieLeft t2; let r2 := trieRight t2
      let lU := trieLeft tU; let rU := trieRight tU
      checkPeakRec edges d (false :: mU) nz1 nz2 l1 l2 lU &&
      checkPeakRec edges d (true  :: mU) true nz2 r1 l2 rU &&
      (if !nz1 && !nz2 then true
       else checkPeakRec edges d (true :: mU) nz1 true l1 r2 rU)

def checkPeakTrie (n : Nat) (edges : List WEdge) (lb : MaskTrie) : Bool :=
  validTrieBounds lb n &&
  checkSingletonsZero n lb &&
  checkPeakRec edges n [] false false lb lb lb

private theorem treeMask_length (n : Nat) : ∀ t : ContractionTree, (treeMask n t).length = n
  | .leaf _ => by simp [treeMask]
  | .merge l r => by simp [treeMask, treeMask_length n l, treeMask_length n r]

private theorem any_or_zipWith : ∀ (xs ys : List Bool),
    xs.length = ys.length → xs.any id = true → (List.zipWith or xs ys).any id = true
  | [], [], _, h => by cases h
  | true :: _, _ :: _, _, _ => rfl
  | false :: xr, b :: yr, hlen, hany => by
    simp only [List.zipWith_cons_cons, Bool.false_or, List.any_cons, id]
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      exact any_or_zipWith xr yr (Nat.succ.inj hlen) hany

private theorem validTreeSubsets_nonempty (n : Nat) :
    ∀ t : ContractionTree, validTreeSubsets n t = true → (treeMask n t).any id = true
  | .leaf i, hv => by
    have hilt : i < n := of_decide_eq_true hv
    unfold treeMask
    rw [List.any_eq_true]
    refine ⟨true, List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, Nat.beq_refl i⟩, rfl⟩
  | .merge l r, hv => by
    simp only [validTreeSubsets, Bool.and_eq_true] at hv
    exact any_or_zipWith (treeMask n l) (treeMask n r)
      ((treeMask_length n l).trans (treeMask_length n r).symm)
      (validTreeSubsets_nonempty n l hv.1.1)

private theorem maskAllTrue_eq_replicate :
    ∀ (m : List Bool), maskAllTrue m = true → m = List.replicate m.length true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [maskAllTrue, Bool.and_eq_true] at h
    rcases h with ⟨rfl, hbs⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (true :: ·) (maskAllTrue_eq_replicate bs hbs)

private theorem maskDisjoint_symm : ∀ (xs ys : List Bool), maskDisjoint xs ys = maskDisjoint ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [maskDisjoint, Bool.and_comm a b, maskDisjoint_symm as bs]

private theorem maskDisjoint_reverse : ∀ (xs ys : List Bool),
    xs.length = ys.length → maskDisjoint xs ys = true → maskDisjoint xs.reverse ys.reverse = true
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | a :: as, b :: bs, hlen, hd => by
    simp only [maskDisjoint, Bool.and_eq_true] at hd
    simp only [List.reverse_cons]
    have ih := maskDisjoint_reverse as bs (Nat.succ.inj hlen) hd.2
    have happ : ∀ (u v : List Bool), u.length = v.length →
        maskDisjoint u v = true → (!(a && b)) = true →
        maskDisjoint (u ++ [a]) (v ++ [b]) = true := by
      intro u
      induction u with
      | nil =>
        intro v hv _ hab
        cases v with
        | nil => simp only [List.nil_append, maskDisjoint, Bool.and_true]; exact hab
        | cons _ _ => cases hv
      | cons x xr ihu =>
        intro v hv huv hab
        cases v with
        | nil => cases hv
        | cons y yr =>
          simp only [maskDisjoint, Bool.and_eq_true] at huv
          simp only [List.cons_append, maskDisjoint, Bool.and_eq_true]
          exact ⟨huv.1, ihu yr (Nat.succ.inj hv) huv.2 hab⟩
    exact happ as.reverse bs.reverse (by simp [Nat.succ.inj hlen]) ih hd.1

private theorem any_reverse (xs : List Bool) : xs.reverse.any id = xs.any id := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have happ : ∀ u : List Bool, (u ++ [b]).any id = (b || u.any id) := by
      intro u
      induction u with
      | nil => simp [id]
      | cons x xr ihu => simp only [List.cons_append, List.any_cons, ihu, id]; cases x <;> cases b <;> cases xr.any id <;> rfl
    simp only [List.reverse_cons, happ, List.any_cons, id, ih]

private theorem zipWith_or_reverse : ∀ (xs ys : List Bool),
    xs.length = ys.length →
    (List.zipWith or xs ys).reverse = List.zipWith or xs.reverse ys.reverse
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    have ih := zipWith_or_reverse as bs (Nat.succ.inj h)
    have happ : ∀ (u v : List Bool), u.length = v.length →
        List.zipWith or (u ++ [a]) (v ++ [b]) = List.zipWith or u v ++ [a || b] := by
      intro u
      induction u with
      | nil =>
        intro v hv; cases v with | nil => rfl | cons _ _ => cases hv
      | cons x xr ihu =>
        intro v hv; cases v with
        | nil => cases hv
        | cons y yr => simp [ihu yr (Nat.succ.inj hv)]
    simp only [List.zipWith_cons_cons, List.reverse_cons, ih]
    exact (happ as.reverse bs.reverse (by simp [Nat.succ.inj h])).symm

private theorem zipWith_or_comm : ∀ (xs ys : List Bool),
    List.zipWith or xs ys = List.zipWith or ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [Bool.or_comm a b, zipWith_or_comm as bs]

private theorem checkOpsRec_sound (edges : List WEdge) :
    ∀ (d : Nat) (acc1 acc2 accU : List Bool) (nz1 nz2 : Bool)
      (tr1 tr2 trU : MaskTrie) (r1 r2 : List Bool),
      validTrieBounds tr1 d = true →
      validTrieBounds tr2 d = true →
      validTrieBounds trU d = true →
      ((!nz1 && !nz2) = true → tr1 = tr2 ∧ acc1 = acc2) →
      r1.length = d →
      r2.length = d →
      maskDisjoint r1 r2 = true →
      (nz1 || r1.any id) = true →
      (nz2 || r2.any id) = true →
      checkOpsRec edges d acc1 acc2 accU nz1 nz2 tr1 tr2 trU = true →
      let rU := List.zipWith or r1 r2
      trieLookupRev trU rU ≤
        trieLookupRev tr1 r1 + trieLookupRev tr2 r2 +
        extDimEdges edges (rU.reverse ++ accU) *
          crossDimEdges edges (r1.reverse ++ acc1) (r2.reverse ++ acc2)
  | 0, acc1, acc2, accU, nz1, nz2, tr1, tr2, trU, r1, r2,
    _, _, hvU, _, hl1, hl2, _, hnz1, hnz2, hrec => by
    cases r1 with
    | cons _ _ => cases hl1
    | nil =>
      cases r2 with
      | cons _ _ => cases hl2
      | nil =>
        cases trU with
        | branch _ _ _ _ => cases hvU
        | const vU =>
          simp only [List.any_nil, Bool.or_false] at hnz1 hnz2
          unfold checkOpsRec at hrec
          rw [hnz1, hnz2, Bool.true_and, if_pos rfl] at hrec
          simp only [Nat.ble_eq, trieHi] at hrec
          simpa [trieLookupRev, trieLo] using hrec
  | d + 1, acc1, acc2, accU, nz1, nz2, tr1, tr2, trU, r1, r2,
    hv1, hv2, hvU, hsym, hl1, hl2, hdisj, hnz1, hnz2, hrec => by
    cases r1 with
    | nil => cases hl1
    | cons b1 rs1 =>
      cases r2 with
      | nil => cases hl2
      | cons b2 rs2 =>
        have hrs1 : rs1.length = d := Nat.succ.inj hl1
        have hrs2 : rs2.length = d := Nat.succ.inj hl2
        have hlenU : (List.zipWith or (b1 :: rs1) (b2 :: rs2)).length = d + 1 := by simp [hrs1, hrs2]
        simp only [maskDisjoint, Bool.and_eq_true] at hdisj
        rcases hdisj with ⟨hnb12, hdisj_rs⟩
        unfold checkOpsRec at hrec
        by_cases hprune : (nz1 && nz2 && Nat.ble (trieHi trU) (trieLo tr1 + trieLo tr2)) = true
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hprune
          have hU_hi := (trieLookupRev_bounds (d + 1) trU _ hvU hlenU).2
          have h1_lo := (trieLookupRev_bounds (d + 1) tr1 _ hv1 hl1).1
          have h2_lo := (trieLookupRev_bounds (d + 1) tr2 _ hv2 hl2).1
          dsimp only
          omega
        · rw [if_neg hprune] at hrec
          dsimp only at hrec
          rcases Bool.and_eq_true_iff.mp hrec with ⟨hrec12, h_ft_cond⟩
          rcases Bool.and_eq_true_iff.mp hrec12 with ⟨h_ff, h_tf⟩
          have happ : ∀ (b : Bool) (rs acc : List Bool),
              (b :: rs).reverse ++ acc = rs.reverse ++ (b :: acc) := by
            intro b rs acc; simp [List.reverse_cons, List.append_assoc]
          have hvl1 := validTrieBounds_left hv1
          have hvr1 := validTrieBounds_right hv1
          have hvl2 := validTrieBounds_left hv2
          have hvr2 := validTrieBounds_right hv2
          have hvlU := validTrieBounds_left hvU
          have hvrU := validTrieBounds_right hvU
          cases b1 with
          | false =>
            cases b2 with
            | false =>
              simp only [List.any_cons, id, Bool.false_or] at hnz1 hnz2
              have ih := checkOpsRec_sound edges d
                (false :: acc1) (false :: acc2) (false :: accU) nz1 nz2
                (trieLeft tr1) (trieLeft tr2) (trieLeft trU) rs1 rs2
                hvl1 hvl2 hvlU
                (fun hnn => ⟨congrArg trieLeft (hsym hnn).1, congrArg (false :: ·) (hsym hnn).2⟩)
                hrs1 hrs2 hdisj_rs hnz1 hnz2 h_ff
              dsimp only [List.zipWith, Bool.false_or, trieLookupRev, Bool.false_eq_true, ite_false] at ih ⊢
              rw [happ, happ, happ]
              exact ih
            | true =>
              simp only [List.any_cons, id, Bool.false_or] at hnz1
              by_cases hnn : (!nz1 && !nz2) = true
              · obtain ⟨htr_eq, hacc_eq⟩ := hsym hnn
                subst htr_eq; subst hacc_eq
                have hnz1_f : nz1 = false := by cases nz1 <;> cases nz2 <;> first | rfl | cases hnn
                have hnz2_f : nz2 = false := by cases nz1 <;> cases nz2 <;> first | rfl | cases hnn
                subst hnz1_f; subst hnz2_f
                have hdisj_swap : maskDisjoint rs2 rs1 = true := by rw [maskDisjoint_symm]; exact hdisj_rs
                have ih := checkOpsRec_sound edges d
                  (true :: acc1) (false :: acc1) (true :: accU) true false
                  (trieRight tr1) (trieLeft tr1) (trieRight trU) rs2 rs1
                  hvr1 hvl1 hvrU
                  (fun hfalse => by simp at hfalse)
                  hrs2 hrs1 hdisj_swap rfl hnz1 h_tf
                simp only [List.zipWith_cons_cons, Bool.false_or, trieLookupRev,
                  Bool.false_eq_true, ite_false, ite_true] at ih ⊢
                rw [happ, happ, happ]
                rw [zipWith_or_comm rs1 rs2,
                    crossDimEdges_symm edges (rs1.reverse ++ (false :: acc1)) (rs2.reverse ++ (true :: acc1)),
                    Nat.add_comm (trieLookupRev (trieLeft tr1) rs1) (trieLookupRev (trieRight tr1) rs2)]
                exact ih
              · rw [if_neg hnn] at h_ft_cond
                have ih := checkOpsRec_sound edges d
                  (false :: acc1) (true :: acc2) (true :: accU) nz1 true
                  (trieLeft tr1) (trieRight tr2) (trieRight trU) rs1 rs2
                  hvl1 hvr2 hvrU
                  (fun hfalse => by simp at hfalse)
                  hrs1 hrs2 hdisj_rs hnz1 rfl h_ft_cond
                dsimp only [List.zipWith, Bool.false_or, trieLookupRev,
                  Bool.false_eq_true, ite_false, ite_true] at ih ⊢
                rw [happ, happ, happ]
                exact ih
          | true =>
            cases b2 with
            | false =>
              simp only [List.any_cons, id, Bool.false_or] at hnz2
              have ih := checkOpsRec_sound edges d
                (true :: acc1) (false :: acc2) (true :: accU) true nz2
                (trieRight tr1) (trieLeft tr2) (trieRight trU) rs1 rs2
                hvr1 hvl2 hvrU
                (fun hfalse => by simp at hfalse)
                hrs1 hrs2 hdisj_rs rfl hnz2 h_tf
              dsimp only [List.zipWith, Bool.true_or, trieLookupRev,
                Bool.false_eq_true, ite_false, ite_true] at ih ⊢
              rw [happ, happ, happ]
              exact ih
            | true => cases hnb12

/-- Subset-DP contraction-operation lower bound (task: complete contraction of weighted graph edges
    on `n` nodes; comparisonClass: valid binary `ContractionTree` schedules; costMeasure: scalar
    multiplication count `treeOps`) (`FI-10`). -/
theorem opsTrie_sound (n : Nat) (edges : List WEdge) (lb : MaskTrie)
    (hcheck : checkOpsTrie n edges lb = true) :
    ∀ t : ContractionTree, validContractionTree n t = true →
      trieLookup lb (List.replicate n true) ≤ treeOps n edges t := by
  simp only [checkOpsTrie, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hvb, hsing⟩, hrec⟩
  have hsub : ∀ t : ContractionTree, validTreeSubsets n t = true →
      trieLookup lb (treeMask n t) ≤ treeOps n edges t := by
    intro t
    induction t with
    | leaf i =>
      intro hv
      have hilt : i < n := of_decide_eq_true hv
      have h0 := List.all_eq_true.mp hsing i (List.mem_range.mpr hilt)
      simp only [Nat.beq_eq] at h0
      unfold treeMask treeOps
      rw [h0]; exact Nat.le_refl 0
    | merge l r ihl ihr =>
      intro hv
      simp only [validTreeSubsets, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hvl, hvr⟩, hdisj⟩
      have hlen_l := treeMask_length n l
      have hlen_r := treeMask_length n r
      have hstep := checkOpsRec_sound edges n [] [] [] false false lb lb lb
        (treeMask n l).reverse (treeMask n r).reverse hvb hvb hvb
        (fun _ => ⟨rfl, rfl⟩)
        (by simp [hlen_l]) (by simp [hlen_r])
        (maskDisjoint_reverse _ _ (hlen_l.trans hlen_r.symm) hdisj)
        (by rw [any_reverse, validTreeSubsets_nonempty n l hvl]; rfl)
        (by rw [any_reverse, validTreeSubsets_nonempty n r hvr]; rfl)
        hrec
      dsimp only at hstep
      rw [← zipWith_or_reverse _ _ (hlen_l.trans hlen_r.symm)] at hstep
      simp only [List.reverse_reverse, List.append_nil] at hstep
      have hl := ihl hvl
      have hr := ihr hvr
      unfold trieLookup at hl hr ⊢
      change trieLookupRev lb (List.zipWith or (treeMask n l) (treeMask n r)).reverse ≤
        treeOps n edges l + treeOps n edges r +
          extDimEdges edges (List.zipWith or (treeMask n l) (treeMask n r)) *
            crossDimEdges edges (treeMask n l) (treeMask n r)
      omega
  intro t hvt
  simp only [validContractionTree, Bool.and_eq_true] at hvt
  have hmask := maskAllTrue_eq_replicate (treeMask n t) hvt.2
  rw [treeMask_length n t] at hmask
  rw [← hmask]
  exact hsub t hvt.1

private theorem checkPeakRec_sound (edges : List WEdge) :
    ∀ (d : Nat) (accU : List Bool) (nz1 nz2 : Bool)
      (tr1 tr2 trU : MaskTrie) (r1 r2 : List Bool),
      validTrieBounds tr1 d = true →
      validTrieBounds tr2 d = true →
      validTrieBounds trU d = true →
      ((!nz1 && !nz2) = true → tr1 = tr2) →
      r1.length = d →
      r2.length = d →
      maskDisjoint r1 r2 = true →
      (nz1 || r1.any id) = true →
      (nz2 || r2.any id) = true →
      checkPeakRec edges d accU nz1 nz2 tr1 tr2 trU = true →
      let rU := List.zipWith or r1 r2
      trieLookupRev trU rU ≤
        max (max (trieLookupRev tr1 r1) (trieLookupRev tr2 r2))
            (extDimEdges edges (rU.reverse ++ accU))
  | 0, accU, nz1, nz2, tr1, tr2, trU, r1, r2,
    _, _, hvU, _, hl1, hl2, _, hnz1, hnz2, hrec => by
    cases r1 with
    | cons _ _ => cases hl1
    | nil =>
      cases r2 with
      | cons _ _ => cases hl2
      | nil =>
        cases trU with
        | branch _ _ _ _ => cases hvU
        | const vU =>
          simp only [List.any_nil, Bool.or_false] at hnz1 hnz2
          unfold checkPeakRec at hrec
          rw [hnz1, hnz2, Bool.true_and, if_pos rfl] at hrec
          simp only [Nat.ble_eq, trieHi] at hrec
          simpa [trieLookupRev, trieLo] using hrec
  | d + 1, accU, nz1, nz2, tr1, tr2, trU, r1, r2,
    hv1, hv2, hvU, hsym, hl1, hl2, hdisj, hnz1, hnz2, hrec => by
    cases r1 with
    | nil => cases hl1
    | cons b1 rs1 =>
      cases r2 with
      | nil => cases hl2
      | cons b2 rs2 =>
        have hrs1 : rs1.length = d := Nat.succ.inj hl1
        have hrs2 : rs2.length = d := Nat.succ.inj hl2
        have hlenU : (List.zipWith or (b1 :: rs1) (b2 :: rs2)).length = d + 1 := by simp [hrs1, hrs2]
        simp only [maskDisjoint, Bool.and_eq_true] at hdisj
        rcases hdisj with ⟨hnb12, hdisj_rs⟩
        unfold checkPeakRec at hrec
        by_cases hprune : (nz1 && nz2 && Nat.ble (trieHi trU) (max (trieLo tr1) (trieLo tr2))) = true
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hprune
          have hU_hi := (trieLookupRev_bounds (d + 1) trU _ hvU hlenU).2
          have h1_lo := (trieLookupRev_bounds (d + 1) tr1 _ hv1 hl1).1
          have h2_lo := (trieLookupRev_bounds (d + 1) tr2 _ hv2 hl2).1
          have hm12 : max (trieLo tr1) (trieLo tr2) ≤ max (trieLookupRev tr1 (b1 :: rs1)) (trieLookupRev tr2 (b2 :: rs2)) :=
            Nat.max_le.mpr ⟨Nat.le_trans h1_lo (Nat.le_max_left _ _), Nat.le_trans h2_lo (Nat.le_max_right _ _)⟩
          exact Nat.le_trans hU_hi (Nat.le_trans hprune.2 (Nat.le_trans hm12 (Nat.le_max_left _ _)))
        · rw [if_neg hprune] at hrec
          dsimp only at hrec
          rcases Bool.and_eq_true_iff.mp hrec with ⟨hrec12, h_ft_cond⟩
          rcases Bool.and_eq_true_iff.mp hrec12 with ⟨h_ff, h_tf⟩
          have happ : ∀ (b : Bool) (rs acc : List Bool),
              (b :: rs).reverse ++ acc = rs.reverse ++ (b :: acc) := by
            intro b rs acc; simp [List.reverse_cons, List.append_assoc]
          have hvl1 := validTrieBounds_left hv1
          have hvr1 := validTrieBounds_right hv1
          have hvl2 := validTrieBounds_left hv2
          have hvr2 := validTrieBounds_right hv2
          have hvlU := validTrieBounds_left hvU
          have hvrU := validTrieBounds_right hvU
          cases b1 with
          | false =>
            cases b2 with
            | false =>
              simp only [List.any_cons, id, Bool.false_or] at hnz1 hnz2
              have ih := checkPeakRec_sound edges d
                (false :: accU) nz1 nz2 (trieLeft tr1) (trieLeft tr2) (trieLeft trU) rs1 rs2
                hvl1 hvl2 hvlU (fun hnn => congrArg trieLeft (hsym hnn))
                hrs1 hrs2 hdisj_rs hnz1 hnz2 h_ff
              dsimp only [List.zipWith, Bool.false_or, trieLookupRev, Bool.false_eq_true, ite_false] at ih ⊢
              rw [happ]
              exact ih
            | true =>
              simp only [List.any_cons, id, Bool.false_or] at hnz1
              by_cases hnn : (!nz1 && !nz2) = true
              · have htr_eq := hsym hnn; subst htr_eq
                have hnz1_f : nz1 = false := by cases nz1 <;> cases nz2 <;> first | rfl | cases hnn
                have hnz2_f : nz2 = false := by cases nz1 <;> cases nz2 <;> first | rfl | cases hnn
                subst hnz1_f; subst hnz2_f
                have hdisj_swap : maskDisjoint rs2 rs1 = true := by rw [maskDisjoint_symm]; exact hdisj_rs
                have ih := checkPeakRec_sound edges d
                  (true :: accU) true false (trieRight tr1) (trieLeft tr1) (trieRight trU) rs2 rs1
                  hvr1 hvl1 hvrU (fun hfalse => by simp at hfalse)
                  hrs2 hrs1 hdisj_swap rfl hnz1 h_tf
                simp only [List.zipWith_cons_cons, Bool.false_or, trieLookupRev,
                  Bool.false_eq_true, ite_false, ite_true] at ih ⊢
                rw [happ, zipWith_or_comm rs1 rs2,
                    Nat.max_comm (trieLookupRev (trieLeft tr1) rs1) (trieLookupRev (trieRight tr1) rs2)]
                exact ih
              · rw [if_neg hnn] at h_ft_cond
                have ih := checkPeakRec_sound edges d
                  (true :: accU) nz1 true (trieLeft tr1) (trieRight tr2) (trieRight trU) rs1 rs2
                  hvl1 hvr2 hvrU (fun hfalse => by simp at hfalse)
                  hrs1 hrs2 hdisj_rs hnz1 rfl h_ft_cond
                dsimp only [List.zipWith, Bool.false_or, trieLookupRev,
                  Bool.false_eq_true, ite_false, ite_true] at ih ⊢
                rw [happ]
                exact ih
          | true =>
            cases b2 with
            | false =>
              simp only [List.any_cons, id, Bool.false_or] at hnz2
              have ih := checkPeakRec_sound edges d
                (true :: accU) true nz2 (trieRight tr1) (trieLeft tr2) (trieRight trU) rs1 rs2
                hvr1 hvl2 hvrU (fun hfalse => by simp at hfalse)
                hrs1 hrs2 hdisj_rs rfl hnz2 h_tf
              dsimp only [List.zipWith, Bool.true_or, trieLookupRev,
                Bool.false_eq_true, ite_false, ite_true] at ih ⊢
              rw [happ]
              exact ih
            | true => cases hnb12

/-- Subset-DP peak-memory lower bound (task: complete contraction of weighted graph edges on `n`
    nodes; comparisonClass: valid binary `ContractionTree` schedules; costMeasure: peak intermediate
    entry count `treePeak`) (`FI-10`). -/
theorem peakTrie_sound (n : Nat) (edges : List WEdge) (lb : MaskTrie)
    (hcheck : checkPeakTrie n edges lb = true) :
    ∀ t : ContractionTree, validContractionTree n t = true →
      trieLookup lb (List.replicate n true) ≤ treePeak n edges t := by
  simp only [checkPeakTrie, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hvb, hsing⟩, hrec⟩
  have hsub : ∀ t : ContractionTree, validTreeSubsets n t = true →
      trieLookup lb (treeMask n t) ≤ treePeak n edges t := by
    intro t
    induction t with
    | leaf i =>
      intro hv
      have hilt : i < n := of_decide_eq_true hv
      have h0 := List.all_eq_true.mp hsing i (List.mem_range.mpr hilt)
      simp only [Nat.beq_eq] at h0
      unfold treeMask treePeak
      rw [h0]; exact Nat.le_refl 0
    | merge l r ihl ihr =>
      intro hv
      simp only [validTreeSubsets, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hvl, hvr⟩, hdisj⟩
      have hlen_l := treeMask_length n l
      have hlen_r := treeMask_length n r
      have hstep := checkPeakRec_sound edges n [] false false lb lb lb
        (treeMask n l).reverse (treeMask n r).reverse hvb hvb hvb
        (fun _ => rfl)
        (by simp [hlen_l]) (by simp [hlen_r])
        (maskDisjoint_reverse _ _ (hlen_l.trans hlen_r.symm) hdisj)
        (by rw [any_reverse, validTreeSubsets_nonempty n l hvl]; rfl)
        (by rw [any_reverse, validTreeSubsets_nonempty n r hvr]; rfl)
        hrec
      dsimp only at hstep
      rw [← zipWith_or_reverse _ _ (hlen_l.trans hlen_r.symm)] at hstep
      simp only [List.reverse_reverse, List.append_nil] at hstep
      have hl := ihl hvl
      have hr := ihr hvr
      unfold trieLookup at hl hr ⊢
      change trieLookupRev lb (List.zipWith or (treeMask n l) (treeMask n r)).reverse ≤
        max (max (treePeak n edges l) (treePeak n edges r))
            (extDimEdges edges (List.zipWith or (treeMask n l) (treeMask n r)))
      have hm12 : max (trieLookupRev lb (treeMask n l).reverse) (trieLookupRev lb (treeMask n r).reverse) ≤
          max (treePeak n edges l) (treePeak n edges r) :=
        Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _), Nat.le_trans hr (Nat.le_max_right _ _)⟩
      have hm_all : max (max (trieLookupRev lb (treeMask n l).reverse) (trieLookupRev lb (treeMask n r).reverse))
          (extDimEdges edges (List.zipWith or (treeMask n l) (treeMask n r))) ≤
          max (max (treePeak n edges l) (treePeak n edges r))
              (extDimEdges edges (List.zipWith or (treeMask n l) (treeMask n r))) :=
        Nat.max_le.mpr ⟨Nat.le_trans hm12 (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
      exact Nat.le_trans hstep hm_all
  intro t hvt
  simp only [validContractionTree, Bool.and_eq_true] at hvt
  have hmask := maskAllTrue_eq_replicate (treeMask n t) hvt.2
  rw [treeMask_length n t] at hmask
  rw [← hmask]
  exact hsub t hvt.1

def framed64OpsTrie : MaskTrie :=
  (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 1073741824 (.const 0) (.branch 0 1073741824 (.const 0) (.const 1073741824))) (.branch 0 2751496192 (.branch 0 1073741824 (.const 0) (.const 1073741824)) (.branch 134217728 2751496192 (.const 134217728) (.const 2751496192)))) (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 134217728 (.const 0) (.const 134217728)) (.branch 1073741824 2751496192 (.const 1073741824) (.const 2751496192))) (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.const 1073741824) (.const 2751496192)) (.const 2751496192)))) (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 301989888 (.branch 0 33554432 (.const 0) (.const 33554432)) (.branch 33554432 301989888 (.const 33554432) (.const 301989888))) (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192)) (.branch 2181038080 2751496192 (.const 2181038080) (.const 2751496192)))) (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.branch 2147483648 2181038080 (.const 2147483648) (.const 2181038080)) (.const 2751496192)) (.const 2751496192)))) (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2147483648 (.const 0) (.const 2147483648)) (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192))) (.branch 33554432 2751496192 (.branch 33554432 2751496192 (.const 33554432) (.const 2751496192)) (.branch 2181038080 2751496192 (.const 2181038080) (.const 2751496192)))) (.branch 33554432 2751496192 (.branch 33554432 2751496192 (.branch 33554432 2181038080 (.const 33554432) (.const 2181038080)) (.const 2751496192)) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.const 301989888) (.const 2751496192)) (.const 2751496192)))) (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.const 1073741824) (.const 2751496192)) (.const 2751496192)) (.const 2751496192)) (.const 2751496192)))) (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 33554432 (.const 0) (.const 33554432)) (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192))) (.branch 33554432 2751496192 (.branch 33554432 301989888 (.const 33554432) (.const 301989888)) (.branch 2181038080 2751496192 (.const 2181038080) (.const 2751496192)))) (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.branch 2147483648 2181038080 (.const 2147483648) (.const 2181038080)) (.const 2751496192)) (.const 2751496192))) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 301989888 2147483648 (.const 2147483648) (.const 301989888)) (.branch 1375731712 2751496192 (.const 2751496192) (.const 1375731712))) (.branch 1375731712 2751496192 (.branch 1375731712 2751496192 (.const 2751496192) (.const 1375731712)) (.branch 2449473536 2751496192 (.const 2751496192) (.const 2449473536)))) (.const 2751496192))) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192)) (.const 2751496192)) (.branch 301989888 2751496192 (.branch 301989888 1375731712 (.const 301989888) (.const 1375731712)) (.const 2751496192))) (.branch 1375731712 2751496192 (.const 2751496192) (.branch 1375731712 2751496192 (.branch 1375731712 2449473536 (.const 1375731712) (.const 2449473536)) (.const 2751496192)))) (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.const 2751496192) (.const 2483027968)) (.branch 2717908992 2751496192 (.const 2751496192) (.const 2717908992)))) (.branch 2717908992 2751496192 (.const 2751496192) (.branch 2717908992 2751496192 (.branch 2717908992 2751496192 (.const 2751496192) (.const 2717908992)) (.branch 2751463424 2751496192 (.const 2751496192) (.const 2751463424)))))))) (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2751496192 (.branch 0 2147483648 (.const 0) (.const 2147483648)) (.branch 33554432 2751496192 (.const 33554432) (.const 2751496192))) (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192)) (.branch 2181038080 2751496192 (.const 2181038080) (.const 2751496192)))) (.branch 33554432 2751496192 (.branch 33554432 2751496192 (.branch 33554432 2181038080 (.const 33554432) (.const 2181038080)) (.branch 301989888 2751496192 (.const 301989888) (.const 2751496192))) (.const 2751496192))) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192)) (.branch 301989888 1375731712 (.const 301989888) (.const 1375731712))) (.const 2751496192)) (.branch 1375731712 2751496192 (.branch 1375731712 2751496192 (.const 2751496192) (.branch 1375731712 2449473536 (.const 1375731712) (.const 2449473536))) (.const 2751496192)))) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.branch 2147483648 2751496192 (.const 2147483648) (.const 2751496192)) (.const 2751496192)) (.const 2751496192)) (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.branch 301989888 2751496192 (.const 301989888) (.const 2751496192)) (.branch 1375731712 2751496192 (.const 1375731712) (.const 2751496192))) (.branch 1375731712 2751496192 (.branch 1375731712 2751496192 (.const 1375731712) (.const 2751496192)) (.branch 2449473536 2751496192 (.const 2449473536) (.const 2751496192))))) (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2717908992 (.const 2483027968) (.const 2717908992))) (.branch 2717908992 2751496192 (.const 2751496192) (.branch 2717908992 2751463424 (.const 2717908992) (.const 2751463424))))))) (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.branch 1073741824 2751496192 (.const 1073741824) (.const 2751496192)) (.const 2751496192)) (.const 2751496192)) (.const 2751496192)) (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2751496192 (.const 2751496192) (.const 2483027968))) (.branch 2717908992 2751496192 (.const 2751496192) (.branch 2717908992 2751496192 (.const 2751496192) (.const 2717908992)))) (.branch 2717908992 2751496192 (.branch 2717908992 2751496192 (.const 2751496192) (.branch 2717908992 2751496192 (.const 2751496192) (.const 2717908992))) (.branch 2751463424 2751496192 (.const 2751496192) (.branch 2751463424 2751496192 (.const 2751496192) (.const 2751463424)))))) (.branch 2483027968 2751496192 (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2751496192 (.const 2751496192) (.branch 2483027968 2751463424 (.branch 2483027968 2717908992 (.const 2483027968) (.const 2717908992)) (.branch 2717908992 2751463424 (.const 2717908992) (.const 2751463424))))) (.branch 2751463424 2751496192 (.branch 2751463424 2751496192 (.const 2751496192) (.branch 2751463424 2751496192 (.const 2751496192) (.branch 2751463424 2751496192 (.const 2751496192) (.const 2751463424)))) (.branch 2751463424 2751496192 (.branch 2751463424 2751496192 (.const 2751496192) (.branch 2751463424 2751496192 (.const 2751496192) (.const 2751463424))) (.branch 2751463424 2751496192 (.branch 2751463424 2751496192 (.const 2751496192) (.const 2751463424)) (.branch 2751463424 2751496192 (.const 2751463424) (.const 2751496192)))))))))

def framed64PeakTrie : MaskTrie :=
  (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.const 0) (.branch 0 4194304 (.const 0) (.const 4194304))) (.branch 0 4194304 (.branch 0 4194304 (.const 0) (.const 4194304)) (.const 4194304))) (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.const 0) (.const 4194304)) (.const 4194304)) (.const 4194304))) (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 524288 (.const 0) (.const 524288)) (.branch 524288 4194304 (.const 524288) (.const 4194304))) (.const 4194304)) (.const 4194304))) (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.const 0) (.const 4194304)) (.const 4194304)) (.branch 524288 4194304 (.branch 524288 4194304 (.const 524288) (.const 4194304)) (.const 4194304))) (.branch 524288 4194304 (.branch 524288 4194304 (.branch 524288 4194304 (.const 524288) (.const 4194304)) (.const 4194304)) (.const 4194304))) (.const 4194304))) (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 524288 (.const 0) (.const 524288)) (.const 4194304)) (.branch 524288 4194304 (.branch 524288 4194304 (.const 524288) (.const 4194304)) (.const 4194304))) (.const 4194304)) (.branch 2097152 4194304 (.branch 2097152 4194304 (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 4194304) (.const 2097152)) (.const 4194304)) (.const 4194304)) (.const 4194304))) (.branch 2097152 4194304 (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 4194304) (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 2097152) (.const 4194304)) (.const 4194304))) (.const 4194304)) (.const 4194304)))) (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.branch 0 4194304 (.const 0) (.const 4194304)) (.branch 524288 4194304 (.const 524288) (.const 4194304))) (.const 4194304)) (.branch 524288 4194304 (.branch 524288 4194304 (.branch 524288 4194304 (.const 524288) (.const 4194304)) (.const 4194304)) (.const 4194304))) (.branch 2097152 4194304 (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 4194304) (.branch 2097152 4194304 (.const 2097152) (.const 4194304))) (.const 4194304)) (.const 4194304))) (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 4194304) (.branch 2097152 4194304 (.branch 2097152 4194304 (.branch 2097152 4194304 (.const 2097152) (.const 4194304)) (.const 4194304)) (.const 4194304))) (.const 4194304))) (.const 4194304)))

def framed32OpsTrie : MaskTrie :=
  (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 67108864 (.const 0) (.branch 0 67108864 (.const 0) (.const 67108864))) (.branch 0 343941120 (.branch 0 67108864 (.const 0) (.const 67108864)) (.branch 8388608 343941120 (.const 8388608) (.const 343941120)))) (.branch 0 343941120 (.branch 0 343941120 (.branch 0 8388608 (.const 0) (.const 8388608)) (.branch 67108864 343941120 (.const 67108864) (.const 343941120))) (.branch 67108864 343941120 (.branch 67108864 343941120 (.const 67108864) (.const 343941120)) (.const 343941120)))) (.branch 0 343941120 (.branch 0 343941120 (.branch 0 37748736 (.branch 0 4194304 (.const 0) (.const 4194304)) (.branch 4194304 37748736 (.const 4194304) (.const 37748736))) (.branch 134217728 343941120 (.branch 134217728 343941120 (.const 134217728) (.const 343941120)) (.branch 138412032 343941120 (.const 138412032) (.const 343941120)))) (.branch 134217728 343941120 (.branch 134217728 343941120 (.branch 134217728 138412032 (.const 134217728) (.const 138412032)) (.const 343941120)) (.const 343941120)))) (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 134217728 (.const 0) (.const 134217728)) (.branch 134217728 343941120 (.const 134217728) (.const 343941120))) (.branch 4194304 343941120 (.branch 4194304 343941120 (.const 4194304) (.const 343941120)) (.branch 138412032 343941120 (.const 138412032) (.const 343941120)))) (.branch 4194304 343941120 (.branch 4194304 343941120 (.branch 4194304 138412032 (.const 4194304) (.const 138412032)) (.const 343941120)) (.branch 37748736 343941120 (.branch 37748736 343941120 (.const 37748736) (.const 343941120)) (.const 343941120)))) (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.const 67108864) (.const 343941120)) (.const 343941120)) (.const 343941120)) (.const 343941120)))) (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 4194304 (.const 0) (.const 4194304)) (.branch 134217728 343941120 (.const 134217728) (.const 343941120))) (.branch 4194304 343941120 (.branch 4194304 37748736 (.const 4194304) (.const 37748736)) (.branch 138412032 343941120 (.const 138412032) (.const 343941120)))) (.branch 134217728 343941120 (.branch 134217728 343941120 (.branch 134217728 138412032 (.const 134217728) (.const 138412032)) (.const 343941120)) (.const 343941120))) (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 37748736 134217728 (.const 134217728) (.const 37748736)) (.branch 171966464 343941120 (.const 343941120) (.const 171966464))) (.branch 171966464 343941120 (.branch 171966464 343941120 (.const 343941120) (.const 171966464)) (.branch 306184192 343941120 (.const 343941120) (.const 306184192)))) (.const 343941120))) (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 134217728 343941120 (.branch 134217728 343941120 (.const 134217728) (.const 343941120)) (.const 343941120)) (.branch 37748736 343941120 (.branch 37748736 171966464 (.const 37748736) (.const 171966464)) (.const 343941120))) (.branch 171966464 343941120 (.const 343941120) (.branch 171966464 343941120 (.branch 171966464 306184192 (.const 171966464) (.const 306184192)) (.const 343941120)))) (.branch 310378496 343941120 (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 343941120 (.branch 310378496 343941120 (.const 343941120) (.const 310378496)) (.branch 339738624 343941120 (.const 343941120) (.const 339738624)))) (.branch 339738624 343941120 (.const 343941120) (.branch 339738624 343941120 (.branch 339738624 343941120 (.const 343941120) (.const 339738624)) (.branch 343932928 343941120 (.const 343941120) (.const 343932928)))))))) (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 343941120 (.branch 0 134217728 (.const 0) (.const 134217728)) (.branch 4194304 343941120 (.const 4194304) (.const 343941120))) (.branch 134217728 343941120 (.branch 134217728 343941120 (.const 134217728) (.const 343941120)) (.branch 138412032 343941120 (.const 138412032) (.const 343941120)))) (.branch 4194304 343941120 (.branch 4194304 343941120 (.branch 4194304 138412032 (.const 4194304) (.const 138412032)) (.branch 37748736 343941120 (.const 37748736) (.const 343941120))) (.const 343941120))) (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 134217728 343941120 (.const 134217728) (.const 343941120)) (.branch 37748736 171966464 (.const 37748736) (.const 171966464))) (.const 343941120)) (.branch 171966464 343941120 (.branch 171966464 343941120 (.const 343941120) (.branch 171966464 306184192 (.const 171966464) (.const 306184192))) (.const 343941120)))) (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 134217728 343941120 (.branch 134217728 343941120 (.branch 134217728 343941120 (.const 134217728) (.const 343941120)) (.const 343941120)) (.const 343941120)) (.branch 37748736 343941120 (.branch 37748736 343941120 (.branch 37748736 343941120 (.const 37748736) (.const 343941120)) (.branch 171966464 343941120 (.const 171966464) (.const 343941120))) (.branch 171966464 343941120 (.branch 171966464 343941120 (.const 171966464) (.const 343941120)) (.branch 306184192 343941120 (.const 306184192) (.const 343941120))))) (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 343941120 (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 339738624 (.const 310378496) (.const 339738624))) (.branch 339738624 343941120 (.const 343941120) (.branch 339738624 343932928 (.const 339738624) (.const 343932928))))))) (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.branch 67108864 343941120 (.const 67108864) (.const 343941120)) (.const 343941120)) (.const 343941120)) (.const 343941120)) (.branch 310378496 343941120 (.branch 310378496 343941120 (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 343941120 (.const 343941120) (.const 310378496))) (.branch 339738624 343941120 (.const 343941120) (.branch 339738624 343941120 (.const 343941120) (.const 339738624)))) (.branch 339738624 343941120 (.branch 339738624 343941120 (.const 343941120) (.branch 339738624 343941120 (.const 343941120) (.const 339738624))) (.branch 343932928 343941120 (.const 343941120) (.branch 343932928 343941120 (.const 343941120) (.const 343932928)))))) (.branch 310378496 343941120 (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 343941120 (.const 343941120) (.branch 310378496 343932928 (.branch 310378496 339738624 (.const 310378496) (.const 339738624)) (.branch 339738624 343932928 (.const 339738624) (.const 343932928))))) (.branch 343932928 343941120 (.branch 343932928 343941120 (.const 343941120) (.branch 343932928 343941120 (.const 343941120) (.branch 343932928 343941120 (.const 343941120) (.const 343932928)))) (.branch 343932928 343941120 (.branch 343932928 343941120 (.const 343941120) (.branch 343932928 343941120 (.const 343941120) (.const 343932928))) (.branch 343932928 343941120 (.branch 343932928 343941120 (.const 343941120) (.const 343932928)) (.branch 343932928 343941120 (.const 343932928) (.const 343941120)))))))))

def framed32PeakTrie : MaskTrie :=
  (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.const 0) (.branch 0 1048576 (.const 0) (.const 1048576))) (.branch 0 1048576 (.branch 0 1048576 (.const 0) (.const 1048576)) (.const 1048576))) (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.const 0) (.const 1048576)) (.const 1048576)) (.const 1048576))) (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 131072 (.const 0) (.const 131072)) (.branch 131072 1048576 (.const 131072) (.const 1048576))) (.const 1048576)) (.const 1048576))) (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.const 0) (.const 1048576)) (.const 1048576)) (.branch 131072 1048576 (.branch 131072 1048576 (.const 131072) (.const 1048576)) (.const 1048576))) (.branch 131072 1048576 (.branch 131072 1048576 (.branch 131072 1048576 (.const 131072) (.const 1048576)) (.const 1048576)) (.const 1048576))) (.const 1048576))) (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 131072 (.const 0) (.const 131072)) (.const 1048576)) (.branch 131072 1048576 (.branch 131072 1048576 (.const 131072) (.const 1048576)) (.const 1048576))) (.const 1048576)) (.branch 524288 1048576 (.branch 524288 1048576 (.branch 524288 1048576 (.branch 524288 1048576 (.const 1048576) (.const 524288)) (.const 1048576)) (.const 1048576)) (.const 1048576))) (.branch 524288 1048576 (.branch 524288 1048576 (.branch 524288 1048576 (.const 1048576) (.branch 524288 1048576 (.branch 524288 1048576 (.const 524288) (.const 1048576)) (.const 1048576))) (.const 1048576)) (.const 1048576)))) (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.branch 0 1048576 (.const 0) (.const 1048576)) (.branch 131072 1048576 (.const 131072) (.const 1048576))) (.const 1048576)) (.branch 131072 1048576 (.branch 131072 1048576 (.branch 131072 1048576 (.const 131072) (.const 1048576)) (.const 1048576)) (.const 1048576))) (.branch 524288 1048576 (.branch 524288 1048576 (.branch 524288 1048576 (.const 1048576) (.branch 524288 1048576 (.const 524288) (.const 1048576))) (.const 1048576)) (.const 1048576))) (.branch 524288 1048576 (.branch 524288 1048576 (.const 1048576) (.branch 524288 1048576 (.branch 524288 1048576 (.branch 524288 1048576 (.const 524288) (.const 1048576)) (.const 1048576)) (.const 1048576))) (.const 1048576))) (.const 1048576)))

def framed128OpsTrie : MaskTrie :=
  (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 17179869184 (.const 0) (.branch 0 17179869184 (.const 0) (.const 17179869184))) (.branch 0 1260573032448 (.branch 0 17179869184 (.const 0) (.const 17179869184)) (.branch 2147483648 1260573032448 (.const 2147483648) (.const 1260573032448)))) (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 2147483648 (.const 0) (.const 2147483648)) (.branch 17179869184 1260573032448 (.const 17179869184) (.const 1260573032448))) (.branch 17179869184 1260573032448 (.branch 17179869184 1260573032448 (.const 17179869184) (.const 1260573032448)) (.const 1260573032448)))) (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 19327352832 (.branch 0 2147483648 (.const 0) (.const 2147483648)) (.branch 2147483648 19327352832 (.const 2147483648) (.const 19327352832))) (.branch 274877906944 1260573032448 (.branch 274877906944 1260573032448 (.const 274877906944) (.const 1260573032448)) (.branch 277025390592 1260573032448 (.const 277025390592) (.const 1260573032448)))) (.branch 274877906944 1260573032448 (.branch 274877906944 1260573032448 (.branch 274877906944 277025390592 (.const 274877906944) (.const 277025390592)) (.const 1260573032448)) (.const 1260573032448)))) (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 274877906944 (.const 0) (.const 274877906944)) (.branch 274877906944 1260573032448 (.const 274877906944) (.const 1260573032448))) (.branch 2147483648 1260573032448 (.branch 2147483648 1260573032448 (.const 2147483648) (.const 1260573032448)) (.branch 277025390592 1260573032448 (.const 277025390592) (.const 1260573032448)))) (.branch 2147483648 1260573032448 (.branch 2147483648 1260573032448 (.branch 2147483648 277025390592 (.const 2147483648) (.const 277025390592)) (.const 1260573032448)) (.branch 19327352832 1260573032448 (.branch 19327352832 1260573032448 (.const 19327352832) (.const 1260573032448)) (.const 1260573032448)))) (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1101659111424 (.const 137438953472) (.const 1101659111424)) (.branch 1101659111424 1260573032448 (.const 1101659111424) (.const 1260573032448))) (.branch 1101659111424 1260573032448 (.branch 1101659111424 1260573032448 (.const 1101659111424) (.const 1260573032448)) (.branch 1103806595072 1260573032448 (.const 1103806595072) (.const 1260573032448)))) (.branch 1101659111424 1260573032448 (.branch 1101659111424 1260573032448 (.branch 1101659111424 1103806595072 (.const 1101659111424) (.const 1103806595072)) (.const 1260573032448)) (.const 1260573032448))))) (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 2147483648 (.const 0) (.const 2147483648)) (.branch 274877906944 1260573032448 (.const 274877906944) (.const 1260573032448))) (.branch 2147483648 1260573032448 (.branch 2147483648 19327352832 (.const 2147483648) (.const 19327352832)) (.branch 277025390592 1260573032448 (.const 277025390592) (.const 1260573032448)))) (.branch 274877906944 1260573032448 (.branch 274877906944 1260573032448 (.branch 274877906944 277025390592 (.const 274877906944) (.const 277025390592)) (.const 1260573032448)) (.const 1260573032448))) (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.const 1260573032448) (.const 139586437120)) (.branch 689342251008 1260573032448 (.const 1260573032448) (.const 689342251008))) (.branch 689342251008 1260573032448 (.branch 689342251008 1260573032448 (.const 1260573032448) (.const 689342251008)) (.branch 1120986464256 1260573032448 (.const 1260573032448) (.const 1120986464256)))) (.const 1260573032448))) (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.const 1260573032448) (.branch 139586437120 1260573032448 (.branch 139586437120 689342251008 (.const 139586437120) (.const 689342251008)) (.const 1260573032448))) (.branch 689342251008 1260573032448 (.const 1260573032448) (.branch 689342251008 1260573032448 (.branch 689342251008 1120986464256 (.const 689342251008) (.const 1120986464256)) (.const 1260573032448)))) (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.const 1260573032448) (.const 1241245548544)) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.const 1258425417728)))) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.branch 1258425417728 1260573032448 (.branch 1258425417728 1260573032448 (.const 1260573032448) (.const 1258425417728)) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.const 1260572901376)))))))) (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 1260573032448 (.branch 0 274877906944 (.const 0) (.const 274877906944)) (.branch 2147483648 1260573032448 (.const 2147483648) (.const 1260573032448))) (.branch 274877906944 1260573032448 (.branch 274877906944 1260573032448 (.const 274877906944) (.const 1260573032448)) (.branch 277025390592 1260573032448 (.const 277025390592) (.const 1260573032448)))) (.branch 2147483648 1260573032448 (.branch 2147483648 1260573032448 (.branch 2147483648 277025390592 (.const 2147483648) (.const 277025390592)) (.branch 19327352832 1260573032448 (.const 19327352832) (.const 1260573032448))) (.const 1260573032448))) (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.const 1260573032448) (.branch 139586437120 689342251008 (.const 139586437120) (.const 689342251008))) (.const 1260573032448)) (.branch 689342251008 1260573032448 (.branch 689342251008 1260573032448 (.const 1260573032448) (.branch 689342251008 1120986464256 (.const 689342251008) (.const 1120986464256))) (.const 1260573032448)))) (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.const 1260573032448) (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.branch 139586437120 1260573032448 (.const 139586437120) (.const 1260573032448)) (.branch 689342251008 1260573032448 (.const 689342251008) (.const 1260573032448))) (.branch 689342251008 1260573032448 (.branch 689342251008 1260573032448 (.const 689342251008) (.const 1260573032448)) (.branch 1120986464256 1260573032448 (.const 1120986464256) (.const 1260573032448))))) (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1258425417728 (.const 1241245548544) (.const 1258425417728))) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.branch 1258425417728 1260572901376 (.const 1258425417728) (.const 1260572901376))))))) (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1260573032448 (.branch 137438953472 1101659111424 (.const 137438953472) (.const 1101659111424)) (.branch 1101659111424 1260573032448 (.const 1101659111424) (.const 1260573032448))) (.branch 1101659111424 1260573032448 (.branch 1101659111424 1260573032448 (.const 1101659111424) (.const 1260573032448)) (.branch 1103806595072 1260573032448 (.const 1103806595072) (.const 1260573032448)))) (.branch 1101659111424 1260573032448 (.branch 1101659111424 1260573032448 (.branch 1101659111424 1103806595072 (.const 1101659111424) (.const 1103806595072)) (.const 1260573032448)) (.const 1260573032448))) (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1260573032448 (.const 1260573032448) (.const 1241245548544))) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.const 1258425417728)))) (.branch 1258425417728 1260573032448 (.branch 1258425417728 1260573032448 (.const 1260573032448) (.branch 1258425417728 1260573032448 (.const 1260573032448) (.const 1258425417728))) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.const 1260572901376)))))) (.branch 1241245548544 1260573032448 (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1260573032448 (.const 1260573032448) (.branch 1241245548544 1260572901376 (.branch 1241245548544 1258425417728 (.const 1241245548544) (.const 1258425417728)) (.branch 1258425417728 1260572901376 (.const 1258425417728) (.const 1260572901376))))) (.branch 1260572901376 1260573032448 (.branch 1260572901376 1260573032448 (.const 1260573032448) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.const 1260572901376)))) (.branch 1260572901376 1260573032448 (.branch 1260572901376 1260573032448 (.const 1260573032448) (.branch 1260572901376 1260573032448 (.const 1260573032448) (.const 1260572901376))) (.branch 1260572901376 1260573032448 (.branch 1260572901376 1260573032448 (.const 1260573032448) (.const 1260572901376)) (.branch 1260572901376 1260573032448 (.const 1260572901376) (.const 1260573032448)))))))))

def framed32_2OpsTrie : MaskTrie :=
  (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 67108864 (.const 0) (.branch 0 67108864 (.const 0) (.const 67108864))) (.branch 0 88088576 (.branch 0 67108864 (.const 0) (.const 67108864)) (.branch 8388608 88088576 (.const 8388608) (.const 88088576)))) (.branch 0 88088576 (.branch 0 88088576 (.branch 0 8388608 (.const 0) (.const 8388608)) (.branch 67108864 88088576 (.const 67108864) (.const 88088576))) (.branch 67108864 88088576 (.branch 67108864 88088576 (.const 67108864) (.const 88088576)) (.const 88088576)))) (.branch 0 88088576 (.branch 0 88088576 (.branch 0 18874368 (.branch 0 2097152 (.const 0) (.const 2097152)) (.branch 2097152 18874368 (.const 2097152) (.const 18874368))) (.branch 67108864 88088576 (.branch 67108864 88088576 (.const 67108864) (.const 88088576)) (.branch 69206016 88088576 (.const 69206016) (.const 88088576)))) (.branch 67108864 88088576 (.branch 67108864 88088576 (.branch 67108864 69206016 (.const 67108864) (.const 69206016)) (.const 88088576)) (.const 88088576)))) (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 67108864 (.const 0) (.const 67108864)) (.branch 67108864 88088576 (.const 67108864) (.const 88088576))) (.branch 2097152 88088576 (.branch 2097152 88088576 (.const 2097152) (.const 88088576)) (.branch 69206016 88088576 (.const 69206016) (.const 88088576)))) (.branch 2097152 88088576 (.branch 2097152 88088576 (.branch 2097152 69206016 (.const 2097152) (.const 69206016)) (.const 88088576)) (.branch 18874368 88088576 (.branch 18874368 88088576 (.const 18874368) (.const 88088576)) (.const 88088576)))) (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.const 33554432) (.const 88088576)) (.const 88088576)) (.const 88088576)) (.const 88088576)))) (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 2097152 (.const 0) (.const 2097152)) (.branch 67108864 88088576 (.const 67108864) (.const 88088576))) (.branch 2097152 88088576 (.branch 2097152 18874368 (.const 2097152) (.const 18874368)) (.branch 69206016 88088576 (.const 69206016) (.const 88088576)))) (.branch 67108864 88088576 (.branch 67108864 88088576 (.branch 67108864 69206016 (.const 67108864) (.const 69206016)) (.const 88088576)) (.const 88088576))) (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 10485760 33554432 (.const 33554432) (.const 10485760)) (.branch 44040192 88088576 (.const 88088576) (.const 44040192))) (.branch 44040192 88088576 (.branch 44040192 88088576 (.const 88088576) (.const 44040192)) (.branch 77594624 88088576 (.const 88088576) (.const 77594624)))) (.const 88088576))) (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.const 33554432) (.const 88088576)) (.const 88088576)) (.branch 10485760 88088576 (.branch 10485760 44040192 (.const 10485760) (.const 44040192)) (.const 88088576))) (.branch 44040192 88088576 (.const 88088576) (.branch 44040192 88088576 (.branch 44040192 77594624 (.const 44040192) (.const 77594624)) (.const 88088576)))) (.branch 79691776 88088576 (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 88088576 (.branch 79691776 88088576 (.const 88088576) (.const 79691776)) (.branch 85983232 88088576 (.const 88088576) (.const 85983232)))) (.branch 85983232 88088576 (.const 88088576) (.branch 85983232 88088576 (.branch 85983232 88088576 (.const 88088576) (.const 85983232)) (.branch 88080384 88088576 (.const 88088576) (.const 88080384)))))))) (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 88088576 (.branch 0 67108864 (.const 0) (.const 67108864)) (.branch 2097152 88088576 (.const 2097152) (.const 88088576))) (.branch 67108864 88088576 (.branch 67108864 88088576 (.const 67108864) (.const 88088576)) (.branch 69206016 88088576 (.const 69206016) (.const 88088576)))) (.branch 2097152 88088576 (.branch 2097152 88088576 (.branch 2097152 69206016 (.const 2097152) (.const 69206016)) (.branch 18874368 88088576 (.const 18874368) (.const 88088576))) (.const 88088576))) (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 33554432 88088576 (.const 33554432) (.const 88088576)) (.branch 10485760 44040192 (.const 10485760) (.const 44040192))) (.const 88088576)) (.branch 44040192 88088576 (.branch 44040192 88088576 (.const 88088576) (.branch 44040192 77594624 (.const 44040192) (.const 77594624))) (.const 88088576)))) (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.const 33554432) (.const 88088576)) (.const 88088576)) (.const 88088576)) (.branch 10485760 88088576 (.branch 10485760 88088576 (.branch 10485760 88088576 (.const 10485760) (.const 88088576)) (.branch 44040192 88088576 (.const 44040192) (.const 88088576))) (.branch 44040192 88088576 (.branch 44040192 88088576 (.const 44040192) (.const 88088576)) (.branch 77594624 88088576 (.const 77594624) (.const 88088576))))) (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 88088576 (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 85983232 (.const 79691776) (.const 85983232))) (.branch 85983232 88088576 (.const 88088576) (.branch 85983232 88080384 (.const 85983232) (.const 88080384))))))) (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.branch 33554432 88088576 (.const 33554432) (.const 88088576)) (.const 88088576)) (.const 88088576)) (.const 88088576)) (.branch 79691776 88088576 (.branch 79691776 88088576 (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 88088576 (.const 88088576) (.const 79691776))) (.branch 85983232 88088576 (.const 88088576) (.branch 85983232 88088576 (.const 88088576) (.const 85983232)))) (.branch 85983232 88088576 (.branch 85983232 88088576 (.const 88088576) (.branch 85983232 88088576 (.const 88088576) (.const 85983232))) (.branch 88080384 88088576 (.const 88088576) (.branch 88080384 88088576 (.const 88088576) (.const 88080384)))))) (.branch 79691776 88088576 (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 88088576 (.const 88088576) (.branch 79691776 88080384 (.branch 79691776 85983232 (.const 79691776) (.const 85983232)) (.branch 85983232 88080384 (.const 85983232) (.const 88080384))))) (.branch 88080384 88088576 (.branch 88080384 88088576 (.const 88088576) (.branch 88080384 88088576 (.const 88088576) (.branch 88080384 88088576 (.const 88088576) (.const 88080384)))) (.branch 88080384 88088576 (.branch 88080384 88088576 (.const 88088576) (.branch 88080384 88088576 (.const 88088576) (.const 88080384))) (.branch 88080384 88088576 (.branch 88080384 88088576 (.const 88088576) (.const 88080384)) (.branch 88080384 88088576 (.const 88080384) (.const 88088576)))))))))

def framed32_2PeakTrie : MaskTrie :=
  (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.const 0) (.branch 0 524288 (.const 0) (.const 524288))) (.branch 0 524288 (.branch 0 524288 (.const 0) (.const 524288)) (.const 524288))) (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.const 0) (.const 524288)) (.const 524288)) (.const 524288))) (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 65536 (.const 0) (.const 65536)) (.branch 65536 524288 (.const 65536) (.const 524288))) (.const 524288)) (.const 524288))) (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.const 0) (.const 524288)) (.const 524288)) (.branch 65536 524288 (.branch 65536 524288 (.const 65536) (.const 524288)) (.const 524288))) (.branch 65536 524288 (.branch 65536 524288 (.branch 65536 524288 (.const 65536) (.const 524288)) (.const 524288)) (.const 524288))) (.const 524288))) (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 65536 (.const 0) (.const 65536)) (.const 524288)) (.branch 65536 524288 (.branch 65536 524288 (.const 65536) (.const 524288)) (.const 524288))) (.const 524288)) (.branch 131072 524288 (.branch 131072 524288 (.branch 131072 524288 (.branch 131072 524288 (.const 524288) (.const 131072)) (.const 524288)) (.const 524288)) (.const 524288))) (.branch 131072 524288 (.branch 131072 524288 (.branch 131072 524288 (.const 524288) (.branch 131072 524288 (.branch 131072 524288 (.const 131072) (.const 524288)) (.const 524288))) (.const 524288)) (.const 524288)))) (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.branch 0 524288 (.const 0) (.const 524288)) (.branch 65536 524288 (.const 65536) (.const 524288))) (.const 524288)) (.branch 65536 524288 (.branch 65536 524288 (.branch 65536 524288 (.const 65536) (.const 524288)) (.const 524288)) (.const 524288))) (.branch 131072 524288 (.branch 131072 524288 (.branch 131072 524288 (.const 524288) (.branch 131072 524288 (.const 131072) (.const 524288))) (.const 524288)) (.const 524288))) (.branch 131072 524288 (.branch 131072 524288 (.const 524288) (.branch 131072 524288 (.branch 131072 524288 (.branch 131072 524288 (.const 131072) (.const 524288)) (.const 524288)) (.const 524288))) (.const 524288))) (.const 524288)))

def ladder1ROpsTrie : MaskTrie :=
  (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 4608 (.branch 0 512 (.const 0) (.branch 0 512 (.const 0) (.const 512))) (.branch 0 4608 (.branch 0 512 (.const 0) (.const 512)) (.branch 1024 4608 (.const 1024) (.const 4608)))) (.branch 0 5152 (.branch 0 4608 (.branch 0 1024 (.const 0) (.const 1024)) (.branch 512 4608 (.const 512) (.const 4608))) (.branch 512 5152 (.branch 512 4608 (.const 512) (.const 4608)) (.branch 4608 5152 (.const 4608) (.const 5152))))) (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 2048 (.const 0) (.const 2048)) (.const 5152)) (.branch 2048 5152 (.branch 2048 2560 (.const 2048) (.const 2560)) (.branch 3072 5152 (.const 5152) (.const 3072)))) (.branch 3072 5152 (.const 5152) (.branch 3072 5152 (.branch 3072 5152 (.const 5152) (.const 3072)) (.branch 5120 5152 (.const 5152) (.const 5120)))))) (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.const 0) (.const 5152)) (.branch 2048 5152 (.const 2048) (.const 5152))) (.const 5152)) (.branch 2048 5152 (.branch 2048 5152 (.branch 2048 5152 (.const 2048) (.const 5152)) (.branch 2560 3072 (.const 2560) (.const 3072))) (.branch 3072 5152 (.const 5152) (.branch 3072 5120 (.const 3072) (.const 5120))))) (.branch 4608 5152 (.branch 4608 5152 (.const 5152) (.branch 4608 5152 (.branch 4608 5152 (.const 5152) (.const 4608)) (.branch 5120 5152 (.const 5152) (.const 5120)))) (.branch 4608 5152 (.branch 4608 5152 (.const 5152) (.branch 4608 5120 (.const 4608) (.const 5120))) (.branch 5120 5152 (.branch 5120 5152 (.const 5152) (.const 5120)) (.branch 5120 5152 (.const 5120) (.const 5152)))))))

def ladder1RPeakTrie : MaskTrie :=
  (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.branch 0 256 (.const 0) (.const 256))) (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256)) (.const 256)) (.const 256)))

def ladder1COpsTrie : MaskTrie :=
  (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 4608 (.branch 0 512 (.const 0) (.branch 0 512 (.const 0) (.const 512))) (.branch 0 4608 (.branch 0 512 (.const 0) (.const 512)) (.branch 1024 4608 (.const 1024) (.const 4608)))) (.branch 0 5152 (.branch 0 4608 (.branch 0 1024 (.const 0) (.const 1024)) (.branch 512 4608 (.const 512) (.const 4608))) (.branch 512 5152 (.branch 512 4608 (.const 512) (.const 4608)) (.branch 4608 5152 (.const 4608) (.const 5152))))) (.branch 0 5152 (.branch 0 5152 (.branch 0 2560 (.branch 0 2048 (.const 0) (.const 2048)) (.branch 2048 2560 (.const 2048) (.const 2560))) (.branch 3072 5152 (.const 5152) (.branch 3072 5152 (.const 5152) (.const 3072)))) (.branch 3072 5152 (.branch 3072 5152 (.const 5152) (.branch 3072 5152 (.const 5152) (.const 3072))) (.branch 5120 5152 (.const 5152) (.branch 5120 5152 (.const 5152) (.const 5120)))))) (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.branch 0 5152 (.const 0) (.const 5152)) (.const 5152)) (.branch 2048 5152 (.branch 2048 5152 (.const 2048) (.const 5152)) (.const 5152))) (.branch 2048 5152 (.branch 2048 5152 (.branch 2048 5152 (.const 2048) (.const 5152)) (.const 5152)) (.branch 2560 5120 (.branch 2560 3072 (.const 2560) (.const 3072)) (.branch 3072 5120 (.const 3072) (.const 5120))))) (.branch 4608 5152 (.branch 4608 5152 (.branch 4608 5152 (.const 5152) (.branch 4608 5152 (.const 5152) (.const 4608))) (.branch 5120 5152 (.const 5152) (.branch 5120 5152 (.const 5152) (.const 5120)))) (.branch 4608 5152 (.branch 5120 5152 (.const 5152) (.branch 5120 5152 (.const 5152) (.const 5120))) (.branch 4608 5152 (.branch 4608 5120 (.const 4608) (.const 5120)) (.branch 5120 5152 (.const 5120) (.const 5152)))))))

def ladder1CPeakTrie : MaskTrie :=
  (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.branch 0 256 (.const 0) (.const 256))) (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256)) (.const 256))) (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.branch 0 256 (.const 0) (.const 256)) (.const 256)) (.const 256)) (.const 256)) (.const 256)))

/-! ### Winning Family (`FramedCrossing8`) vs Disappearing-Saving Families (`Ladder2x`, `SeriesCells`) -/

def framedUnsplitEdges (d dc dd : Nat) : List WEdge :=
  [ ⟨0, 3, 8⟩, ⟨1, 2, 8⟩,
    ⟨0, 4, d⟩, ⟨1, 4, d⟩, ⟨2, 5, d⟩, ⟨3, 5, d⟩,
    ⟨0, 6, d⟩, ⟨2, 6, d⟩, ⟨1, 7, d⟩, ⟨3, 7, d⟩,
    ⟨4, 6, dc⟩, ⟨6, 5, dc⟩, ⟨5, 7, dc⟩, ⟨7, 4, dc⟩,
    ⟨4, 5, dd⟩, ⟨6, 7, dd⟩ ]

def framedREdges (d dc dd : Nat) : List WEdge :=
  [ ⟨0, 8, 8⟩, ⟨1, 8, 8⟩, ⟨2, 9, 8⟩, ⟨3, 9, 8⟩, ⟨8, 9, 8⟩,
    ⟨0, 4, d⟩, ⟨1, 4, d⟩, ⟨2, 5, d⟩, ⟨3, 5, d⟩,
    ⟨0, 6, d⟩, ⟨2, 6, d⟩, ⟨1, 7, d⟩, ⟨3, 7, d⟩,
    ⟨4, 6, dc⟩, ⟨6, 5, dc⟩, ⟨5, 7, dc⟩, ⟨7, 4, dc⟩,
    ⟨4, 5, dd⟩, ⟨6, 7, dd⟩ ]

def framedCEdges (d dc dd : Nat) : List WEdge :=
  [ ⟨0, 8, 8⟩, ⟨2, 8, 8⟩, ⟨1, 9, 8⟩, ⟨3, 9, 8⟩, ⟨8, 9, 8⟩,
    ⟨0, 4, d⟩, ⟨1, 4, d⟩, ⟨2, 5, d⟩, ⟨3, 5, d⟩,
    ⟨0, 6, d⟩, ⟨2, 6, d⟩, ⟨1, 7, d⟩, ⟨3, 7, d⟩,
    ⟨4, 6, dc⟩, ⟨6, 5, dc⟩, ⟨5, 7, dc⟩, ⟨7, 4, dc⟩,
    ⟨4, 5, dd⟩, ⟨6, 7, dd⟩ ]

def framedTreeR : ContractionTree :=
  .merge (.merge (.leaf 3) (.merge (.merge (.leaf 2) (.leaf 5)) (.merge (.leaf 7) (.merge (.leaf 6) (.merge (.merge (.leaf 1) (.leaf 4)) (.merge (.leaf 0) (.leaf 8))))))) (.leaf 9)

def framedTreeC : ContractionTree :=
  .merge (.merge (.leaf 3) (.merge (.merge (.leaf 1) (.leaf 7)) (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.leaf 2) (.leaf 6)) (.merge (.leaf 0) (.leaf 8))))))) (.leaf 9)

def framedSignedLedger (d dc dd : Nat) : DecompCostLedger where
  branchCount       := 2
  maxCoeffAbs       := 1
  branchArithOps    := treeOps 10 (framedREdges d dc dd) framedTreeR +
                       treeOps 10 (framedCEdges d dc dd) framedTreeC
  peakMemoryEntries := max (treePeak 10 (framedREdges d dc dd) framedTreeR)
                           (treePeak 10 (framedCEdges d dc dd) framedTreeC)
  reconstructionOps := 2

def framed64UnsplitOptTree : ContractionTree :=
  .merge (.leaf 3) (.merge (.merge (.leaf 5) (.merge (.leaf 2) (.merge (.leaf 1) (.merge (.merge (.leaf 0) (.leaf 4)) (.leaf 6))))) (.leaf 7))

def framed64UnsplitPeakTree : ContractionTree :=
  .merge (.merge (.merge (.leaf 3) (.leaf 5)) (.merge (.merge (.leaf 1) (.merge (.leaf 0) (.leaf 4))) (.merge (.leaf 2) (.leaf 6)))) (.leaf 7)

/-- Genuine Net-Saving Family (`FI-10`): on `FramedCrossing8(64, 2, 4)`, the signed `2X = R + C`
    reframing (`2,290,091,010` total ops, `2,097,152` peak) strictly beats EVERY one of the
    `135,135` unsplit contraction trees (`min_ops = 2,751,496,192`, `min_peak = 4,194,304`, `2x` peak cut)! -/
private theorem framed64_opsTrie_ok :
    checkOpsTrie 8 (framedUnsplitEdges 64 2 4) framed64OpsTrie = true := by decide

private theorem framed64_peakTrie_ok :
    checkPeakTrie 8 (framedUnsplitEdges 64 2 4) framed64PeakTrie = true := by decide

theorem framed64_signed_beats_all_unsplit_trees :
    validContractionTree 10 framedTreeR = true ∧
    validContractionTree 10 framedTreeC = true ∧
    validContractionTree 8 framed64UnsplitOptTree = true ∧
    (framedSignedLedger 64 2 4).totalArithOps = 2290091010 ∧
    (framedSignedLedger 64 2 4).peakMemoryEntries = 2097152 ∧
    treeOps 8 (framedUnsplitEdges 64 2 4) framed64UnsplitOptTree = 2751496192 ∧
    treePeak 8 (framedUnsplitEdges 64 2 4) framed64UnsplitPeakTree = 4194304 ∧
    (∀ t : ContractionTree, validContractionTree 8 t = true →
      2751496192 ≤ treeOps 8 (framedUnsplitEdges 64 2 4) t ∧
      4194304 ≤ treePeak 8 (framedUnsplitEdges 64 2 4) t ∧
      (framedSignedLedger 64 2 4).totalArithOps < treeOps 8 (framedUnsplitEdges 64 2 4) t ∧
      (framedSignedLedger 64 2 4).peakMemoryEntries < treePeak 8 (framedUnsplitEdges 64 2 4) t) := by
  have hcOps := framed64_opsTrie_ok
  have hcPeak := framed64_peakTrie_ok
  have hlOps : trieLookup framed64OpsTrie (List.replicate 8 true) = 2751496192 := by decide
  have hlPeak : trieLookup framed64PeakTrie (List.replicate 8 true) = 4194304 := by decide
  have hsOps : (framedSignedLedger 64 2 4).totalArithOps = 2290091010 := by decide
  have hsPeak : (framedSignedLedger 64 2 4).peakMemoryEntries = 2097152 := by decide
  refine ⟨by decide, by decide, by decide, hsOps, hsPeak, by decide, by decide, fun t hvt => ?_⟩
  have ho := opsTrie_sound 8 (framedUnsplitEdges 64 2 4) framed64OpsTrie hcOps t hvt
  have hp := peakTrie_sound 8 (framedUnsplitEdges 64 2 4) framed64PeakTrie hcPeak t hvt
  rw [hlOps] at ho
  rw [hlPeak] at hp
  refine ⟨ho, hp, ?_, ?_⟩
  · rw [hsOps]; omega
  · rw [hsPeak]; omega

/-- `FramedCrossing8(32, 2, 4)` strict win across all `135,135` unsplit trees (`287,310,850 < 343,941,120`, `2x` peak cut). -/
theorem framed32_signed_beats_all_unsplit_trees :
    (framedSignedLedger 32 2 4).totalArithOps = 287310850 ∧
    (framedSignedLedger 32 2 4).peakMemoryEntries = 524288 ∧
    (∀ t : ContractionTree, validContractionTree 8 t = true →
      343941120 ≤ treeOps 8 (framedUnsplitEdges 32 2 4) t ∧
      1048576 ≤ treePeak 8 (framedUnsplitEdges 32 2 4) t ∧
      (framedSignedLedger 32 2 4).totalArithOps < treeOps 8 (framedUnsplitEdges 32 2 4) t ∧
      (framedSignedLedger 32 2 4).peakMemoryEntries < treePeak 8 (framedUnsplitEdges 32 2 4) t) := by
  have hcOps : checkOpsTrie 8 (framedUnsplitEdges 32 2 4) framed32OpsTrie = true := by decide
  have hcPeak : checkPeakTrie 8 (framedUnsplitEdges 32 2 4) framed32PeakTrie = true := by decide
  have hlOps : trieLookup framed32OpsTrie (List.replicate 8 true) = 343941120 := by decide
  have hlPeak : trieLookup framed32PeakTrie (List.replicate 8 true) = 1048576 := by decide
  have hsOps : (framedSignedLedger 32 2 4).totalArithOps = 287310850 := by decide
  have hsPeak : (framedSignedLedger 32 2 4).peakMemoryEntries = 524288 := by decide
  refine ⟨hsOps, hsPeak, fun t hvt => ?_⟩
  have ho := opsTrie_sound 8 (framedUnsplitEdges 32 2 4) framed32OpsTrie hcOps t hvt
  have hp := peakTrie_sound 8 (framedUnsplitEdges 32 2 4) framed32PeakTrie hcPeak t hvt
  rw [hlOps] at ho
  rw [hlPeak] at hp
  refine ⟨ho, hp, ?_, ?_⟩
  · rw [hsOps]; omega
  · rw [hsPeak]; omega

/-- `FramedCrossing8(128, 2, 32)` `2.01x` arithmetic speedup across all `135,135` unsplit trees
    (`627,098,780,674 < 1,260,573,032,448`). -/
theorem framed128_signed_beats_all_unsplit_ops :
    (framedSignedLedger 128 2 32).totalArithOps = 627098780674 ∧
    (∀ t : ContractionTree, validContractionTree 8 t = true →
      1260573032448 ≤ treeOps 8 (framedUnsplitEdges 128 2 32) t ∧
      (framedSignedLedger 128 2 32).totalArithOps < treeOps 8 (framedUnsplitEdges 128 2 32) t) := by
  have hcOps : checkOpsTrie 8 (framedUnsplitEdges 128 2 32) framed128OpsTrie = true := by decide
  have hlOps : trieLookup framed128OpsTrie (List.replicate 8 true) = 1260573032448 := by decide
  have hsOps : (framedSignedLedger 128 2 32).totalArithOps = 627098780674 := by decide
  refine ⟨hsOps, fun t hvt => ?_⟩
  have ho := opsTrie_sound 8 (framedUnsplitEdges 128 2 32) framed128OpsTrie hcOps t hvt
  rw [hlOps] at ho
  refine ⟨ho, ?_⟩
  rw [hsOps]; omega

/-- `FramedCrossing8(32, 2, 2)` `4x` peak intermediate memory reduction (`131,072` vs `524,288`)
    paired with explicit operations tradeoff (`88,088,576` unsplit vs `111,150,082` signed). -/
theorem framed32_2_signed_4x_peak_reduction :
    (framedSignedLedger 32 2 2).peakMemoryEntries = 131072 ∧
    (framedSignedLedger 32 2 2).totalArithOps = 111150082 ∧
    treeOps 8 (framedUnsplitEdges 32 2 2) framed64UnsplitOptTree = 88088576 ∧
    (∀ t : ContractionTree, validContractionTree 8 t = true →
      88088576 ≤ treeOps 8 (framedUnsplitEdges 32 2 2) t ∧
      524288 ≤ treePeak 8 (framedUnsplitEdges 32 2 2) t ∧
      4 * (framedSignedLedger 32 2 2).peakMemoryEntries ≤ treePeak 8 (framedUnsplitEdges 32 2 2) t) := by
  have hcOps : checkOpsTrie 8 (framedUnsplitEdges 32 2 2) framed32_2OpsTrie = true := by decide
  have hcPeak : checkPeakTrie 8 (framedUnsplitEdges 32 2 2) framed32_2PeakTrie = true := by decide
  have hlOps : trieLookup framed32_2OpsTrie (List.replicate 8 true) = 88088576 := by decide
  have hlPeak : trieLookup framed32_2PeakTrie (List.replicate 8 true) = 524288 := by decide
  have hsPeak : (framedSignedLedger 32 2 2).peakMemoryEntries = 131072 := by decide
  refine ⟨hsPeak, by decide, by decide, fun t hvt => ?_⟩
  have ho := opsTrie_sound 8 (framedUnsplitEdges 32 2 2) framed32_2OpsTrie hcOps t hvt
  have hp := peakTrie_sound 8 (framedUnsplitEdges 32 2 2) framed32_2PeakTrie hcPeak t hvt
  rw [hlOps] at ho
  rw [hlPeak] at hp
  refine ⟨ho, hp, ?_⟩
  rw [hsPeak]; omega

/-- Disappearing-Saving Family 1 (`Ladder2x(k+1)` at `D = 2, Q = 8`, `FI-10`). -/
def ladderUnsplitEdges : Nat → List WEdge
  | 0 => [⟨0, 1, 2⟩]
  | k + 1 =>
    ladderUnsplitEdges k ++
    [ ⟨2 * (k + 1), 2 * (k + 1) + 1, 2⟩,
      ⟨2 * k, 2 * (k + 1), 2⟩,
      ⟨2 * k + 1, 2 * (k + 1) + 1, 2⟩,
      ⟨2 * k, 2 * (k + 1) + 1, 8⟩,
      ⟨2 * (k + 1), 2 * k + 1, 8⟩ ]

def ladderBranchEdgesAux (medBase : Nat) : Nat → List Bool → List WEdge
  | _, [] => []
  | j, false :: rest =>
    let m1 := medBase + 2 * j
    let m2 := medBase + 2 * j + 1
    [ ⟨2 * j, 2 * (j + 1), 2⟩, ⟨2 * j + 1, 2 * (j + 1) + 1, 2⟩,
      ⟨2 * j, m1, 8⟩, ⟨2 * (j + 1), m1, 8⟩,
      ⟨2 * j + 1, m2, 8⟩, ⟨2 * (j + 1) + 1, m2, 8⟩, ⟨m1, m2, 8⟩ ] ++
    ladderBranchEdgesAux medBase (j + 1) rest
  | j, true :: rest =>
    let m1 := medBase + 2 * j
    let m2 := medBase + 2 * j + 1
    [ ⟨2 * j, 2 * (j + 1), 2⟩, ⟨2 * j + 1, 2 * (j + 1) + 1, 2⟩,
      ⟨2 * j, m1, 8⟩, ⟨2 * j + 1, m1, 8⟩,
      ⟨2 * (j + 1), m2, 8⟩, ⟨2 * (j + 1) + 1, m2, 8⟩, ⟨m1, m2, 8⟩ ] ++
    ladderBranchEdgesAux medBase (j + 1) rest

def ladderBranchEdges (k : Nat) (σ : List Bool) : List WEdge :=
  ((List.range (k + 1)).map (fun j => (⟨2 * j, 2 * j + 1, 2⟩ : WEdge))) ++
  ladderBranchEdgesAux (2 * (k + 1)) 0 σ

def ladder1UnsplitTree : ContractionTree :=
  .merge (.merge (.leaf 1) (.leaf 2)) (.merge (.leaf 0) (.leaf 3))

def ladder1TreeR : ContractionTree :=
  .merge (.merge (.merge (.leaf 0) (.leaf 2)) (.leaf 4)) (.merge (.merge (.leaf 1) (.leaf 3)) (.leaf 5))

def ladder1TreeC : ContractionTree :=
  .merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 4)) (.merge (.merge (.leaf 2) (.leaf 3)) (.leaf 5))

def ladder1SignedLedger : DecompCostLedger where
  branchCount       := 2
  maxCoeffAbs       := 1
  branchArithOps    := treeOps 6 (ladderBranchEdges 1 [false]) ladder1TreeR +
                       treeOps 6 (ladderBranchEdges 1 [true]) ladder1TreeC
  peakMemoryEntries := max (treePeak 6 (ladderBranchEdges 1 [false]) ladder1TreeR)
                           (treePeak 6 (ladderBranchEdges 1 [true]) ladder1TreeC)
  reconstructionOps := 2

/-- Disappearing-Saving Theorem (`Ladder2x2(2, 8)` at `k = 1`, `FI-10`):
    direct unsplit contraction takes `272` ops and `16` peak entries, whereas EVERY pair of
    valid contraction trees `(tR, tC)` across all `945 × 945` signed trees requires at least
    `5,152 + 5,152 + 2 = 10,306` total ops (`37.89x` worse!) and `256` peak entries (`16x` worse!). -/
theorem ladder1_unsplit_beats_all_signed_trees :
    validContractionTree 4 ladder1UnsplitTree = true ∧
    treeOps 4 (ladderUnsplitEdges 1) ladder1UnsplitTree = 272 ∧
    treePeak 4 (ladderUnsplitEdges 1) ladder1UnsplitTree = 16 ∧
    ladder1SignedLedger.totalArithOps = 10306 ∧
    ladder1SignedLedger.peakMemoryEntries = 256 ∧
    (∀ tR tC : ContractionTree,
      validContractionTree 6 tR = true → validContractionTree 6 tC = true →
      5152 ≤ treeOps 6 (ladderBranchEdges 1 [false]) tR ∧
      5152 ≤ treeOps 6 (ladderBranchEdges 1 [true]) tC ∧
      treeOps 4 (ladderUnsplitEdges 1) ladder1UnsplitTree <
        treeOps 6 (ladderBranchEdges 1 [false]) tR +
        treeOps 6 (ladderBranchEdges 1 [true]) tC + 2 ∧
      treePeak 4 (ladderUnsplitEdges 1) ladder1UnsplitTree <
        max (treePeak 6 (ladderBranchEdges 1 [false]) tR)
            (treePeak 6 (ladderBranchEdges 1 [true]) tC)) := by
  have hcRO : checkOpsTrie 6 (ladderBranchEdges 1 [false]) ladder1ROpsTrie = true := by decide
  have hcCO : checkOpsTrie 6 (ladderBranchEdges 1 [true]) ladder1COpsTrie = true := by decide
  have hcRP : checkPeakTrie 6 (ladderBranchEdges 1 [false]) ladder1RPeakTrie = true := by decide
  have hcCP : checkPeakTrie 6 (ladderBranchEdges 1 [true]) ladder1CPeakTrie = true := by decide
  have hlRO : trieLookup ladder1ROpsTrie (List.replicate 6 true) = 5152 := by decide
  have hlCO : trieLookup ladder1COpsTrie (List.replicate 6 true) = 5152 := by decide
  have hlRP : trieLookup ladder1RPeakTrie (List.replicate 6 true) = 256 := by decide
  have hlCP : trieLookup ladder1CPeakTrie (List.replicate 6 true) = 256 := by decide
  have huO : treeOps 4 (ladderUnsplitEdges 1) ladder1UnsplitTree = 272 := by decide
  have huP : treePeak 4 (ladderUnsplitEdges 1) ladder1UnsplitTree = 16 := by decide
  refine ⟨by decide, huO, huP, by decide, by decide, fun tR tC hvR hvC => ?_⟩
  have hoR := opsTrie_sound 6 (ladderBranchEdges 1 [false]) ladder1ROpsTrie hcRO tR hvR
  have hoC := opsTrie_sound 6 (ladderBranchEdges 1 [true]) ladder1COpsTrie hcCO tC hvC
  have hpR := peakTrie_sound 6 (ladderBranchEdges 1 [false]) ladder1RPeakTrie hcRP tR hvR
  have hpC := peakTrie_sound 6 (ladderBranchEdges 1 [true]) ladder1CPeakTrie hcCP tC hvC
  rw [hlRO] at hoR; rw [hlCO] at hoC; rw [hlRP] at hpR; rw [hlCP] at hpC
  refine ⟨hoR, hoC, ?_, ?_⟩
  · rw [huO]; omega
  · rw [huP]; omega

def ladder2UnsplitTree : ContractionTree :=
  .merge (.merge (.merge (.leaf 1) (.leaf 2)) (.merge (.merge (.leaf 0) (.leaf 3)) (.leaf 4))) (.leaf 5)

def ladder3UnsplitTree : ContractionTree :=
  .merge (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 1) (.leaf 2)) (.merge (.leaf 0) (.leaf 3))) (.merge (.leaf 5) (.leaf 6)))) (.leaf 7)

def ladder2SignedLedger : DecompCostLedger where
  branchCount       := 4
  maxCoeffAbs       := 1
  branchArithOps    :=
    treeOps 10 (ladderBranchEdges 2 [false, false])
      (.merge (.leaf 5) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 6)) (.merge (.leaf 1) (.leaf 7))))) (.merge (.leaf 4) (.leaf 8))) (.leaf 9))) +
    treeOps 10 (ladderBranchEdges 2 [true, false])
      (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 6)) (.merge (.leaf 7) (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 4) (.leaf 8)) (.merge (.leaf 5) (.leaf 9))))))) +
    treeOps 10 (ladderBranchEdges 2 [false, true])
      (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 6)) (.merge (.leaf 1) (.leaf 7))))) (.leaf 8)) (.merge (.merge (.leaf 4) (.leaf 5)) (.leaf 9))) +
    treeOps 10 (ladderBranchEdges 2 [true, true])
      (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 6)) (.leaf 7)))) (.leaf 8)) (.merge (.merge (.leaf 4) (.leaf 5)) (.leaf 9)))
  peakMemoryEntries := 512
  reconstructionOps := 4

def ladder3SignedLedger : DecompCostLedger where
  branchCount       := 8
  maxCoeffAbs       := 1
  branchArithOps    :=
    treeOps 14 (ladderBranchEdges 3 [false, false, false])
      (.merge (.leaf 7) (.merge (.merge (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 8)) (.merge (.leaf 1) (.leaf 9))))) (.leaf 10)) (.leaf 11)))) (.merge (.leaf 6) (.leaf 12))) (.leaf 13))) +
    treeOps 14 (ladderBranchEdges 3 [true, false, false])
      (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 8)) (.merge (.leaf 9) (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.leaf 11) (.merge (.leaf 10) (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.leaf 6) (.leaf 12)) (.merge (.leaf 7) (.leaf 13))))))))))) +
    treeOps 14 (ladderBranchEdges 3 [false, true, false])
      (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 8)) (.merge (.leaf 1) (.leaf 9))))) (.leaf 10)) (.merge (.leaf 11) (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.leaf 6) (.leaf 12)) (.merge (.leaf 7) (.leaf 13))))))) +
    treeOps 14 (ladderBranchEdges 3 [true, true, false])
      (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 8)) (.leaf 9)))) (.leaf 10)) (.merge (.leaf 11) (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.leaf 6) (.leaf 12)) (.merge (.leaf 7) (.leaf 13))))))) +
    treeOps 14 (ladderBranchEdges 3 [false, false, true])
      (.merge (.merge (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 8)) (.merge (.leaf 1) (.leaf 9))))) (.leaf 10)) (.leaf 11)))) (.leaf 12)) (.merge (.merge (.leaf 6) (.leaf 7)) (.leaf 13))) +
    treeOps 14 (ladderBranchEdges 3 [true, false, true])
      (.merge (.merge (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 8)) (.leaf 9)))) (.leaf 10)) (.leaf 11)))) (.leaf 12)) (.merge (.merge (.leaf 6) (.leaf 7)) (.leaf 13))) +
    treeOps 14 (ladderBranchEdges 3 [false, true, true])
      (.merge (.merge (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.leaf 0) (.leaf 8)) (.merge (.leaf 1) (.leaf 9))))) (.leaf 10)) (.leaf 11)))) (.leaf 12)) (.merge (.merge (.leaf 6) (.leaf 7)) (.leaf 13))) +
    treeOps 14 (ladderBranchEdges 3 [true, true, true])
      (.merge (.merge (.merge (.leaf 5) (.merge (.leaf 4) (.merge (.merge (.merge (.leaf 3) (.merge (.leaf 2) (.merge (.merge (.merge (.leaf 0) (.leaf 1)) (.leaf 8)) (.leaf 9)))) (.leaf 10)) (.leaf 11)))) (.leaf 12)) (.merge (.merge (.leaf 6) (.leaf 7)) (.leaf 13)))
  peakMemoryEntries := 2048
  reconstructionOps := 8

theorem ladder2_and_ladder3_cost_profiles :
    validContractionTree 6 ladder2UnsplitTree = true ∧
    treeOps 6 (ladderUnsplitEdges 2) ladder2UnsplitTree = 6176 ∧
    treePeak 6 (ladderUnsplitEdges 2) ladder2UnsplitTree = 256 ∧
    ladder2SignedLedger.totalArithOps = 116868 ∧
    validContractionTree 8 ladder3UnsplitTree = true ∧
    treeOps 8 (ladderUnsplitEdges 3) ladder3UnsplitTree = 16416 ∧
    treePeak 8 (ladderUnsplitEdges 3) ladder3UnsplitTree = 256 ∧
    ladder3SignedLedger.totalArithOps = 512264 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Disappearing-Saving Family 2 (`SeriesCells`, `FI-10`):
    each single branch (`R` or `C`) of one `FramedCrossing8(64, 2, 4)` cell takes `1,145,045,504`
    ops; at `k = 1` signed reframing wins (`2,290,091,010 < 2,751,496,192`), whereas for every
    `k ≥ 2` independent cells in series, naive global `2^k`-branch expansion (`9,160,364,036`
    branch ops + `4` reconstruction ops = `9,160,364,040` at `k = 2`) strictly loses to
    cell-by-cell contraction (`5,502,992,385` at `k = 2`). -/
def seriesCellsUnsplitOps (k : Nat) : Nat :=
  k * 2751496192 + (k - 1)

def seriesCellsGlobalSignedLedger (k : Nat) : DecompCostLedger where
  branchCount       := 2 ^ k
  maxCoeffAbs       := 1
  branchArithOps    := 2 ^ k * (k * 1145045504 + (k - 1))
  peakMemoryEntries := 2097152
  reconstructionOps := 2 ^ k

theorem series_naive_global_expansion_loses :
    (seriesCellsGlobalSignedLedger 1).totalArithOps < seriesCellsUnsplitOps 1 ∧
    seriesCellsUnsplitOps 2 = 5502992385 ∧
    (seriesCellsGlobalSignedLedger 2).branchArithOps = 9160364036 ∧
    (seriesCellsGlobalSignedLedger 2).totalArithOps = 9160364040 ∧
    ∀ k : Nat, 2 ≤ k →
      seriesCellsUnsplitOps k < (seriesCellsGlobalSignedLedger k).totalArithOps := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro k hk
  unfold seriesCellsUnsplitOps seriesCellsGlobalSignedLedger DecompCostLedger.totalArithOps
  dsimp only
  have hpow4 : 4 ≤ 2 ^ k := by
    have hk2 : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    obtain ⟨m, rfl⟩ := hk2
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4]
    omega
  have hmul : 4 * (k * 1145045504 + (k - 1)) ≤ 2 ^ k * (k * 1145045504 + (k - 1)) :=
    Nat.mul_le_mul_right _ hpow4
  omega


/-! ## Part 4. Dual `(SemanticCert, ResourceCert)` Schema & Constructive Party Pseudometrics (`FI-11`, `FI-12`) -/

/-- Pure mathematical diagnostic of comparing a decomposition ledger against a baseline cost
    (strictly separated from certificate validity predicates per `goo-lean4-diagnostic-alias-firewall`;
    zero compatibility `abbrev` aliases). -/
inductive CostOutcome where
  | netSaving
  | overheadDominates
  | neutralOrMixed
deriving DecidableEq, Repr

/-- Exact semantic preservation certificate retaining denominator scale, branch coefficients,
    branch networks, and per-branch contraction plans (`FI-11`). -/
structure SemanticCert where
  targetNet  : TensorNet
  denomScale : Nat
  branches   : List (Int × TensorNet × PlanExpr)

def verifySemanticCert (c : SemanticCert) : Bool :=
  Nat.ble 1 c.denomScale &&
  decide (c.branches ≠ []) &&
  c.branches.all (fun (_, bNet, bPlan) => checkCompleteContractionPlan bNet bPlan) &&
  decide ((c.denomScale : Int) * evalTensorNet c.targetNet =
    (c.branches.map (fun (coeff, bNet, bPlan) => coeff * evalPlan bNet bPlan)).sum)

/-- Realized upper-bound resource certificate comparing a concrete decomposition's
    `DecompCostLedger` against a baseline contraction tree (`FI-11`). -/
structure UpperResourceCert where
  nBaseNodes  : Nat
  baseEdges   : List WEdge
  baseTree    : ContractionTree
  branchSpecs : List (Nat × List WEdge × ContractionTree)
  ledger      : DecompCostLedger
  outcome     : CostOutcome
deriving DecidableEq, Repr

def verifyUpperResourceCert (c : UpperResourceCert) : Bool :=
  validContractionTree c.nBaseNodes c.baseTree &&
  decide (c.branchSpecs ≠ []) &&
  c.branchSpecs.all (fun (nb, _, tb) => validContractionTree nb tb) &&
  Nat.beq c.ledger.branchCount c.branchSpecs.length &&
  Nat.beq c.ledger.branchArithOps
    ((c.branchSpecs.map (fun (nb, eb, tb) => treeOps nb eb tb)).sum) &&
  Nat.beq c.ledger.peakMemoryEntries
    ((c.branchSpecs.map (fun (nb, eb, tb) => treePeak nb eb tb)).foldl Nat.max 0) &&
  let baseOps  := treeOps c.nBaseNodes c.baseEdges c.baseTree
  let basePeak := treePeak c.nBaseNodes c.baseEdges c.baseTree
  match c.outcome with
  | .netSaving =>
      Nat.ble (c.ledger.totalArithOps + 1) baseOps &&
      Nat.ble (c.ledger.peakMemoryEntries + 1) basePeak
  | .overheadDominates =>
      Nat.ble (baseOps + 1) c.ledger.totalArithOps
  | .neutralOrMixed => true

/-- Obstruction / global lower-bound resource certificate over ALL valid contraction trees
    via `MaskTrie`, explicitly carrying `LowerBoundScope` (`FI-11`). -/
structure ObstructionResourceCert where
  scope        : LowerBoundScope
  nNodes       : Nat
  edges        : List WEdge
  opsTrie      : MaskTrie
  peakTrie     : MaskTrie
  claimedMinOp : Nat
  claimedMinPk : Nat
deriving DecidableEq, Repr

def verifyObstructionCert (c : ObstructionResourceCert) : Bool :=
  decide (c.scope.task ≠ "") &&
  decide (c.scope.comparisonClass ≠ "") &&
  decide (c.scope.costMeasure ≠ "") &&
  checkOpsTrie c.nNodes c.edges c.opsTrie &&
  checkPeakTrie c.nNodes c.edges c.peakTrie &&
  Nat.ble c.claimedMinOp (trieLookup c.opsTrie (List.replicate c.nNodes true)) &&
  Nat.ble c.claimedMinPk (trieLookup c.peakTrie (List.replicate c.nNodes true))

inductive ResourceCert where
  | upper       : UpperResourceCert → ResourceCert
  | obstruction : ObstructionResourceCert → ResourceCert
  | paired      : UpperResourceCert → ObstructionResourceCert → ResourceCert
deriving DecidableEq, Repr

def verifyResourceCert : ResourceCert → Bool
  | .upper u => verifyUpperResourceCert u
  | .obstruction o => verifyObstructionCert o
  | .paired u o =>
      verifyUpperResourceCert u &&
      verifyObstructionCert o &&
      Nat.beq u.nBaseNodes o.nNodes &&
      decide (u.baseEdges = o.edges)

/-- Dual Computon Reframing Certificate (`FI-11`): pairs exact semantic identity preservation
    (`SemanticCert`) with priced resource/obstruction verification (`ResourceCert`). -/
structure DualReframingCert where
  semantic : SemanticCert
  resource : ResourceCert

def verifyDualReframingCert (c : DualReframingCert) : Bool :=
  verifySemanticCert c.semantic && verifyResourceCert c.resource

theorem verifySemanticCert_sound (c : SemanticCert) (hv : verifySemanticCert c = true) :
    1 ≤ c.denomScale ∧
    c.branches ≠ [] ∧
    (∀ b ∈ c.branches, checkCompleteContractionPlan b.2.1 b.2.2 = true) ∧
    (c.denomScale : Int) * evalTensorNet c.targetNet =
      (c.branches.map (fun (coeff, bNet, _) => coeff * evalTensorNet bNet)).sum := by
  simp only [verifySemanticCert, Bool.and_eq_true, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨hden, hne⟩, hall⟩, heq⟩
  refine ⟨hden, of_decide_eq_true hne, fun b hb => List.all_eq_true.mp hall b hb, ?_⟩
  rw [of_decide_eq_true heq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rcases b with ⟨coeff, bNet, bPlan⟩
  rw [plan_preserves_contraction bNet bPlan (List.all_eq_true.mp hall _ hb)]

theorem verifyUpperResourceCert_sound (c : UpperResourceCert)
    (hv : verifyUpperResourceCert c = true) :
    validContractionTree c.nBaseNodes c.baseTree = true ∧
    c.ledger.branchCount = c.branchSpecs.length ∧
    c.ledger.branchArithOps =
      (c.branchSpecs.map (fun (nb, eb, tb) => treeOps nb eb tb)).sum ∧
    (c.outcome = .netSaving →
      c.ledger.totalArithOps < treeOps c.nBaseNodes c.baseEdges c.baseTree ∧
      c.ledger.peakMemoryEntries < treePeak c.nBaseNodes c.baseEdges c.baseTree) ∧
    (c.outcome = .overheadDominates →
      treeOps c.nBaseNodes c.baseEdges c.baseTree < c.ledger.totalArithOps) := by
  unfold verifyUpperResourceCert at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hvb, _⟩, _⟩, hbc⟩, hbo⟩, _⟩, hout⟩
  refine ⟨hvb, hbc, hbo, ?_, ?_⟩
  · intro hns
    rw [hns] at hout
    simp only [Bool.and_eq_true, Nat.ble_eq] at hout
    exact ⟨by omega, by omega⟩
  · intro hod
    rw [hod] at hout
    simp only [Nat.ble_eq] at hout
    omega

theorem verifyObstructionCert_sound (c : ObstructionResourceCert)
    (hv : verifyObstructionCert c = true) :
    c.scope.task ≠ "" ∧ c.scope.comparisonClass ≠ "" ∧ c.scope.costMeasure ≠ "" ∧
    ∀ t : ContractionTree, validContractionTree c.nNodes t = true →
      c.claimedMinOp ≤ treeOps c.nNodes c.edges t ∧
      c.claimedMinPk ≤ treePeak c.nNodes c.edges t := by
  simp only [verifyObstructionCert, Bool.and_eq_true, Nat.ble_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨ht, hcc⟩, hcm⟩, hcO⟩, hcP⟩, hleO⟩, hleP⟩
  refine ⟨of_decide_eq_true ht, of_decide_eq_true hcc, of_decide_eq_true hcm, fun t hvt => ?_⟩
  exact ⟨Nat.le_trans hleO (opsTrie_sound c.nNodes c.edges c.opsTrie hcO t hvt),
         Nat.le_trans hleP (peakTrie_sound c.nNodes c.edges c.peakTrie hcP t hvt)⟩

def framed64ObstructionCert : ObstructionResourceCert where
  scope :=
    { task := "Contract unsplit 8-node FramedCrossing8(64, 2, 4) tensor network"
      comparisonClass := "All 135,135 valid binary ContractionTree schedules on 8 nodes"
      costMeasure := "Exact pairwise contraction treeOps and intermediate treePeak" }
  nNodes       := 8
  edges        := framedUnsplitEdges 64 2 4
  opsTrie      := framed64OpsTrie
  peakTrie     := framed64PeakTrie
  claimedMinOp := 2751496192
  claimedMinPk := 4194304

def framed64UpperCert : UpperResourceCert where
  nBaseNodes  := 8
  baseEdges   := framedUnsplitEdges 64 2 4
  baseTree    := framed64UnsplitOptTree
  branchSpecs := [(10, framedREdges 64 2 4, framedTreeR), (10, framedCEdges 64 2 4, framedTreeC)]
  ledger      := framedSignedLedger 64 2 4
  outcome     := .netSaving

def ladder1UpperCert : UpperResourceCert where
  nBaseNodes  := 4
  baseEdges   := ladderUnsplitEdges 1
  baseTree    := ladder1UnsplitTree
  branchSpecs := [(6, ladderBranchEdges 1 [false], ladder1TreeR),
                  (6, ladderBranchEdges 1 [true], ladder1TreeC)]
  ledger      := ladder1SignedLedger
  outcome     := .overheadDominates

def concreteSemanticCert : SemanticCert where
  targetNet  := concreteUnsplitNet
  denomScale := 2
  branches   := [(1, concreteBranchNetR, concretePlanRow),
                 (1, concreteBranchNetC, concretePlanCol)]

def concreteDualCert : DualReframingCert where
  semantic := concreteSemanticCert
  resource := .paired framed64UpperCert framed64ObstructionCert

theorem concrete_certificates_verified :
    verifyObstructionCert framed64ObstructionCert = true ∧
    verifyUpperResourceCert framed64UpperCert = true ∧
    verifyUpperResourceCert ladder1UpperCert = true ∧
    verifySemanticCert concreteSemanticCert = true ∧
    verifyDualReframingCert concreteDualCert = true := by
  have hobs : verifyObstructionCert framed64ObstructionCert = true := by
    unfold verifyObstructionCert framed64ObstructionCert
    dsimp only
    rw [framed64_opsTrie_ok, framed64_peakTrie_ok]
    decide
  have hup64 : verifyUpperResourceCert framed64UpperCert = true := by decide
  have hupL1 : verifyUpperResourceCert ladder1UpperCert = true := by decide
  have hsem : verifySemanticCert concreteSemanticCert = true := by
    obtain ⟨_, hvR, hvC, heq⟩ := concrete_crossed_net_contraction_eq
    unfold verifySemanticCert
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
    refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, ?_⟩
    · dsimp only [concreteSemanticCert, List.all]
      rw [hvR, hvC]; rfl
    · dsimp only [concreteSemanticCert, List.map, List.sum_cons, List.sum_nil]
      omega
  have hdual : verifyDualReframingCert concreteDualCert = true := by
    unfold verifyDualReframingCert concreteDualCert verifyResourceCert
    dsimp only
    rw [hsem, hup64, hobs]
    decide
  exact ⟨hobs, hup64, hupL1, hsem, hdual⟩

/-! ### Constructive Party Pseudometrics & Non-Separation Witness (`FI-12`) -/

/-- Constructive rational party pseudometric on `P` (`paper.md` §2.2), valued in `[0, 1] ∩ Q`
    (`WitnessedDifference.FiniteHermitianization.Q`).
    Explicit scope boundaries (`FI-12`):
    (1) `dist u v = 0` does NOT imply `u = v` unless `MetricSeparated` is hypothesized;
    (2) general nonconstructive spectral points in `paper.md` §2 do NOT form an executable cost oracle;
    (3) finite tensor party pseudometrics describe cut/flattening resources, NOT Lorentzian spacetime geometry. -/
structure RatPseudometric (P : Type) where
  dist          : P → P → Q
  dist_nonneg   : ∀ u v, 0 ≤ dist u v
  dist_le_one   : ∀ u v, dist u v ≤ 1
  dist_self     : ∀ u, dist u u = 0
  dist_symm     : ∀ u v, dist u v = dist v u
  dist_triangle : ∀ u v w, dist u w ≤ dist u v + dist v w

/-- Explicit metric separation hypothesis (`goo-pseudometric-separation-claim-gate`). -/
def MetricSeparated {P : Type} (pm : RatPseudometric P) : Prop :=
  ∀ u v : P, pm.dist u v = 0 → u = v

theorem eq_of_dist_le_zero_of_separated {P : Type} (pm : RatPseudometric P)
    (hsep : MetricSeparated pm) {u v : P} (hle : pm.dist u v ≤ 0) : u = v :=
  hsep u v (le_antisymm hle (pm.dist_nonneg u v))

/-- Zero-distance equivalence setoid `u ≈ v ↔ pm.dist u v = 0` for quotient factorization. -/
def zeroDistSetoid {P : Type} (pm : RatPseudometric P) : Setoid P where
  r u v := pm.dist u v = 0
  iseqv :=
    { refl := pm.dist_self
      symm := fun {u v} h => (pm.dist_symm v u).trans h
      trans := fun {u v w} huv hvw => by
        have htri := pm.dist_triangle u v w
        rw [huv, hvw, Q.add_zero] at htri
        exact le_antisymm htri (pm.dist_nonneg u w) }

/-- Constructive `[0, 1]`-valued cut pseudometric `d_π(u, v) = [π(u) ≠ π(v)]` on bipartition `π : P → Bool`. -/
def bipartitionRatPseudometric {P : Type} (π : P → Bool) : RatPseudometric P where
  dist u v := if π u == π v then 0 else 1
  dist_nonneg u v := by
    cases π u == π v <;> decide
  dist_le_one u v := by
    cases π u == π v <;> decide
  dist_self u := by
    simp
  dist_symm u v := by
    cases π u <;> cases π v <;> rfl
  dist_triangle u v w := by
    cases π u <;> cases π v <;> cases π w <;> decide

/-- Convex-cone scaling of a `RatPseudometric` by `α ∈ [0, 1] ∩ Q`. -/
def scaleRatPseudometric {P : Type} (α : Q) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (pm : RatPseudometric P) : RatPseudometric P where
  dist u v := α * pm.dist u v
  dist_nonneg u v := Q.mul_nonneg h0 (pm.dist_nonneg u v)
  dist_le_one u v := by
    have hd := pm.dist_le_one u v
    have hd0 := pm.dist_nonneg u v
    -- `α * d ≤ α * 1 = α ≤ 1`
    have hsub : 0 ≤ 1 - pm.dist u v := (Q.le_iff_sub_nonneg _ _).mp hd
    have hprod : 0 ≤ α * (1 - pm.dist u v) := Q.mul_nonneg h0 hsub
    rw [Q.mul_sub, Q.mul_one] at hprod
    exact le_trans ((Q.le_iff_sub_nonneg _ _).mpr hprod) h1
  dist_self u := by rw [pm.dist_self u, Q.mul_zero]
  dist_symm u v := by rw [pm.dist_symm u v]
  dist_triangle u v w := by
    have htri := pm.dist_triangle u v w
    have hsub : 0 ≤ (pm.dist u v + pm.dist v w) - pm.dist u w := (Q.le_iff_sub_nonneg _ _).mp htri
    have hprod : 0 ≤ α * ((pm.dist u v + pm.dist v w) - pm.dist u w) := Q.mul_nonneg h0 hsub
    rw [Q.mul_sub, Q.mul_add] at hprod
    exact (Q.le_iff_sub_nonneg _ _).mpr hprod

/-- Sub-unit sum of two `RatPseudometric`s (`pm₁.dist + pm₂.dist ≤ 1`). -/
def addRatPseudometric {P : Type} (pm₁ pm₂ : RatPseudometric P)
    (hcap : ∀ u v, pm₁.dist u v + pm₂.dist u v ≤ 1) : RatPseudometric P where
  dist u v := pm₁.dist u v + pm₂.dist u v
  dist_nonneg u v := Q.add_nonneg (pm₁.dist_nonneg u v) (pm₂.dist_nonneg u v)
  dist_le_one := hcap
  dist_self u := by rw [pm₁.dist_self u, pm₂.dist_self u, Q.add_zero]
  dist_symm u v := by rw [pm₁.dist_symm u v, pm₂.dist_symm u v]
  dist_triangle u v w := by
    have h1 := (Q.le_iff_sub_nonneg _ _).mp (pm₁.dist_triangle u v w)
    have h2 := (Q.le_iff_sub_nonneg _ _).mp (pm₂.dist_triangle u v w)
    have hsum := Q.add_nonneg h1 h2
    have hring : ((pm₁.dist u v + pm₁.dist v w) - pm₁.dist u w) +
        ((pm₂.dist u v + pm₂.dist v w) - pm₂.dist u w) =
        ((pm₁.dist u v + pm₂.dist u v) + (pm₁.dist v w + pm₂.dist v w)) -
        (pm₁.dist u w + pm₂.dist u w) := by rat_ring
    rw [hring] at hsum
    exact (Q.le_iff_sub_nonneg _ _).mpr hsum

/-- Concrete 4-party rational cut-cone pseudometric on `Fin 4`:
    `d = (1/2) * d_{01|23} + (1/3) * d_{013|2}` (`0, 1` top row; `2, 3` bottom row). -/
def cutRow01 : Fin 4 → Bool := fun p => decide (2 ≤ p.val)
def cutIso2  : Fin 4 → Bool := fun p => decide (p.val = 2)

def halfRat  : Q := Q.mk ⟨1, 2, by decide⟩
def thirdRat : Q := Q.mk ⟨1, 3, by decide⟩
def fiveSixthsRat : Q := Q.mk ⟨5, 6, by decide⟩

def rowCrossingPseudometric : RatPseudometric (Fin 4) :=
  addRatPseudometric
    (scaleRatPseudometric halfRat (by decide) (by decide) (bipartitionRatPseudometric cutRow01))
    (scaleRatPseudometric thirdRat (by decide) (by decide) (bipartitionRatPseudometric cutIso2))
    (fun u v => by revert u v; decide)

theorem rowCrossingPseudometric_values :
    rowCrossingPseudometric.dist 0 1 = 0 ∧
    rowCrossingPseudometric.dist 0 2 = fiveSixthsRat ∧
    rowCrossingPseudometric.dist 0 3 = halfRat ∧
    rowCrossingPseudometric.dist 2 3 = thirdRat := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Explicit zero-distance non-separation witness (`(0 : Fin 4) ≠ 1` with `dist 0 1 = 0`). -/
theorem rowCrossingPseudometric_non_separated_witness :
    (0 : Fin 4) ≠ 1 ∧ rowCrossingPseudometric.dist 0 1 = 0 :=
  ⟨by decide, by decide⟩

theorem rowCrossingPseudometric_not_metricSeparated :
    ¬ MetricSeparated rowCrossingPseudometric := by
  intro hsep
  have h01 : (0 : Fin 4) = 1 := hsep 0 1 rowCrossingPseudometric_non_separated_witness.2
  exact rowCrossingPseudometric_non_separated_witness.1 h01

/-- Weighted wire bit-length `∑_e bitCap_e * d(u_e, v_e)` (`paper.md` §2.3 `ℓ(G, d)`). -/
def wireBitLength {P : Type} (pm : RatPseudometric P)
    (wires : List (P × P × Nat)) : Q :=
  wires.foldr (fun (u, v, capBits) acc => Q.ofInt (Int.ofNat capBits) * pm.dist u v + acc) 0

/-- Bipartition cut-capacity lower bound (`paper.md` §2.3 flat-vs-contracting obstruction):
    for any bipartition `π`, `wireBitLength (bipartitionRatPseudometric π) wires` equals the
    exact sum of bit capacities of wires crossing the cut `π u ≠ π v`! -/
theorem bipartition_hub_wire_bound {P : Type} (π : P → Bool)
    (wires : List (P × P × Nat)) :
    wireBitLength (bipartitionRatPseudometric π) wires =
      Q.ofInt (Int.ofNat
        ((wires.filter (fun (u, v, _) => !(π u == π v))).map (fun (_, _, c) => c)).sum) := by
  induction wires with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨u, v, cap⟩
    simp only [wireBitLength, List.foldr_cons]
    unfold wireBitLength at ih
    rw [ih]
    unfold bipartitionRatPseudometric
    dsimp only
    cases hcut : (π u == π v) with
    | true =>
      have hnot : (!(π u == π v)) = false := by rw [hcut]; rfl
      rw [if_pos rfl, Q.mul_zero, Q.zero_add, List.filter_cons]
      dsimp only
      rw [hnot]
      rfl
    | false =>
      have hnot : (!(π u == π v)) = true := by rw [hcut]; rfl
      rw [if_neg Bool.false_ne_true, Q.mul_one, List.filter_cons]
      dsimp only
      rw [hnot, if_pos rfl, List.map_cons, List.sum_cons, ← ofInt_add]
      rfl

/-! ## Part 5. `DER-193` Tensor Contraction Bridge, 4-Guard Normalization & `CMP-029` Width-3 Compiler (`FI-13`) -/

open OmegaCodex.Computation

/-! ### 5.1 CNF-to-`TensorNet` Bridge (`cnfTensorNet`) -/

def boolVecToNatVec (a : List Bool) : List Nat :=
  a.map (fun b => if b then 1 else 0)

def natVecToBoolVec (a : List Nat) : List Bool :=
  a.map (fun v => v != 0)

def clauseFactor (c : SignedSumCount.Clause) : TensorFactor where
  scope := c.map Prod.fst
  table vs :=
    let ok := (c.zip vs).any (fun ((_, pol), v) => (v != 0) == pol)
    if ok then 1 else 0

def cnfTensorNet (numV : Nat) (φ : SignedSumCount.CNF) : TensorNet where
  wireDims := List.replicate numV 2
  factors  := φ.map clauseFactor

private theorem readWire_natVecToBoolVec :
    ∀ (a : List Nat) (i : Nat),
      SignedSumCount.lookup (natVecToBoolVec a) i = (readWire a i != 0)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xr, i + 1 => readWire_natVecToBoolVec xr i

private theorem evalFactor_clauseFactor (c : SignedSumCount.Clause) (a : List Nat) :
    evalFactor (clauseFactor c) a =
      if SignedSumCount.clauseSat (natVecToBoolVec a) c then 1 else 0 := by
  unfold evalFactor clauseFactor SignedSumCount.clauseSat
  dsimp only
  rw [List.map_map, Function.comp_def]
  have hzip : ∀ cl : SignedSumCount.Clause,
      (cl.zip (cl.map (fun l => readWire a l.1))).any (fun p => (p.2 != 0) == p.1.2) =
      cl.any (SignedSumCount.litSat (natVecToBoolVec a)) := by
    intro cl
    induction cl with
    | nil => rfl
    | cons l lr ih =>
      rcases l with ⟨vIdx, pol⟩
      simp only [List.map_cons, List.zip_cons_cons, List.any_cons, ih]
      unfold SignedSumCount.litSat
      rw [readWire_natVecToBoolVec a vIdx]
  have hfn : (fun ((_, pol), v) => (v != 0) == pol) = (fun (p : SignedSumCount.Lit × Nat) => (p.2 != 0) == p.1.2) := by
    funext ⟨⟨_, _⟩, _⟩; rfl
  rw [hfn, hzip c]

private theorem evalFactorProd_cnf (φ : SignedSumCount.CNF) (a : List Nat) :
    evalFactorProd (φ.map clauseFactor) a =
      if SignedSumCount.cnfSat (natVecToBoolVec a) φ then 1 else 0 := by
  induction φ with
  | nil => rfl
  | cons c cr ih =>
    simp only [List.map_cons, evalFactorProd, evalFactor_clauseFactor, ih,
      SignedSumCount.cnfSat, List.all_cons]
    by_cases h1 : SignedSumCount.clauseSat (natVecToBoolVec a) c = true <;>
    by_cases h2 : cr.all (SignedSumCount.clauseSat (natVecToBoolVec a)) = true <;>
    simp [h1, h2]

private theorem sum_allDomainVecs_rep2 :
    ∀ (k : Nat) (q : List Bool → Bool),
      ((allDomainVecs (List.replicate k 2)).map (fun a => if q (natVecToBoolVec a) then (1 : Int) else 0)).sum =
        ((SignedSumCount.allVecs k).countP q : Int)
  | 0, q => by
    simp only [List.replicate, allDomainVecs, SignedSumCount.allVecs, List.map, List.sum_cons,
      List.sum_nil, List.countP_cons, List.countP_nil, natVecToBoolVec]
    by_cases hq : q [] = true <;> simp [hq]
  | k + 1, q => by
    have hr2 : List.range 2 = [0, 1] := rfl
    simp only [List.replicate_succ, allDomainVecs, hr2, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, list_sum_int_append, List.map_map, Function.comp_def]
    have h0 : ∀ a : List Nat, natVecToBoolVec (0 :: a) = false :: natVecToBoolVec a := fun _ => rfl
    have h1 : ∀ a : List Nat, natVecToBoolVec (1 :: a) = true :: natVecToBoolVec a := fun _ => rfl
    simp only [h0, h1]
    have ih0 := sum_allDomainVecs_rep2 k (fun v => q (false :: v))
    have ih1 := sum_allDomainVecs_rep2 k (fun v => q (true :: v))
    rw [ih0, ih1]
    simp only [SignedSumCount.allVecs, List.countP_append, List.countP_map, Function.comp_def]
    omega

/-- Exact CNF model count as a finite tensor-network contraction (`FI-13`). -/
theorem cnf_tensor_contraction_eq_models (numV : Nat) (φ : SignedSumCount.CNF) :
    evalTensorNet (cnfTensorNet numV φ) =
      ((SignedSumCount.allVecs numV).countP (fun a => SignedSumCount.cnfSat a φ) : Int) := by
  unfold evalTensorNet cnfTensorNet
  dsimp only
  rw [List.map_congr_left (fun a _ => evalFactorProd_cnf φ a)]
  exact sum_allDomainVecs_rep2 numV (fun b => SignedSumCount.cnfSat b φ)

theorem signedSum_eq_tensor_contraction (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p) :
    SignedSumCount.signedSum n p =
      2 * evalTensorNet (cnfTensorNet (SignedSumCount.numVars n p) (SignedSumCount.cnf n p)) -
        (2 ^ n : Int) := by
  rw [SignedSumCount.signedSum_eq_models n p hwf, cnf_tensor_contraction_eq_models]
  rfl

/-! ### 5.2 Guard 1: Duplicate-Variable Deduplication (`dedupMono` / `dedupPoly`) -/

def dedupMono : SignedSumCount.Monomial → SignedSumCount.Monomial
  | [] => []
  | i :: rest =>
    let d := dedupMono rest
    if d.contains i then d else i :: d

def dedupPoly (p : SignedSumCount.Poly) : SignedSumCount.Poly :=
  p.map dedupMono

theorem dedupMono_mem_iff (mono : SignedSumCount.Monomial) :
    ∀ (x : Nat), x ∈ dedupMono mono ↔ x ∈ mono := by
  induction mono with
  | nil => intro x; simp [dedupMono]
  | cons i rest ih =>
    intro x
    unfold dedupMono
    dsimp only
    by_cases hc : (dedupMono rest).contains i = true
    · rw [if_pos hc, ih x]
      have him : i ∈ rest := (ih i).mp (List.contains_iff_mem.mp hc)
      constructor
      · intro hx; exact List.mem_cons_of_mem _ hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact him
        · exact hxr
    · rw [if_neg hc, List.mem_cons, ih x]
      simp

theorem dedupMono_nodup : ∀ (mono : SignedSumCount.Monomial), (dedupMono mono).Nodup
  | [] => List.nodup_nil
  | i :: rest => by
    unfold dedupMono
    dsimp only
    by_cases hc : (dedupMono rest).contains i = true
    · rw [if_pos hc]; exact dedupMono_nodup rest
    · rw [if_neg hc, List.nodup_cons]
      refine ⟨fun hm => hc (List.contains_iff_mem.mpr hm), dedupMono_nodup rest⟩

theorem dedupMono_length_le : ∀ (mono : SignedSumCount.Monomial),
    (dedupMono mono).length ≤ mono.length
  | [] => Nat.le_refl 0
  | i :: rest => by
    unfold dedupMono; dsimp only
    have ih := dedupMono_length_le rest
    by_cases hc : (dedupMono rest).contains i = true
    · rw [if_pos hc]; simp; omega
    · rw [if_neg hc]; simp; omega

theorem monoVal_dedupMono (x : List Bool) (mono : SignedSumCount.Monomial) :
    SignedSumCount.monoVal x (dedupMono mono) = SignedSumCount.monoVal x mono := by
  unfold SignedSumCount.monoVal
  cases h : mono.all (SignedSumCount.lookup x) with
  | true =>
    rw [List.all_eq_true] at h ⊢
    intro i hi
    exact h i ((dedupMono_mem_iff mono i).mp hi)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro hd
    have hall : mono.all (SignedSumCount.lookup x) = true := by
      rw [List.all_eq_true]
      intro i hi
      exact List.all_eq_true.mp hd i ((dedupMono_mem_iff mono i).mpr hi)
    rw [h] at hall; cases hall

theorem dedupPoly_preserves_semantics (n : Nat) (p : SignedSumCount.Poly) :
    (∀ x, SignedSumCount.eval x (dedupPoly p) = SignedSumCount.eval x p) ∧
    SignedSumCount.zeros n (dedupPoly p) = SignedSumCount.zeros n p ∧
    SignedSumCount.signedSum n (dedupPoly p) = SignedSumCount.signedSum n p ∧
    SignedSumCount.degree (dedupPoly p) ≤ SignedSumCount.degree p ∧
    (SignedSumCount.WellFormed n p → SignedSumCount.WellFormed n (dedupPoly p)) ∧
    (SignedSumCount.WellFormed n p →
      SignedSumCount.models n (dedupPoly p) = SignedSumCount.models n p) := by
  have heval : ∀ x, SignedSumCount.eval x (dedupPoly p) = SignedSumCount.eval x p := by
    intro x
    unfold SignedSumCount.eval SignedSumCount.forcedY dedupPoly
    rw [List.map_map]
    have hfn : (SignedSumCount.monoVal x ∘ dedupMono) = SignedSumCount.monoVal x :=
      funext fun m => monoVal_dedupMono x m
    rw [hfn]
  have hzeros : SignedSumCount.zeros n (dedupPoly p) = SignedSumCount.zeros n p := by
    unfold SignedSumCount.zeros
    exact List.countP_congr fun x _ => by rw [heval x]
  have hsum : SignedSumCount.signedSum n (dedupPoly p) = SignedSumCount.signedSum n p := by
    rw [SignedSumCount.signedSum_eq_zeros, SignedSumCount.signedSum_eq_zeros, hzeros]
  have hdeg : SignedSumCount.degree (dedupPoly p) ≤ SignedSumCount.degree p := by
    have hgen : ∀ q : SignedSumCount.Poly, SignedSumCount.degree (dedupPoly q) ≤ SignedSumCount.degree q := by
      intro q
      induction q with
      | nil => exact Nat.le_refl 0
      | cons m rest ih =>
        simp only [dedupPoly, List.map_cons, SignedSumCount.degree, List.foldr_cons]
        have hm := dedupMono_length_le m
        unfold dedupPoly SignedSumCount.degree at ih
        exact Nat.max_le.mpr ⟨Nat.le_trans hm (Nat.le_max_left _ _), Nat.le_trans ih (Nat.le_max_right _ _)⟩
    exact hgen p
  have hwf_imp : SignedSumCount.WellFormed n p → SignedSumCount.WellFormed n (dedupPoly p) := by
    intro hwf m' hm' i hi
    rcases List.mem_map.mp hm' with ⟨m, hm, rfl⟩
    exact hwf m hm i ((dedupMono_mem_iff m i).mp hi)
  refine ⟨heval, hzeros, hsum, hdeg, hwf_imp, fun hwf => ?_⟩
  rw [SignedSumCount.models_eq_zeros n (dedupPoly p) (hwf_imp hwf),
      SignedSumCount.models_eq_zeros n p hwf, hzeros]

private def clauseHeadVar : SignedSumCount.Clause → Option Nat
  | [] => none
  | l :: _ => some l.1

private theorem map_nodup_of_inj_mem {α β : Type} {xs : List α} (f : α → β)
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xr ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun a ha b hb h =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h)⟩
    rintro ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
    exact hnd.1 (heq ▸ hy)

private theorem monoClauses_nodup_and_head (yv : Nat) (mono : SignedSumCount.Monomial)
    (hnd : mono.Nodup) :
    (SignedSumCount.monoClauses yv mono).Nodup ∧
    ∀ c ∈ SignedSumCount.monoClauses yv mono, clauseHeadVar c = some yv := by
  refine ⟨?_, ?_⟩
  · unfold SignedSumCount.monoClauses
    rw [List.nodup_append]
    refine ⟨map_nodup_of_inj_mem _ hnd (fun a _ b _ h => by injection h with _ h2; injection h2 with h3 _; injection h3),
            by simp, ?_⟩
    intro c₁ hc₁ c₂ hc₂ heq
    rcases List.mem_map.mp hc₁ with ⟨i, _, rfl⟩
    simp only [List.mem_singleton] at hc₂
    subst hc₂
    injection heq with hhead _
    injection hhead with _ hpol
    cases hpol
  · intro c hc
    rcases SignedSumCount.monoClauses_mem yv mono c hc with ⟨i, _, rfl⟩ | rfl <;> rfl

private theorem yBlock_nodup_and_head (n : Nat) :
    ∀ (j : Nat) (rest : SignedSumCount.Poly),
      (∀ m ∈ rest, m.Nodup) →
      (SignedSumCount.yBlock n j rest).Nodup ∧
      ∀ c ∈ SignedSumCount.yBlock n j rest, ∃ k < rest.length, clauseHeadVar c = some (n + j + k)
  | _, [], _ => ⟨List.nodup_nil, fun _ h => by simp [SignedSumCount.yBlock] at h⟩
  | j, m :: rest, hall => by
    obtain ⟨hnd_m, hhd_m⟩ := monoClauses_nodup_and_head (n + j) m (hall m (List.mem_cons_self ..))
    obtain ⟨hnd_r, hhd_r⟩ := yBlock_nodup_and_head n (j + 1) rest
      (fun m' hm' => hall m' (List.mem_cons_of_mem _ hm'))
    refine ⟨?_, ?_⟩
    · unfold SignedSumCount.yBlock
      rw [List.nodup_append]
      refine ⟨hnd_m, hnd_r, ?_⟩
      intro c₁ hc₁ c₂ hc₂ heq
      subst heq
      have h1 := hhd_m c₁ hc₁
      obtain ⟨k, _, h2⟩ := hhd_r c₁ hc₂
      rw [h1] at h2
      injection h2 with hv
      omega
    · intro c hc
      simp only [SignedSumCount.yBlock, List.mem_append] at hc
      rcases hc with h1 | h2
      · exact ⟨0, by simp, by simpa using hhd_m c h1⟩
      · obtain ⟨k, hk, hhead⟩ := hhd_r c h2
        refine ⟨k + 1, by simp; omega, ?_⟩
        have heq : n + (j + 1) + k = n + j + (k + 1) := by omega
        rw [heq] at hhead
        exact hhead

private theorem xorClauses_nodup_head_len (n m j : Nat) :
    (SignedSumCount.xorClauses n m j).Nodup ∧
    ∀ c ∈ SignedSumCount.xorClauses n m j, clauseHeadVar c = some (n + m + j) ∧ 2 ≤ c.length := by
  unfold SignedSumCount.xorClauses
  by_cases hj : j = 0
  · subst hj
    simp only [ite_true]
    refine ⟨?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, and_true]
      intro h; injection h with h1 _; injection h1 with _ hp; cases hp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ⟨rfl, by simp⟩
  · simp only [hj, ite_false]
    refine ⟨?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; injection h with _ h2; injection h2 with h3 _; injection h3 with _ hp; cases hp
      · intro h; injection h with h1 _; injection h1 with _ hp; cases hp
      · intro h; injection h with h1 _; injection h1 with _ hp; cases hp
      · intro h; injection h with h1 _; injection h1 with _ hp; cases hp
      · intro h; injection h with h1 _; injection h1 with _ hp; cases hp
      · intro h; injection h with _ h2; injection h2 with h3 _; injection h3 with _ hp; cases hp
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp⟩

private theorem nodup_flatMap_range :
    ∀ (k : Nat) (f : Nat → SignedSumCount.CNF),
      (∀ j < k, (f j).Nodup) →
      (∀ j₁ < k, ∀ j₂ < k, ∀ c, c ∈ f j₁ → c ∈ f j₂ → j₁ = j₂) →
      ((List.range k).flatMap f).Nodup
  | 0, _, _, _ => List.nodup_nil
  | k + 1, f, hnd, hdisj => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨nodup_flatMap_range k f (fun j hj => hnd j (by omega))
              (fun j₁ hj₁ j₂ hj₂ c hc₁ hc₂ => hdisj j₁ (by omega) j₂ (by omega) c hc₁ hc₂),
            hnd k (Nat.lt_succ_self k), ?_⟩
    intro c₁ hc₁ c₂ hc₂ heq
    subst heq
    rcases List.mem_flatMap.mp hc₁ with ⟨j, hj, hcj⟩
    have hj_lt : j < k := List.mem_range.mp hj
    have hjk := hdisj j (by omega) k (Nat.lt_succ_self k) c₁ hcj hc₂
    omega

/-- Guard 1 Theorem: If every monomial in `p` is duplicate-free (`∀ mono ∈ p, mono.Nodup`),
    then `SignedSumCount.cnf n p` is unconditionally duplicate-free (`Nodup`). -/
theorem cnf_nodup_of_mono_nodup (n : Nat) (p : SignedSumCount.Poly)
    (hmono : ∀ mono ∈ p, mono.Nodup) :
    (SignedSumCount.cnf n p).Nodup := by
  let m := p.length
  obtain ⟨hnd_y, hhd_y⟩ := yBlock_nodup_and_head n 0 p hmono
  have hnd_z : (SignedSumCount.zBlock n m).Nodup := by
    unfold SignedSumCount.zBlock
    apply nodup_flatMap_range m (SignedSumCount.xorClauses n m)
    · intro j _; exact (xorClauses_nodup_head_len n m j).1
    · intro j₁ _ j₂ _ c hc₁ hc₂
      have h1 := ((xorClauses_nodup_head_len n m j₁).2 c hc₁).1
      have h2 := ((xorClauses_nodup_head_len n m j₂).2 c hc₂).1
      rw [h1] at h2
      injection h2 with hv
      omega
  have hhd_z : ∀ c ∈ SignedSumCount.zBlock n m,
      (∃ j < m, clauseHeadVar c = some (n + m + j)) ∧ 2 ≤ c.length := by
    intro c hc
    unfold SignedSumCount.zBlock at hc
    rcases List.mem_flatMap.mp hc with ⟨j, hj, hcj⟩
    obtain ⟨hhd, hlen⟩ := (xorClauses_nodup_head_len n m j).2 c hcj
    exact ⟨⟨j, List.mem_range.mp hj, hhd⟩, hlen⟩
  have hnd_yz : (SignedSumCount.yBlock n 0 p ++ SignedSumCount.zBlock n m).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd_y, hnd_z, ?_⟩
    intro c₁ hc₁ c₂ hc₂ heq
    subst heq
    obtain ⟨k, hk, h1⟩ := hhd_y c₁ hc₁
    obtain ⟨⟨j, _, h2⟩, _⟩ := hhd_z c₁ hc₂
    rw [h1] at h2
    injection h2 with hv
    omega
  unfold SignedSumCount.cnf
  rw [List.nodup_append]
  refine ⟨hnd_yz, ?_, ?_⟩
  · unfold SignedSumCount.unitClause
    by_cases hm : p.length = 0
    · simp [hm]
    · simp [hm]
  · intro c₁ hc₁ c₂ hc₂ heq
    subst heq
    unfold SignedSumCount.unitClause at hc₂
    by_cases hm : p.length = 0
    · simp [hm] at hc₂
    · simp only [hm, ite_false, List.mem_singleton] at hc₂
      rcases List.mem_append.mp hc₁ with hy | hz
      · obtain ⟨k, hk, h1⟩ := hhd_y c₁ hy
        rw [hc₂] at h1
        injection h1 with hv
        omega
      · obtain ⟨_, hlen⟩ := hhd_z c₁ hz
        rw [hc₂] at hlen
        cases hlen with
        | step h => cases h

theorem cnf_dedupPoly_nodup (n : Nat) (p : SignedSumCount.Poly) :
    (SignedSumCount.cnf n (dedupPoly p)).Nodup := by
  apply cnf_nodup_of_mono_nodup
  intro mono hmono
  rcases List.mem_map.mp hmono with ⟨m, _, rfl⟩
  exact dedupMono_nodup m

/-! ### 5.3 Guard 2: Unused-Variable Compaction (`occurringVars`, `compactPoly`, `AllOccur`, `2 ^ unused`) -/

def occursInPoly (p : SignedSumCount.Poly) (i : Nat) : Bool :=
  p.any (fun mono => mono.contains i)

def occurringVars (n : Nat) (p : SignedSumCount.Poly) : List Nat :=
  (List.range n).filter (occursInPoly p)

def indexOfNat : List Nat → Nat → Nat
  | [], _ => 0
  | v :: vs, i => if v = i then 0 else 1 + indexOfNat vs i

def compactPoly (vars : List Nat) (p : SignedSumCount.Poly) : SignedSumCount.Poly :=
  p.map (fun mono => mono.map (indexOfNat vars))

def AllOccur (numV : Nat) (f : SignedSumCount.CNF) : Prop :=
  ∀ v < numV, ∃ c ∈ f, ∃ l ∈ c, l.1 = v

def extractVec (vars : List Nat) (x : List Bool) : List Bool :=
  vars.map (SignedSumCount.lookup x)

private theorem indexOfNat_lt_and_getElem {vars : List Nat} (hnd : vars.Nodup) :
    ∀ {i : Nat}, i ∈ vars →
      ∃ hlt : indexOfNat vars i < vars.length, vars[indexOfNat vars i]'hlt = i := by
  induction vars with
  | nil => intro _ hm; nomatch hm
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    intro i hi
    by_cases hvi : v = i
    · subst hvi
      have hidx : indexOfNat (v :: vs) v = 0 := if_pos rfl
      refine ⟨by rw [hidx]; exact Nat.succ_pos vs.length, ?_⟩
      simp only [hidx, List.getElem_cons_zero]
    · have hidx : indexOfNat (v :: vs) i = (indexOfNat vs i) + 1 := by
        change (if v = i then 0 else 1 + indexOfNat vs i) = (indexOfNat vs i) + 1
        rw [if_neg hvi, Nat.add_comm]
      have hir : i ∈ vs := by
        rcases List.mem_cons.mp hi with rfl | hr
        · exact False.elim (hvi rfl)
        · exact hr
      obtain ⟨hlt, hget⟩ := ih hnd.2 hir
      refine ⟨by rw [hidx]; exact Nat.succ_lt_succ hlt, ?_⟩
      simp only [hidx, List.getElem_cons_succ, hget]

private theorem getElem_indexOfNat {vars : List Nat} (hnd : vars.Nodup) :
    ∀ (k : Nat) (hk : k < vars.length), indexOfNat vars (vars[k]'hk) = k := by
  induction vars with
  | nil => intro _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    intro k hk
    cases k with
    | zero =>
      exact if_pos rfl
    | succ k' =>
      have hk' : k' < vs.length := Nat.lt_of_succ_lt_succ hk
      have hne : v ≠ vs[k']'hk' := fun heq => hnd.1 (heq ▸ List.getElem_mem hk')
      change (if v = vs[k']'hk' then 0 else 1 + indexOfNat vs (vs[k']'hk')) = k' + 1
      rw [if_neg hne, ih hnd.2 k' hk', Nat.add_comm]

private theorem lookup_extractVec {vars : List Nat} (hnd : vars.Nodup) (x : List Bool)
    {i : Nat} (hi : i ∈ vars) :
    SignedSumCount.lookup (extractVec vars x) (indexOfNat vars i) = SignedSumCount.lookup x i := by
  obtain ⟨hlt, hget⟩ := indexOfNat_lt_and_getElem hnd hi
  unfold SignedSumCount.lookup extractVec
  have hlen : (vars.map (SignedSumCount.lookup x)).length = vars.length := List.length_map _
  rw [List.getElem?_eq_getElem (hlen ▸ hlt), List.getElem_map, Option.getD_some, hget]; rfl

private theorem mem_occurringVars_of_mem_mono {n : Nat} {p : SignedSumCount.Poly}
    (hwf : SignedSumCount.WellFormed n p) {mono : SignedSumCount.Monomial} (hm : mono ∈ p)
    {i : Nat} (hi : i ∈ mono) :
    i ∈ occurringVars n p := by
  unfold occurringVars
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr (hwf mono hm i hi), ?_⟩
  unfold occursInPoly
  exact List.any_eq_true.mpr ⟨mono, hm, List.contains_iff_mem.mpr hi⟩

theorem compactPoly_wf_deg_nodup (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p) :
    let vars := occurringVars n p
    let p_comp := compactPoly vars p
    vars.Nodup ∧
    vars.length ≤ n ∧
    p_comp.length = p.length ∧
    SignedSumCount.degree p_comp = SignedSumCount.degree p ∧
    SignedSumCount.WellFormed vars.length p_comp ∧
    ((∀ mono ∈ p, mono.Nodup) → ∀ mono' ∈ p_comp, mono'.Nodup) := by
  dsimp only
  let vars := occurringVars n p
  have hnd : vars.Nodup := nodup_filter_bool (occursInPoly p) (nodup_range_nat _)
  have hlen_le : vars.length ≤ n := by
    dsimp only [vars, occurringVars]
    have h := List.length_filter_le (occursInPoly p) (List.range n)
    simpa using h
  have hdeg_gen : ∀ q : SignedSumCount.Poly,
      SignedSumCount.degree (compactPoly vars q) = SignedSumCount.degree q := by
    intro q
    induction q with
    | nil => rfl
    | cons m rest ih =>
      simp only [compactPoly, List.map_cons, SignedSumCount.degree, List.foldr_cons, List.length_map]
      exact congrArg (max m.length) ih
  have hdeg := hdeg_gen p
  have hwf_c : SignedSumCount.WellFormed vars.length (compactPoly vars p) := by
    intro mono' hmono' j hj
    rcases List.mem_map.mp hmono' with ⟨mono, hmono, rfl⟩
    rcases List.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact (indexOfNat_lt_and_getElem hnd (mem_occurringVars_of_mem_mono hwf hmono hi)).1
  refine ⟨hnd, hlen_le, List.length_map _, hdeg, hwf_c, ?_⟩
  intro hmono_nd mono' hmono'
  rcases List.mem_map.mp hmono' with ⟨mono, hmono, rfl⟩
  apply map_nodup_of_inj_mem (indexOfNat vars) (hmono_nd mono hmono)
  intro i₁ hi₁ i₂ hi₂ heq
  obtain ⟨hlt₁, hget₁⟩ := indexOfNat_lt_and_getElem hnd (mem_occurringVars_of_mem_mono hwf hmono hi₁)
  obtain ⟨hlt₂, hget₂⟩ := indexOfNat_lt_and_getElem hnd (mem_occurringVars_of_mem_mono hwf hmono hi₂)
  have hcongr : vars[indexOfNat vars i₁]'hlt₁ = vars[indexOfNat vars i₂]'hlt₂ := by
    congr 1
  rw [hget₁, hget₂] at hcongr
  exact hcongr

private theorem yBlock_contains_kth (n : Nat) :
    ∀ (j : Nat) (rest : SignedSumCount.Poly) (k : Nat) (hk : k < rest.length) (c : SignedSumCount.Clause),
      c ∈ SignedSumCount.monoClauses (n + j + k) (rest[k]'hk) →
      c ∈ SignedSumCount.yBlock n j rest
  | _, [], _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | j, m :: rest, 0, _, c, hc => by
    unfold SignedSumCount.yBlock
    rw [List.mem_append]
    exact Or.inl (by simpa using hc)
  | j, _ :: rest, k + 1, hk, c, hc => by
    unfold SignedSumCount.yBlock
    rw [List.mem_append]
    right
    have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
    have heq : n + (j + 1) + k = n + j + (k + 1) := by omega
    exact yBlock_contains_kth n (j + 1) rest k hk' c (by simpa [heq] using hc)

/-- Guard 2 `AllOccur` Theorem: for any non-empty well-formed polynomial (`p ≠ []`),
    every variable `v < numVars vars.length (compactPoly vars p)` occurs in at least one clause! -/
theorem cnf_compactPoly_allOccur (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p) (hne : p ≠ []) :
    let vars := occurringVars n p
    let p_comp := compactPoly vars p
    AllOccur (SignedSumCount.numVars vars.length p_comp) (SignedSumCount.cnf vars.length p_comp) := by
  dsimp only
  let vars := occurringVars n p
  let n_occ := vars.length
  let p_comp := compactPoly vars p
  let m := p_comp.length
  have hnd : vars.Nodup := nodup_filter_bool (occursInPoly p) (nodup_range_nat _)
  have hm_eq : m = p.length := List.length_map _
  have hm_pos : 0 < m := by
    cases p with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp [m, p_comp, compactPoly]
  intro v hv
  unfold SignedSumCount.numVars at hv
  by_cases hv1 : v < n_occ
  · -- `v < n_occ`: `vars[v]` occurs in some `mono ∈ p`
    have hmem_v : vars[v]'hv1 ∈ vars := List.getElem_mem hv1
    have hocc : occursInPoly p (vars[v]'hv1) = true := (List.mem_filter.mp hmem_v).2
    unfold occursInPoly at hocc
    rcases List.any_eq_true.mp hocc with ⟨mono, hmono_mem, hcont⟩
    have hi_in_mono : vars[v]'hv1 ∈ mono := List.contains_iff_mem.mp hcont
    rcases List.getElem_of_mem hmono_mem with ⟨k, hk, hget_k⟩
    have hk_comp : k < p_comp.length := by dsimp only [p_comp, compactPoly]; rw [List.length_map]; exact hk
    have hmono_comp : p_comp[k]'hk_comp = mono.map (indexOfNat vars) := by
      simp [p_comp, compactPoly, hget_k]
    have hv_in_comp : v ∈ p_comp[k]'hk_comp := by
      rw [hmono_comp]
      exact List.mem_map.mpr ⟨vars[v]'hv1, hi_in_mono, getElem_indexOfNat hnd v hv1⟩
    let cl : SignedSumCount.Clause := [(n_occ + k, false), (v, true)]
    have hcl_mc : cl ∈ SignedSumCount.monoClauses (n_occ + 0 + k) (p_comp[k]'hk_comp) := by
      simp only [Nat.add_zero, SignedSumCount.monoClauses, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨v, hv_in_comp, rfl⟩)
    have hcl_y : cl ∈ SignedSumCount.yBlock n_occ 0 p_comp :=
      yBlock_contains_kth n_occ 0 p_comp k hk_comp cl hcl_mc
    refine ⟨cl, ?_, (v, true), by simp [cl], rfl⟩
    unfold SignedSumCount.cnf
    exact List.mem_append_left _ (List.mem_append_left _ hcl_y)
  · by_cases hv2 : v < n_occ + m
    · -- `n_occ ≤ v < n_occ + m`: `v = n_occ + k`, head of `(v, true) :: ...` in `monoClauses`
      let k := v - n_occ
      have hk : k < p_comp.length := by omega
      have hvk : n_occ + 0 + k = v := by omega
      let cl : SignedSumCount.Clause := (v, true) :: (p_comp[k]'hk).map (fun i => (i, false))
      have hcl_mc : cl ∈ SignedSumCount.monoClauses (n_occ + 0 + k) (p_comp[k]'hk) := by
        rw [hvk]
        simp [SignedSumCount.monoClauses, cl]
      have hcl_y : cl ∈ SignedSumCount.yBlock n_occ 0 p_comp :=
        yBlock_contains_kth n_occ 0 p_comp k hk cl hcl_mc
      refine ⟨cl, ?_, (v, true), List.mem_cons_self .., rfl⟩
      unfold SignedSumCount.cnf
      exact List.mem_append_left _ (List.mem_append_left _ hcl_y)
    · dsimp only [n_occ, m, p_comp, vars] at hv hv1 hv2 ⊢
      let j := v - ((occurringVars n p).length + (compactPoly (occurringVars n p) p).length)
      have hj : j < (compactPoly (occurringVars n p) p).length := by omega
      have hvj : (occurringVars n p).length + (compactPoly (occurringVars n p) p).length + j = v := by omega
      by_cases hj0 : j = 0
      · let cl : SignedSumCount.Clause := [(v, false), (n_occ, true)]
        have hcl_z : cl ∈ SignedSumCount.zBlock n_occ m := by
          unfold SignedSumCount.zBlock
          refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hm_pos, ?_⟩
          unfold SignedSumCount.xorClauses
          rw [if_pos rfl]
          dsimp only [n_occ, m, p_comp, vars] at *
          have hv0 : (occurringVars n p).length + (compactPoly (occurringVars n p) p).length = v := by omega
          rw [hv0]
          exact List.mem_cons_self ..
        refine ⟨cl, ?_, (v, false), List.mem_cons_self .., rfl⟩
        unfold SignedSumCount.cnf
        exact List.mem_append_left _ (List.mem_append_right _ hcl_z)
      · let cl : SignedSumCount.Clause := [(v, false), (v - 1, true), ((occurringVars n p).length + j, true)]
        have hcl_z : cl ∈ SignedSumCount.zBlock (occurringVars n p).length (compactPoly (occurringVars n p) p).length := by
          unfold SignedSumCount.zBlock
          refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          unfold SignedSumCount.xorClauses
          rw [if_neg hj0, hvj]
          exact List.mem_cons_self ..
        refine ⟨cl, ?_, (v, false), List.mem_cons_self .., rfl⟩
        unfold SignedSumCount.cnf
        exact List.mem_append_left _ (List.mem_append_right _ hcl_z)

private theorem eval_compactPoly (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p) (x : List Bool) :
    SignedSumCount.eval (extractVec (occurringVars n p) x) (compactPoly (occurringVars n p) p) =
      SignedSumCount.eval x p := by
  let vars := occurringVars n p
  have hnd : vars.Nodup := nodup_filter_bool (occursInPoly p) (nodup_range_nat _)
  unfold SignedSumCount.eval SignedSumCount.forcedY compactPoly
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro mono hmono
  unfold SignedSumCount.monoVal
  -- Show `(mono.map (indexOfNat vars)).all (lookup (extractVec vars x)) = mono.all (lookup x)`
  have hall_map : ∀ (ms : List Nat),
      (∀ i ∈ ms, i ∈ vars) →
      (ms.map (indexOfNat vars)).all (SignedSumCount.lookup (extractVec vars x)) =
        ms.all (SignedSumCount.lookup x) := by
    intro ms
    induction ms with
    | nil => intros; rfl
    | cons i mr ihm =>
      intro hms
      simp only [List.map_cons, List.all_cons]
      rw [lookup_extractVec hnd x (hms i (List.mem_cons_self ..)),
          ihm (fun j hj => hms j (List.mem_cons_of_mem _ hj))]
  exact hall_map mono (fun i hi => mem_occurringVars_of_mem_mono hwf hmono hi)

private theorem sum_countP_allVecs1 {α : Type} (xs : List α) (f : α → List Bool → Bool) :
    (xs.map (fun x => (SignedSumCount.allVecs 1).countP (f x))).sum =
      (xs.map (fun x => if f x [false] then 1 else 0)).sum +
      (xs.map (fun x => if f x [true] then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xr ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h1 : (SignedSumCount.allVecs 1).countP (f x) =
        (if f x [false] then 1 else 0) + (if f x [true] then 1 else 0) := by
      change ([[false], [true]] : List (List Bool)).countP (f x) = _
      by_cases hf : f x [false] = true <;> by_cases ht : f x [true] = true <;> simp [hf, ht] <;> omega
    rw [h1]; omega

private theorem countP_extractVec_filter_range (keep : Nat → Bool) :
    ∀ (n : Nat) (Qpred : List Bool → Bool),
      let vars := (List.range n).filter keep
      (SignedSumCount.allVecs n).countP (fun x => Qpred (extractVec vars x)) =
        2 ^ (n - vars.length) * (SignedSumCount.allVecs vars.length).countP Qpred
  | 0, Qpred => by
    simp [SignedSumCount.allVecs, extractVec]
  | n + 1, Qpred => by
    dsimp only
    let varsN := (List.range n).filter keep
    have hsplit := SignedSumCount.countP_allVecs_add
      (fun x => Qpred (extractVec ((List.range (n + 1)).filter keep) x)) n 1
    have hn1 : n + 1 = n + 1 := rfl
    rw [hsplit, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    have hextract_left : ∀ (x : List Bool) (hx : x.length = n) (b : Bool),
        extractVec varsN (x ++ [b]) = extractVec varsN x := by
      intro x hx b
      unfold extractVec
      apply List.map_congr_left
      intro v hv
      have hvlt : v < x.length := hx ▸ List.mem_range.mp (List.mem_filter.mp hv).1
      exact SignedSumCount.lookup_append_left x [b] v hvlt
    cases hk : keep n with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.append_nil]
      change ((SignedSumCount.allVecs n).map (fun x =>
        (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec varsN (x ++ w))))).sum =
        2 ^ (n + 1 - varsN.length) * (SignedSumCount.allVecs varsN.length).countP Qpred
      have hlen_le : varsN.length ≤ n := by
        simpa using List.length_filter_le keep (List.range n)
      have hstep : ∀ x ∈ SignedSumCount.allVecs n,
          (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec varsN (x ++ w))) =
          2 * (if Qpred (extractVec varsN x) then 1 else 0) := by
        intro x hx
        have hxlen := (SignedSumCount.mem_allVecs n x).1 hx
        have ha1 : SignedSumCount.allVecs 1 = [[false], [true]] := rfl
        rw [ha1]
        simp only [List.countP_cons, List.countP_nil]
        rw [hextract_left x hxlen false, hextract_left x hxlen true]
        cases Qpred (extractVec varsN x) <;> simp
      rw [SignedSumCount.sum_map_congr_mem _ _ _ hstep]
      have hmul2 : ∀ xs : List (List Bool),
          (xs.map (fun x => 2 * (if Qpred (extractVec varsN x) then 1 else 0))).sum =
          2 * (xs.map (fun x => if Qpred (extractVec varsN x) then 1 else 0)).sum := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xr ih => simp only [List.map_cons, List.sum_cons, ih]; omega
      rw [hmul2, ← SignedSumCount.countP_eq_sum_indicator]
      dsimp only [varsN] at hlen_le ⊢
      rw [countP_extractVec_filter_range keep n Qpred]
      have hsub : n + 1 - ((List.range n).filter keep).length = (n - ((List.range n).filter keep).length) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
    | true =>
      simp only [ite_true, List.length_append, List.length_singleton]
      change ((SignedSumCount.allVecs n).map (fun x =>
        (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec (varsN ++ [n]) (x ++ w))))).sum =
        2 ^ (n + 1 - (varsN.length + 1)) * (SignedSumCount.allVecs (varsN.length + 1)).countP Qpred
      have hlen_le : varsN.length ≤ n := by
        simpa using List.length_filter_le keep (List.range n)
      have hsub : n + 1 - (varsN.length + 1) = n - varsN.length := by omega
      rw [hsub]
      have hstep : ∀ x ∈ SignedSumCount.allVecs n,
          (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec (varsN ++ [n]) (x ++ w))) =
          (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec varsN x ++ w)) := by
        intro x hx
        have hxlen := (SignedSumCount.mem_allVecs n x).1 hx
        have ha1 : SignedSumCount.allVecs 1 = [[false], [true]] := rfl
        rw [ha1]
        have hex_app : ∀ b : Bool,
            extractVec (varsN ++ [n]) (x ++ [b]) = extractVec varsN x ++ [b] := by
          intro b
          unfold extractVec
          rw [List.map_append, List.map_singleton]
          congr 1
          · exact hextract_left x hxlen b
          · have hright := SignedSumCount.lookup_append_right x [b] 0
            rw [hxlen, Nat.add_zero] at hright
            rw [hright]; rfl
        simp only [List.countP_cons, List.countP_nil, hex_app]
      rw [SignedSumCount.sum_map_congr_mem _ _ _ hstep]
      have ih0 := countP_extractVec_filter_range keep n (fun u => Qpred (u ++ [false]))
      have ih1 := countP_extractVec_filter_range keep n (fun u => Qpred (u ++ [true]))
      dsimp only at ih0 ih1
      have hsum1 : ((SignedSumCount.allVecs n).map (fun x =>
          (SignedSumCount.allVecs 1).countP (fun w => Qpred (extractVec varsN x ++ w)))).sum =
          (SignedSumCount.allVecs n).countP (fun x => Qpred (extractVec varsN x ++ [false])) +
          (SignedSumCount.allVecs n).countP (fun x => Qpred (extractVec varsN x ++ [true])) := by
        rw [sum_countP_allVecs1 (SignedSumCount.allVecs n) (fun x w => Qpred (extractVec varsN x ++ w)),
            SignedSumCount.countP_eq_sum_indicator, SignedSumCount.countP_eq_sum_indicator]
      rw [hsum1, ih0, ih1, ← Nat.mul_add]
      congr 1
      rw [SignedSumCount.countP_allVecs_add Qpred varsN.length 1,
          sum_countP_allVecs1 (SignedSumCount.allVecs varsN.length) (fun u w => Qpred (u ++ w)),
          SignedSumCount.countP_eq_sum_indicator, SignedSumCount.countP_eq_sum_indicator]

/-- Guard 2 Exact `2 ^ unused` Scaling Theorem (`zeros`, `models`, and `signedSum`!). -/
theorem compactPoly_preserves_counts (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p) :
    let vars := occurringVars n p
    let unused := n - vars.length
    let p_comp := compactPoly vars p
    SignedSumCount.zeros n p = 2 ^ unused * SignedSumCount.zeros vars.length p_comp ∧
    SignedSumCount.models n p = 2 ^ unused * SignedSumCount.models vars.length p_comp ∧
    SignedSumCount.signedSum n p = (2 ^ unused : Int) * SignedSumCount.signedSum vars.length p_comp := by
  dsimp only
  let vars := occurringVars n p
  let unused := n - vars.length
  let p_comp := compactPoly vars p
  have hspec := compactPoly_wf_deg_nodup n p hwf
  dsimp only at hspec
  have hlen_le : vars.length ≤ n := hspec.2.1
  have hwf_c : SignedSumCount.WellFormed vars.length p_comp := hspec.2.2.2.2.1
  have hz : SignedSumCount.zeros n p = 2 ^ unused * SignedSumCount.zeros vars.length p_comp := by
    unfold SignedSumCount.zeros
    have hcongr : (SignedSumCount.allVecs n).countP (fun x => !SignedSumCount.eval x p) =
        (SignedSumCount.allVecs n).countP (fun x => !SignedSumCount.eval (extractVec vars x) p_comp) :=
      List.countP_congr fun x _ => by rw [eval_compactPoly n p hwf x]
    rw [hcongr]
    exact countP_extractVec_filter_range (occursInPoly p) n (fun u => !SignedSumCount.eval u p_comp)
  have hm : SignedSumCount.models n p = 2 ^ unused * SignedSumCount.models vars.length p_comp := by
    rw [SignedSumCount.models_eq_zeros n p hwf,
        SignedSumCount.models_eq_zeros vars.length p_comp hwf_c, hz]
  refine ⟨hz, hm, ?_⟩
  rw [SignedSumCount.signedSum_eq_zeros, SignedSumCount.signedSum_eq_zeros, hz]
  have hpow : (2 ^ n : Int) = (2 ^ unused : Int) * (2 ^ vars.length : Int) := by
    have hn : n = unused + vars.length := by omega
    conv => lhs; rw [hn]
    rw [Int.pow_add]
  dsimp only [vars, unused, p_comp] at hpow ⊢
  rw [hpow]
  push_cast
  int_ring

/-! ### 5.4 Guard 3: Empty / Small-`numV` Base Cases & Decided Countermodel Witnesses -/

theorem signedSum_empty_poly (n : Nat) :
    SignedSumCount.signedSum n [] = (2 ^ n : Int) := by
  rw [SignedSumCount.signedSum_eq_zeros]
  have hz : SignedSumCount.zeros n [] = 2 ^ n := by
    unfold SignedSumCount.zeros
    have hall : (SignedSumCount.allVecs n).countP (fun _ => true) = (SignedSumCount.allVecs n).length := by
      induction SignedSumCount.allVecs n with
      | nil => rfl
      | cons _ t ih => simp [ih]
    have hev : ∀ x : List Bool, (!SignedSumCount.eval x []) = true := fun _ => rfl
    rw [List.countP_congr (fun x _ => by rw [hev x]), hall, SignedSumCount.length_allVecs]
  rw [hz, Int.natCast_pow]
  change 2 * (2 ^ n : Int) - (2 ^ n : Int) = (2 ^ n : Int)
  omega

/-- Decided witnesses for Guards 1-3 (`[[0, 0]]` duplicate clause collision, `n = 5` `[[0, 1, 2]]`
    `2 ^ 2 = 4` unused-variable scaling, and `n = 1` `[[0]]` `numVars = 3 < 4` base case). -/
theorem guard_countermodel_witnesses :
    (decide ((SignedSumCount.cnf 2 [[0, 0]]).Nodup) = false ∧
     decide ((SignedSumCount.cnf 2 (dedupPoly [[0, 0]])).Nodup) = true ∧
     SignedSumCount.signedSum 2 [[0, 0]] = 0) ∧
    ((occurringVars 5 [[0, 1, 2]]).length = 3 ∧
     SignedSumCount.models 5 [[0, 1, 2]] = 28 ∧
     SignedSumCount.models 3 (compactPoly (occurringVars 5 [[0, 1, 2]]) [[0, 1, 2]]) = 7 ∧
     SignedSumCount.signedSum 5 [[0, 1, 2]] = 24) ∧
    (SignedSumCount.numVars 1 [[0]] = 3 ∧
     SignedSumCount.signedSum 1 [[0]] = 0) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide⟩⟩

/-! ### 5.5 `CMP-029` Full-List Fresh-Index Width-4-to-Width-3 Compiler & Bit Encoder (`FI-13`) -/

def negLit (l : SignedSumCount.Lit) : SignedSumCount.Lit := (l.1, !l.2)

/-- Single-clause parsimonious width-4-to-width-3 split allocating fresh variable `w = nextVar`
    defining `w ↔ (l₀ ∨ l₁)` when `c` has length 4, and emitting `c` unchanged when `c.length ≤ 3`. -/
def compileClause4To3 (nextVar : Nat) : SignedSumCount.Clause → Nat × SignedSumCount.CNF
  | [l₀, l₁, l₂, l₃] =>
    let w := nextVar
    (w + 1,
     [ [(w, false), l₀, l₁],
       [(w, true), negLit l₀],
       [(w, true), negLit l₁],
       [(w, true), l₂, l₃] ])
  | c => (nextVar, [c])

/-- Full-list fresh-index width-4-to-width-3 parsimonious CNF compiler over `SignedSumCount.CNF`. -/
def compileWidth4To3CNF : Nat → SignedSumCount.CNF → Nat × SignedSumCount.CNF
  | nextVar, [] => (nextVar, [])
  | nextVar, c :: cs =>
    let (nextVar₁, c₃) := compileClause4To3 nextVar c
    let (nextVar₂, cs₃) := compileWidth4To3CNF nextVar₁ cs
    (nextVar₂, c₃ ++ cs₃)

private theorem compileClause4To3_shape (nextVar : Nat) (c : SignedSumCount.Clause)
    (hw4 : c.length ≤ 4) (hvars : ∀ l ∈ c, l.1 < nextVar) :
    let (nv', c₃) := compileClause4To3 nextVar c
    nextVar ≤ nv' ∧ nv' ≤ nextVar + 1 ∧
    c₃.length ≤ 4 ∧
    (∀ c' ∈ c₃, c'.length ≤ 3) ∧
    (∀ c' ∈ c₃, ∀ l ∈ c', l.1 < nv') := by
  match c with
  | [] => exact ⟨Nat.le_refl _, by omega, by simp, by simp, fun c' hc' l hl => by simp at hc'; subst hc'; cases hl⟩
  | [l₀] =>
    exact ⟨Nat.le_refl _, by omega, by simp, by simp,
      fun c' hc' l hl => by simp at hc'; subst hc'; exact hvars l hl⟩
  | [l₀, l₁] =>
    exact ⟨Nat.le_refl _, by omega, by simp, by simp,
      fun c' hc' l hl => by simp at hc'; subst hc'; exact hvars l hl⟩
  | [l₀, l₁, l₂] =>
    exact ⟨Nat.le_refl _, by omega, by simp, by simp,
      fun c' hc' l hl => by simp at hc'; subst hc'; exact hvars l hl⟩
  | [l₀, l₁, l₂, l₃] =>
    dsimp only [compileClause4To3]
    have h0 : l₀.1 < nextVar := hvars l₀ (by simp)
    have h1 : l₁.1 < nextVar := hvars l₁ (by simp)
    have h2 : l₂.1 < nextVar := hvars l₂ (by simp)
    have h3 : l₃.1 < nextVar := hvars l₃ (by simp)
    refine ⟨by omega, Nat.le_refl _, by simp, ?_, ?_⟩
    · intro c' hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> simp
    · intro c' hc' l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | hl1
        · dsimp only; omega
        · rcases hl1 with rfl | rfl
          · omega
          · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, negLit] at hl
        rcases hl with rfl | rfl
        · dsimp only; omega
        · dsimp only; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, negLit] at hl
        rcases hl with rfl | rfl
        · dsimp only; omega
        · dsimp only; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | hl1
        · dsimp only; omega
        · rcases hl1 with rfl | rfl
          · omega
          · omega
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hw4

private theorem lookup_take_lt (a : List Bool) {i k : Nat} (hi : i < k) :
    SignedSumCount.lookup (a.take k) i = SignedSumCount.lookup a i := by
  unfold SignedSumCount.lookup
  by_cases ha : i < a.length
  · have htk : i < (a.take k).length := by rw [List.length_take]; omega
    rw [List.getElem?_eq_getElem htk, List.getElem?_eq_getElem ha, List.getElem_take]
  · have htk : ¬ (i < (a.take k).length) := by rw [List.length_take]; omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt htk), List.getElem?_eq_none (Nat.le_of_not_lt ha)]

private theorem clauseSat_take_of_vars_lt {c : SignedSumCount.Clause} {k : Nat}
    (hcl : ∀ l ∈ c, l.1 < k) (a : List Bool) :
    SignedSumCount.clauseSat (a.take k) c = SignedSumCount.clauseSat a c := by
  unfold SignedSumCount.clauseSat
  induction c with
  | nil => rfl
  | cons l lr ihl =>
    simp only [List.any_cons, ihl (fun l' hl' => hcl l' (List.mem_cons_of_mem _ hl'))]
    unfold SignedSumCount.litSat
    rw [lookup_take_lt a (hcl l (List.mem_cons_self ..))]

private theorem cnfSat_take_of_vars_lt {φ : SignedSumCount.CNF} {k : Nat}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < k) (a : List Bool) :
    SignedSumCount.cnfSat (a.take k) φ = SignedSumCount.cnfSat a φ := by
  unfold SignedSumCount.cnfSat
  induction φ with
  | nil => rfl
  | cons c cr ih =>
    simp only [List.all_cons]
    rw [clauseSat_take_of_vars_lt (hvars c (List.mem_cons_self ..)) a,
        ih (fun c' hc' l hl => hvars c' (List.mem_cons_of_mem _ hc') l hl)]

private theorem compileClause4To3_fibre (nextVar : Nat) (l₀ l₁ l₂ l₃ : SignedSumCount.Lit)
    (hvars : ∀ l ∈ ([l₀, l₁, l₂, l₃] : SignedSumCount.Clause), l.1 < nextVar)
    (a : List Bool) (hlen : a.length = nextVar) (b : Bool) :
    SignedSumCount.cnfSat (a ++ [b]) (compileClause4To3 nextVar [l₀, l₁, l₂, l₃]).2 =
      ((b == (SignedSumCount.litSat a l₀ || SignedSumCount.litSat a l₁)) &&
       SignedSumCount.clauseSat a [l₀, l₁, l₂, l₃]) := by
  have hl : ∀ l ∈ ([l₀, l₁, l₂, l₃] : SignedSumCount.Clause),
      SignedSumCount.litSat (a ++ [b]) l = SignedSumCount.litSat a l := by
    intro l hmem
    unfold SignedSumCount.litSat
    rw [SignedSumCount.lookup_append_left a [b] l.1 (hlen ▸ hvars l hmem)]
  have hneg : ∀ l ∈ ([l₀, l₁, l₂, l₃] : SignedSumCount.Clause),
      SignedSumCount.litSat (a ++ [b]) (negLit l) = !SignedSumCount.litSat a l := by
    intro l hmem
    unfold SignedSumCount.litSat negLit
    dsimp only
    rw [SignedSumCount.lookup_append_left a [b] l.1 (hlen ▸ hvars l hmem)]
    cases SignedSumCount.lookup a l.1 <;> cases l.2 <;> rfl
  have hw_f : SignedSumCount.litSat (a ++ [b]) (nextVar, false) = !b := by
    unfold SignedSumCount.litSat; dsimp only
    have hr := SignedSumCount.lookup_append_right a [b] 0
    rw [hlen, Nat.add_zero] at hr
    rw [hr]; cases b <;> rfl
  have hw_t : SignedSumCount.litSat (a ++ [b]) (nextVar, true) = b := by
    unfold SignedSumCount.litSat; dsimp only
    have hr := SignedSumCount.lookup_append_right a [b] 0
    rw [hlen, Nat.add_zero] at hr
    rw [hr]; cases b <;> rfl
  dsimp only [compileClause4To3]
  simp only [SignedSumCount.cnfSat, SignedSumCount.clauseSat, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil]
  rw [hw_f, hw_t,
      hl l₀ (by simp), hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp),
      hneg l₀ (by simp), hneg l₁ (by simp)]
  cases SignedSumCount.litSat a l₀ <;>
  cases SignedSumCount.litSat a l₁ <;>
  cases SignedSumCount.litSat a l₂ <;>
  cases SignedSumCount.litSat a l₃ <;>
  cases b <;> rfl

private theorem compileWidth4To3CNF_countP_aux :
    ∀ (φ : SignedSumCount.CNF) (nextVar : Nat) (P : List Bool → Bool),
      (∀ c ∈ φ, c.length ≤ 4) →
      (∀ c ∈ φ, ∀ l ∈ c, l.1 < nextVar) →
      let (nv', φ₃) := compileWidth4To3CNF nextVar φ
      (SignedSumCount.allVecs nv').countP (fun a => P (a.take nextVar) && SignedSumCount.cnfSat a φ₃) =
        (SignedSumCount.allVecs nextVar).countP (fun a => P a && SignedSumCount.cnfSat a φ)
  | [], nextVar, P, _, _ => by
    dsimp only [compileWidth4To3CNF]
    apply List.countP_congr
    intro a ha
    have hlen := (SignedSumCount.mem_allVecs nextVar a).1 ha
    have htk : a.take nextVar = a := List.take_of_length_le (Nat.le_of_eq hlen)
    rw [htk]
  | c :: cs, nextVar, P, hw4, hvars => by
    dsimp only [compileWidth4To3CNF]
    have hc_w4 : c.length ≤ 4 := hw4 c (List.mem_cons_self ..)
    have hc_v : ∀ l ∈ c, l.1 < nextVar := hvars c (List.mem_cons_self ..)
    have hcs_w4 : ∀ c' ∈ cs, c'.length ≤ 4 := fun c' hc' => hw4 c' (List.mem_cons_of_mem _ hc')
    have hcs_v : ∀ c' ∈ cs, ∀ l ∈ c', l.1 < nextVar :=
      fun c' hc' l hl => hvars c' (List.mem_cons_of_mem _ hc') l hl
    have hsh := compileClause4To3_shape nextVar c hc_w4 hc_v
    dsimp only at hsh
    let nv₁ := (compileClause4To3 nextVar c).1
    let c₃  := (compileClause4To3 nextVar c).2
    have hnv_le : nextVar ≤ nv₁ := hsh.1
    have hc₃_v : ∀ c' ∈ c₃, ∀ l ∈ c', l.1 < nv₁ := hsh.2.2.2.2
    have hcs_v₁ : ∀ c' ∈ cs, ∀ l ∈ c', l.1 < nv₁ :=
      fun c' hc' l hl => Nat.lt_of_lt_of_le (hcs_v c' hc' l hl) hnv_le
    let P₁ : List Bool → Bool := fun u => P (u.take nextVar) && SignedSumCount.cnfSat u c₃
    have hrew : ∀ a ∈ SignedSumCount.allVecs (compileWidth4To3CNF nv₁ cs).1,
        (P (a.take nextVar) && SignedSumCount.cnfSat a (c₃ ++ (compileWidth4To3CNF nv₁ cs).2)) =
        (P₁ (a.take nv₁) && SignedSumCount.cnfSat a (compileWidth4To3CNF nv₁ cs).2) := by
      intro a _
      rw [SignedSumCount.cnfSat_append]
      unfold P₁
      have htk : (a.take nv₁).take nextVar = a.take nextVar := by
        rw [List.take_take, Nat.min_eq_left hnv_le]
      rw [htk, cnfSat_take_of_vars_lt hc₃_v a, Bool.and_assoc]
    rw [List.countP_congr (fun a ha => by rw [hrew a ha])]
    rw [compileWidth4To3CNF_countP_aux cs nv₁ P₁ hcs_w4 hcs_v₁]
    -- Now reduce `(allVecs nv₁).countP (fun u => P₁ u && cnfSat u cs)` to `(allVecs nextVar)`!
    cases c with
    | nil =>
      dsimp only [nv₁, c₃, P₁, compileClause4To3]
      apply List.countP_congr
      intro u hu
      have hlen := (SignedSumCount.mem_allVecs nextVar u).1 hu
      rw [List.take_of_length_le (Nat.le_of_eq hlen)]
      simp only [SignedSumCount.cnfSat, List.all_cons, List.all_nil, Bool.and_true]
      cases P u <;> cases SignedSumCount.clauseSat u [] <;> cases cs.all (SignedSumCount.clauseSat u) <;> rfl
    | cons l₀ c_rest1 =>
      cases c_rest1 with
      | nil =>
        dsimp only [nv₁, c₃, P₁, compileClause4To3]
        apply List.countP_congr
        intro u hu
        have hlen := (SignedSumCount.mem_allVecs nextVar u).1 hu
        rw [List.take_of_length_le (Nat.le_of_eq hlen)]
        simp only [SignedSumCount.cnfSat, List.all_cons, List.all_nil, Bool.and_true]
        cases P u <;> cases SignedSumCount.clauseSat u [l₀] <;> cases cs.all (SignedSumCount.clauseSat u) <;> rfl
      | cons l₁ c_rest2 =>
        cases c_rest2 with
        | nil =>
          dsimp only [nv₁, c₃, P₁, compileClause4To3]
          apply List.countP_congr
          intro u hu
          have hlen := (SignedSumCount.mem_allVecs nextVar u).1 hu
          rw [List.take_of_length_le (Nat.le_of_eq hlen)]
          simp only [SignedSumCount.cnfSat, List.all_cons, List.all_nil, Bool.and_true]
          cases P u <;> cases SignedSumCount.clauseSat u [l₀, l₁] <;> cases cs.all (SignedSumCount.clauseSat u) <;> rfl
        | cons l₂ c_rest3 =>
          cases c_rest3 with
          | nil =>
            dsimp only [nv₁, c₃, P₁, compileClause4To3]
            apply List.countP_congr
            intro u hu
            have hlen := (SignedSumCount.mem_allVecs nextVar u).1 hu
            rw [List.take_of_length_le (Nat.le_of_eq hlen)]
            simp only [SignedSumCount.cnfSat, List.all_cons, List.all_nil, Bool.and_true]
            cases P u <;> cases SignedSumCount.clauseSat u [l₀, l₁, l₂] <;> cases cs.all (SignedSumCount.clauseSat u) <;> rfl
          | cons l₃ c_rest4 =>
            cases c_rest4 with
            | nil =>
              dsimp only [nv₁, P₁]
              change (SignedSumCount.allVecs (nextVar + 1)).countP
                  (fun u => (P (u.take nextVar) && SignedSumCount.cnfSat u c₃) && SignedSumCount.cnfSat u cs) =
                (SignedSumCount.allVecs nextVar).countP
                  (fun a => P a && SignedSumCount.cnfSat a ([l₀, l₁, l₂, l₃] :: cs))
              rw [SignedSumCount.countP_allVecs_add _ nextVar 1, SignedSumCount.countP_eq_sum_indicator]
              apply SignedSumCount.sum_map_congr_mem
              intro a ha
              have hlen := (SignedSumCount.mem_allVecs nextVar a).1 ha
              have ha1 : SignedSumCount.allVecs 1 = [[false], [true]] := rfl
              rw [ha1]
              have hstep : ∀ b : Bool,
                  ((P ((a ++ [b]).take nextVar) && SignedSumCount.cnfSat (a ++ [b]) c₃) &&
                    SignedSumCount.cnfSat (a ++ [b]) cs) =
                  ((b == (SignedSumCount.litSat a l₀ || SignedSumCount.litSat a l₁)) &&
                   (P a && SignedSumCount.cnfSat a ([l₀, l₁, l₂, l₃] :: cs))) := by
                intro b
                have htk : (a ++ [b]).take nextVar = a := by
                  have := List.take_append_of_le_length (l₁ := a) (l₂ := [b]) (Nat.le_of_eq hlen.symm)
                  rw [this, List.take_of_length_le (Nat.le_of_eq hlen)]
                have hcs_app : SignedSumCount.cnfSat (a ++ [b]) cs = SignedSumCount.cnfSat a cs := by
                  have h1 := (cnfSat_take_of_vars_lt hcs_v (a ++ [b])).symm
                  rw [htk] at h1
                  exact h1
                rw [htk, hcs_app]
                dsimp only [c₃]
                rw [compileClause4To3_fibre nextVar l₀ l₁ l₂ l₃ hc_v a hlen b]
                simp only [SignedSumCount.cnfSat, List.all_cons]
                cases b <;>
                cases (SignedSumCount.litSat a l₀ || SignedSumCount.litSat a l₁) <;>
                cases P a <;>
                cases SignedSumCount.clauseSat a [l₀, l₁, l₂, l₃] <;>
                cases cs.all (SignedSumCount.clauseSat a) <;> rfl
              simp only [List.countP_cons, List.countP_nil, hstep]
              by_cases hs01 : (SignedSumCount.litSat a l₀ || SignedSumCount.litSat a l₁) = true <;>
              by_cases hpa : (P a && SignedSumCount.cnfSat a ([l₀, l₁, l₂, l₃] :: cs)) = true <;>
              simp [hs01, hpa]
            | cons _ _ =>
              simp at hc_w4

/-- **`CMP-029` Full-List Width-4-to-Width-3 Parsimonious Compiler Soundness (`FI-13`):**
    for ANY width-`≤ 4` `SignedSumCount.CNF` `φ` over `numV` variables:
    (1) `numV ≤ numV' ≤ numV + φ.length`,
    (2) `φ₃.length ≤ 4 * φ.length`,
    (3) every clause in `φ₃` has width `≤ 3` and variables `< numV'`, and
    (4) `#models(numV', φ₃) = #models(numV, φ)` (exact parsimony!). -/
theorem compileWidth4To3CNF_sound (numV : Nat) (φ : SignedSumCount.CNF)
    (hw4 : ∀ c ∈ φ, c.length ≤ 4)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < numV) :
    let (numV', φ₃) := compileWidth4To3CNF numV φ
    numV ≤ numV' ∧
    numV' ≤ numV + φ.length ∧
    φ₃.length ≤ 4 * φ.length ∧
    (∀ c' ∈ φ₃, c'.length ≤ 3) ∧
    (∀ c' ∈ φ₃, ∀ l ∈ c', l.1 < numV') ∧
    (SignedSumCount.allVecs numV').countP (fun a => SignedSumCount.cnfSat a φ₃) =
      (SignedSumCount.allVecs numV).countP (fun a => SignedSumCount.cnfSat a φ) := by
  have hshape : ∀ (cs : SignedSumCount.CNF) (nv : Nat),
      (∀ c ∈ cs, c.length ≤ 4) →
      (∀ c ∈ cs, ∀ l ∈ c, l.1 < nv) →
      let (nv', cs₃) := compileWidth4To3CNF nv cs
      nv ≤ nv' ∧ nv' ≤ nv + cs.length ∧ cs₃.length ≤ 4 * cs.length ∧
      (∀ c' ∈ cs₃, c'.length ≤ 3) ∧ (∀ c' ∈ cs₃, ∀ l ∈ c', l.1 < nv') := by
    intro cs
    induction cs with
    | nil =>
      intro nv _ _
      exact ⟨Nat.le_refl nv, by simp, by simp, by simp, by simp⟩
    | cons c cr ih =>
      intro nv hcw hcv
      dsimp only [compileWidth4To3CNF]
      have h1 := compileClause4To3_shape nv c (hcw c (List.mem_cons_self ..)) (hcv c (List.mem_cons_self ..))
      dsimp only at h1
      let nv₁ := (compileClause4To3 nv c).1
      let c₃  := (compileClause4To3 nv c).2
      have h2 := ih nv₁ (fun c' hc' => hcw c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' l hl => Nat.lt_of_lt_of_le (hcv c' (List.mem_cons_of_mem _ hc') l hl) h1.1)
      dsimp only [nv₁, c₃] at h2
      refine ⟨Nat.le_trans h1.1 h2.1, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_append, List.length_cons]; have := h1.2.2.1; have := h2.2.2.1; omega
      · intro c' hc'
        rcases List.mem_append.mp hc' with hL | hR
        · exact h1.2.2.2.1 c' hL
        · exact h2.2.2.2.1 c' hR
      · intro c' hc' l hl
        rcases List.mem_append.mp hc' with hL | hR
        · exact Nat.lt_of_lt_of_le (h1.2.2.2.2 c' hL l hl) h2.1
        · exact h2.2.2.2.2 c' hR l hl
  have hs := hshape φ numV hw4 hvars
  dsimp only at hs ⊢
  have hcnt := compileWidth4To3CNF_countP_aux φ numV (fun _ => true) hw4 hvars
  dsimp only [Bool.true_and] at hcnt
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, hcnt⟩

private theorem negLit_inj {a b : SignedSumCount.Lit} (h : negLit a = negLit b) : a = b := by
  rcases a with ⟨va, pa⟩
  rcases b with ⟨vb, pb⟩
  unfold negLit at h
  dsimp only at h
  injection h with hv hp
  subst hv
  cases pa <;> cases pb <;> first | rfl | cases hp

private theorem compileClause4To3_cases (nextVar : Nat) (c : SignedSumCount.Clause) :
    compileClause4To3 nextVar c = (nextVar, [c]) ∨
    (∃ l₀ l₁ l₂ l₃ : SignedSumCount.Lit,
      c = [l₀, l₁, l₂, l₃] ∧
      compileClause4To3 nextVar c =
        (nextVar + 1,
         [ [(nextVar, false), l₀, l₁],
           [(nextVar, true), negLit l₀],
           [(nextVar, true), negLit l₁],
           [(nextVar, true), l₂, l₃] ])) := by
  match c with
  | [] => exact Or.inl rfl
  | [_] => exact Or.inl rfl
  | [_, _] => exact Or.inl rfl
  | [_, _, _] => exact Or.inl rfl
  | [l₀, l₁, l₂, l₃] => exact Or.inr ⟨l₀, l₁, l₂, l₃, rfl, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ => exact Or.inl rfl

/-- Clause-count lower bound (task: parsimonious width-4-to-width-3 CNF compilation via
    `compileWidth4To3CNF`; comparisonClass: input CNF lists `φ`; costMeasure: output clause count):
    `compileWidth4To3CNF` never decreases clause count (`1` or `4` emitted per input clause). -/
theorem compileWidth4To3CNF_length_ge (nextVar : Nat) (φ : SignedSumCount.CNF) :
    φ.length ≤ (compileWidth4To3CNF nextVar φ).2.length := by
  induction φ generalizing nextVar with
  | nil => simp [compileWidth4To3CNF]
  | cons c cs ih =>
    dsimp only [compileWidth4To3CNF]
    have hih := ih (compileClause4To3 nextVar c).1
    rcases compileClause4To3_cases nextVar c with hkeep | ⟨l₀, l₁, l₂, l₃, _, hsplit⟩
    · rw [hkeep] at hih ⊢
      dsimp only at hih ⊢
      simp only [List.cons_append, List.nil_append, List.length_cons]
      omega
    · rw [hsplit] at hih ⊢
      dsimp only at hih ⊢
      simp only [List.cons_append, List.nil_append, List.length_cons]
      omega

private theorem compileWidth4To3CNF_preserves_occ :
    ∀ (φ : SignedSumCount.CNF) (nextVar v : Nat),
      (∃ c ∈ φ, ∃ l ∈ c, l.1 = v) →
      ∃ c' ∈ (compileWidth4To3CNF nextVar φ).2, ∃ l' ∈ c', l'.1 = v
  | [], _, _, ⟨_, hc, _⟩ => nomatch hc
  | c :: cs, nextVar, v, ⟨d, hd, l, hl, hlv⟩ => by
    dsimp only [compileWidth4To3CNF]
    rcases List.mem_cons.mp hd with rfl | hd_cs
    · rcases compileClause4To3_cases nextVar d with hkeep | ⟨l₀, l₁, l₂, l₃, rfl, hsplit⟩
      · rw [hkeep]
        exact ⟨d, List.mem_append.mpr (Or.inl (List.mem_singleton.mpr rfl)), l, hl, hlv⟩
      · rw [hsplit]
        dsimp only
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with h0 | h1 | h2 | h3
        · exact ⟨[(nextVar, false), l₀, l₁], List.mem_append.mpr (Or.inl (by simp)), l₀, by simp, h0 ▸ hlv⟩
        · exact ⟨[(nextVar, false), l₀, l₁], List.mem_append.mpr (Or.inl (by simp)), l₁, by simp, h1 ▸ hlv⟩
        · exact ⟨[(nextVar, true), l₂, l₃], List.mem_append.mpr (Or.inl (by simp)), l₂, by simp, h2 ▸ hlv⟩
        · exact ⟨[(nextVar, true), l₂, l₃], List.mem_append.mpr (Or.inl (by simp)), l₃, by simp, h3 ▸ hlv⟩
    · obtain ⟨c', hc', l', hl', hlv'⟩ :=
        compileWidth4To3CNF_preserves_occ cs (compileClause4To3 nextVar c).1 v ⟨d, hd_cs, l, hl, hlv⟩
      exact ⟨c', List.mem_append.mpr (Or.inr hc'), l', hl', hlv'⟩

private theorem compileWidth4To3CNF_fresh_occ :
    ∀ (φ : SignedSumCount.CNF) (nextVar v : Nat),
      nextVar ≤ v →
      v < (compileWidth4To3CNF nextVar φ).1 →
      ∃ c' ∈ (compileWidth4To3CNF nextVar φ).2, ∃ l' ∈ c', l'.1 = v
  | [], nextVar, v, hge, hlt => by
    dsimp only [compileWidth4To3CNF] at hlt
    omega
  | c :: cs, nextVar, v, hge, hlt => by
    dsimp only [compileWidth4To3CNF] at hlt ⊢
    rcases compileClause4To3_cases nextVar c with hkeep | ⟨l₀, l₁, l₂, l₃, _, hsplit⟩
    · rw [hkeep] at hlt ⊢
      dsimp only at hlt ⊢
      obtain ⟨c', hc', l', hl', hlv'⟩ := compileWidth4To3CNF_fresh_occ cs nextVar v hge hlt
      exact ⟨c', List.mem_append.mpr (Or.inr hc'), l', hl', hlv'⟩
    · rw [hsplit] at hlt ⊢
      dsimp only at hlt ⊢
      by_cases hveq : v = nextVar
      · subst hveq
        exact ⟨[(v, false), l₀, l₁], List.mem_append.mpr (Or.inl (by simp)), (v, false), by simp, rfl⟩
      · have hge1 : nextVar + 1 ≤ v := by omega
        obtain ⟨c', hc', l', hl', hlv'⟩ := compileWidth4To3CNF_fresh_occ cs (nextVar + 1) v hge1 hlt
        exact ⟨c', List.mem_append.mpr (Or.inr hc'), l', hl', hlv'⟩

/-- `AllOccur` preservation across `compileWidth4To3CNF`: every original occurring variable `< nextVar`
    and every newly allocated Tseitin variable `< nv'` occurs in `φ₃`. -/
theorem compileWidth4To3CNF_allOccur (nextVar : Nat) (φ : SignedSumCount.CNF)
    (hocc : AllOccur nextVar φ) :
    AllOccur (compileWidth4To3CNF nextVar φ).1 (compileWidth4To3CNF nextVar φ).2 := by
  intro v hv
  by_cases hlt : v < nextVar
  · exact compileWidth4To3CNF_preserves_occ φ nextVar v (hocc v hlt)
  · exact compileWidth4To3CNF_fresh_occ φ nextVar v (Nat.le_of_not_lt hlt) hv

private theorem compileWidth4To3CNF_clause_origin :
    ∀ (φ : SignedSumCount.CNF) (nextVar : Nat) (c' : SignedSumCount.Clause),
      c' ∈ (compileWidth4To3CNF nextVar φ).2 →
      c' ∈ φ ∨ (∃ w : Nat, nextVar ≤ w ∧ ∃ pol : Bool, ∃ ls : SignedSumCount.Clause, c' = (w, pol) :: ls)
  | [], _, _, hc' => nomatch hc'
  | c :: cs, nextVar, c', hc' => by
    dsimp only [compileWidth4To3CNF] at hc'
    rcases compileClause4To3_cases nextVar c with hkeep | ⟨l₀, l₁, l₂, l₃, _, hsplit⟩
    · rw [hkeep] at hc'
      dsimp only at hc'
      rcases List.mem_append.mp hc' with hc_head | hc_tail
      · simp only [List.mem_singleton] at hc_head
        exact Or.inl (hc_head ▸ List.mem_cons_self ..)
      · rcases compileWidth4To3CNF_clause_origin cs nextVar c' hc_tail with hmem | hfresh
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · exact Or.inr hfresh
    · rw [hsplit] at hc'
      dsimp only at hc'
      rcases List.mem_append.mp hc' with hc_head | hc_tail
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_head
        rcases hc_head with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨nextVar, Nat.le_refl _, false, [l₀, l₁], rfl⟩
        · exact Or.inr ⟨nextVar, Nat.le_refl _, true, [negLit l₀], rfl⟩
        · exact Or.inr ⟨nextVar, Nat.le_refl _, true, [negLit l₁], rfl⟩
        · exact Or.inr ⟨nextVar, Nat.le_refl _, true, [l₂, l₃], rfl⟩
      · rcases compileWidth4To3CNF_clause_origin cs (nextVar + 1) c' hc_tail with hmem | ⟨w, hw, pol, ls, heq⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
        · exact Or.inr ⟨w, by omega, pol, ls, heq⟩

/-- `Nodup` preservation across `compileWidth4To3CNF` whenever input clauses are distinct,
    variables are `< nextVar`, and every 4-literal clause `[l₀, l₁, l₂, l₃] ∈ φ` has `l₀ ≠ l₁`. -/
theorem compileWidth4To3CNF_nodup (nextVar : Nat) (φ : SignedSumCount.CNF)
    (hnd : φ.Nodup)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < nextVar)
    (hdist : ∀ l₀ l₁ l₂ l₃ : SignedSumCount.Lit, [l₀, l₁, l₂, l₃] ∈ φ → l₀ ≠ l₁) :
    (compileWidth4To3CNF nextVar φ).2.Nodup := by
  induction φ generalizing nextVar with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    rw [List.nodup_cons] at hnd
    have hvars_c : ∀ l ∈ c, l.1 < nextVar := hvars c (List.mem_cons_self ..)
    have hvars_cs : ∀ c' ∈ cs, ∀ l ∈ c', l.1 < nextVar :=
      fun c' hc' l hl => hvars c' (List.mem_cons_of_mem _ hc') l hl
    have hdist_cs : ∀ l₀ l₁ l₂ l₃ : SignedSumCount.Lit, [l₀, l₁, l₂, l₃] ∈ cs → l₀ ≠ l₁ :=
      fun l₀ l₁ l₂ l₃ hm => hdist l₀ l₁ l₂ l₃ (List.mem_cons_of_mem _ hm)
    dsimp only [compileWidth4To3CNF]
    rcases compileClause4To3_cases nextVar c with hkeep | ⟨l₀, l₁, l₂, l₃, hceq, hsplit⟩
    · rw [hkeep]
      dsimp only
      rw [List.nodup_append]
      refine ⟨by simp, ih nextVar hnd.2 hvars_cs hdist_cs, ?_⟩
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [List.mem_singleton] at hc₁
      subst hc₁
      subst heq
      rcases compileWidth4To3CNF_clause_origin cs nextVar c₁ hc₂ with hmem | ⟨w, hw, pol, _, hc_eq⟩
      · exact hnd.1 hmem
      · have hw_lt : w < nextVar := hvars_c (w, pol) (hc_eq ▸ List.mem_cons_self ..)
        omega
    · rw [hsplit]
      dsimp only
      rw [List.nodup_append]
      have hne01 : l₀ ≠ l₁ := hdist l₀ l₁ l₂ l₃ (hceq ▸ List.mem_cons_self ..)
      have hnd4 :
          ([ [(nextVar, false), l₀, l₁],
             [(nextVar, true), negLit l₀],
             [(nextVar, true), negLit l₁],
             [(nextVar, true), l₂, l₃] ] : SignedSumCount.CNF).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
        · intro h; injection h with hh _; injection hh with _ hp; cases hp
        · intro h; injection h with hh _; injection hh with _ hp; cases hp
        · intro h; injection h with hh _; injection hh with _ hp; cases hp
        · intro h; injection h with _ ht; injection ht with hneg _
          exact hne01 (negLit_inj hneg)
        · intro h; injection h with _ ht; injection ht with _ ht2; cases ht2
        · intro h; injection h with _ ht; injection ht with _ ht2; cases ht2
      have hvars_cs1 : ∀ c' ∈ cs, ∀ l ∈ c', l.1 < nextVar + 1 :=
        fun c' hc' l hl => Nat.lt_trans (hvars_cs c' hc' l hl) (Nat.lt_succ_self nextVar)
      refine ⟨hnd4, ih (nextVar + 1) hnd.2 hvars_cs1 hdist_cs, ?_⟩
      intro c₁ hc₁ c₂ hc₂ heq
      subst heq
      have hhead_nv : ∃ pol : Bool, ∃ ls : SignedSumCount.Clause, c₁ = (nextVar, pol) :: ls := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁
        rcases hc₁ with rfl | rfl | rfl | rfl
        · exact ⟨false, [l₀, l₁], rfl⟩
        · exact ⟨true, [negLit l₀], rfl⟩
        · exact ⟨true, [negLit l₁], rfl⟩
        · exact ⟨true, [l₂, l₃], rfl⟩
      rcases hhead_nv with ⟨pol₁, ls₁, hc₁_eq⟩
      rcases compileWidth4To3CNF_clause_origin cs (nextVar + 1) c₁ hc₂ with hmem | ⟨w, hw, _, _, hc₂_eq⟩
      · have hnv_lt : nextVar < nextVar := hvars_cs c₁ hmem (nextVar, pol₁) (hc₁_eq ▸ List.mem_cons_self ..)
        omega
      · rw [hc₁_eq] at hc₂_eq
        injection hc₂_eq with hh _
        injection hh with hw_eq _
        omega

/-- Every 4-literal clause `[l₀, l₁, l₂, l₃]` in `SignedSumCount.cnf n p` has `l₀ ≠ l₁`
    (`l₀` has polarity `true` on `y_j` while `l₁` has polarity `false` on `x_{i_0}`). -/
theorem cnf_width4_first_two_ne (n : Nat) (p : SignedSumCount.Poly) :
    ∀ (l₀ l₁ l₂ l₃ : SignedSumCount.Lit),
      [l₀, l₁, l₂, l₃] ∈ SignedSumCount.cnf n p → l₀ ≠ l₁ := by
  have hy : ∀ (j : Nat) (rest : SignedSumCount.Poly) (l₀ l₁ l₂ l₃ : SignedSumCount.Lit),
      [l₀, l₁, l₂, l₃] ∈ SignedSumCount.yBlock n j rest → l₀ ≠ l₁ := by
    intro j rest
    induction rest generalizing j with
    | nil => intro _ _ _ _ hm; simp [SignedSumCount.yBlock] at hm
    | cons mono rest' ih =>
      intro l₀ l₁ l₂ l₃ hm
      unfold SignedSumCount.yBlock at hm
      rcases List.mem_append.mp hm with hmc | hrest
      · unfold SignedSumCount.monoClauses at hmc
        rcases List.mem_append.mp hmc with hbin | hwide
        · rcases List.mem_map.mp hbin with ⟨_, _, heq⟩
          injection heq with _ ht1
          injection ht1 with _ ht2
          cases ht2
        · simp only [List.mem_singleton] at hwide
          cases mono with
          | nil =>
            injection hwide with _ ht1
            cases ht1
          | cons i₀ _ =>
            simp only [List.map_cons] at hwide
            injection hwide with h0 ht1
            injection ht1 with h1 _
            subst h0; subst h1
            intro hfalse
            injection hfalse with _ hp
            cases hp
      · exact ih (j + 1) l₀ l₁ l₂ l₃ hrest
  intro l₀ l₁ l₂ l₃ hmem
  unfold SignedSumCount.cnf at hmem
  rcases List.mem_append.mp hmem with hyz | hunit
  · rcases List.mem_append.mp hyz with hyb | hzb
    · exact hy 0 p l₀ l₁ l₂ l₃ hyb
    · unfold SignedSumCount.zBlock at hzb
      rcases List.mem_flatMap.mp hzb with ⟨j, _, hxor⟩
      unfold SignedSumCount.xorClauses at hxor
      by_cases hj : j = 0
      · rw [if_pos hj] at hxor
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxor
        rcases hxor with heq | heq <;>
          (injection heq with _ ht1; injection ht1 with _ ht2; cases ht2)
      · rw [if_neg hj] at hxor
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxor
        rcases hxor with heq | heq | heq | heq <;>
          (injection heq with _ ht1; injection ht1 with _ ht2; injection ht2 with _ ht3; cases ht3)
  · unfold SignedSumCount.unitClause at hunit
    by_cases hm : p.length = 0
    · simp [hm] at hunit
    · rw [if_neg hm] at hunit
      simp only [List.mem_singleton] at hunit
      injection hunit with _ ht1
      cases ht1

/-! ### 5.6 Canonical Prefix-Free Logarithmic Bit Encoder (`encodeCnfBits` / `decodeCnfBits`) -/

def logBitWidthAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + logBitWidthAux fuel (x / 2)

def logBitWidth (x : Nat) : Nat := logBitWidthAux x x

theorem lt_two_pow_logBitWidth (x : Nat) : x < 2 ^ logBitWidth x := by
  have haux : ∀ (fuel y : Nat), y ≤ fuel → y < 2 ^ logBitWidthAux fuel y := by
    intro fuel
    induction fuel with
    | zero => intro y hy; simp [logBitWidthAux]; omega
    | succ fuel ih =>
      intro y hy
      unfold logBitWidthAux
      by_cases hy0 : y = 0
      · subst hy0; simp
      · rw [if_neg hy0, Nat.add_comm 1, Nat.pow_succ]
        have hdiv_le : y / 2 ≤ fuel := by omega
        have hlt := ih (y / 2) hdiv_le
        omega
  exact haux x x (Nat.le_refl x)

theorem two_pow_pred_le_of_pos (x : Nat) (hx : 1 ≤ x) :
    2 ^ (logBitWidth x - 1) ≤ x := by
  have haux : ∀ (fuel y : Nat), 1 ≤ y → y ≤ fuel → 2 ^ (logBitWidthAux fuel y - 1) ≤ y := by
    intro fuel
    induction fuel with
    | zero => intro y hy1 hy0; omega
    | succ fuel ih =>
      intro y hy1 hyf
      unfold logBitWidthAux
      have hynz : y ≠ 0 := by omega
      rw [if_neg hynz]
      have hsub : (1 + logBitWidthAux fuel (y / 2)) - 1 = logBitWidthAux fuel (y / 2) := by omega
      rw [hsub]
      by_cases hd0 : y / 2 = 0
      · have hw0 : logBitWidthAux fuel 0 = 0 := by cases fuel <;> rfl
        rw [hd0, hw0]; simp; omega
      · have hd1 : 1 ≤ y / 2 := by omega
        have hdf : y / 2 ≤ fuel := by omega
        have hpos_w : 1 ≤ logBitWidthAux fuel (y / 2) := by
          cases fuel with
          | zero => omega
          | succ f' => unfold logBitWidthAux; rw [if_neg hd0]; omega
        have hw_eq : logBitWidthAux fuel (y / 2) = (logBitWidthAux fuel (y / 2) - 1) + 1 := by omega
        have hrec := ih (y / 2) hd1 hdf
        rw [hw_eq, Nat.pow_succ]
        omega
  exact haux x x hx (Nat.le_refl x)

def encodeFixedBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, x => (x % 2 == 1) :: encodeFixedBits w (x / 2)

def decodeFixedBits : Nat → List Bool → Option (Nat × List Bool)
  | 0, rem => some (0, rem)
  | _ + 1, [] => none
  | w + 1, b :: rem =>
    match decodeFixedBits w rem with
    | some (hi, rem') => some ((if b then 1 else 0) + 2 * hi, rem')
    | none => none

private theorem encodeFixedBits_length (w x : Nat) : (encodeFixedBits w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [encodeFixedBits, ih (x / 2)]

private theorem decodeFixedBits_encode :
    ∀ (w x : Nat) (rem : List Bool), x < 2 ^ w →
      decodeFixedBits w (encodeFixedBits w x ++ rem) = some (x, rem)
  | 0, x, rem, hlt => by
    have hx0 : x = 0 := by simp at hlt; exact hlt
    subst hx0; rfl
  | w + 1, x, rem, hlt => by
    simp only [encodeFixedBits, List.cons_append, decodeFixedBits]
    have hdiv : x / 2 < 2 ^ w := by rw [Nat.pow_succ] at hlt; omega
    rw [decodeFixedBits_encode w (x / 2) rem hdiv]
    dsimp only
    congr 1; refine Prod.ext ?_ rfl
    by_cases hm : x % 2 = 1
    · rw [beq_iff_eq.mpr hm, if_pos rfl]; omega
    · have hm0 : x % 2 = 0 := by omega
      have hbf : (x % 2 == 1) = false := by rw [hm0]; rfl
      rw [hbf]; simp; omega

def encodeUnaryNat : Nat → List Bool
  | 0 => [false]
  | w + 1 => true :: encodeUnaryNat w

def decodeUnaryNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rem => some (0, rem)
  | true :: rem =>
    match decodeUnaryNat rem with
    | some (w, rem') => some (w + 1, rem')
    | none => none

private theorem encodeUnaryNat_length (w : Nat) : (encodeUnaryNat w).length = w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [encodeUnaryNat, ih]

private theorem decodeUnaryNat_encode :
    ∀ (w : Nat) (rem : List Bool), decodeUnaryNat (encodeUnaryNat w ++ rem) = some (w, rem)
  | 0, rem => rfl
  | w + 1, rem => by
    simp only [encodeUnaryNat, List.cons_append, decodeUnaryNat, decodeUnaryNat_encode w rem]

def encodeClauseBits (w : Nat) : SignedSumCount.Clause → List Bool
  | [] => [false]
  | (v, pol) :: ls => true :: pol :: (encodeFixedBits w v ++ encodeClauseBits w ls)

def decodeClauseBits (w : Nat) : Nat → List Bool → Option (SignedSumCount.Clause × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rem => some ([], rem)
  | _ + 1, true :: [] => none
  | fuel + 1, true :: pol :: rem =>
    match decodeFixedBits w rem with
    | some (v, rem₁) =>
      match decodeClauseBits w fuel rem₁ with
      | some (ls, rem₂) => some ((v, pol) :: ls, rem₂)
      | none => none
    | none => none

def encodeCnfBodyBits (w : Nat) : SignedSumCount.CNF → List Bool
  | [] => [false]
  | c :: cs => true :: (encodeClauseBits w c ++ encodeCnfBodyBits w cs)

def decodeCnfBodyBits (w : Nat) : Nat → List Bool → Option (SignedSumCount.CNF × List Bool)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: rem => some ([], rem)
  | fuel + 1, true :: rem =>
    match decodeClauseBits w (fuel + 1) rem with
    | some (c, rem₁) =>
      match decodeCnfBodyBits w fuel rem₁ with
      | some (cs, rem₂) => some (c :: cs, rem₂)
      | none => none
    | none => none

/-- Canonical self-delimiting logarithmic bit encoder `encodeCnfBits k numV φ : List Bool`:
    encodes bit-width `w = logBitWidth (max k numV)` in unary (`O(log(max k numV))` bits),
    followed by `k` (`w` bits), `numV` (`w` bits), and each clause/literal in `w + 2` bits per literal. -/
def encodeCnfBits (k numV : Nat) (φ : SignedSumCount.CNF) : List Bool :=
  let w := logBitWidth (max k numV)
  encodeUnaryNat w ++ encodeFixedBits w k ++ encodeFixedBits w numV ++ encodeCnfBodyBits w φ

def decodeCnfBits (bits : List Bool) : Option (Nat × Nat × SignedSumCount.CNF) :=
  match decodeUnaryNat bits with
  | some (w, rem₀) =>
    match decodeFixedBits w rem₀ with
    | some (k, rem₁) =>
      match decodeFixedBits w rem₁ with
      | some (numV, rem₂) =>
        match decodeCnfBodyBits w (rem₂.length + 1) rem₂ with
        | some (φ, []) => some (k, numV, φ)
        | _ => none
      | none => none
    | none => none
  | none => none

private theorem decodeClauseBits_encode (w : Nat) :
    ∀ (c : SignedSumCount.Clause) (fuel : Nat) (rem : List Bool),
      c.length < fuel →
      (∀ l ∈ c, l.1 < 2 ^ w) →
      decodeClauseBits w fuel (encodeClauseBits w c ++ rem) = some (c, rem)
  | [], 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | [], _ + 1, rem, _, _ => rfl
  | _ :: _, 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | (v, pol) :: ls, fuel + 1, rem, hlt, hvars => by
    simp only [encodeClauseBits, List.cons_append, List.append_assoc, decodeClauseBits]
    have hv : v < 2 ^ w := hvars (v, pol) (List.mem_cons_self ..)
    rw [decodeFixedBits_encode w v (encodeClauseBits w ls ++ rem) hv]
    dsimp only
    rw [decodeClauseBits_encode w ls fuel rem (by simp at hlt; omega)
          (fun l hl => hvars l (List.mem_cons_of_mem _ hl))]

private theorem encodeClauseBits_pos_len (w : Nat) : ∀ c : SignedSumCount.Clause, 1 ≤ (encodeClauseBits w c).length
  | [] => by simp [encodeClauseBits]
  | _ :: _ => by simp [encodeClauseBits]

private theorem decodeCnfBodyBits_encode (w : Nat) :
    ∀ (φ : SignedSumCount.CNF) (fuel : Nat) (rem : List Bool),
      (encodeCnfBodyBits w φ ++ rem).length < fuel →
      (∀ c ∈ φ, ∀ l ∈ c, l.1 < 2 ^ w) →
      decodeCnfBodyBits w fuel (encodeCnfBodyBits w φ ++ rem) = some (φ, rem)
  | [], 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | [], _ + 1, rem, _, _ => rfl
  | _ :: _, 0, _, hlt, _ => False.elim (Nat.not_lt_zero _ hlt)
  | c :: cs, fuel + 1, rem, hlt, hvars => by
    simp only [encodeCnfBodyBits, List.cons_append, List.append_assoc, decodeCnfBodyBits]
    have hlen_c : c.length < fuel + 1 := by
      -- `encodeClauseBits w c` has length `≥ c.length + 1`, so `1 + (c.length + 1) ≤ (encodeCnfBodyBits w (c :: cs) ++ rem).length < fuel + 1`
      have hcl_ge : ∀ cl : SignedSumCount.Clause, cl.length + 1 ≤ (encodeClauseBits w cl).length := by
        intro cl
        induction cl with
        | nil => simp [encodeClauseBits]
        | cons lp lr ih =>
          rcases lp with ⟨v, pol⟩
          simp only [encodeClauseBits, List.length_cons, List.length_append, encodeFixedBits_length]
          omega
      have hc1 := hcl_ge c
      simp only [encodeCnfBodyBits, List.cons_append, List.length_cons, List.length_append] at hlt
      omega
    rw [decodeClauseBits_encode w c (fuel + 1) (encodeCnfBodyBits w cs ++ rem) hlen_c
          (hvars c (List.mem_cons_self ..))]
    dsimp only
    have hlen_cs : (encodeCnfBodyBits w cs ++ rem).length < fuel := by
      have hc_pos := encodeClauseBits_pos_len w c
      simp only [encodeCnfBodyBits, List.cons_append, List.length_cons, List.length_append] at hlt ⊢
      omega
    rw [decodeCnfBodyBits_encode w cs fuel rem hlen_cs
          (fun c' hc' l hl => hvars c' (List.mem_cons_of_mem _ hc') l hl)]

private theorem encodeClauseBits_length_le (w k : Nat) :
    ∀ (c : SignedSumCount.Clause), c.length ≤ k →
      (encodeClauseBits w c).length ≤ k * (w + 2) + 1 := by
  intro c hle
  have hexact : ∀ cl : SignedSumCount.Clause,
      (encodeClauseBits w cl).length = cl.length * (w + 2) + 1 := by
    intro cl
    induction cl with
    | nil => simp [encodeClauseBits]
    | cons lp lr ih =>
      rcases lp with ⟨v, pol⟩
      simp only [encodeClauseBits, List.length_cons, List.length_append, encodeFixedBits_length, ih]
      rw [Nat.succ_mul]
      omega
  rw [hexact c]
  have hm := Nat.mul_le_mul_right (w + 2) hle
  omega

/-- Exact lossless roundtrip & `O(|φ| * log(max k numV))` bit-length theorem for `encodeCnfBits` (`CMP-029`). -/
theorem encodeCnfBits_roundtrip_and_length (k numV : Nat) (φ : SignedSumCount.CNF)
    (hw_cl : ∀ c ∈ φ, c.length ≤ k)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < numV) :
    let w := logBitWidth (max k numV)
    decodeCnfBits (encodeCnfBits k numV φ) = some (k, numV, φ) ∧
    (encodeCnfBits k numV φ).length ≤ (3 * w + 2) + φ.length * (k * (w + 2) + 2) := by
  dsimp only
  let w := logBitWidth (max k numV)
  have hlt_max : max k numV < 2 ^ w := lt_two_pow_logBitWidth (max k numV)
  have hk_lt : k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_max_left k numV) hlt_max
  have hv_lt : numV < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_max_right k numV) hlt_max
  have hvars_w : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 2 ^ w :=
    fun c hc l hl => Nat.lt_trans (hvars c hc l hl) hv_lt
  refine ⟨?_, ?_⟩
  · unfold encodeCnfBits decodeCnfBits
    dsimp only [w] at hk_lt hv_lt hvars_w ⊢
    simp only [List.append_assoc]
    rw [decodeUnaryNat_encode (logBitWidth (max k numV)) _]
    dsimp only
    rw [decodeFixedBits_encode (logBitWidth (max k numV)) k _ hk_lt]
    dsimp only
    rw [decodeFixedBits_encode (logBitWidth (max k numV)) numV _ hv_lt]
    dsimp only
    have hbody := decodeCnfBodyBits_encode w φ ((encodeCnfBodyBits w φ).length + 1) []
      (by simp) hvars_w
    rw [List.append_nil] at hbody
    rw [hbody]
  · unfold encodeCnfBits
    dsimp only
    simp only [List.length_append, encodeUnaryNat_length, encodeFixedBits_length]
    have hbody_le : ∀ (cs : SignedSumCount.CNF),
        (∀ c ∈ cs, c.length ≤ k) →
        (encodeCnfBodyBits w cs).length ≤ 1 + cs.length * (k * (w + 2) + 2) := by
      intro cs
      induction cs with
      | nil => intros; simp [encodeCnfBodyBits]
      | cons c cr ih =>
        intro hcw
        simp only [encodeCnfBodyBits, List.length_cons, List.length_append]
        have hc := encodeClauseBits_length_le w k c (hcw c (List.mem_cons_self ..))
        have hr := ih (fun c' hc' => hcw c' (List.mem_cons_of_mem _ hc'))
        have hmul : (cr.length + 1) * (k * (w + 2) + 2) = cr.length * (k * (w + 2) + 2) + (k * (w + 2) + 2) := Nat.succ_mul _ _
        omega
    have hb := hbody_le φ hw_cl
    dsimp only [w] at hb
    omega

/-! ### 5.7 Guard 4: Conditional `#4-SAT` & `#3-SAT` Subexponential Rate Transfer (`FI-13`, `CMP-029`) -/

/-- Pure hypothesis structure for any exact `#4-SAT` model counter on canonical `AllOccur` + `Nodup` instances. -/
structure Width4ClauseCountBound (stepBound : Nat → Nat → Nat) where
  countModels : Nat → SignedSumCount.CNF → Nat × Nat
  sound_and_bounded :
    ∀ (numV : Nat) (φ : SignedSumCount.CNF),
      4 ≤ numV →
      2 ≤ φ.length →
      φ.Nodup →
      (∀ c ∈ φ, c.length ≤ 4) →
      (∀ c ∈ φ, ∀ l ∈ c, l.1 < numV) →
      AllOccur numV φ →
      (countModels numV φ).1 = (SignedSumCount.allVecs numV).countP (fun a => SignedSumCount.cnfSat a φ) ∧
      (countModels numV φ).2 ≤ stepBound numV φ.length

/-- Pure hypothesis structure for any exact `#3-SAT` model counter on canonical `AllOccur` + `Nodup`
    instances taking `(numV, φ₃)` and its canonical bit encoding. -/
structure Width3ClauseCountBound (stepBound : Nat → Nat → Nat → Nat) where
  countModels3 : Nat → SignedSumCount.CNF → List Bool → Nat × Nat
  sound_and_bounded :
    ∀ (numV : Nat) (φ₃ : SignedSumCount.CNF),
      4 ≤ numV →
      2 ≤ φ₃.length →
      φ₃.Nodup →
      (∀ c ∈ φ₃, c.length ≤ 3) →
      (∀ c ∈ φ₃, ∀ l ∈ c, l.1 < numV) →
      AllOccur numV φ₃ →
      let bits := encodeCnfBits 3 numV φ₃
      (countModels3 numV φ₃ bits).1 =
        (SignedSumCount.allVecs numV).countP (fun a => SignedSumCount.cnfSat a φ₃) ∧
      (countModels3 numV φ₃ bits).2 ≤ stepBound numV φ₃.length bits.length

def guardedSignedSumWith4 {stepBound : Nat → Nat → Nat}
    (solver : Width4ClauseCountBound stepBound) (n : Nat) (p : SignedSumCount.Poly) : Int × Nat :=
  let p₁     := dedupPoly p
  let vars   := occurringVars n p₁
  let n_occ  := vars.length
  let unused := n - n_occ
  let p_norm := compactPoly vars p₁
  let numV   := SignedSumCount.numVars n_occ p_norm
  if p_norm.length = 0 then
    ((2 ^ n : Int), 1)
  else if numV < 4 then
    let cnt := SignedSumCount.models n_occ p_norm
    ((2 ^ unused : Int) * (2 * (cnt : Int) - (2 ^ n_occ : Int)), 2 ^ numV + 2)
  else
    let φ := SignedSumCount.cnf n_occ p_norm
    let (cnt, steps) := solver.countModels numV φ
    ((2 ^ unused : Int) * (2 * (cnt : Int) - (2 ^ n_occ : Int)), steps + 2)

/-- Master Conditional `#4-SAT` Rate Transfer Theorem (`FI-13`):
    normalizes any degree-`≤ 3` polynomial `p` via Guards 1-3 (`dedupPoly` + `compactPoly`) and
    transfers `Width4ClauseCountBound` with `(numV ≤ n + 2*m, φ.length ≤ 8*m - 1)`! -/
theorem conditional_signedSum_subexp_transfer {stepBound : Nat → Nat → Nat}
    (solver : Width4ClauseCountBound stepBound) (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p)
    (hdeg : SignedSumCount.degree (dedupPoly p) ≤ 3) :
    let p₁     := dedupPoly p
    let vars   := occurringVars n p₁
    let n_occ  := vars.length
    let p_norm := compactPoly vars p₁
    let numV   := SignedSumCount.numVars n_occ p_norm
    let φ      := SignedSumCount.cnf n_occ p_norm
    (guardedSignedSumWith4 solver n p).1 = SignedSumCount.signedSum n p ∧
    ((p.length = 0 ∧ (guardedSignedSumWith4 solver n p).2 ≤ 1) ∨
     (1 ≤ p.length ∧ numV < 4 ∧ (guardedSignedSumWith4 solver n p).2 ≤ 10) ∨
     (1 ≤ p.length ∧ 4 ≤ numV ∧ numV ≤ n + 2 * p.length ∧ φ.length ≤ 8 * p.length - 1 ∧
      (guardedSignedSumWith4 solver n p).2 ≤ stepBound numV φ.length + 2)) := by
  dsimp only
  let p₁     := dedupPoly p
  let vars   := occurringVars n p₁
  let n_occ  := vars.length
  let unused := n - n_occ
  let p_norm := compactPoly vars p₁
  let numV   := SignedSumCount.numVars n_occ p_norm
  let φ      := SignedSumCount.cnf n_occ p_norm
  have hd_sem := dedupPoly_preserves_semantics n p
  have hwf₁ : SignedSumCount.WellFormed n p₁ := hd_sem.2.2.2.2.1 hwf
  have hc_spec := compactPoly_wf_deg_nodup n p₁ hwf₁
  dsimp only at hc_spec
  have hlen_p₁ : p₁.length = p.length := List.length_map _
  have hlen_norm : p_norm.length = p.length := hc_spec.2.2.1.trans hlen_p₁
  have hdeg_norm : SignedSumCount.degree p_norm ≤ 3 := by rw [hc_spec.2.2.2.1]; exact hdeg
  have hwf_norm : SignedSumCount.WellFormed n_occ p_norm := hc_spec.2.2.2.2.1
  have hnd_mono₁ : ∀ m ∈ p₁, m.Nodup := by
    intro m hm; rcases List.mem_map.mp hm with ⟨m0, _, rfl⟩; exact dedupMono_nodup m0
  have hnd_norm : (SignedSumCount.cnf n_occ p_norm).Nodup :=
    cnf_nodup_of_mono_nodup n_occ p_norm (hc_spec.2.2.2.2.2 hnd_mono₁)
  have hc_cnt := compactPoly_preserves_counts n p₁ hwf₁
  dsimp only at hc_cnt
  unfold guardedSignedSumWith4
  dsimp only
  by_cases hm0 : p_norm.length = 0
  · rw [if_pos hm0]
    have hp_nil : p = [] := List.length_eq_zero_iff.mp (hlen_norm.symm.trans hm0)
    subst hp_nil
    exact ⟨(signedSum_empty_poly n).symm, Or.inl ⟨rfl, Nat.le_refl 1⟩⟩
  · rw [if_neg hm0]
    have hp_pos : 1 ≤ p.length := by omega
    have hp₁_ne : p₁ ≠ [] := fun h => hm0 (by rw [hlen_norm, ← hlen_p₁, h]; rfl)
    by_cases hsmall : numV < 4
    · rw [if_pos hsmall]
      have hval : (2 ^ unused : Int) * (2 * (SignedSumCount.models n_occ p_norm : Int) - (2 ^ n_occ : Int)) =
          SignedSumCount.signedSum n p := by
        have hs_norm := SignedSumCount.signedSum_eq_models n_occ p_norm hwf_norm
        rw [← hs_norm, ← hc_cnt.2.2, hd_sem.2.2.1]
      have hpow_le : 2 ^ numV + 2 ≤ 10 := by
        have hv3 : numV = 0 ∨ numV = 1 ∨ numV = 2 ∨ numV = 3 := by omega
        rcases hv3 with h | h | h | h <;> (rw [h]; decide)
      exact ⟨hval, Or.inr (Or.inl ⟨hp_pos, hsmall, hpow_le⟩)⟩
    · rw [if_neg hsmall]
      have hge4 : 4 ≤ numV := by omega
      have hφ_ge2 : 2 ≤ φ.length := by
        have hcl := SignedSumCount.cnf_length n_occ p_norm
        rw [if_neg hm0] at hcl
        dsimp only [φ]
        rw [hcl]
        have h1 : 1 ≤ p_norm.length := by omega
        omega
      have hall_occ : AllOccur numV φ := cnf_compactPoly_allOccur n p₁ hwf₁ hp₁_ne
      have hsol := solver.sound_and_bounded numV φ hge4 hφ_ge2 hnd_norm
        (SignedSumCount.cnf_width_four n_occ p_norm hdeg_norm)
        (SignedSumCount.cnf_vars n_occ p_norm hwf_norm)
        hall_occ
      have hcnt_eq : (solver.countModels numV φ).1 = SignedSumCount.models n_occ p_norm := hsol.1
      have hval : (2 ^ unused : Int) * (2 * ((solver.countModels numV φ).1 : Int) - (2 ^ n_occ : Int)) =
          SignedSumCount.signedSum n p := by
        rw [hcnt_eq]
        have hs_norm := SignedSumCount.signedSum_eq_models n_occ p_norm hwf_norm
        rw [← hs_norm, ← hc_cnt.2.2, hd_sem.2.2.1]
      have hnumV_le : numV ≤ n + 2 * p.length := by
        dsimp only [numV, SignedSumCount.numVars, n_occ, vars, p_norm]
        have := hc_spec.2.1
        omega
      have hφ_le : φ.length ≤ 8 * p.length - 1 := by
        have hle := (SignedSumCount.cnf_length_le n_occ p_norm hdeg_norm).1
        rw [hlen_norm] at hle
        exact hle
      exact ⟨hval, Or.inr (Or.inr ⟨hp_pos, hge4, hnumV_le, hφ_le, Nat.add_le_add_right hsol.2 2⟩)⟩

def guardedSignedSumWith3 {stepBound : Nat → Nat → Nat → Nat}
    (solver3 : Width3ClauseCountBound stepBound) (n : Nat) (p : SignedSumCount.Poly) : Int × Nat :=
  let p₁     := dedupPoly p
  let vars   := occurringVars n p₁
  let n_occ  := vars.length
  let unused := n - n_occ
  let p_norm := compactPoly vars p₁
  let numV₄  := SignedSumCount.numVars n_occ p_norm
  if p_norm.length = 0 then
    ((2 ^ n : Int), 1)
  else
    let φ₄ := SignedSumCount.cnf n_occ p_norm
    let (numV₃, φ₃) := compileWidth4To3CNF numV₄ φ₄
    if numV₃ < 4 then
      let cnt := (SignedSumCount.allVecs numV₃).countP (fun a => SignedSumCount.cnfSat a φ₃)
      ((2 ^ unused : Int) * (2 * (cnt : Int) - (2 ^ n_occ : Int)), 2 ^ numV₃ + 2)
    else
      let bits := encodeCnfBits 3 numV₃ φ₃
      let (cnt, steps) := solver3.countModels3 numV₃ φ₃ bits
      ((2 ^ unused : Int) * (2 * (cnt : Int) - (2 ^ n_occ : Int)), steps + 2)

/-- **`CMP-029` Full Conditional `#3-SAT` Rate Transfer Theorem (`FI-13`):**
    composes Guards 1-3 (`dedupPoly`, `compactPoly`, and `m = 0` / `numV₃ < 4` base cases) with the
    full-list fresh-index width-3 parsimonious compiler `compileWidth4To3CNF` and canonical
    logarithmic bit encoder `encodeCnfBits`, propagating all four `MainResults` promise
    preconditions and `(numV₃ ≤ n + 10*m - 1, φ₃.length ≤ 32*m - 4)` to any `Width3ClauseCountBound`! -/
theorem conditional_signedSum_width3_subexp_transfer {stepBound : Nat → Nat → Nat → Nat}
    (solver3 : Width3ClauseCountBound stepBound) (n : Nat) (p : SignedSumCount.Poly)
    (hwf : SignedSumCount.WellFormed n p)
    (hdeg : SignedSumCount.degree (dedupPoly p) ≤ 3) :
    let p₁     := dedupPoly p
    let vars   := occurringVars n p₁
    let n_occ  := vars.length
    let p_norm := compactPoly vars p₁
    let numV₄  := SignedSumCount.numVars n_occ p_norm
    let φ₄     := SignedSumCount.cnf n_occ p_norm
    let (numV₃, φ₃) := compileWidth4To3CNF numV₄ φ₄
    let bits   := encodeCnfBits 3 numV₃ φ₃
    let w      := logBitWidth (max 3 numV₃)
    (guardedSignedSumWith3 solver3 n p).1 = SignedSumCount.signedSum n p ∧
    ((p.length = 0 ∧ (guardedSignedSumWith3 solver3 n p).2 ≤ 1) ∨
     (1 ≤ p.length ∧ numV₃ < 4 ∧ (guardedSignedSumWith3 solver3 n p).2 ≤ 10) ∨
     (1 ≤ p.length ∧
      4 ≤ numV₃ ∧
      2 ≤ φ₃.length ∧
      φ₃.Nodup ∧
      AllOccur numV₃ φ₃ ∧
      numV₃ ≤ numV₄ + φ₄.length ∧
      φ₃.length ≤ 4 * φ₄.length ∧
      numV₃ ≤ n + 10 * p.length - 1 ∧
      φ₃.length ≤ 32 * p.length - 4 ∧
      (∀ c ∈ φ₃, c.length ≤ 3) ∧
      decodeCnfBits bits = some (3, numV₃, φ₃) ∧
      bits.length ≤ (3 * w + 2) + φ₃.length * (3 * (w + 2) + 2) ∧
      (guardedSignedSumWith3 solver3 n p).2 ≤ stepBound numV₃ φ₃.length bits.length + 2)) := by
  dsimp only
  let p₁     := dedupPoly p
  let vars   := occurringVars n p₁
  let n_occ  := vars.length
  let unused := n - n_occ
  let p_norm := compactPoly vars p₁
  let numV₄  := SignedSumCount.numVars n_occ p_norm
  let φ₄     := SignedSumCount.cnf n_occ p_norm
  have hd_sem := dedupPoly_preserves_semantics n p
  have hwf₁ : SignedSumCount.WellFormed n p₁ := hd_sem.2.2.2.2.1 hwf
  have hc_spec := compactPoly_wf_deg_nodup n p₁ hwf₁
  dsimp only at hc_spec
  have hlen_p₁ : p₁.length = p.length := List.length_map _
  have hlen_norm : p_norm.length = p.length := hc_spec.2.2.1.trans hlen_p₁
  have hdeg_norm : SignedSumCount.degree p_norm ≤ 3 := by rw [hc_spec.2.2.2.1]; exact hdeg
  have hwf_norm : SignedSumCount.WellFormed n_occ p_norm := hc_spec.2.2.2.2.1
  have hc_cnt := compactPoly_preserves_counts n p₁ hwf₁
  dsimp only at hc_cnt
  unfold guardedSignedSumWith3
  dsimp only
  by_cases hm0 : p_norm.length = 0
  · rw [if_pos hm0]
    have hp_nil : p = [] := List.length_eq_zero_iff.mp (hlen_norm.symm.trans hm0)
    subst hp_nil
    exact ⟨(signedSum_empty_poly n).symm, Or.inl ⟨rfl, Nat.le_refl 1⟩⟩
  · rw [if_neg hm0]
    have hp_pos : 1 ≤ p.length := by omega
    have hp₁_ne : p₁ ≠ [] := fun h => hm0 (by rw [hlen_norm, ← hlen_p₁, h]; rfl)
    have hw4 : ∀ c ∈ φ₄, c.length ≤ 4 := SignedSumCount.cnf_width_four n_occ p_norm hdeg_norm
    have hvars4 : ∀ c ∈ φ₄, ∀ l ∈ c, l.1 < numV₄ := SignedSumCount.cnf_vars n_occ p_norm hwf_norm
    have hcomp := compileWidth4To3CNF_sound numV₄ φ₄ hw4 hvars4
    dsimp only at hcomp
    let numV₃ := (compileWidth4To3CNF numV₄ φ₄).1
    let φ₃    := (compileWidth4To3CNF numV₄ φ₄).2
    by_cases hsmall3 : numV₃ < 4
    · rw [if_pos hsmall3]
      have hcnt_eq : (SignedSumCount.allVecs numV₃).countP (fun a => SignedSumCount.cnfSat a φ₃) =
          SignedSumCount.models n_occ p_norm := hcomp.2.2.2.2.2
      have hval : (2 ^ unused : Int) *
          (2 * (((SignedSumCount.allVecs numV₃).countP (fun a => SignedSumCount.cnfSat a φ₃) : Nat) : Int) -
            (2 ^ n_occ : Int)) = SignedSumCount.signedSum n p := by
        rw [hcnt_eq]
        have hs_norm := SignedSumCount.signedSum_eq_models n_occ p_norm hwf_norm
        rw [← hs_norm, ← hc_cnt.2.2, hd_sem.2.2.1]
      have hpow_le : 2 ^ numV₃ + 2 ≤ 10 := by
        have hv3 : numV₃ = 0 ∨ numV₃ = 1 ∨ numV₃ = 2 ∨ numV₃ = 3 := by omega
        rcases hv3 with h | h | h | h <;> (rw [h]; decide)
      exact ⟨hval, Or.inr (Or.inl ⟨hp_pos, hsmall3, hpow_le⟩)⟩
    · rw [if_neg hsmall3]
      have hge4 : 4 ≤ numV₃ := by omega
      have hφ4_ge2 : 2 ≤ φ₄.length := by
        have hcl := SignedSumCount.cnf_length n_occ p_norm
        rw [if_neg hm0] at hcl
        dsimp only [φ₄]
        rw [hcl]
        have h1 : 1 ≤ p_norm.length := by omega
        omega
      have hφ3_ge2 : 2 ≤ φ₃.length :=
        Nat.le_trans hφ4_ge2 (compileWidth4To3CNF_length_ge numV₄ φ₄)
      have hnd_mono₁ : ∀ m ∈ p₁, m.Nodup := by
        intro m hm; rcases List.mem_map.mp hm with ⟨m0, _, rfl⟩; exact dedupMono_nodup m0
      have hnd4 : φ₄.Nodup := cnf_nodup_of_mono_nodup n_occ p_norm (hc_spec.2.2.2.2.2 hnd_mono₁)
      have hnd3 : φ₃.Nodup :=
        compileWidth4To3CNF_nodup numV₄ φ₄ hnd4 hvars4 (cnf_width4_first_two_ne n_occ p_norm)
      have hall4 : AllOccur numV₄ φ₄ := cnf_compactPoly_allOccur n p₁ hwf₁ hp₁_ne
      have hall3 : AllOccur numV₃ φ₃ := compileWidth4To3CNF_allOccur numV₄ φ₄ hall4
      have henc := encodeCnfBits_roundtrip_and_length 3 numV₃ φ₃ hcomp.2.2.2.1 hcomp.2.2.2.2.1
      dsimp only at henc
      have hsol3 := solver3.sound_and_bounded numV₃ φ₃ hge4 hφ3_ge2 hnd3
        hcomp.2.2.2.1 hcomp.2.2.2.2.1 hall3
      dsimp only at hsol3
      have hcnt_eq : (solver3.countModels3 numV₃ φ₃ (encodeCnfBits 3 numV₃ φ₃)).1 =
          SignedSumCount.models n_occ p_norm := by
        rw [hsol3.1, hcomp.2.2.2.2.2]
        rfl
      have hval : (2 ^ unused : Int) *
          (2 * ((solver3.countModels3 numV₃ φ₃ (encodeCnfBits 3 numV₃ φ₃)).1 : Int) - (2 ^ n_occ : Int)) =
          SignedSumCount.signedSum n p := by
        rw [hcnt_eq]
        have hs_norm := SignedSumCount.signedSum_eq_models n_occ p_norm hwf_norm
        rw [← hs_norm, ← hc_cnt.2.2, hd_sem.2.2.1]
      have hφ4_le : φ₄.length ≤ 8 * p.length - 1 := by
        have hle := (SignedSumCount.cnf_length_le n_occ p_norm hdeg_norm).1
        rw [hlen_norm] at hle; exact hle
      have hnumV4_le : numV₄ ≤ n + 2 * p.length := by
        dsimp only [numV₄, SignedSumCount.numVars, n_occ, vars, p_norm]
        have := hc_spec.2.1; omega
      have hnumV3_le : numV₃ ≤ n + 10 * p.length - 1 := by
        dsimp only [numV₃, numV₄, φ₄] at hcomp hφ4_le ⊢
        omega
      have hφ3_le : φ₃.length ≤ 32 * p.length - 4 := by
        dsimp only [φ₃, numV₄, φ₄] at hcomp hφ4_le ⊢
        omega
      have hsteps_le : (solver3.countModels3 numV₃ φ₃ (encodeCnfBits 3 numV₃ φ₃)).2 + 2 ≤
          stepBound numV₃ φ₃.length (encodeCnfBits 3 numV₃ φ₃).length + 2 :=
        Nat.add_le_add_right hsol3.2 2
      exact ⟨hval, Or.inr (Or.inr ⟨hp_pos, hge4, hφ3_ge2, hnd3, hall3, hcomp.2.1, hcomp.2.2.1,
        hnumV3_le, hφ3_le, hcomp.2.2.2.1, henc.1, henc.2, hsteps_le⟩)⟩

/-- Concrete decided `CMP-029` witness on `p = [[0, 1, 2]]` (`n = 3`, `numV₄ = 5`, `7` clauses):
    `compileWidth4To3CNF` allocates `1` fresh variable (`numV₃ = 6`), emits `10` width-`≤ 3`
    clauses, preserves `#models = 7` (`signedSum = 6`), and roundtrips `encodeCnfBits`. -/
def cmp029WitnessPair : Nat × SignedSumCount.CNF :=
  compileWidth4To3CNF 5 (SignedSumCount.cnf 3 [[0, 1, 2]])

theorem cmp029_x012_width3_witness :
    cmp029WitnessPair.1 = 6 ∧
    cmp029WitnessPair.2.length = 10 ∧
    cmp029WitnessPair.2.all (fun c => decide (c.length ≤ 3)) = true ∧
    (SignedSumCount.allVecs cmp029WitnessPair.1).countP
      (fun a => SignedSumCount.cnfSat a cmp029WitnessPair.2) = 7 ∧
    decodeCnfBits (encodeCnfBits 3 cmp029WitnessPair.1 cmp029WitnessPair.2) =
      some (3, cmp029WitnessPair.1, cmp029WitnessPair.2) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact (encodeCnfBits_roundtrip_and_length 3 cmp029WitnessPair.1 cmp029WitnessPair.2
    (by decide) (by decide)).1


end OmegaCodex.Computation.SignedTensorCrossing
