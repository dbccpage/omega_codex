import WitnessedDifference.RationalBoostGroup

/-!
# Scale is not kept: dilation keeps the cone and scales the interval

DER-12601 (Milestone 6, sub-derivation 6). Discharges OWE-6393 in one spatial dimension.
On the terms of DER-12600 (interval `t² - x²`, `c = 1`, rationals):

* the dilation `(t, x) ↦ (L t, L x)` multiplies the interval by `L²`;
* for `L > 0` it keeps the future cone `0 ≤ t ∧ x² ≤ t²` exactly (both ways);
* it keeps the interval of every displacement exactly when `L² = 1`;
* for `L² ≠ 1` it is no boost; it commutes with every boost;
* the cone readout does not determine the interval: `(1, 0)` and `(2, 0)` are both in the
  future cone with intervals `1` and `4`. So along dilations the cone order descends and
  the interval does not; the scale is a separate readout.
-/

namespace WitnessedDifference.ConeDilation

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.RationalLorentzBoost
open WitnessedDifference.RationalBoostGroup

def dilate (L t x : Q) : Q × Q := (L * t, L * x)

/-- The future causal cone, apex at the origin: `0 ≤ t` and `x² ≤ t²`. -/
def FutureCausal (t x : Q) : Prop := 0 ≤ t ∧ x * x ≤ t * t

instance (t x : Q) : Decidable (FutureCausal t x) := by
  unfold FutureCausal
  exact inferInstance

/-- Dilation multiplies the interval by `L²`. -/
theorem interval_dilate (L t x : Q) :
    squaredInterval (dilate L t x).1 (dilate L t x).2 = (L * L) * squaredInterval t x := by
  simp only [dilate, squaredInterval]
  rat_ring

theorem nonneg_of_pos {a : Q} (h : 0 < a) : 0 ≤ a := by
  induction a using Quotient.ind with
  | _ a =>
    change 0 * a.den < a.num * 1 at h
    change 0 * a.den ≤ a.num * 1
    omega

theorem mul_le_mul_left_of_nonneg {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [Q.le_iff_sub_nonneg] at h ⊢
  have e : c * b - c * a = c * (b - a) := by rat_ring
  rw [e]
  exact Q.mul_nonneg hc h

/-- A positive dilation keeps the future cone. -/
theorem dilate_keeps_cone {L t x : Q} (hL : 0 < L) (h : FutureCausal t x) :
    FutureCausal (dilate L t x).1 (dilate L t x).2 := by
  obtain ⟨ht, hx⟩ := h
  have hL0 : 0 ≤ L := nonneg_of_pos hL
  refine ⟨Q.mul_nonneg hL0 ht, ?_⟩
  simp only [dilate]
  have e1 : L * x * (L * x) = (L * L) * (x * x) := by rat_ring
  have e2 : L * t * (L * t) = (L * L) * (t * t) := by rat_ring
  rw [e1, e2]
  exact mul_le_mul_left_of_nonneg hx (Q.mul_nonneg hL0 hL0)

/-- A positive dilation also reflects the future cone, so it keeps the cone order exactly. -/
theorem dilate_reflects_cone {L t x : Q} (hL : 0 < L)
    (h : FutureCausal (dilate L t x).1 (dilate L t x).2) : FutureCausal t x := by
  obtain ⟨ht, hx⟩ := h
  simp only [dilate] at ht hx
  refine ⟨?_, ?_⟩
  · apply Q.le_of_mul_le_mul_left _ hL
    rw [Q.mul_zero]
    exact ht
  · have e1 : L * x * (L * x) = (L * L) * (x * x) := by rat_ring
    have e2 : L * t * (L * t) = (L * L) * (t * t) := by rat_ring
    rw [e1, e2] at hx
    exact Q.le_of_mul_le_mul_left hx (Q.mul_pos hL hL)

theorem dilate_cone_iff {L : Q} (hL : 0 < L) (t x : Q) :
    FutureCausal (dilate L t x).1 (dilate L t x).2 ↔ FutureCausal t x :=
  ⟨dilate_reflects_cone hL, dilate_keeps_cone hL⟩

/-- A dilation keeps the interval of every displacement exactly when `L² = 1`. -/
theorem dilate_keeps_interval_iff (L : Q) :
    (∀ t x : Q, squaredInterval (dilate L t x).1 (dilate L t x).2 = squaredInterval t x) ↔
      L * L = 1 := by
  constructor
  · intro h
    have h1 := h 1 0
    rw [interval_dilate] at h1
    have e : squaredInterval 1 0 = 1 := by decide +kernel
    rw [e, Q.mul_one] at h1
    exact h1
  · intro h t x
    rw [interval_dilate, h, Q.one_mul]

/-- A dilation with `L² ≠ 1` is no normalized boost: they differ at `(1, 0)`. -/
theorem dilate_not_boost {L a b : Q} (hL : L * L ≠ 1) (hab : Normalized a b) :
    dilate L 1 0 ≠ boost a b 1 0 := by
  intro heq
  have hb := boost_preserves_interval a b hab 1 0
  rw [← heq, interval_dilate] at hb
  have e : squaredInterval 1 0 = 1 := by decide +kernel
  rw [e, Q.mul_one] at hb
  exact hL hb

/-- Dilations commute with boosts. -/
theorem dilate_comm_boost (L a b t x : Q) :
    dilate L (boost a b t x).1 (boost a b t x).2 =
      boost a b (dilate L t x).1 (dilate L t x).2 := by
  simp only [dilate, boost, Prod.mk.injEq]
  constructor <;> rat_ring

/-- The cone readout does not determine the interval. -/
theorem cone_does_not_determine_interval :
    FutureCausal 1 0 ∧ FutureCausal 2 0 ∧ squaredInterval 1 0 ≠ squaredInterval 2 0 := by
  decide +kernel

/-- So the interval does not descend along the cone readout. -/
theorem interval_not_function_of_cone :
    ¬ ∀ t x t' x' : Q, (FutureCausal t x ↔ FutureCausal t' x') →
      squaredInterval t x = squaredInterval t' x' := by
  intro h
  obtain ⟨h1, h2, hne⟩ := cone_does_not_determine_interval
  exact hne (h 1 0 2 0 ⟨fun _ => h2, fun _ => h1⟩)

/-- The fixture of OWE-6393 in one spatial dimension: `L = 2` takes the interval of `(1, 0)`
from `1` to `4`, of the spacelike `(1, 2)` from `-3` to `-12`, and keeps `(1, 1)` on the cone. -/
theorem dilation_fixture :
    squaredInterval (dilate 2 1 0).1 (dilate 2 1 0).2 = 4 ∧
    squaredInterval (dilate 2 1 2).1 (dilate 2 1 2).2 = -12 ∧
    squaredInterval (dilate 2 1 1).1 (dilate 2 1 1).2 = 0 := by
  decide +kernel

#print axioms interval_dilate
#print axioms dilate_cone_iff
#print axioms dilate_keeps_interval_iff
#print axioms dilate_not_boost
#print axioms dilate_comm_boost
#print axioms interval_not_function_of_cone
#print axioms dilation_fixture

end WitnessedDifference.ConeDilation
