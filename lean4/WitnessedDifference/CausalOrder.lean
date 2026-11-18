import WitnessedDifference.RationalBoostGroup

/-!
# Causal order, boost invariance of the forward cone, and spacelike non-transitivity (Milestone 6.2)

Core-only Lean 4.33 module (imports `WitnessedDifference.RationalBoostGroup`, hence
`WitnessedDifference.RationalLorentzBoost` and `WitnessedDifference.FiniteHermitianization`;
axioms within `propext` and `Quot.sound`).

Layer: formal distinction and structural obstruction on finite step graphs and `(1+1)` rational
event coordinates `(t, x) : Q × Q`.

Main results:
1. **Finite strict posets and step reachability**:
   * `StrictPoset`: irreflexivity and transitivity on `0..n-1` imply asymmetry
     (`strictPoset_asymmetric`).
   * `reachIn`: bounded directed-walk reachability composes across step counts (`reachIn_trans`).
   * If a rank map `tau : Nat → Int` strictly increases on every step, every positive-length walk
     strictly increases `tau` (`reachIn_increases_rank`), so no vertex reaches itself
     (`acyclic_rank_irrefl`); without acyclicity, a three-event directed cycle reaches itself in
     three steps (`cyclic_three_step_self_loop`).
2. **Forward causal cone and orthochronous rational boosts**:
   * Lightcone coordinates `u = dt - dx` and `v = dt + dx` factor the squared interval:
     `squaredInterval dt dx = (dt - dx) * (dt + dx)` (`interval_lightcone_factor`).
   * Strict future-timelike relation `timelikeLt e1 e2` (`0 < dt - dx ∧ 0 < dt + dx`) is a strict
     partial order (`timelikeLt_irrefl`, `timelikeLt_trans`, `timelikeLt_implies_time_lt`).
   * Under any normalized rational boost `(a, b)` (`a^2 - b^2 = 1`) with positive Doppler factor
     `0 < a + b`, lightcone displacements scale by `k` and `k⁻¹` (`boost_lightcone_scale`), so
     `timelikeLt` is preserved (`boost_preserves_timelikeLt`).
3. **Spacelike separation: boost invariance, non-transitivity, and relative simultaneity**:
   * `spacelike e1 e2` (`squaredInterval dt dx < 0`) is symmetric (`spacelike_symm`) and invariant
     under every normalized rational boost (`boost_preserves_spacelike`).
   * **Spacelike separation is not transitive** (`spacelike_not_transitive`): `A = (0, 0)` and
     `B = (1, 2)` are spacelike, and `B = (1, 2)` and `C = (2, 0)` are spacelike, while `C` lies
     strictly inside the future timelike cone of `A`.
   * **Time order reverses on spacelike pairs** (`spacelike_time_order_reverses`): `A = (0, 0)` has
     smaller coordinate time than `B = (1, 2)` at rest, whereas after `threeFifthsBoost`
     `(a, b) = (5/4, 3/4)` (`0 < a + b = 2`) the boosted time of `B` is `-1/4 < 0`.

Terms kept: the `(1+1)` rational event carrier, `squaredInterval`, and `boost` from `OWE-10600`.
-/

namespace WitnessedDifference.CausalOrder

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.RationalLorentzBoost
open WitnessedDifference.RationalBoostGroup

/-! ## 1. Finite strict posets and step-walk acyclicity -/

structure StrictPoset (n : Nat) (rel : Nat → Nat → Bool) : Prop where
  irrefl : ∀ i, i < n → rel i i = false
  trans : ∀ i j k, i < n → j < n → k < n → rel i j = true → rel j k = true → rel i k = true

theorem strictPoset_asymmetric {n : Nat} {rel : Nat → Nat → Bool} (hp : StrictPoset n rel)
    {i j : Nat} (hi : i < n) (hj : j < n) (hij : rel i j = true) : rel j i = false := by
  cases hji : rel j i with
  | false => rfl
  | true =>
    have hii := hp.trans i j i hi hj hi hij hji
    rw [hp.irrefl i hi] at hii
    cases hii

/-- `reachIn n step k u v` holds when a walk of `k + 1` steps inside `0..n-1` goes from `u` to `v`. -/
def reachIn (n : Nat) (step : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, u, v => step u v
  | k + 1, u, v => (List.range n).any (fun w => step u w && reachIn n step k w v)

private theorem band_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem reachIn_trans (n : Nat) (step : Nat → Nat → Bool) :
    ∀ (k1 k2 u w v : Nat), w < n →
      reachIn n step k1 u w = true →
      reachIn n step k2 w v = true →
      reachIn n step (k1 + k2 + 1) u v = true
  | 0, k2, u, w, v, hw, h1, h2 => by
    have e : 0 + k2 + 1 = k2 + 1 := Nat.zero_add (k2 + 1)
    rw [e]
    unfold reachIn
    exact List.any_eq_true.mpr ⟨w, List.mem_range.mpr hw, (band_iff _ _).mpr ⟨h1, h2⟩⟩
  | k1 + 1, k2, u, w, v, hw, h1, h2 => by
    unfold reachIn at h1
    obtain ⟨m, hm_mem, hm⟩ := List.any_eq_true.mp h1
    obtain ⟨hum, hmw⟩ := (band_iff _ _).mp hm
    have ih := reachIn_trans n step k1 k2 m w v hw hmw h2
    have e : (k1 + 1) + k2 + 1 = (k1 + k2 + 1) + 1 := by omega
    rw [e]
    unfold reachIn
    exact List.any_eq_true.mpr ⟨m, hm_mem, (band_iff _ _).mpr ⟨hum, ih⟩⟩

/-- When a time-rank `tau` strictly increases along every step, every walk strictly increases `tau`. -/
theorem reachIn_increases_rank (n : Nat) (step : Nat → Nat → Bool) (tau : Nat → Int)
    (hstep : ∀ u v, u < n → v < n → step u v = true → tau u < tau v) :
    ∀ (k u v : Nat), u < n → v < n → reachIn n step k u v = true → tau u < tau v
  | 0, u, v, hu, hv, h => hstep u v hu hv h
  | k + 1, u, v, hu, hv, h => by
    unfold reachIn at h
    obtain ⟨w, hw_mem, hw⟩ := List.any_eq_true.mp h
    have hw_lt : w < n := List.mem_range.mp hw_mem
    obtain ⟨huw, hwv⟩ := (band_iff _ _).mp hw
    have t1 := hstep u w hu hw_lt huw
    have t2 := reachIn_increases_rank n step tau hstep k w v hw_lt hv hwv
    omega

theorem acyclic_rank_irrefl (n : Nat) (step : Nat → Nat → Bool) (tau : Nat → Int)
    (hstep : ∀ u v, u < n → v < n → step u v = true → tau u < tau v)
    (k u : Nat) (hu : u < n) : reachIn n step k u u = false := by
  cases hr : reachIn n step k u u with
  | false => rfl
  | true =>
    have hlt := reachIn_increases_rank n step tau hstep k u u hu hu hr
    omega

/-- Without acyclicity, a three-vertex cycle `0 → 1 → 2 → 0` has a closed causal walk. -/
def cyc3Step (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

theorem cyclic_three_step_self_loop :
    reachIn 3 cyc3Step 0 0 0 = false ∧
    reachIn 3 cyc3Step 1 0 0 = false ∧
    reachIn 3 cyc3Step 2 0 0 = true := by
  decide

/-! ## 2. Forward causal cone on `(1+1)` rational events and boost invariance -/

abbrev Event := Q × Q

private theorem q_add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  RationalBoostGroup.add_pos ha hb

private theorem q_lt_irrefl (a : Q) : ¬ (a < a) := by
  induction a using Quotient.ind with
  | _ ra =>
    change ¬ (ra.num * ra.den < ra.num * ra.den)
    omega

private theorem q_sub_pos_iff (x y : Q) : 0 < y - x ↔ x < y := by
  induction x using Quotient.ind with | _ rx =>
  induction y using Quotient.ind with | _ ry =>
  change (0 * (ry.den * rx.den) < (ry.num * rx.den - rx.num * ry.den) * 1) ↔
    (rx.num * ry.den < ry.num * rx.den)
  constructor <;> (intro h; omega)

private theorem q_lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c := by
  have h1 : 0 < b - a := (q_sub_pos_iff a b).mpr hab
  have h2 : 0 < c - b := (q_sub_pos_iff b c).mpr hbc
  have hs := q_add_pos h1 h2
  have eq : (b - a) + (c - b) = c - a := by rat_ring
  rw [eq] at hs
  exact (q_sub_pos_iff a c).mp hs

theorem interval_lightcone_factor (dt dx : Q) :
    squaredInterval dt dx = (dt - dx) * (dt + dx) := by
  unfold squaredInterval
  rat_ring

/-- Strict future-timelike causal order: both lightcone increments `dt - dx` and `dt + dx` positive. -/
def timelikeLt (e1 e2 : Event) : Prop :=
  0 < (e2.1 - e1.1) - (e2.2 - e1.2) ∧ 0 < (e2.1 - e1.1) + (e2.2 - e1.2)

theorem timelikeLt_irrefl (e : Event) : ¬ timelikeLt e e := by
  rintro ⟨h1, _⟩
  have hz : (e.1 - e.1) - (e.2 - e.2) = 0 := by rat_ring
  rw [hz] at h1
  exact q_lt_irrefl 0 h1

theorem timelikeLt_trans {e1 e2 e3 : Event} (h12 : timelikeLt e1 e2) (h23 : timelikeLt e2 e3) :
    timelikeLt e1 e3 := by
  obtain ⟨u12, v12⟩ := h12
  obtain ⟨u23, v23⟩ := h23
  refine ⟨?_, ?_⟩
  · have hs := q_add_pos u12 u23
    have eq : ((e2.1 - e1.1) - (e2.2 - e1.2)) + ((e3.1 - e2.1) - (e3.2 - e2.2)) =
        (e3.1 - e1.1) - (e3.2 - e1.2) := by rat_ring
    rwa [eq] at hs
  · have hs := q_add_pos v12 v23
    have eq : ((e2.1 - e1.1) + (e2.2 - e1.2)) + ((e3.1 - e2.1) + (e3.2 - e2.2)) =
        (e3.1 - e1.1) + (e3.2 - e1.2) := by rat_ring
    rwa [eq] at hs

theorem timelikeLt_implies_time_lt_and_pos_interval {e1 e2 : Event} (h : timelikeLt e1 e2) :
    e1.1 < e2.1 ∧ 0 < squaredInterval (e2.1 - e1.1) (e2.2 - e1.2) := by
  obtain ⟨hu, hv⟩ := h
  refine ⟨?_, ?_⟩
  · have hs := q_add_pos hu hv
    have eq : ((e2.1 - e1.1) - (e2.2 - e1.2)) + ((e2.1 - e1.1) + (e2.2 - e1.2)) =
        2 * (e2.1 - e1.1) := by rat_ring
    rw [eq] at hs
    have hdt : 0 < e2.1 - e1.1 := by
      have hp2 : (0 : Q) < 2⁻¹ := Q.inv_pos.mpr (by decide)
      have hm := Q.mul_pos hp2 hs
      have eq2 : (2 : Q)⁻¹ * (2 * (e2.1 - e1.1)) = e2.1 - e1.1 := by
        rw [← Q.mul_assoc, Q.inv_mul_cancel 2 (by decide), Q.one_mul]
      rwa [eq2] at hm
    exact (q_sub_pos_iff e1.1 e2.1).mp hdt
  · rw [interval_lightcone_factor]
    exact Q.mul_pos hu hv

def boostEvent (a b : Q) (e : Event) : Event := boost a b e.1 e.2

theorem boost_lightcone_scale (a b dt dx : Q) :
    (boost a b dt dx).1 - (boost a b dt dx).2 = (a + b) * (dt - dx) ∧
    (boost a b dt dx).1 + (boost a b dt dx).2 = (a - b) * (dt + dx) := by
  simp only [boost]
  constructor <;> rat_ring

/-- Every normalized rational boost with positive Doppler factor `0 < a + b` preserves `timelikeLt`. -/
theorem boost_preserves_timelikeLt {a b : Q} (hnorm : Normalized a b) (hk : 0 < doppler a b)
    {e1 e2 : Event} (h : timelikeLt e1 e2) :
    timelikeLt (boostEvent a b e1) (boostEvent a b e2) := by
  obtain ⟨hu, hv⟩ := h
  have hlin1 : (boostEvent a b e2).1 - (boostEvent a b e1).1 = (boost a b (e2.1 - e1.1) (e2.2 - e1.2)).1 := by
    simp only [boostEvent, boost]; rat_ring
  have hlin2 : (boostEvent a b e2).2 - (boostEvent a b e1).2 = (boost a b (e2.1 - e1.1) (e2.2 - e1.2)).2 := by
    simp only [boostEvent, boost]; rat_ring
  obtain ⟨su, sv⟩ := boost_lightcone_scale a b (e2.1 - e1.1) (e2.2 - e1.2)
  have hconj_pos : 0 < a - b := by
    rw [conjugate_eq_inv hnorm]
    exact Q.inv_pos.mpr hk
  unfold timelikeLt
  rw [hlin1, hlin2, su, sv]
  unfold doppler at hk
  exact ⟨Q.mul_pos hk hu, Q.mul_pos hconj_pos hv⟩

/-! ## 3. Spacelike separation: boost invariance, non-transitivity, and relative simultaneity -/

def spacelike (e1 e2 : Event) : Prop :=
  squaredInterval (e2.1 - e1.1) (e2.2 - e1.2) < 0

instance (e1 e2 : Event) : Decidable (spacelike e1 e2) := by
  unfold spacelike; infer_instance

instance (e1 e2 : Event) : Decidable (timelikeLt e1 e2) := by
  unfold timelikeLt; infer_instance

instance (a b : Q) : Decidable (Normalized a b) := by
  unfold Normalized; infer_instance

theorem spacelike_symm {e1 e2 : Event} (h : spacelike e1 e2) : spacelike e2 e1 := by
  unfold spacelike squaredInterval at *
  have eq : (e1.1 - e2.1) * (e1.1 - e2.1) - (e1.2 - e2.2) * (e1.2 - e2.2) =
      (e2.1 - e1.1) * (e2.1 - e1.1) - (e2.2 - e1.2) * (e2.2 - e1.2) := by rat_ring
  rwa [eq]

theorem boost_preserves_spacelike {a b : Q} (hnorm : Normalized a b)
    {e1 e2 : Event} (h : spacelike e1 e2) :
    spacelike (boostEvent a b e1) (boostEvent a b e2) := by
  unfold spacelike at *
  have hlin1 : (boostEvent a b e2).1 - (boostEvent a b e1).1 = (boost a b (e2.1 - e1.1) (e2.2 - e1.2)).1 := by
    simp only [boostEvent, boost]; rat_ring
  have hlin2 : (boostEvent a b e2).2 - (boostEvent a b e1).2 = (boost a b (e2.1 - e1.1) (e2.2 - e1.2)).2 := by
    simp only [boostEvent, boost]; rat_ring
  rw [hlin1, hlin2, boost_preserves_interval a b hnorm]
  exact h

/-- Spacelike separation is NOT transitive: `A = (0, 0)` and `B = (1, 2)` are spacelike,
`B = (1, 2)` and `C = (2, 0)` are spacelike, while `A` strictly precedes `C` inside the future cone. -/
theorem spacelike_not_transitive :
    let eA : Event := (0, 0)
    let eB : Event := (1, 2)
    let eC : Event := (2, 0)
    spacelike eA eB ∧ spacelike eB eC ∧ timelikeLt eA eC ∧ ¬ spacelike eA eC := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩
  intro hsp
  have hpos := (timelikeLt_implies_time_lt_and_pos_interval (e1 := (0, 0)) (e2 := (2, 0))
    ⟨by decide +kernel, by decide +kernel⟩).2
  exact q_lt_irrefl 0 (q_lt_trans hpos hsp)

/-- Relative simultaneity: on the spacelike pair `A = (0, 0)`, `B = (1, 2)`, coordinate time satisfies
`t(A) < t(B)` in the rest frame, whereas after the orthochronous boost `(5/4, 3/4)` (`0 < a + b = 2`),
`t'(B) = -1/4 < 0 = t'(A)`. -/
theorem spacelike_time_order_reverses :
    let eA : Event := (0, 0)
    let eB : Event := (1, 2)
    Normalized (5 / 4) (3 / 4) ∧
    (0 : Q) < doppler (5 / 4) (3 / 4) ∧
    spacelike eA eB ∧
    eA.1 < eB.1 ∧
    (boostEvent (5 / 4) (3 / 4) eB).1 < (boostEvent (5 / 4) (3 / 4) eA).1 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end WitnessedDifference.CausalOrder
