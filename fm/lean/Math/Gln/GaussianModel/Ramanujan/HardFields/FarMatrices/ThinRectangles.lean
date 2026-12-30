import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.CrossingSquare

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset

variable {K X Y : Type} [Field K] {d : X → X → ℝ} {ρ e : ℝ}

variable (K) in
def IsLength (d : X → X → ℝ) : Prop := ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (π : P → X),
  ∃ p : Stock K P → ℝ, IsMonotoneAdditiveOnTensorsPrice p ∧ ∀ x y, p (oneBitWire K x y) = d (π x) (π y)

lemma IsMonotoneAdditiveOnTensorsPrice.length [Fintype X] [DecidableEq X] [Nonempty X] {p : Stock K X → ℝ} (hp : IsMonotoneAdditiveOnTensorsPrice p) :
    IsLength K fun x y => p (oneBitWire K x y) := fun _ _ _ _ π => ⟨_, hp.push π, by simp⟩

variable (K) in
def Quad (ρ e : ℝ) : Prop := ∃ (X : Type) (d : X → X → ℝ) (a b a' b' : X), IsLength K d ∧ d a a' = 1 ∧ d a b ≤ ρ ∧ d a' b' ≤ ρ ∧
  e ≤ d a b' + d b a' - d a a' - d b b'

variable (K) in
def Strip (ρ e : ℝ) : Prop := ∃ (X : Type) (d : X → X → ℝ) (a b a' b' c c' : X), IsLength K d ∧ d a a' = 1 ∧ d a c = 1 / 3 ∧
  d c c' = 1 / 3 ∧ d a' c' = 1 / 3 ∧ d a b ≤ ρ ∧ d a' b' ≤ ρ ∧ e ≤ d a b' + d b a' - d a a' - d b b' ∧
  d b c + 1 / 3 + d b' c' ≤ d b b' + 18 * e

namespace IsLength
variable (hd : IsLength K d) (a b c : X)
include hd

lemma metric : 0 ≤ d a b ∧ d a a = 0 ∧ d a b = d b a ∧ d a c ≤ d a b + d b c := by
  obtain ⟨p, hp, e⟩ := hd _ ![a, b, c]
  exact ⟨by simpa [e] using hp.nonneg (oneBitWire K 0 1), by simpa [hp.one] using (e 0 0).symm,
    by simpa [e] using congrArg p (link_comm (X := Bool) 0 1), by simpa [e, hp.mul] using hp.mono (link_le_link_mul_link (X := Bool) 0 1 2)⟩

lemma nonneg : 0 ≤ d a b := (hd.metric a b a).1

lemma self : d a a = 0 := (hd.metric a a a).2.1

lemma symm : d a b = d b a := (hd.metric a b a).2.2.1

lemma triangle : d a c ≤ d a b + d b c := (hd.metric a b c).2.2.2

lemma path (z : X) : d a z ≤ d a b + d b c + d c z := by linarith [hd.triangle a b c, hd.triangle a c z]

lemma quad (a' b' : X) (h0 : 0 < d a a') (h1 : d a b ≤ ρ * d a a') (h2 : d a' b' ≤ ρ * d a a')
    (h3 : e * d a a' ≤ d a b' + d b a' - d a a' - d b b') : Quad K ρ e :=
  ⟨X, fun x y => d x y / d a a', a, b, a', b', fun P _ _ _ π => let ⟨_, hp, e⟩ := hd P π; ⟨_, hp.div h0, by simp [e]⟩,
    div_self h0.ne', by simp only [← add_div, ← sub_div, div_le_iff₀ h0, le_div_iff₀ h0]; exact ⟨h1, h2, h3⟩⟩

lemma rows (a' b' : X) {n : ℕ} (hn : 0 < n) : ∃ (Y : Type) (D : Y → Y → ℝ) (x y : ℕ → Y), IsLength K D ∧
    (D (x 0) (y 0) = d a b ∧ D (x n) (y n) = d a' b' ∧ D (x 0) (x n) = d a a' ∧ D (y 0) (y n) = d b b' ∧
      D (x 0) (y n) = d a b' ∧ D (y 0) (x n) = d b a') ∧ (∀ i, D (x i) (y i) ≤ max (d a b) (d a' b')) ∧
    (∀ i j, i ≤ j → D (x i) (x j) ≤ (j - i) * (d a a' / n)) ∧ ∀ i j, i ≤ j → D (y i) (y j) ≤ (j - i) * (d b b' / n) := by
  have := NeZero.of_pos hn
  obtain ⟨p, hp, e⟩ := hd (Bool × Bool) fun x => cond x.1 (cond x.2 b' b) (cond x.2 a' a)
  let z (s : Bool) (i : ℕ) : Bool × Fin (n + 1) := (s, ⟨min i n, by omega⟩)
  let ι (x : Bool × Bool) := z x.1 (cond x.2 n 0)
  let π (c : Fin n) (x : Bool × Fin (n + 1)) : Bool × Bool := (x.1, c.1 < x.2.1)
  have hz (c s i) : π c (z s i) = (s, decide (c.1 < i)) := by simp [π, z]
  have hι (c) : ∀ x, π c (ι x) = x := by simp [ι, hz]
  obtain ⟨q, hq, h1, h2⟩ := hp.extend ι π hι (∏ x : _ × _, oneBitWire K x.1 x.2)
  have le (x y) : q (oneBitWire K (ι x) (ι y)) ≤ p (oneBitWire K x y) := (h2 _).trans (by simp [hι])
  simp only [map_prod, hp.prod, hq.prod, push_link] at h1
  have eq (x y) := ((sum_eq_sum_iff_of_le fun x _ => le x.1 x.2).1 (h1.antisymm' (sum_le_sum fun _ _ => le _ _)) (x, y)
    (mem_univ _)).trans (e x y)
  have along (s i j) (h : i ≤ j) : q (oneBitWire K (z s i) (z s j)) ≤ (j - i) * (p (oneBitWire K (s, false) (s, true)) / n) := by
    have (c : ℕ) : p (oneBitWire K (s, decide (c < i)) (s, decide (c < j))) = if c ∈ Ico i j then p (oneBitWire K (s, false) (s, true)) else 0 := by
      rcases lt_or_ge c i with a | a
      · simp [a, a.trans_le h, a.not_ge, hp.one]
      · by_cases b : c < j <;> simp [a, a.not_gt, b, hp.one]
    grw [h2, Fintype.expect_eq_sum_div_card]
    simp only [push_link, hz, this]
    rw [← sum_range fun c => if c ∈ Ico i j then p (oneBitWire K (s, false) (s, true)) else 0, sum_ite_mem, sum_const, nsmul_eq_mul]
    have := hp.nonneg (oneBitWire K (s, false) (s, true))
    grw [inter_subset_right]; simp [h, mul_div_assoc]
  simp only [e] at along
  refine ⟨_, _, z false, z true, hq.length, ⟨eq (false, false) (true, false), eq (false, true) (true, true),
    eq (false, false) (false, true), eq (true, false) (true, true), eq (false, false) (true, true), eq (true, false) (false, true)⟩,
    fun i => (h2 _).trans (expect_le univ_nonempty fun c _ => ?_), along false, along true⟩
  by_cases h : c.1 < i <;> simp [hz, h, e]

end IsLength

lemma Quad.le (h : Quad K ρ e) : e ≤ 2 * ρ := by
  obtain ⟨X, d, a, b, a', b', hd, -, h1, -, h2⟩ := h
  linarith [hd.triangle a b b', hd.triangle b a a', hd.symm a b]

lemma Quad.step (h : Quad K ρ e) (k : ¬ Quad K (3 * ρ) (27 * e)) : Strip K ρ e := by
  obtain ⟨X, d, a, b, a', b', hd, h0, h1, h2, h3⟩ := h
  obtain ⟨Y, D, x, y, hD, ⟨-, -, e1, e2, e3, e4⟩, hs, hx, hy⟩ := hd.rows a b a' b' three_pos
  replace hs (i) := (hs i).trans (max_le h1 h2)
  replace hx (i) : D (x i) (x (i + 1)) ≤ 1 / 3 := by simpa [h0] using hx i (i + 1)
  replace hy (i) : D (y i) (y (i + 1)) ≤ d b b' / 3 := by simpa using hy i (i + 1)
  obtain ⟨x0, x1, x2⟩ : D (x 0) (x 1) = 1 / 3 ∧ D (x 1) (x 2) = 1 / 3 ∧ D (x 2) (x 3) = 1 / 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hx 0, hx 1, hx 2, hD.path (x 0) (x 1) (x 2) (x 3)]
  have (i j) (h : D (x i) (x j) = 1 / 3) : D (x i) (y j) + D (y i) (x j) - D (y i) (y j) < 1 / 3 + 9 * e := by
    contrapose! k
    apply hD.quad (x i) (y i) (x j) (y j) <;> rw [h] <;> linarith [hs i, hs j]
  refine ⟨Y, D, x 0, y 0, x 3, y 3, x 1, x 2, hD, e1.trans h0, x0, x1, hD.symm .. ▸ x2, hs 0, hs 3, by linarith, ?_⟩
  linarith [this 0 1 x0, this 2 3 x2, hy 0, hy 1, hy 2, hD.path (x 0) (y 1) (y 2) (x 3), hD.symm (y 3) (x 2)]

variable (K) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] [Algebra.IsAlgebraic (ZMod p) K]

theorem exists_quad (h : ¬ CrossingBuilt p) : ∃ c > 0, ∀ ρ₀ > 0, ∃ ρ > 0, ρ < ρ₀ ∧ Quad K ρ (c * ρ ^ 2) := by
  obtain ⟨d, hd, h1, h2, h3⟩ := exists_square K p h
  obtain ⟨γ, hγ, h3⟩ := exists_pos_add_of_lt' h3
  refine ⟨γ ^ 3 / 8, by positivity, fun ρ₀ hρ => ?_⟩
  obtain ⟨n, hρ, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (2 / γ)).eventually_lt_const hρ).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨Y, D, x, y, hD, ⟨e1, e2, -, -, e3, e4⟩, -, hx, hy⟩ := hd.length.rows 0 3 1 2 hn
  have e5 := hd.length.symm 3 1
  obtain ⟨⟨i, j⟩, hij, h⟩ := exists_le_of_sum_le (s := range n ×ˢ range n) (f := fun _ => γ / n ^ 2)
    (g := fun z => (D (x z.1) (y (z.2 + 1)) - D (x z.1) (y z.2)) - (D (x (z.1 + 1)) (y (z.2 + 1)) - D (x (z.1 + 1)) (y z.2)))
    (by simp [hn.ne']) (by
      have e (i) := sum_range_sub (fun j => D (x i) (y j)) n
      conv_rhs => rw [sum_product]; enter [2, i]; rw [sum_sub_distrib, e i, e (i + 1)]
      rw [sum_range_sub' fun i => D (x i) (y n) - D (x i) (y 0)]
      calc _ = γ := by simp; field_simp
        _ ≤ _ := by linarith [hD.symm (y 0) (x n)])
  obtain ⟨hi, hj⟩ : i < n ∧ j < n := by simpa using hij
  have h4 : D (x 0) (x i) + D (x i) (x n) + (D (y 0) (y j) + D (y j) (y n)) ≤ 1 := by
    grw [hx 0 i i.zero_le, hx i n hi.le, hy 0 j j.zero_le, hy j n hj.le, ← h2]
    apply le_of_eq; push_cast; field_simp; ring
  have lo : 1 / n ≤ 2 / γ / n * D (x i) (y j) := by
    grw [← show γ / 2 ≤ D (x i) (y j) by
      linarith [hD.path (x 0) (x i) (y j) (y n), hD.path (y 0) (y j) (x i) (x n), hD.symm (x i) (y j)]]
    apply le_of_eq; field_simp
  refine ⟨_, by positivity, hρ, hD.quad (x i) (x (i + 1)) (y j) (y (j + 1))
    (pos_of_mul_pos_right (lo.trans_lt' (by positivity)) (by positivity)) ?_ ?_ ?_⟩
  · grw [← lo, hx i (i + 1) (by simp)]; simp only [Nat.cast_succ, add_sub_cancel_left, one_mul]
    gcongr; linarith [hd.nonneg (oneBitWire K 3 2)]
  · grw [← lo, hy j (j + 1) (by simp)]; simp only [Nat.cast_succ, add_sub_cancel_left, one_mul]
    gcongr; linarith [hd.nonneg (oneBitWire K 0 1)]
  · calc _ ≤ γ ^ 3 / 8 * (2 / γ / n) ^ 2 * 2 := by
          gcongr
          linarith [hD.path (x i) (x 0) (y 0) (y j), hD.symm (x i) (x 0), hD.nonneg (x i) (x n), hD.nonneg (y j) (y n),
            hD.nonneg (x n) (y n)]
      _ = γ / n ^ 2 := by field_simp; norm_num
      _ ≤ _ := by linarith

theorem exists_strip (h : ¬ CrossingBuilt p) :
    ∃ c > 0, ∀ ρ₀ > 0, ∃ ρ e, 0 < ρ ∧ ρ < ρ₀ ∧ c * ρ ^ 2 ≤ e ∧ e ≤ 2 * ρ ∧ Strip K ρ e := by
  obtain ⟨c, hc, h⟩ := exists_quad K p h
  refine ⟨c, hc, fun ρ₀ h0 => ?_⟩
  obtain ⟨ρ, hρ, h1, h⟩ := h (c * ρ₀ ^ 2 / 2) (by positivity)
  have small {t : ℝ} (ht : 0 < t) (h : Quad K (t * ρ) (t * (c * (t * ρ) ^ 2))) : t * ρ < ρ₀ := by
    have := le_of_mul_le_mul_left (h.le.trans_eq (mul_left_comm ..)) ht
    exact lt_of_pow_lt_pow_left₀ 2 h0.le (lt_of_mul_lt_mul_left (by linarith) hc.le)
  by_contra! k
  have (j : ℕ) : Quad K (3 ^ j * ρ) (3 ^ j * (c * (3 ^ j * ρ) ^ 2)) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      by_contra H
      exact k _ _ (by positivity) (small (by positivity) ih) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
        ih.le (ih.step (by convert H using 2 <;> ring))
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (ρ₀ / ρ) (y := 3) (by norm_num)
  exact (small (by positivity) (this j)).not_gt ((div_lt_iff₀ hρ).1 hj)

end RamanujanBound.HardFields.Far
