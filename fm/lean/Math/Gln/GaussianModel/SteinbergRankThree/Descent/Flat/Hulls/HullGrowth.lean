import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth.MacaulayBound

namespace SteinbergRankThree.Descent.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {G : HaarGroup} {B : Base G} {𝓕 : Family B.V} {X : ℕ → Sys B.Ω} {w η Λ : ℝ}

theorem Thin.hullAt_mem (x : 𝓕.Over X) (z : 0 < w) (t : 0 < η) (l : 0 ≤ Λ) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·),
    letI h := 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ
    𝓕.hullAt (fun n => (p n).1 * X n) η Λ ∈ Set.Icc (h - 2 * η) (((1 + η / w) ^ 2 + η / w) * (h + η) + η) := by
  have u := 𝓕.unit_pos
  have s := 𝓕.sq_unit_pos
  filter_upwards [𝓕.pads_over fun n => mul_pos z (u n), pads_of_eventually (Eventually.mono x fun n x =>
    (B.v.tower.isSharp.eventually_hull_le (isTame B) x (mul_pos z (u n)) (mul_pos t (u n)) (mul_nonneg (s n).le l) (mul_pos t (s n))).and
      (eventually_hull_mul_le B x (mul_pos z (u n)) (mul_pos t (u n)) (mul_nonneg (s n).le l) (mul_pos t (s n))))] with p ⟨o, p0⟩ h
  have lim := tendsto_hullIn (X := fun n => (p n).1 * X n) (o.mul x) p0 l
  refine ⟨le_hullAt_of_eventually (o.mul x).sourced t l ?_, hullAt_le_of_eventually (o.mul x).sourced t l ?_⟩
  · filter_upwards [h, lim.eventually_const_le (sub_lt_self _ t)] with n h k
    filter_upwards [h.1] with q h
    replace h := div_le_div_of_nonneg_right h (s n).le
    simp only [add_div, mul_div_cancel_right₀ _ (s n).ne', div_div, ← mul_assoc _ _ Λ] at h
    simp only [term, Pi.mul_apply]
    linarith
  · filter_upwards [h, lim.eventually_le_const (lt_add_of_pos_right _ t)] with n h k
    filter_upwards [h.2] with q h
    replace h := div_le_div_of_nonneg_right h (s n).le
    rw [mul_div_mul_right _ _ (u n).ne', add_div, mul_div_cancel_right₀ _ (s n).ne', mul_div_assoc] at h
    simp only [div_div, ← mul_assoc _ _ Λ] at h
    grw [k] at h
    exact h

theorem hullIn_pad (x : 𝓕.Over X) (z : 0 < w) : ∀ᶠ p in 𝓕.pads (w * 𝓕.unit ·), ∀ Λ ≥ 0,
    𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ = 𝓕.hull (fun n => (p n).1 * X n) Λ := by
  have (a : ℚ × ℕ) := eventually_imp_distrib_left.2 fun h : (0 : ℝ) ≤ a.1 ∧ 0 < (a.2 : ℝ)⁻¹ => Thin.hullAt_mem x z h.2 h.1
  filter_upwards [eventually_countable_forall.2 this, 𝓕.pads_over fun n => mul_pos z (𝓕.unit_pos n)] with p h ⟨o, p0⟩ Λ l
  replace o : 𝓕.Over fun n => (p n).1 * X n := o.mul x
  have eq (a : ℚ) (l : (0 : ℝ) ≤ a) : 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) a = 𝓕.hull (fun n => (p n).1 * X n) a := by
    obtain ⟨t, pos⟩ := tendsto_nhdsWithin_iff.1 tendsto_inv_nat
    replace h := pos.mono fun j z => h (a, j) ⟨l, z⟩
    dsimp only at h
    generalize 𝓕.hullIn _ _ a = c at h
    exact tendsto_nhds_unique (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((Continuous.tendsto' (f := fun η => c - 2 * η) (by fun_prop) 0 c (by simp)).comp t)
      ((Continuous.tendsto' (f := fun η => ((1 + η / w) ^ 2 + η / w) * (c + η) + η) (by fun_prop) 0 c (by simp)).comp t)
      (h.mono fun _ => And.left) (h.mono fun _ => And.right)) ((tendsto_hullAt o.sourced l).comp tendsto_inv_nat)
  have i := isHull_hullIn o.sourced p0
  exact (i.le_of_rat o.isHull (fun a l => (eq a l).le) l).antisymm (o.isHull.le_of_rat i (fun a l => (eq a l).ge) l)

end SteinbergRankThree.Descent.Pads
