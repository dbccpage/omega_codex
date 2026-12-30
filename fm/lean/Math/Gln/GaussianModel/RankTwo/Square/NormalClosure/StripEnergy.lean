import Gln.GaussianModel.RankTwo.Square.Zeros.Main
import Gln.GaussianModel.RankTwo.Square.Zeros.BoxTransform

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations Real
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) {ξ : Posn} {ℓ a b h : ℝ}

theorem exists_E_brick : ∃ C > 0, ∀ (ξ : Posn) a b S {h}, 0 ≤ h → Q.Tame ((positionBoxOfClasses ξ a b S).indicator fun _ => h) ∧ ∀ {ℓ}, a ≤ 1 → 0 < ℓ → ℓ ≤ 1 →
    (0 < b → a * min 1 b ^ datum.d ≤ rayNum * ℓ) → Q.E ((positionBoxOfClasses ξ a b S).indicator fun _ => h) ≤ C * exp ξ.1 * h ^ 2 * (ℓ * (1 - log ℓ)) := by
  obtain ⟨C, c, n, count, energy⟩ := Q.exists_zeros
  have := one_le_rayNum
  refine ⟨(rayNum * 2 * 4 ^ datum.d * (exp 1 * (2 + 1))) ^ 2 * (48 * 6 ^ datum.d * (C + 1)), by positivity, fun ξ a b S h z => ?_⟩
  obtain e | ⟨p, q⟩ := em' (0 < a ∧ 0 < b)
  · rw [show positionBoxOfClasses ξ a b S = ∅ by simp [positionBoxOfClasses]; grind, Set.indicator_empty', E_zero]
    exact ⟨.zero, fun _ p l _ => by have := sub_nonneg.2 ((log_nonpos p.le l).trans zero_le_one); positivity⟩
  have a0 := lt_min one_pos p; have b0 := lt_min one_pos q
  obtain ⟨t, le⟩ := energy ((positionBoxOfClasses 0 a b S).indicator fun _ => h) _ (openProfile_indicator isOpen_positionBoxOfClasses ((Metric.isBounded_Ioo ..).prod (.all _)) z) fun χ F =>
    (mul_le_mul_of_nonneg_left ((count χ).sum_le c a0 (min_le_left ..) b0 (min_le_left ..) F) (sq_nonneg (2 * 4 ^ datum.d * (h * (exp a * (2 + a)))))).trans' <| by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => by grw [FewZeros.norm_transform_le S p q z, mul_pow, mul_left_comm]
  rw [show (positionBoxOfClasses ξ a b S).indicator (fun _ => h) = shift (ξ.1, ξ.2.1, 0) ((positionBoxOfClasses 0 a b S).indicator fun _ => h) by
    ext; simp [shift, Set.indicator, mem_positionBoxOfClasses, dist_eq_norm, sub_lt_iff_lt_add'], t.E_shift]
  refine ⟨t.shift _, fun {ℓ} l pos one small => ?_⟩
  have o := sub_nonneg.2 ((FewZeros.log_sides_nonpos (d := datum.d) p l b0 (min_le_left ..)).trans zero_le_one)
  rw [min_eq_right l] at le
  have v : 0 < a * min 1 b ^ datum.d := by positivity
  generalize a * min 1 b ^ datum.d = x at le v o small
  have k : x * (1 - log x) ≤ rayNum * (ℓ * (1 - log ℓ)) := by
    have k := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pos v)) v.le
    rw [log_div pos.ne' v.ne', mul_sub_one, mul_div_cancel₀ _ v.ne'] at k
    linarith [mul_le_mul_of_nonpos_right (small q) (log_nonpos pos.le one), le_mul_of_one_le_left pos.le this]
  replace v := mul_nonneg v.le o
  generalize x * _ = x at le v k
  grw [le, exp_le_exp.2 l, (by linarith : 2 + a ≤ 2 + 1), (le_add_of_nonneg_right zero_le_one : C ≤ C + 1), k]; exact le_of_eq (by ring)

theorem tame_slabStrip {a b} (n : 0 ≤ h) : Q.Tame (slabStrip ξ a b h) := by rw [slabStrip, positionBox_eq]; exact (Q.exists_E_brick.choose_spec.2 _ _ _ _ n).1

theorem strip_eq_add : strip ξ ℓ h = (positionBoxOfClasses ξ (sideOf ℓ) (sideOf ℓ) {ξ.2.2}).indicator (fun _ => h) +
    (positionBoxOfClasses (ξ + ((sideOf ℓ - sideOf ℓ * fillOf (sideOf ℓ)) / 2, 0)) (sideOf ℓ * fillOf (sideOf ℓ)) (sideOf ℓ) {ξ.2.2}ᶜ).indicator fun _ => h := by
  rw [strip, boxAt_eq_union, Set.indicator_union_of_disjoint (by simp +contextual [Set.disjoint_left, mem_positionBoxOfClasses])]; rfl

theorem tame_strip (n : 0 ≤ h) : Q.Tame (strip ξ ℓ h) := by rw [strip_eq_add]; apply Tame.add <;> exact (Q.exists_E_brick.choose_spec.2 _ _ _ _ n).1

theorem exists_E_slabStrip : ∃ C > 0, ∀ (ξ : Posn) a b h, a ≤ 1 → 0 ≤ h → Q.E (slabStrip ξ a b h) ≤ C * exp ξ.1 * h ^ 2 := by
  refine Q.exists_E_brick.imp fun C ⟨c, k⟩ => ⟨c, fun ξ a b h l n => ?_⟩
  rw [slabStrip, positionBox_eq]
  exact ((k _ _ _ _ n).2 l one_pos le_rfl fun _ => by grw [l, min_le_left, ← one_le_rayNum]; simp).trans (by simp)

theorem exists_E_strip_sharp : ∃ C > 0, ∀ (ξ : Posn) {ℓ h}, 0 < ℓ → ℓ ≤ 1 → 0 ≤ h → Q.E (strip ξ ℓ h) ≤ C * exp ξ.1 * h ^ 2 * (ℓ * (1 - log ℓ)) := by
  obtain ⟨C, c, k⟩ := Q.exists_E_brick
  refine ⟨2 * C * (1 + exp 1), by positivity, fun ξ ℓ h p l n => ?_⟩
  have s := sideOf_pos p; have one := sideOf_le_one l; have := rayNum_pos; have := sub_nonneg.2 ((log_nonpos p.le l).trans zero_le_one)
  have f : 0 ≤ fillOf (sideOf ℓ) := by unfold fillOf; positivity
  have short : sideOf ℓ * fillOf (sideOf ℓ) ≤ sideOf ℓ := mul_le_of_le_one_right s.le (min_le_left ..)
  have v : sideOf ℓ * min 1 (sideOf ℓ) ^ datum.d ≤ rayNum * ℓ := by
    refine le_of_le_of_eq ?_ (congrArg _ (volOf_sideOf p.le)); grw [volOf, ← f]; exact le_of_eq (by field)
  grw [strip_eq_add, (k _ _ _ _ n).1.E_add_le (k _ _ _ _ n).1, (k _ _ _ _ n).2 one p l fun _ => v, (k _ _ _ _ n).2 (short.trans one) p l fun _ => by grw [short, v],
    Prod.fst_add, exp_add, show ((sideOf ℓ - sideOf ℓ * fillOf (sideOf ℓ)) / 2, (0 : PositionAngleClass)).1 ≤ 1 by dsimp only; linarith [mul_nonneg s.le f]]
  exact le_of_eq (by ring)

theorem exists_E_strip : ∃ C > 0, ∀ (ξ : Posn) ℓ h, 0 ≤ ℓ → ℓ ≤ 1 → 0 ≤ h → Q.E (strip ξ ℓ h) ≤ C * exp ξ.1 * h ^ 2 := by
  refine Q.exists_E_strip_sharp.imp fun C ⟨c, k⟩ => ⟨c, fun ξ ℓ h z l n => ?_⟩
  obtain rfl | v := z.eq_or_lt
  · rw [strip_length_zero, E_zero]; positivity
  · exact (k ξ v l n).trans (mul_le_of_le_one_right (by positivity) (by grw [← one_sub_inv_le_log_of_pos v, sub_sub_cancel, mul_inv_le_one]))

end RankTwoForms.Square
