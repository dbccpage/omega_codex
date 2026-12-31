import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.SectionCount
import Gln.GaussianModel.Foundations.Theta.Bubble.Main

noncomputable section
namespace GaussianFoundations.Motives.Fields
open Finset Filter GaussianFoundations.Theta
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X X' : Line 𝓜} {q w w' m M : ℕ} {ε : ℝ}
  {V V' : ℕ → L.Sub Unit}

theorem sum_dist_offset (h : Monotone V) (r : Fin w) (q) : ∑ i ∈ range q, dist (V (i * w + r)) (V (i * w)) ≤ 1 := by
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub (fun i => rk (V (i * w))) q).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)))
  rw [dist_comm, dist_of_le (h (by simp))]; gcongr; exact h (by linarith [r.2])

theorem abs_coarse (h : Monotone V) (h' : Monotone V') (w0 : 0 < w) (q) :
    |𝔼 j ∈ range (q * w), dist (V j) (V' j) - 𝔼 i ∈ range q, dist (V (i * w)) (V' (i * w))| ≤ 2 / q := by
  have : NeZero w := ⟨w0.ne'⟩
  have e : 𝔼 j ∈ range (q * w), dist (V j) (V' j) = 𝔼 r : Fin w, 𝔼 i ∈ range q, dist (V (i * w + r)) (V' (i * w + r)) := by
    simp [expect_eq_sum_div_card, Jet.sum_blocks, ← sum_div, div_div, sum_comm (s := range q)]
  rw [e, ← Fintype.expect_const (ι := Fin w) (𝔼 i ∈ range q, dist (V (i * w)) _), ← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le univ_nonempty fun r _ => ?_)
  grw [← expect_sub_distrib, abs_expect_le, expect_eq_sum_div_card, card_range]; gcongr
  refine (sum_le_sum fun i _ => dist_dist_dist_le ..).trans ?_
  grw [sum_add_distrib, sum_dist_offset h, sum_dist_offset h']; norm_num

def meanMark (X : Line 𝓜) : ℝ := 1 - 𝔼 b ∈ X.pts, (1 - rk (X.mark b))

theorem meanMark_conjLine (g) (X : Line 𝓜) : meanMark (conjLine g X) = meanMark X := by simp [meanMark, expect_eq_sum_div_card]

theorem value_mono (X : Line 𝓜) (m a) : Monotone (X.value m a) := fun _ _ _ => Lines.step_mono X m a (by gcongr)

theorem abs_rk_value (r : 0 ∈ X.unmarkedPoints) (q0 : 0 < q) (w0 : 0 < w) : |meanMark X - 𝔼 i ∈ range q, rk (X.value (q * w) 0 (i * w))| ≤ 2 / q := by
  have n := card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have := abs_coarse (Lines.step_mono X (q * w) 0) (monotone_const (c := ⊥)) (Nat.mul_pos w0 n) q
  simp only [dist_comm _ (⊥ : L.Sub Unit), dist_of_le bot_le, rk_bot, sub_zero, ← mul_assoc] at this
  unfold Line.value; convert this using 3
  rw [expect_eq_sum_div_card, Lines.sum_rk_step X _ _ (X.mem_unmarkedPoints.1 r).2, Lines.rk_sections X (by gcongr; omega), meanMark, expect_eq_sum_div_card, card_range]
  push_cast; field

theorem val_le_val (r : 0 ∈ X.unmarkedPoints) (l : (|(M : ℝ) - m| + 1) * #X.pts ≤ ε * M) {a} (h : a ∈ Set.Icc (0 : ℝ) #X.pts) : val X m a ≤ val X M (a + ε) := by
  have f := Nat.floor_le (mul_nonneg h.1 m.cast_nonneg)
  obtain e | e := le_total m M <;> obtain ⟨k, rfl⟩ := exists_add_of_le e <;> simp at l
  · exact (step_le_thick r m k _).trans (le_val (by push_cast; nlinarith [mul_nonneg h.1 k.cast_nonneg]))
  · exact (step_anti e ..).trans (le_val (f.trans (by push_cast; nlinarith [mul_le_mul_of_nonneg_right h.2 k.cast_nonneg, h.1, h.2])))

theorem exists_isRadius (S : Finset K) : ∃ ρ r, 0 < r ∧ Ideles.IsRadius S ρ r := by
  obtain ⟨d, d0, i⟩ := exists_integral_multiples ℤ ℚ (image₂ (fun a b => (a - b)⁻¹) S S)
  refine ⟨.mk0 d (by simpa), ((eventually_gt_atTop 0).and (S.eventually_all.2 fun a m => S.eventually_all.2 fun b k => ?_)).exists⟩
  filter_upwards [eventually_all.2 fun w : NumberField.InfinitePlace K => (Real.tendsto_exp_atTop.atTop_div_const two_pos).eventually_ge_atTop (w (d / (a - b)))]
  exact fun r h _ => ⟨by simpa [div_eq_mul_inv] using i _ (mem_image₂_of_mem m k), h⟩

variable [Reductions L]

def valueStack (X : Line 𝓜) (q w : ℕ) : L.Sub Unit := stack q fun i => X.value (q * w) 0 (i * w)

theorem dist_valueStack_ge (w0 : 0 < w) : 𝔼 j ∈ range (q * w), dist (X.value (q * w) 0 j) (X'.value (q * w) 0 j) - 2 / q ≤ dist (valueStack X q w) (valueStack X' q w) := by
  rw [← dist_red_zero, valueStack, valueStack, dist_red_stack, sub_le_comm]; simp only [dist_red_zero]
  exact (abs_le.1 (abs_coarse (value_mono X ..) (value_mono X' ..) w0 q)).2

theorem dist_reduction_valueStack_le {U : L.Div} (r : 0 ∈ X.unmarkedPoints) (r' : 0 ∈ X'.unmarkedPoints) (card : #X'.pts = #X.pts) (mean : meanMark X' = meanMark X)
    (q0 : 0 < q) (w0 : 0 < w) (w1 : 0 < w')
    (H : ∀ a ∈ Set.Icc (0 : ℝ) #X.pts, exc (red U (val X (q * w) a)) (red U (val X' (q * w') (a + ε))) ≤ ε) :
    dist (red U (valueStack X q w)) (red U (valueStack X' q w')) ≤ 4 * ε + 6 / q := by
  have e : 0 ≤ ε := (exc_nonneg ..).trans (H 0 (by simp))
  have n : (1 : ℝ) ≤ #X.pts := mod_cast card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have step i (l : i ∈ range q) : exc (red U (X.value (q * w) 0 (i * w))) (red U (X'.value (q * w') 0 (i * w'))) ≤
      ε + exc (X'.value (q * w') 0 ((i + ⌈ε * q⌉₊) * w')) (X'.value (q * w') 0 (i * w')) := by
    refine (excess_triangle₄ ..).trans (add_le_add (le_trans (excess_mono₃ ((red U).mono (le_val (le_of_eq (by push_cast; field))))
      ((red U).mono (Lines.step_mono _ _ _ (Nat.floor_le_of_le ?_)))) (H (i / q * #X.pts) ⟨by positivity, ?_⟩)) ((red U).excess_spec_le ..))
    · rw [card]; push_cast; grw [← Nat.le_ceil]; field_simp; nlinarith [mul_nonneg q.cast_nonneg e]
    · grw [(mem_range.1 l).le, div_self_le_one, one_mul]
  have := expect_le_expect step
  rw [expect_add_distrib, expect_const (by simpa using q0.ne'), expect_eq_sum_div_card _ fun i => exc (X'.value ..) _, card_range] at this
  grw [sum_exc_le_of_le_shift (Y := fun i => X'.value (q * w') 0 (i * w')) (c := ⌈ε * q⌉₊) (fun _ _ _ => value_mono _ _ _ (by gcongr)) fun _ _ => le_rfl,
    Nat.ceil_lt_add_one (by positivity), add_div, mul_div_cancel_right₀ _ (by positivity)] at this
  rw [valueStack, valueStack, dist_red_stack]; simp only [dist_eq_two_mul_excess, (red U).rk_eq, expect_sub_distrib, expect_add_distrib, ← mul_expect]
  linear_combination 2 * this + (abs_le.1 (abs_rk_value r q0 w0)).2 + (abs_le.1 (abs_rk_value r' q0 w1)).1 + mean

theorem dist_valueStack_le (r : 0 ∈ X.unmarkedPoints) (q0 : 0 < q) (w0 : 0 < w) (w1 : 0 < w') :
    dist (valueStack X q w) (valueStack X q w') ≤ 4 * #X.pts * |1 - (w / w' : ℝ)| + (4 * #X.pts + 6) / q := by
  rw [← dist_red_zero]
  refine (dist_reduction_valueStack_le (ε := (|1 - (w / w' : ℝ)| + 1 / q) * #X.pts) r r rfl rfl q0 w0 w1 fun a h =>
    (excess_eq_zero₂.2 ((red 0).mono (val_le_val r ?_ h))).trans_le (by positivity)).trans_eq (by ring)
  rw [mul_right_comm, add_mul _ (1 / _), Nat.cast_mul, Nat.cast_mul, show (q * w' - q * w : ℝ) = (1 - w / w') * (q * w') by field]
  gcongr (?_ + ?_) * _ <;> simp [q0.ne', Nat.succ_le_iff, w1]

theorem exists_bdl_dist_pile_le_ht_le (r : 0 ∈ X.unmarkedPoints) : ∃ C C' : ℝ, ∀ q > 0, ∀ w > 0, ∃ Y, Bdl Y ∧ dist Y (valueStack X q w) ≤ C / q ∧ ht Y ≤ C' * (q * w) := by
  obtain ⟨C, B⟩ := exists_bubbles 𝓜
  obtain ⟨ρ, s, s0, radius⟩ := exists_isRadius X.pts
  have n := card_pos.2 ⟨0, X.unmarkedPoints_subset r⟩
  have C1 := B.one_le
  refine ⟨2 * C + 1, 2 * (C * s * #X.pts), fun q q0 w w0 => ?_⟩
  obtain ⟨Y, b, d, low⟩ := B.exists_low X (q * w) radius s0.le
  replace d := (div_le_one (by positivity)).2 (d 0 r)
  replace low := (div_le_one (by positivity)).2 ((single_le_sum (fun a _ => sum_nonneg fun i _ => ht_nonneg (b a i)) r).trans low)
  rw [Jet.sum_blocks, sum_comm, sum_div] at d low
  obtain ⟨k, -, l⟩ := exists_le_of_sum_le ⟨⟨0, w0⟩, mem_univ _⟩ (g := fun _ => (2 / w : ℝ))
    (sum_add_distrib.trans_le ((add_le_add d low).trans_eq (by simp; field)))
  have l₁ := le_of_add_le_of_nonneg_left l (div_nonneg (sum_nonneg fun _ _ => ht_nonneg (b ..)) (by positivity))
  have l₂ := le_of_add_le_of_nonneg_right l (by positivity)
  rw [div_le_iff₀ (by positivity)] at l₁ l₂
  refine ⟨stack q fun i => Y 0 (i * w + k), isBundle_stack fun _ => b .., ?_, ?_⟩
  · rw [valueStack, dist_stack]; gcongr
    grw [sum_le_sum fun i _ => dist_triangle _ (X.value (q * w) 0 (i * w + k)) _, sum_add_distrib, l₁, sum_dist_offset (value_mono X ..),
      div_le_self zero_le_two (Nat.one_le_cast.2 w0)]
  · grw [ht_stack fun _ => b .., l₂]; apply le_of_eq; push_cast; field

end GaussianFoundations.Motives.Fields
