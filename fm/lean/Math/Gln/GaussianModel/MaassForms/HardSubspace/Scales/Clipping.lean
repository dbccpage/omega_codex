import Gln.GaussianModel.MaassForms.HardSubspace.Scales.FlagDifferenceLaw

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Lin.Sub
variable {L : Lin} [Ranked L] {ι κ ρ : Type} [Finite ι] [Finite κ] [Finite ρ] {a b l u v : ℝ} {x y z y' z' : SubspaceFlag₂ L ι}

def clip (x y : SubspaceFlag₂ L ι) (a : ℝ) : SubspaceFlag₂ L ι := (x ⊔ y.shift (-a)) ⊓ y.shift a

theorem clip_apply (t) : clip x y a t = (x t ⊔ y (t + a)) ⊓ y (t - a) := by simp [clip]

theorem clip_le (t) : clip x y a t ≤ y (t - a) := (clip_apply t).trans_le inf_le_right

theorem apply_add_le_clip (h : 0 ≤ a) (t) : y (t + a) ≤ clip x y a t := (le_inf le_sup_right (y.antitone (by linarith))).trans_eq (clip_apply t).symm

theorem close_clip_of_nonneg (h : 0 ≤ a) : Close y (clip x y a) a := fun t => ⟨by simpa using apply_add_le_clip h (t - a), clip_le t⟩

theorem map_clip [Nonempty ρ] (e : ι × ρ ≃ κ) : (clip x y a).map (spread e) = clip (x.map (spread e)) (y.map (spread e)) a :=
  GaussianFoundations.Flag.ext fun t => by simp only [GaussianFoundations.Flag.map_apply, clip_apply, spread_inf, spread_sup]

theorem Close.clip (h : Close y z l) (q : 0 ≤ l) (x : SubspaceFlag₂ L ι) (a) : Close (clip x y a) (clip x z a) l := by
  have {y z : SubspaceFlag₂ L ι} (h : Close y z l) t : Scales.clip x y a t ≤ Scales.clip x z a (t - l) := by
    rw [clip_apply, clip_apply, sub_right_comm, sub_add_eq_add_sub]; exact inf_le_inf (sup_le_sup (x.antitone (by linarith)) (h _).1) (h _).1
  exact fun t => ⟨this h t, this h.symm t⟩

theorem rk_sup_inf_eq_add_excess_sub (X : L.Sub ι) {A B : L.Sub ι} (h : A ≤ B) : rk ((X ⊔ A) ⊓ B) = rk X + exc A X - exc X B := by
  have := rk_sup_add_inf (X ⊔ A) B
  rw [sup_assoc, sup_eq_right.2 h] at this; rw [exc, exc, sup_comm A]; linarith

theorem dist_clip_le (h : 0 ≤ a) (t) : dist (clip x y a t) (x t) ≤ exc (y (t + a)) (x t) + exc (x t) (y (t - a)) := by
  have : exc (clip x y a t) (x t) ≤ exc (y (t + a)) (x t) := by grw [clip_apply, inf_le_left, excess_sup_le₂, excess_self₃, zero_add]
  have e := rk_sup_inf_eq_add_excess_sub (x t) (y.antitone (by linarith : t - a ≤ t + a))
  rw [← clip_apply] at e; rw [dist_eq_two_mul_excess]; linarith

theorem tail_sub_le (y z : SubspaceFlag₂ L ι) (p : 0 < b) (q : 0 ≤ l) (h : 2 * b ≤ a) : tail (gap y z) a - tail (gap y z) (a + l) ≤ l * tail (gap y z) b / b := by
  rw [le_div_iff₀' p, tail, tail, tail, ← integral_sub (integrable_tail ..) (integrable_tail ..), ← integral_const_mul, ← integral_const_mul]
  refine integral_mono (((integrable_tail ..).sub (integrable_tail ..)).const_mul _) ((integrable_tail ..).const_mul _) fun x => ?_
  simp only [max_def]; split_ifs <;> nlinarith

variable [Nonempty ι]

theorem Close.tail_gap_clip_le_add (h : Close z y l) (x : SubspaceFlag₂ L ι) (p : 0 < b) (q : 0 ≤ l) (o : l ≤ b) :
    tail (gap (Scales.clip x z (3 * b)) (Scales.clip x y (3 * b))) 0 ≤ l * tail (gap y x) b / b + l * tail (gap x y) b / b := by
  grw [← tail_sub_le (a := 3 * b - l) y x p q (by linarith), ← tail_sub_le (a := 3 * b) x y p q (by linarith), sub_add_cancel]
  refine le_of_mul_le_mul_left ?_ (card_pos ι)
  rw [mul_add, mul_sub, mul_sub]
  refine (integrates_tail ..).le (((integrates_tail ..).sub (integrates_tail ..)).add ((integrates_tail' ..).sub (integrates_tail' ..))) fun t => ?_
  rw [add_zero, clip_apply, clip_apply]
  grw [(h (t + 3 * b)).1, (h (t - 3 * b)).1]
  rw [excess_of_ge₂ (by gcongr (_ ⊔ y ?_) ⊓ y ?_ <;> linarith), rk_sup_inf_eq_add_excess_sub _ (y.antitone (by linarith)), rk_sup_inf_eq_add_excess_sub _ (y.antitone (by linarith)), add_sub_assoc t, sub_sub t]
  linarith

theorem Close.rms_gap_clip_le_sqrt_tail (h : Close y z l) (x : SubspaceFlag₂ L ι) (p : 0 < b) (q : 0 ≤ l) (o : l ≤ b) {μ} (e : gap y x = μ ∧ gap x y = μ) (f : gap z x = μ ∧ gap x z = μ) :
    measureRootMeanSquare (gap (Scales.clip x y (3 * b)) (Scales.clip x z (3 * b))) ≤ l * √(4 * tail μ b / b) := by
  have := tail_nonneg μ b
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [(h.clip q x _).rootMeanSquare_sq_le, h.tail_gap_clip_le_add x p q o, h.symm.tail_gap_clip_le_add x p q o, e.1, e.2, f.1, f.2, mul_pow, Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

def Thin (μ : Measure ℝ) (u : ℝ) : Prop := ∀ b > 0, b ^ 4 * tail μ b ≤ u ^ 5

omit [Nonempty ι] in
theorem thin_of_ge (r : measureRootMeanSquare (gap y z) ≤ u) (h : ∀ b ≥ u, b ^ 4 * tail (gap y z) b ≤ u ^ 5) : Thin (gap y z) u := fun b p => by
  rcases le_total u b with o | o
  · exact h b o
  have := measureRootMeanSquare_nonneg (gap y z); have := p.le.trans o
  calc _ = b ^ 3 * (b * tail (gap y z) b) := by ring
    _ ≤ u ^ 3 * u ^ 2 := by grw [tail_le_rootMeanSquare y z p.le, r, o]
    _ = _ := by ring

omit [Nonempty ι] in
theorem thin_of_step (p : 0 < u) (r : measureRootMeanSquare (gap y z) ≤ u) (h : ∀ b ≥ u, b ^ 2 * tail (gap y z) (7 * b) ≤ u ^ 2 * tail (gap y z) b) : Thin (gap y z) (49 * u) := by
  refine thin_of_ge (by linarith) fun b o => ?_
  obtain ⟨b, rfl⟩ : ∃ c, b = 7 * (7 * c) := ⟨b / 49, by ring⟩
  have k : tail (gap y z) b ≤ u := le_of_mul_le_mul_left
    (by nlinarith [tail_le_rootMeanSquare (b := b) y z (by linarith), measureRootMeanSquare_nonneg (gap y z), tail_nonneg (gap y z) b]) p
  calc _ = 7 ^ 6 * b ^ 2 * ((7 * b) ^ 2 * tail (gap y z) (7 * (7 * b))) := by ring
    _ ≤ 7 ^ 6 * u ^ 2 * (b ^ 2 * tail (gap y z) (7 * b)) := by grw [h (7 * b) (by linarith)]; exact le_of_eq (by ring)
    _ ≤ _ := by grw [h b (by linarith), k]; linarith [pow_pos p 5]

theorem Thin.close (t : Thin (gap y' z') u) (r : measureRootMeanSquare (gap y' z') ≤ u) (p : 0 < u) (h : Close y y' u) (k : Close z z' u) : Thin (gap y z) (4 * u) := by
  refine thin_of_ge (by linarith [h.measureRootMeanSquare_le_add k]) fun b o => ?_
  grw [h.tail_le k (b := b / 2) (by linarith)]; linarith [t (b / 2) (by linarith), pow_pos p 5]

omit [Nonempty ι] in
theorem Thin.rms_gap_sq_le_tail (t : Thin (gap y z) u) (s : gap z y = gap y z) (p : 0 < a) : measureRootMeanSquare (gap y z) ^ 2 ≤ 4 * (a * tail (gap y z) 0 + u ^ 5 / a ^ 3 / 3) := by
  obtain ⟨i, e⟩ := integral_sq_eq measurable_id' (memLp_gap y z)
  have k b : ∫ x, max (-x - b) 0 ∂gap y z = tail (gap y z) b := by rw [integral_gap_swap y z fun x => max (x - b) 0, s, tail]
  have i : IntegrableOn (tail (gap y z)) (Ioi 0) := (integral_posPart_sq measurable_id' (memLp_gap y z)).1
  simp only [k, ← tail.eq_1, ← two_mul, integral_const_mul] at e
  have A : ∫ b in Ioc 0 a, tail (gap y z) b ≤ a * tail (gap y z) 0 := by
    refine (setIntegral_mono_on (g := fun _ => tail (gap y z) 0) (i.mono_set Ioc_subset_Ioi_self) (by simp) measurableSet_Ioc fun b m => ?_).trans (by simp [p.le])
    exact integral_mono (integrable_tail ..) (integrable_tail ..) fun x => max_le_max (by linarith [m.1]) le_rfl
  have j := i.mono_set (Ioi_subset_Ioi p.le)
  have B : ∫ b in Ioi a, tail (gap y z) b ≤ u ^ 5 / a ^ 3 / 3 := by
    refine (setIntegral_mono_on j ((integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) p).const_mul (u ^ 5)) measurableSet_Ioi fun b m => ?_).trans_eq ?_
    · have q : 0 < b := p.trans m
      rw [Real.rpow_neg q.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]; simpa using t b q
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) p]; norm_num; field_simp
  rw [measureRootMeanSquare_sq, e, ← Ioc_union_Ioi_eq_Ioi p.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (i.mono_set Ioc_subset_Ioi_self) j]; linarith

end Maass.HardSubspace₂.Scales
