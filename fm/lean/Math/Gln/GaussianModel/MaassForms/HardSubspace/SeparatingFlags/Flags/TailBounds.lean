import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.Exchanges

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations Lin.Sub Scales Function MeasureTheory Set
variable {L : Lin} [Ranked L] {ι P : Type} [Finite ι] [Nonempty ι] [Finite P] {a w l U : ℝ} {μ : Measure ℝ}

def beyond (μ : Measure ℝ) (a : ℝ) : ℝ := μ.real {x | a < |x|}

theorem beyond_nonneg (μ a) : 0 ≤ beyond μ a := measureReal_nonneg

theorem measurable_beyond (a : ℝ) : MeasurableSet {x : ℝ | a < |x|} := measurableSet_lt measurable_const (by fun_prop)

theorem mul_beyond (μ a) (w : ℝ) : w * beyond μ a = ∫ x, {x | a < |x|}.indicator (fun _ => w) x ∂μ := by
  rw [integral_indicator_const _ (measurable_beyond a), mul_comm]; rfl

theorem fourth_le [IsProbabilityMeasure μ] (p : 0 < U) (h : ∀ a > 0, beyond μ a ≤ (U / a) ^ 2 * beyond μ (a / 6)) (i : Integrable (· ^ 4) μ) :
    ∫ x, x ^ 4 ∂μ ≤ 3 * (6 * U) ^ 4 := by
  have six a (q : 0 < a) : beyond μ a ≤ (6 * U / a) ^ 6 := by
    grw [h a q, h _ (by positivity), h _ (by positivity), beyond, measureReal_le_one]; exact le_of_eq (by field_simp)
  have u : Integrable ((Ioc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) := continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  have v := (integrableOn_Ioi_rpow_of_lt (a := -3 / 2) (by norm_num) one_pos).integrable_indicator measurableSet_Ioi
  rw [← div_le_iff₀ (by positivity), ← integral_div, (i.div_const _).integral_eq_integral_meas_lt (.of_forall fun _ => by positivity),
    ← integral_indicator measurableSet_Ioi]
  refine (integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => measureReal_nonneg)) (u.fun_add v) (.of_forall fun t => ?_)).trans_eq ?_
  · obtain k | k := le_or_gt t 0
    · simp [k.not_gt, (k.trans zero_le_one).not_gt]
    obtain j | j := le_or_gt t 1
    · simp [k, j, j.not_gt]
    simp only [mem_Ioi, k, j, indicator_of_mem, mem_Ioc, j.not_ge, and_false, not_false_eq_true, indicator_of_notMem, zero_add]
    obtain ⟨s, q, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 4 = t := ⟨_, Real.rpow_pos_of_pos k _, Real.rpow_inv_natCast_pow k.le four_ne_zero⟩
    refine (measureReal_mono fun x m => ?_).trans ((six (s * (6 * U)) (by positivity)).trans_eq ?_)
    · rw [mem_ofPred_eq, lt_div_iff₀ (by positivity), ← mul_pow, ← Even.pow_abs (by decide) x] at m; exact lt_of_pow_lt_pow_left₀ 4 (abs_nonneg x) m
    · rw [← Real.rpow_natCast s, ← Real.rpow_mul q.le]; norm_num; field_simp
  · rw [integral_add u v, integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) one_pos]; norm_num

variable {y z : SubspaceFlag₂ L ι}

theorem tail_gap_clip_le_beyond (h : Close z y w) (x : SubspaceFlag₂ L ι) (q : 0 ≤ w) (o : w ≤ a / 2) : tail (gap (clip x z a) (clip x y a)) 0 ≤ w * beyond (gap y x) (a / 2) := by
  trans tail (gap y x) (a - w) - tail (gap y x) a + (tail (gap x y) a - tail (gap x y) (a + w))
  · refine le_of_mul_le_mul_left ?_ (card_pos ι)
    rw [mul_add, mul_sub, mul_sub]
    refine (integrates_tail ..).le (((integrates_tail ..).sub (integrates_tail ..)).add ((integrates_tail' ..).sub (integrates_tail' ..))) fun t => ?_
    rw [add_zero, clip_apply, clip_apply]
    grw [(h (t + a)).1, (h (t - a)).1]
    rw [excess_of_ge₂ (by gcongr (_ ⊔ y ?_) ⊓ y ?_ <;> linarith), rk_sup_inf_eq_add_excess_sub _ (y.antitone (by linarith)), rk_sup_inf_eq_add_excess_sub _ (y.antitone (by linarith)), add_sub_assoc t, sub_sub t]
    linarith
  have i := integrable_tail y x
  have j (b : ℝ) : Integrable (fun u => max (-u - b) 0) (gap y x) := (((memLp_gap y x).integrable one_le_two).neg.sub (integrable_const b)).pos_part
  simp only [tail]
  rw [← integral_gap_swap y x (fun u => max (u - a) 0), ← integral_gap_swap y x fun u => max (u - (a + w)) 0, ← integral_sub (i _) (i _), ← integral_sub (j _) (j _),
    ← integral_add ((i _).sub' (i _)) ((j _).sub' (j _)), mul_beyond]
  refine integral_mono (((i _).sub' (i _)).fun_add ((j _).sub' (j _))) ((integrable_const w).indicator (measurable_beyond _)) fun u => ?_
  clear i j h; simp only [indicator_apply, mem_ofPred_eq]; grind

variable {y z : SubspaceFlag₂ L (P → Bool)} {S : ℕ → Set P} {h : ℕ → P ↪ P} {N : ℕ}

theorem beyond_le (c : Close y z a) (p : 0 ≤ a) (S) : a ^ 2 * beyond (ex y S) (3 * a) ≤ exchangeDisplacement z S ^ 2 := by
  have m (y : SubspaceFlag₂ L (P → Bool)) (b : ℝ) : MemLp (fun x => |x| - b) 2 (ex y S) := (memLp_gap ..).abs.sub (memLp_const b)
  have e (y : SubspaceFlag₂ L (P → Bool)) b (q : 0 ≤ b) : ∫ x, max (|x| - b) 0 ∂ex y S = 2 * tail (ex y S) b := by
    simpa only [(apart_base S).gap_eq, (apart_base S).symm.gap_eq, two_mul] using integral_abs_gap (y.map (push (side ∅))) (y.map (push (side S))) q
  obtain ⟨i, u⟩ := GaussianFoundations.Flag.integral_posPart_sq (by fun_prop) (m y (2 * a))
  obtain ⟨j, v⟩ := GaussianFoundations.Flag.integral_posPart_sq (by fun_prop) (m z 0)
  have := setIntegral_mono_on i j measurableSet_Ioi fun b (q : 0 < b) => by
    simp only [sub_sub]; rw [e y _ (by positivity), e z _ (by positivity)]; gcongr 2 * ?_; exact c.tail_ex_le S (by linarith)
  rw [u, v, div_le_div_iff_of_pos_right two_pos] at this
  refine le_trans ?_ (this.trans_eq (by simp [measureRootMeanSquare_sq]))
  rw [mul_beyond]
  refine integral_mono ((integrable_const _).indicator (measurable_beyond _)) (m y _).pos_part.integrable_sq fun x => ?_
  simp only [indicator_apply, mem_ofPred_eq]; split_ifs
  exacts [pow_le_pow_left₀ p (le_max_of_le_left (by linarith)) _, by positivity]

theorem beyond_step (T : IsDoublingTower y S h N l) (o : (N + 1) * l ≤ a / 2) :
    a ^ 2 * beyond (ex y (S N)) (3 * a) ≤ 2 * (31 * l * √2 ^ N) ^ 2 * beyond (ex y (S N)) (a / 2) := by
  have q := T.pos
  have p : 0 < a := by nlinarith [N.cast_nonneg (α := ℝ)]
  have z := beyond_nonneg (ex y (S N)) (a / 2)
  have A := apart_base (S N)
  let Y := clip (y.map (push (side (S N)))) (y.map (push (side ∅))) a
  have key {Q : Type} [Finite Q] {e f : P ↪ Q} {m} (c : Close (y.map (push e)) (y.map (push f)) m) (k : ∀ p ∉ S N, e p = f p) (m0 : 0 ≤ m) (mb : m ≤ a / 2) :
      measureRootMeanSquare (gap (Y.map (push (.sumMap (.refl P) e))) (Y.map (push (.sumMap (.refl P) f)))) ≤ m * √(2 * beyond (ex y (S N)) (a / 2)) := by
    have b (e : P ↪ Q) : (y.map (push (side ∅))).map (push (.sumMap (.refl P) e)) = (y.map (push e)).map (push .inr) := by
      simp only [map_push]; congr 2; ext; simp [side_apply]
    have x : (y.map (push (side (S N)))).map (push (.sumMap (.refl P) e)) = (y.map (push (side (S N)))).map (push (.sumMap (.refl P) f)) := by
      simp only [map_push]; congr 2; ext p; by_cases n : p ∈ S N <;> simp [side_apply, n, k]
    have c := c.map (push (.inr : Q ↪ P ⊕ Q)); rw [← b, ← b] at c
    have d (e : P ⊕ P ↪ P ⊕ Q) : Y.map (push e) = clip (.map _ (push e)) (.map _ (push e)) _ := map_clip _
    rw [d, d, x]; refine le_of_sq_le_sq ?_ (by positivity)
    grw [(c.clip m0 _ _).rootMeanSquare_sq_le, tail_gap_clip_le_beyond c _ m0 mb, tail_gap_clip_le_beyond c.symm _ m0 mb]
    rw [gap_push, ← x, gap_push, A.gap_eq, mul_pow, Real.sq_sqrt (by positivity)]; exact le_of_eq (by ring)
  have U : Tower Y (fun i => Sum.inr '' S i) (fun i => .sumMap (.refl P) (h i)) N (l * √(2 * beyond (ex y (S N)) (a / 2))) := by
    refine ⟨fun i k => ?_, ?_, fun i k => ?_⟩
    · ext (p | p) <;> simp [T.succ i k, mem_symmDiff]
    · refine le_trans ?_ (key T.zero (fun p n => by simp [side_apply, mt (@T.sub p) n]) q.le (by nlinarith [N.cast_nonneg (α := ℝ)]))
      rw [Apart.gap_eq]; rintro (p | p) (q | q) <;> simp [apart_base (S 0) _ _]
    · have := key (f := .refl P) (m := (i + 1) * l) (by simpa using T.half i k) (T.fix i k) (by positivity) (by grw [← o, k])
      rwa [show Embedding.sumMap (.refl P) (.refl P) = .refl _ by ext (p | p) <;> rfl, map_push_refl, mul_assoc] at this
  have t := beyond_le (z := Y) (close_clip_of_nonneg p.le) p.le (Sum.inr '' S N)
  rw [ex_push, show side ∅ ⁻¹' (Sum.inr '' S N) = S N by ext; simp [side_apply]] at t
  refine t.trans ((pow_le_pow_left₀ (measureRootMeanSquare_nonneg _) U.upper 2).trans_eq ?_)
  simp only [mul_pow]; rw [Real.sq_sqrt (by positivity)]; ring

omit [Nonempty ι] in
theorem integrable_fourth {y z : SubspaceFlag₂ L ι} (b : Scales.Bounded y) (c : Scales.Bounded z) : Integrable (· ^ 4) (gap y z) :=
  let ⟨l, c⟩ := b.close c
  .of_bound (by fun_prop) (l ^ 4) (c.ae.mono fun x h => by rw [norm_pow]; gcongr; exact h)

theorem Regular.fourth {M} [NeZero M] {y : SubspaceFlag₂ L (Bits M)} (r : Regular y l) (b : Scales.Bounded y) (o : 2 ^ N ≤ M) :
    ∫ x, x ^ 4 ∂ex y (block 0 (2 ^ N)) ≤ (1100 * l * √2 ^ N) ^ 4 := by
  have q := r.pos
  have u : 0 < l * √2 ^ N := by positivity
  refine (fourth_le (μ := ex y _) (U := 132 * (l * √2 ^ N)) (by positivity) (fun a p => ?_) (integrable_fourth (b.map _) (b.map _))).trans (by linarith [pow_pos u 4])
  have z := beyond_nonneg (ex y (block 0 (2 ^ N))) (a / 6)
  obtain k | k := le_total a (132 * (l * √2 ^ N))
  · exact (measureReal_mono fun x (m : a < |x|) => show a / 6 < |x| by linarith).trans (le_mul_of_one_le_left z (one_le_pow₀ ((one_le_div p).2 k)))
  have := beyond_step (a := a / 3) (r.doublingTower_block_of_le o) (by grw [succ_le_root]; linarith)
  rw [show 3 * (a / 3) = a by ring, show a / 3 / 2 = a / 6 by ring] at this
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [mul_nonneg (sq_nonneg (l * √2 ^ N)) z]

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
