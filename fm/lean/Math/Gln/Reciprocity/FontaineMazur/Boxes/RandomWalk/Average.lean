import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.FirstVariation
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Real MeasureTheory Filter Topology FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes

variable {p : ℕ} {a n c M X ε w : ℝ}

theorem mem_window_exp {y : ℝ} : p ∈ window w (exp y) ↔ p.Prime ∧ y ≤ log p ∧ log p < y + w := by
  rw [mem_window]
  refine and_congr_right fun hp => ?_
  have : (0 : ℝ) < p := mod_cast hp.pos
  rw [le_log_iff_exp_le this, log_lt_iff_lt_exp this, exp_add, mul_comm]

theorem tendsto_weight_window_exp (hw : 0 ≤ w) : Tendsto (fun y => weight (window w (exp y))) atTop (𝓝 w) := by
  obtain ⟨C, h⟩ := Window.abs_weight_sub_le
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨Λ, two, small⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (tendsto_inv_atTop_zero.eventually (gt_mem_nhds pos))).exists
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (Λ ^ C)] with y hy using (h two hy hw).trans_lt small

theorem weight_window_exp_le (hw : 0 ≤ w) (y : ℝ) : weight (window w (exp y)) ≤ 4 * (w + 1) :=
  Primes.sum_weight_le (u := y) hw fun _ hp => by
    obtain ⟨h, h₁, h₂⟩ := mem_window_exp.1 hp
    exact ⟨h, h₁, h₂.le⟩

theorem sum_integral_le {g : ℕ → ℝ → ℝ} (hg : ∀ p, IntegrableOn (g p) (Set.Ico 0 1)) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (all : ∀ y ∈ Set.Icc (a - 1) (a + n),
      ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * g p (log p - y) ≤ c + M)
    (inner : ∀ y ∈ Set.Icc a (a + n - 1),
      ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * g p (log p - y) ≤ c) :
    ∑ p ∈ window n (exp a), log p / p * ∫ u in Set.Ico 0 1, g p u ≤ (n + 1) * c + 2 * M := by
  have int (p : ℕ) : Integrable fun y => log p / p * (Set.Ico 0 1).indicator (g p) (log p - y) :=
    (((hg p).integrable_indicator measurableSet_Ico).comp_sub_left _).const_mul _
  have block (u v k : ℝ) : Integrable ((Set.Icc u v).indicator fun _ => k) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have key := integral_mono (integrable_finset_sum (window n (exp a)) fun p _ => int p)
    ((block (a - 1) (a + n) c).add ((block (a - 1) a M).add (block (a + n - 1) (a + n) M))) fun y => by
      have eq : ∑ p ∈ window n (exp a), log p / p * (Set.Ico 0 1).indicator (g p) (log p - y) =
          ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * g p (log p - y) := by
        rw [← sum_ite_mem]
        refine sum_congr rfl fun p hp => ?_
        simp [Set.indicator_apply, mem_window_exp, (mem_window.1 hp).1, sub_lt_iff_lt_add']
      have out (h : y ∉ Set.Icc (a - 1) (a + n)) :
          ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * g p (log p - y) = 0 :=
        sum_eq_zero fun p hp => (h (by simp only [mem_inter, mem_window_exp] at hp; constructor <;> linarith)).elim
      have h₁ := all y
      have h₂ := inner y
      dsimp only [Pi.add_apply]
      rw [eq]
      generalize ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * g p (log p - y) = F at *
      simp only [Set.indicator_apply, Set.mem_Icc] at *
      clear all inner int block eq
      grind
  rw [integral_finset_sum _ fun p _ => int p, integral_add' (block ..) ((block ..).add (block ..)),
    integral_add' (block ..) (block ..)] at key
  simp only [integral_const_mul, integral_sub_left_eq_self, integral_indicator measurableSet_Ico,
    integral_indicator_const _ measurableSet_Icc] at key
  rw [volume_real_Icc_of_le (by linarith), volume_real_Icc_of_le (by linarith),
    volume_real_Icc_of_le (by linarith)] at key
  exact key.trans_eq (by simp only [smul_eq_mul]; ring)

theorem HasMeanGain.le {f : ℕ → ℝ → ℝ} {G : ℝ} (h : HasMeanGain f X ε G) (bound : ∀ p y, |f p y| ≤ M)
    (far : ∀ᶠ y in atTop, c ≤ ∑ p ∈ window 1 (exp y), log p / p * f p y) : c - ε ≤ G := by
  obtain ⟨g, int, eq, near⟩ := h
  have hM := (abs_nonneg _).trans (bound 0 0)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (far.and (tendsto_exp_atTop.eventually_ge_atTop X))
  have part {y} (hy : y₀ ≤ y) {s} (hs : s ⊆ window 1 (exp y)) :
      ∑ p ∈ s, log p / p * -g p (log p - y) ≤ ε - ∑ p ∈ s, log p / p * f p y := by
    rw [le_sub_iff_add_le, ← sum_add_distrib]
    refine le_trans (sum_le_sum fun p _ => ?_) ((sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
      mul_nonneg (Primes.weight_nonneg p) (abs_nonneg _)).trans (near y (hy₀ y hy).2))
    rw [← mul_add, neg_add_eq_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (Primes.weight_nonneg p)
  have key {n : ℝ} (hn : 0 ≤ n) : n * -G ≤ (n + 1) * (ε - c) + 2 * (|c| + 4 * M) := by
    refine le_of_tendsto ((tendsto_weight_window_exp hn).mul_const _) ?_
    filter_upwards [eventually_ge_atTop (y₀ + 1)] with a ha
    refine le_trans (by simp [integral_neg, eq, weight, sum_mul]) (sum_integral_le (a := a)
      (g := fun p u => -g p u) (fun p => (int p).neg) hn (by positivity) (fun y hy => ?_) fun y hy => ?_)
    · refine (part (by linarith [hy.1]) inter_subset_right).trans ?_
      have h₁ : weight (window n (exp a) ∩ window 1 (exp y)) * -M ≤
          ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * f p y := by
        rw [weight, sum_mul]
        exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (abs_le.1 (bound p y)).1 (Primes.weight_nonneg p)
      have h₂ := (Window.weight_mono (inter_subset_right (s₁ := window n (exp a)))).trans
        (Window.weight_le_four le_rfl (exp_pos y))
      nlinarith [le_abs_self c]
    · rw [inter_eq_right.2 fun p hp => by
        rw [mem_window_exp] at hp ⊢
        exact ⟨hp.1, by linarith [hy.1], by linarith [hy.2]⟩]
      have le : y₀ ≤ y := by linarith [hy.1]
      linarith [part le subset_rfl, (hy₀ y le).1]
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_nat_gt ((ε - c + 2 * (|c| + 4 * M)) / (c - ε - G))
  rw [div_lt_iff₀ (sub_pos.2 lt)] at hn
  linarith [key n.cast_nonneg]

theorem sum_meanGain_le {I E : Type*} [Fintype I] {f : I → E → ℕ → ℝ → ℝ} {G : I → E → ℝ}
    (h : ∀ i e, HasMeanGain (f i e) X ε (G i e)) {net : Finset E} {ξ : ℕ → I → E} (mem : ∀ p i, ξ p i ∈ net)
    (hn : 0 ≤ n) (far : X ≤ exp (a - 1)) (le : ∀ y ∈ Set.Icc (a - 1) (a + n),
      ∑ p ∈ window n (exp a) ∩ window 1 (exp y), log p / p * ∑ i, f i (ξ p i) p y ≤ c) :
    ∑ p ∈ window n (exp a), log p / p * ∑ i, G i (ξ p i) ≤ (n + 1) * (c + Fintype.card I * (#net * ε)) := by
  choose g int eq near using h
  have key (y) (hy : y ∈ Set.Icc (a - 1) (a + n)) : ∑ p ∈ window n (exp a) ∩ window 1 (exp y),
      log p / p * ∑ i, g i (ξ p i) p (log p - y) ≤ c + Fintype.card I * (#net * ε) := by
    have error : ∑ p ∈ window n (exp a) ∩ window 1 (exp y),
        log p / p * ∑ i, ∑ e ∈ net, |f i e p y - g i e p (log p - y)| ≤ Fintype.card I * (#net * ε) := by
      refine (sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ =>
        mul_nonneg (Primes.weight_nonneg p) (by positivity)).trans ?_
      simp only [mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun i _ => sum_comm.trans_le (sum_le_sum fun e _ =>
        near i e y (far.trans (exp_le_exp.2 hy.1)))).trans (by simp)
    refine le_trans ?_ (add_le_add (le y hy) error)
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Primes.weight_nonneg p)
    have := single_le_sum (f := fun e => |f i e p y - g i e p (log p - y)|) (fun _ _ => abs_nonneg _) (mem p i)
    linarith [(abs_le.1 this).1]
  have := sum_integral_le (a := a) (g := fun p u => ∑ i, g i (ξ p i) p u)
    (fun p => integrable_finset_sum _ fun i _ => int i _ p) hn le_rfl
    (fun y hy => (key y hy).trans (add_zero _).ge) fun y hy => key y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [mul_zero, add_zero] at this
  refine le_trans (sum_le_sum fun p _ => ?_) this
  simp only [integral_finset_sum _ fun i _ => int i (ξ p i) p, eq, le_rfl]

theorem HasMeanGain.of_near {f g : ℕ → ℝ → ℝ} {G ε' : ℝ} (int : ∀ p, IntegrableOn (g p) (Set.Ico 0 1))
    (near : ∀ y, X ≤ exp y → ∑ p ∈ window 1 (exp y), log p / p * |f p y - g p (log p - y)| ≤ ε)
    (mean : ∀ y, X ≤ exp y → ∑ p ∈ window 1 (exp y), log p / p * |(∫ u in Set.Ico 0 1, g p u) - G| ≤ ε') :
    HasMeanGain f X (ε + ε') G := by
  have const (k : ℝ) : IntegrableOn (fun _ => k) (Set.Ico (0 : ℝ) 1) := integrableOn_const (by simp)
  refine ⟨fun p u => g p u - ((∫ u in Set.Ico 0 1, g p u) - G), fun p => (int p).sub (const _),
    fun p => by rw [integral_sub (int p) (const _)]; simp, fun y hy => ?_⟩
  refine le_trans ?_ (add_le_add (near y hy) (mean y hy))
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Primes.weight_nonneg p)
  rw [← sub_add]
  exact abs_add_le ..

theorem HasMeanGain.mono {f : ℕ → ℝ → ℝ} {G X' ε' : ℝ} (h : HasMeanGain f X ε G) (hX : X ≤ X') (hε : ε ≤ ε') :
    HasMeanGain f X' ε' G :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun y hy => (h.2.2 y (hX.trans hy)).trans hε⟩

end FontaineMazurTheory.Boxes
