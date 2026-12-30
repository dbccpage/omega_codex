import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace HeckeEquidistribution

open Primes

variable {x a L c c' ε R : ℝ} {f g : ℕ → ℝ → ℝ} {b b' : ℕ → ℝ} {w : ℝ → ℝ}

theorem mean_add : primeMean x a L (fun p u => f p u + g p u) = primeMean x a L f + primeMean x a L g := by
  simp only [primeMean, mul_add, Finset.sum_add_distrib, add_div]

theorem mean_mul (c : ℝ) : primeMean x a L (fun p u => c * f p u) = c * primeMean x a L f := by
  simp only [primeMean, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem eventually_mean_le (a : ℝ) (pos : 0 < L) (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ u, f p u ≤ c) (lt : c < c') :
    ∀ᶠ x in atTop, primeMean x a L f ≤ c' := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  have far : Tendsto (fun x => exp (x - (a + L))) atTop atTop := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have lim := ((hasDensity_one.tendsto_sum_exp_mul pos.le).comp far).mul_const c
  filter_upwards [lim.eventually_le_const (show _ < c' * L by nlinarith), far.eventually_ge_atTop N] with x le large
  simp only [Function.comp, ← exp_add, show L + (x - (a + L)) = x - a by ring, mul_one, Finset.sum_mul] at le
  refine (div_le_iff₀ pos).2 (le.trans' (Finset.sum_le_sum fun p mem => ?_))
  obtain ⟨hp, ge, -⟩ := mem_between_exp.1 mem
  exact mul_le_mul_of_nonneg_left (h p (mod_cast large.trans ((le_log_iff_exp_le (mod_cast hp.pos)).1 ge)) hp _) (weight_nonneg p)

def Low (b : ℕ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (a : ℝ) (s : ℝ → ℝ), Continuous s → (∀ u, s u ∈ Icc 0 1) →
  ∀ᶠ x in atTop, primeMean x a L (fun p u => s u * b p) ≤ ε

theorem Low.add (h : Low b) (h' : Low b') : Low fun p => b p + b' p := fun ε pos => by
  filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with L h h' a s hs mem
  filter_upwards [h a s hs mem, h' a s hs mem] with x h h'
  simp only [mul_add, mean_add]; linarith

theorem Low.const_mul (h : Low b) (hc : 0 < c) : Low fun p => c * b p := fun ε pos =>
  (h _ (div_pos pos hc)).mono fun L h a s hs mem => (h a s hs mem).mono fun x h => by
    simpa only [mul_left_comm _ c, mean_mul c] using (le_div_iff₀' hc).1 h

theorem Low.sum {b : ℕ → ℕ → ℝ} (h : ∀ k, Low (b k)) (n : ℕ) : Low fun p => ∑ k ∈ Finset.range n, b k p := by
  induction n with
  | zero => exact fun ε pos => by simp [primeMean, pos.le]
  | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h n)

theorem Low.of_approx (h : ∀ η > (0 : ℝ), ∃ b', Low b' ∧ ∀ p, p.Prime → b p - b' p ≤ η) : Low b := fun ε pos => by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨b', low, le⟩ := h _ e
  filter_upwards [low _ (half_pos pos), eventually_gt_atTop 0] with L low hL a s hs mem
  filter_upwards [low a s hs mem, eventually_mean_le (f := fun p u => s u * (b p - b' p)) (c' := ε / 2) a hL
    (.of_forall fun p hp u => (mul_le_mul_of_nonneg_left (le p hp) (mem u).1).trans (mul_le_of_le_one_left e.le (mem u).2))
    (by linarith)] with x h h'
  simpa only [← mean_add, ← mul_add, add_sub_cancel, add_halves] using add_le_add h h'

theorem Low.signed (h : Low b) (h' : Low (-b)) (hc : 0 < c) (pos : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (a : ℝ) (s : ℝ → ℝ), Continuous s → (∀ u, |s u| ≤ c) →
      ∀ᶠ x in atTop, primeMean x a L (fun p u => s u * b p) ≤ ε := by
  filter_upwards [h.const_mul hc _ (half_pos pos), h'.const_mul hc _ (half_pos pos)] with L h h' a s hs le
  have mem {t : ℝ} (h : |t| ≤ c) : (c + t) / (2 * c) ∈ Icc 0 1 :=
    ⟨div_nonneg (by linarith [neg_abs_le t]) (by positivity), (div_le_one (by positivity)).2 (by linarith [le_abs_self t])⟩
  filter_upwards [h a (fun u => (c + s u) / (2 * c)) (by fun_prop) fun u => mem (le u),
    h' a (fun u => (c + -s u) / (2 * c)) (by fun_prop) fun u => mem ((abs_neg _).trans_le (le u))] with x h h'
  refine le_of_eq_of_le ?_ ((add_le_add h h').trans_eq (add_halves ε))
  rw [← mean_add]; congr; ext p u
  rw [Pi.neg_apply]; field_simp; ring

def mostly : Filter ℝ :=
  comk (fun E => ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ᶠ x in atTop, ∑ i ∈ Finset.range N, E.indicator 1 (x - i) ≤ ε * N)
    (fun ε pos => .of_forall fun N => .of_forall fun x => by simp; positivity)
    (fun _ h _ sub ε pos => (h ε pos).mono fun _ h => h.mono fun x h =>
      h.trans' (Finset.sum_le_sum fun (i : ℕ) _ => indicator_le_indicator_of_subset sub zero_le_one (x - i)))
    fun E h E' h' ε pos => by
      filter_upwards [h _ (half_pos pos), h' _ (half_pos pos)] with N h h'
      filter_upwards [h, h'] with x h h'
      refine le_trans ?_ ((add_le_add h h').trans_eq (by ring))
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases a : x - i ∈ E <;> by_cases b : x - i ∈ E' <;> simp [a, b]

theorem mem_mostly {E : Set ℝ} : E ∈ mostly ↔
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ᶠ x in atTop, ∑ i ∈ Finset.range N, Eᶜ.indicator 1 (x - i) ≤ ε * N := Iff.rfl

instance : mostly.NeBot := ⟨fun bot => by
  obtain ⟨N, h, pos⟩ := ((mem_mostly.1 (empty_mem_iff_bot.2 bot) _ one_half_pos).and (eventually_gt_atTop 0)).exists
  obtain ⟨x, h⟩ := h.exists
  have : (0 : ℝ) < N := mod_cast pos
  simp at h; linarith⟩

theorem mostly_le : mostly ≤ atTop := fun E h => mem_mostly.2 fun ε pos => .of_forall fun N => by
  filter_upwards [(eventually_all_finset (Finset.range N)).2 fun i _ =>
    (tendsto_atTop_add_const_right _ (-i : ℝ) tendsto_id).eventually_mem h] with x h
  exact (Finset.sum_eq_zero fun i hi => indicator_of_notMem (not_not.2 (h i hi)) _).trans_le (by positivity)

theorem tendsto_mostly {f : ℝ → ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ᶠ x in atTop, ∑ i ∈ Finset.range N, |f (x - i)| ≤ ε * N) : Tendsto f mostly (𝓝 0) :=
  Metric.tendsto_nhds.2 fun η hη => mem_mostly.2 fun ε pos => (h _ (mul_pos hη pos)).mono fun N h => h.mono fun x h => by
    refine le_of_mul_le_mul_left (le_trans ?_ (h.trans_eq (mul_assoc ..))) hη
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases far : η ≤ |f (x - i)| <;> simp [indicator, far]

theorem exists_sum_abs_le (hw : Continuous w) (hR : 0 ≤ R) (zero : ∀ v ∉ Icc (-R) R, w v = 0) :
    ∃ c > 0, ∀ (N : ℕ) (u : ℝ), ∑ i ∈ Finset.range N, |w (u - i)| ≤ c := by
  obtain ⟨M, pos, le⟩ := (isCompact_Icc (a := -R) (b := R).image hw).isBounded.exists_pos_norm_le
  refine ⟨M * (2 * R + 1), by positivity, fun N u => ?_⟩
  let clamp (i : ℕ) := max (-R - 1) (min R (u - i))
  have step (i : ℕ) : |w (u - i)| ≤ M * (clamp i - clamp (i + 1)) := by
    simp only [clamp, Nat.cast_succ]
    by_cases mem : u - i ∈ Icc (-R) R
    · exact (le _ (mem_image_of_mem w mem)).trans (le_mul_of_one_le_right pos.le (by obtain ⟨_, _⟩ := mem; grind))
    · rw [zero _ mem, abs_zero]; exact mul_nonneg pos.le (by grind)
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  exact mul_le_mul_of_nonneg_left (by simp only [clamp]; grind) pos.le

theorem Low.tendsto_primeSum (h : Low b) (h' : Low (-b)) (hw : Continuous w) (hR : 0 ≤ R) (zero : ∀ v ∉ Icc (-R) R, w v = 0) :
    Tendsto (fun x => primeSum b fun v => w (x - v)) mostly (𝓝 0) := by
  classical
  obtain ⟨c, hc, bound⟩ := exists_sum_abs_le hw hR zero
  refine tendsto_mostly fun ε pos => ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).eventually (h.signed h' hc (half_pos pos)),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * R)] with N h long
  filter_upwards [(eventually_all_finset (Finset.range N).powerset).2 fun S _ =>
    h (-R) (fun u => ∑ i ∈ Finset.range N, (if i ∈ S then 1 else -1) * w (u - i)) (by fun_prop) fun u =>
      (Finset.abs_sum_le_sum_abs ..).trans ((bound N u).trans' (Finset.sum_le_sum fun i _ => by split_ifs <;> simp))] with x h
  have := (div_le_iff₀ (by linarith)).1 (h _ (Finset.mem_powerset.2
    (Finset.filter_subset (fun i : ℕ => 0 ≤ primeSum b fun v => w (x - i - v)) _)))
  refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have lt : (i : ℝ) < N := mod_cast Finset.mem_range.1 hi
  have sum := primeSum_eq_sum_between b (D := fun u => w (u - i)) (u := -R) (w := -R + 2 * N)
    (fun v out => zero _ fun mem => out ⟨by linarith [mem.1, i.cast_nonneg (α := ℝ)], by linarith [mem.2]⟩) x
  simp only [sub_right_comm x _ (i : ℝ), Finset.mem_filter, hi, true_and] at sum ⊢
  split_ifs with sign
  · rw [abs_of_nonneg sign, sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [abs_of_neg (not_le.1 sign), sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

end HeckeEquidistribution

end FontaineMazurTheory.Monodromy
