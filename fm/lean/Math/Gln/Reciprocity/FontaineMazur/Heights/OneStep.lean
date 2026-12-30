import Gln.Reciprocity.FontaineMazur.Heights.ProfileLevelSets
import Gln.Reciprocity.FontaineMazur.Heights.IncrementLevelSets
import Gln.Reciprocity.FontaineMazur.Heights.ManyDigitsHeight

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

def stepLoss (L : ℕ) (k : ℝ) : ℝ := k ^ 2 * Real.log L + 1 / L

def advance (r : ℝ) (K B : ℕ) (a : ι → ℝ → ℕ) (s : ι × Fin (K + 1) × Fin B) (μ : ℝ) : ℕ :=
  a s.1 μ + rise r s.2 K μ

def backwardStep (r : ℝ) (K B : ℕ) (a : ι → ℝ → ℕ) (s : ι × Fin (K + 1) × Fin B) (μ : ℝ) : ℕ :=
  a s.1 μ - rise r s.2 (a s.1 μ) μ

variable {C r k : ℝ} {K B L N : ℕ} {I : 𝓞 F}

theorem eventually_stepLoss : ∀ᶠ L : ℕ in atTop, ∀ k, k ^ 2 ≤ stepLoss L k ∧ 1 / L ≤ stepLoss L k := by
  filter_upwards [eventually_le_cast (Real.exp 1)] with L big k
  have : 1 ≤ Real.log L := by simpa using Real.log_le_log (Real.exp_pos 1) big
  exact ⟨le_add_of_le_of_nonneg (le_mul_of_one_le_right (sq_nonneg k) this) (by positivity),
    le_add_of_nonneg_left (by positivity)⟩

theorem eventually_floor (hk : k ∈ Set.Ioc 0 1) :
    ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ → 0 < K ∧ K ≤ k * N ∧ (K : ℝ) ≤ N := by
  filter_upwards [eventually_le_cast (1 / k)] with N big K e
  have le : K ≤ k * N := e ▸ Nat.floor_le (mul_nonneg hk.1.le N.cast_nonneg)
  exact ⟨e ▸ Nat.floor_pos.2 ((div_le_iff₀' hk.1).1 big), le, le.trans (mul_le_of_le_one_left N.cast_nonneg hk.2)⟩

theorem eventually_low (hr : 0 < r) : ∀ᶠ L : ℕ in atTop,
    ∀ t : Fin (levels L), Real.exp (-(10 * L : ℕ)) ≤ r * (t + 1) / levels L := by
  filter_upwards [eventually_mul_pow_le_exp (2 / r) 0 (d := 1 / 9) (by norm_num)] with L big t
  rw [pow_zero, mul_one, div_le_iff₀ hr] at big
  refine le_trans ?_ (div_le_div₀ (by positivity) (le_mul_of_one_le_right hr.le (by simp))
    (Nat.cast_pos.2 t.pos) (levels_le L))
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    show ((10 * L : ℕ) : ℝ) = L / (1 / 9) + L by push_cast; ring, Real.exp_add]
  linear_combination Real.exp L * big

protected theorem IsList.advance {a : ι → ℝ → ℕ} {R : ℝ} (h : IsList C L N a) (hr : 0 < r) (top : 2 * r ≤ C)
    (hR : 1 ≤ R) (inv : r⁻¹ ≤ R) (hk : 0 ≤ k) (hK : 0 < K) (le : K ≤ k * N)
    (low : ∀ t : Fin B, Real.exp (-L) ≤ r * (t + 1) / B) : IsList (C + k * R) L N (advance r K B a) := by
  refine ⟨fun s => ?_, fun μ pos => ?_⟩
  · have c := (isCount_rise hr s.2 (measurable_const (a := K))).weaken le (low _) top
    refine ⟨(h.count _).measurable.add c.measurable, fun μ => ?_, fun μ ne => ?_⟩
    · rw [advance, Nat.cast_add]; linear_combination (h.count s.1).le μ + c.le μ + k * N * hR
    · refine Set.Ioc_subset_Ioc_right (le_add_of_nonneg_right (by positivity)) ?_
      exact (not_and_or.1 (mt Nat.add_eq_zero_iff.2 ne)).elim ((h.count _).support μ) (c.support μ)
  have K1 : (1 : ℝ) ≤ K := mod_cast hK
  have : (K + 2) * nullUnit r μ ≤ 12 * (k * N) * (R / 12 * μ) :=
    mul_le_mul (by linarith) ((nullUnit_le_mul hr pos.le).trans (by gcongr)) (nullUnit_nonneg hr μ) (by positivity)
  rw [Fintype.sum_prod_type]
  simp only [advance, Nat.cast_add, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, Nat.cast_mul, Nat.cast_one]
  linear_combination ((K + 1) * B : ℝ) * (h.mean μ pos + (Fintype.card ι : ℝ) * this) +
    (Fintype.card ι : ℝ) * sum_rise_le hr hK B K μ

theorem isList_backwardStep {a : ι → ℝ → ℕ} (h : ∀ i, Count C L N (a i)) (le : ∀ i, ∀ μ > 0, (a i μ : ℝ) ≤ C * N * μ) :
    IsList C L N (backwardStep r K B a) :=
  .of_le (fun s => (h s.1).below ((h _).measurable.sub (measurable_rise (h _).measurable)) fun _ => Nat.sub_le ..)
    fun s μ pos => (Nat.cast_le.2 (Nat.sub_le ..)).trans (le s.1 μ pos)

variable (X)

theorem eventually_profiles (sq : (I : F) ^ 2 = -1) (hC : 1 ≤ C) (hr : r ∈ Set.Icc C⁻¹ (C / 2)) :
    ∃ c ≥ 0, ∀ᶠ L : ℕ in atTop, ∀ k ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ →
    ∃ (n : Fin (K + 1) → ℕ) (z : ℝ), (∀ l, L ^ 2 * N ≤ n l ∧ n l ≤ (10 * L) ^ 2 * N) ∧ (∀ l, n l.rev = n l) ∧
    (∀ l, n l * Real.log 2 ∈ Set.Icc (50 * (L ^ 2 * N * Real.log 2)) (50 * (L ^ 2 * N * Real.log 2) + K)) ∧
    ∑ l, n l * Real.log 2 = (K + 1) * z ∧ ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ), (∀ i, Count C (10 * L) N (a i)) →
    cost (Real.exp ((10 * L : ℕ) / 4) * N)
        (boxPoint X (fun p : ι × Fin (K + 1) => forward r K (Real.exp (-(10 * L : ℕ))) (a p.1) p.2) (n ·.2)) ≤
      (K + 1) * (listExcess X (10 * L) N a + Fintype.card ι * N ^ 2 * (c * stepLoss L k) + ∑ i,
        ((z - deg (a i ·) - K * Real.log 2 / 12) * wt (a i ·) + r * (K * Real.log 2 / 12) * (z - deg (a i ·)))) ∧
    cost (Real.exp ((10 * L : ℕ) / 4) * N)
        (boxPoint X (fun p : ι × Fin (K + 1) => backward r K (a p.1) p.2) (n ·.2)) ≤
      (K + 1) * (listExcess X (10 * L) N a + Fintype.card ι * N ^ 2 * (c * stepLoss L k) + ∑ i,
        ((z - deg (a i ·) + K * Real.log 2 / 12) * wt (a i ·) + r * (K * Real.log 2 / 12) * deg (a i ·))) := by
  obtain ⟨c, step⟩ := cost_penalisedHeight_step_manyDigits X sq hC
  refine ⟨2 * |c| + 1, by positivity, ?_⟩
  filter_upwards [eventually_comp_ten_mul step, eventually_comp_ten_mul (eventually_excess_le X C),
    eventually_le_cast (22 * C), eventually_ge_atTop 10, eventually_stepLoss] with L step lower big ten loss k hk
  filter_upwards [step r hr k ⟨hk.1, hk.2.trans hC⟩, lower, eventually_floor hk] with N step lower floor K e
  have KN : K ≤ L ^ 2 * N := (Nat.cast_le.1 (floor K e).2.2).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have square : (10 * L) ^ 2 * N = 100 * (L ^ 2 * N) := by ring
  have short (l) : side K l ≤ K := (Nat.log_mono_right ((K.choose_le_two_pow l).trans
    (Nat.pow_le_pow_left (by norm_num) K))).trans (Nat.log_pow (by norm_num) K).le
  refine ⟨fun l => (10 * L) ^ 2 * N / 2 + side K l,
    (∑ l : Fin (K + 1), (((10 * L) ^ 2 * N / 2 + side K l : ℕ) : ℝ)) * Real.log 2 / (K + 1),
    fun l => by have := short l; beta_reduce; omega, fun l => by simp [side, Nat.choose_symm l.is_le], fun l => ?_,
    by rw [← sum_mul]; field_simp, fun ι _ a ha => ?_⟩
  · have s0 : (0 : ℝ) ≤ side K l := Nat.cast_nonneg _
    have s1 : (side K l : ℝ) ≤ K := mod_cast short l
    rw [show (10 * L) ^ 2 * N / 2 = 50 * (L ^ 2 * N) by omega]
    push_cast
    constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have h1 : (1 / (10 * L : ℕ) : ℝ) ≤ 1 / L := by gcongr; omega
  have h2 : Real.log (10 * L : ℕ) ≤ 2 * Real.log L := by
    rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]; push_cast; gcongr; exact mod_cast ten
  have h3 : c * (k ^ 2 * Real.log (10 * L : ℕ) + 1 / (10 * L : ℕ)) ≤ |c| * (2 * stepLoss L k) := by
    have : (0 : ℝ) ≤ 1 / L := by positivity
    refine mul_le_mul (le_abs_self c) ?_ (by positivity) (abs_nonneg c)
    rw [stepLoss]; linear_combination k ^ 2 * h2 + h1 + this
  refine (step K e ι a _ ha fun m ge le => lower ι a m
    (fun i => ⟨ha i, fits_of_large hC big (by omega) _ (ha i).isSupportedIn⟩) le).imp (·.trans ?_) (·.trans ?_)
  all_goals
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    linear_combination ((K + 1) * Fintype.card ι * N ^ 2 : ℝ) * (h3 + h1 + (loss k).2)

section Profiles

variable {a : ℝ → ℕ} {lo : ℝ} (hr : 0 < r) (meas : Measurable a)
include hr meas

private theorem forward_eq (l j μ) : (forward r K lo a l j μ : ℝ) =
    if j < a μ then 1 else if lo < μ then gap r μ / (2 * r * K) * (K - (l + (j - a μ)) : ℕ) else 0 := by
  rw [forward_apply hr meas]
  exact ite_congr rfl (fun _ => rfl) fun _ => by congr 3; omega

private theorem forward_small (l j μ) : (forward r K lo a l j μ : ℝ) ≤ 1 := by
  rw [forward_eq hr meas]; split_ifs; exacts [le_rfl, gap_mul_sub_le_one hr, zero_le_one]

private theorem isLevel_forward (p : Fin (K + 1) × Fin B) (low : lo ≤ r * (p.2 + 1) / B) :
    IsLevel B (forward r K lo a p.1) p.2 fun μ => a μ + rise r p K μ := fun j μ => by
  have key := lt_rise_of_le (p := p) (j := j - a μ) (μ := μ) hr le_rfl
  have inside := (isCount_rise hr p (measurable_const (a := K))).eq_zero_below μ
  rw [forward_eq hr meas]
  beta_reduce at inside ⊢
  split_ifs with h1 h2
  · exact ⟨fun _ => by simp, by omega⟩
  · exact ⟨fun h => by linarith [key.1 (by omega)], fun h => le_of_not_ge (mt key.2 (by omega))⟩
  · have := inside (by linarith)
    exact ⟨by omega, fun _ => by rw [mul_zero]; positivity⟩

private theorem backward_eq (l : Fin (K + 1)) (j μ) :
    (backward r K a l j μ : ℝ) = if j < a μ then 1 + tilt r K (a μ) (l + j) μ else 0 :=
  backward_apply hr meas l.is_le j μ

private theorem isLevel_lower (p : Fin (K + 1) × Fin B) :
    IsLevel B (backward r K a p.1.rev) p.2.rev fun μ => a μ - rise r p (a μ) μ := fun j μ => by
  have key := lt_rise (p := p) (j := a μ - 1 - j) (c := a μ) (μ := μ) hr
  rw [backward_eq hr meas]
  beta_reduce
  split_ifs with h1
  · rw [Fin.val_rev, Fin.val_rev, Nat.add_sub_add_right, tilt_rev p.1.is_le h1, Nat.cast_sub p.2.2, Nat.cast_succ]
    rw [and_iff_right (by omega)] at key
    exact ⟨fun h => by linarith [not_le.1 (mt key.2 (by omega))], fun h => by linarith [key.1 (by omega)]⟩
  · exact ⟨by omega, fun _ => by rw [mul_zero]; positivity⟩

private theorem isLevel_upper (p : Fin (K + 1) × Fin B) :
    IsLevel B (backward r K a p.1) (B + p.2) fun μ => rise r p (a μ) μ := fun j μ => by
  rw [backward_eq hr meas, ← not_lt (a := j), lt_rise hr, Nat.cast_add]
  split_ifs with h1
  · rw [and_iff_right h1]; constructor <;> intro h <;> linarith
  · exact ⟨fun h => (h1 h.1).elim, fun _ => by rw [mul_zero]; positivity⟩

end Profiles

theorem listExcess_advance (sq : (I : F) ^ 2 = -1) (hC : 1 ≤ C) (hr : r ∈ Set.Icc C⁻¹ (C / 2)) :
    ∃ c > 0, ∀ᶠ L : ℕ in atTop, ∀ k ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ →
    ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ), IsList C (10 * L) N a →
    listExcess X L N (fun s => trunc L (advance r K (levels L) a s)) ≤
      (K + 1) * levels L * (listExcess X (10 * L) N a + Fintype.card ι * N ^ 2 * (c * stepLoss L k)) := by
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have top : 2 * r ≤ C := by linarith [hr.2]
  obtain ⟨c, hc, step⟩ := eventually_profiles X sq hC hr
  refine ⟨c + r + 3, by positivity, ?_⟩
  filter_upwards [step, eventually_cut X (C := C + 1 * C) (by linarith), eventually_low pos, eventually_stepLoss,
    eventually_le_cast (22 * C), eventually_mul_pow_le_exp (100 * r * Real.log 2) 3 one_pos,
    eventually_gt_atTop 0] with L step cut low loss big many Lpos k hk
  filter_upwards [step k hk, cut, eventually_floor hk, eventually_le_cast (C ^ 2 * L)]
    with N step cut floor large K e ι _ a ha
  obtain ⟨hK, Kk, KN⟩ := floor K e
  obtain ⟨n, z, sizes, -, hn, hz, step⟩ := step K e
  have meas (i) := (ha.count i).measurable
  have h1 := (step ι a ha.count).1
  let e₀ := (Equiv.prodAssoc ι (Fin (K + 1)) (Fin (levels L))).symm
  have h2 := cut _ _ (fun p : ι × Fin (K + 1) => forward r K (Real.exp (-(10 * L : ℕ))) (a p.1) p.2) (n ·.2)
    (halves e₀ e₀) (advance r K (levels L) a) (fun _ => 0) (fun _ => 0)
    (fun p j μ => (forward_small pos (meas _) ..).trans one_le_two)
    (fun p j μ ne => by
      suffices j < a p.1 μ + K ∧ μ ∈ Set.Ioc _ C from ⟨this.1.trans_le (Nat.le_floor (by
        push_cast; linear_combination (ha.count p.1).le μ + KN + (N : ℝ) * hC)), this.2.1, by linarith [this.2.2]⟩
      rw [← NNReal.coe_ne_zero, forward_eq pos (meas _)] at ne
      split_ifs at ne with h1 h2
      · exact ⟨by omega, (ha.count p.1).support μ (by omega)⟩
      · have := Nat.cast_ne_zero.1 (right_ne_zero_of_mul ne)
        exact ⟨by omega, h2, (gap_support pos (left_ne_zero_of_mul (left_ne_zero_of_mul ne))).2.trans top⟩
      · exact (ne rfl).elim)
    (sizes ·.2) (ha.advance pos top hC (inv_le_of_inv_le₀ (by positivity) hr.1) zero_le_one hK (by linarith) low)
    (fun _ => ⟨⟨measurable_const, fun _ => by simp; positivity, by simp⟩, by simpa using fits_zero 0⟩)
    (Sum.forall.2 ⟨fun s => isLevel_forward pos (meas _) s.2 (low _), fun s j μ => ⟨by simp, fun _ =>
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (forward_small pos (meas _) ..)).trans
        (by norm_cast; simp; omega)⟩⟩)
  have h3 := sum_le_sum (s := univ) fun i _ => forward_terms pos hK (levels L) (ha.count i).tame hn hz
    (((ha.count i).deg_le hC big).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have h4 := sum_le_sum (s := univ) fun i _ => ((ha.count i).wt_mem (zero_le_one.trans hC)).2
  have h5 : C ^ 2 ≤ N / L := (le_div_iff₀ (by positivity)).2 large
  have h6 : 100 * r * Real.log 2 * L ^ 2 ≤ levels L / L := by
    rw [le_div_iff₀ (by positivity)]; rw [div_one] at many; linarith [exp_le_levels L]
  have h7 : (K : ℝ) ^ 2 ≤ (k * N) ^ 2 := by gcongr
  have zero : wt (fun _ => 0) = 0 := MeasureTheory.integral_zero ..
  rw [Fintype.sum_prod_type] at h2
  simp only [halves_inl, e₀, Equiv.prodAssoc_symm_apply, Pi.zero_apply, Nat.cast_zero, zero, mul_zero, add_zero,
    advance, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul (Fintype.card ι), Nat.cast_succ K] at h2
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1 h3 h4
  linear_combination (levels L : ℝ) * h1 + h2 + h3 + ((K + 1) * levels L : ℝ) *
    (h4 + (Fintype.card ι : ℝ) * ((N : ℝ) * h5 + r * h7 + (N ^ 2 : ℝ) * (r * (loss k).1 + 3 * (loss k).2))) +
    ((K + 1) * Fintype.card ι * N : ℝ) * (100 * r * Real.log 2 * L ^ 2 * KN + (N : ℝ) * h6)

def netExcess (c : ℝ) (L N : ℕ) (a : ι → ℝ → ℕ) : ℝ := listExcess X L N a - c * N * ∑ i, deg (a i ·)

theorem netExcess_backwardStep (sq : (I : F) ^ 2 = -1) (hC : 1 ≤ C) (hr : r ∈ Set.Icc C⁻¹ (C / 2)) :
    ∃ c > 0, ∀ᶠ L : ℕ in atTop, ∀ k ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ N : ℕ in atTop, ∀ K, K = ⌊k * N⌋₊ →
    ∀ (ι : Type) [Fintype ι] (a : ι → ℝ → ℕ), (∀ i, Count C (10 * L) N (a i)) →
    (∀ i, ∀ μ > 0, (a i μ : ℝ) ≤ C * N * μ) →
    netExcess X (2 * C ^ 3) L N (fun s => trunc L (backwardStep r K (levels L) a s)) ≤
      (K + 1) * levels L * (netExcess X (2 * C ^ 3) (10 * L) N a +
        Fintype.card ι * N ^ 2 * (2 * C ^ 3 * (k * (Real.log 2 / 12)) + c * stepLoss L k)) := by
  have pos : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  have top : 2 * r ≤ C := by linarith [hr.2]
  obtain ⟨c, hc, step⟩ := eventually_profiles X sq hC hr
  refine ⟨c + 7 * r + 9 / 4, by positivity, ?_⟩
  filter_upwards [step, eventually_cut X hC, eventually_low pos, eventually_stepLoss, eventually_trunc C,
    eventually_mul_pow_le_exp (2 * C ^ 3 / 3) 0 two_pos, eventually_gt_atTop 0]
    with L step cut low loss cheap big Lpos k hk
  filter_upwards [step k hk, cut, eventually_floor hk, eventually_le_cast (C ^ 3 * Real.log 2 / 3 * L)]
    with N step cut floor large K e ι _ a ha le
  obtain ⟨hK, Kk, KN⟩ := floor K e
  obtain ⟨n, z, sizes, rev, -, hz, step⟩ := step K e
  obtain ⟨w, wide, few⟩ := exists_periods (levels L)
  have meas (i) := (ha i).measurable
  have list : IsList C (10 * L) N (backwardStep r K (levels L) a) := isList_backwardStep ha le
  have h1 := (step ι a ha).2
  let e₀ := (Equiv.prodAssoc ι (Fin (K + 1)) (Fin (levels L))).symm
  let e₁ := ((Equiv.refl ι).prodCongr (Fin.revPerm.prodCongr Fin.revPerm)).trans e₀
  have h2 := cut _ _ (fun p : ι × Fin (K + 1) => backward r K (a p.1) p.2) (n ·.2) (halves e₁ e₀)
    (backwardStep r K (levels L) a) (fun s μ => rise r s.2 (a s.1 μ) μ) (fun s => K * w s.2.2)
    (fun p j μ => by
      rw [backward_eq pos (meas _)]; split_ifs
      exacts [(add_le_add le_rfl ((tilt_le pos).trans (gap_mul_sub_le_one pos))).trans (by norm_num), zero_le_two])
    (fun p j μ ne => by
      rw [← NNReal.coe_ne_zero, backward_eq pos (meas _)] at ne
      exact (ha p.1).isSupportedIn ((digits_ne_zero (meas _)).2 (ite_ne_right_iff.1 ne).1))
    (sizes ·.2) list
    (fun s => by
      have := levels_pos L
      refine ⟨(ha s.1).below (measurable_rise (meas _)) fun _ => rise_le, fits_of_isSupportedIn (w := w s.2.2)
        (by positivity) (isCount_rise pos s.2 (meas s.1)).isSupportedIn ?_ (by simp)⟩
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linear_combination r * wide s.2.2)
    (Sum.forall.2 ⟨fun s => isLevel_lower pos (meas _) s.2, fun s => isLevel_upper pos (meas _) s.2⟩)
  have h3 := sum_le_sum (s := univ) fun i _ => backward_terms (m := fun t => (K * w t : ℕ) * Real.log 2)
    (c := 2 * C ^ 3 * N) pos hK (meas i) (ha i).tame hz (fun _ => by positivity)
    (by simp only [Nat.cast_mul, mul_assoc, ← mul_sum]; gcongr) (by
      have := (ha i).tame.deg_le_mul (δ := C) (by positivity) (le i) fun μ h => by simp [(ha i).eq_zero_above μ h]
      linear_combination ((ha i).wt_mem (zero_le_one.trans hC)).2 + 2 * r * this + C ^ 2 * N * (top + hC))
  have h4 := sum_le_sum (s := univ) fun s _ =>
    (abs_sub_le_iff.1 ((list.count s).tame.deg_sub_le ((list.count s).trunc L).tame)).1
  have h5 : C ^ 3 * Real.log 2 / 3 ≤ N / L := (le_div_iff₀ (by positivity)).2 large
  have h6 := (mul_le_mul_of_nonneg_right (show 2 * C ^ 3 * N ≤ _ by linear_combination (3 * N : ℝ) * big)
    (sum_nonneg fun s _ => apart_nonneg ..)).trans (cheap _ N _ _ list)
  have h7 : (K : ℝ) ^ 2 ≤ (k * N) ^ 2 := by gcongr
  have size (s) : n (e₁ s).1.2 = n s.2.1 := rev _
  rw [Fintype.sum_prod_type] at h2
  rw [sum_sub_distrib, Fintype.sum_prod_type] at h4
  simp only [halves_inl, halves_inr, size, e₀, Equiv.prodAssoc_symm_apply, backwardStep, apart, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul (Fintype.card ι), Nat.cast_mul (K + 1), Nat.cast_succ K] at h2 h4 h6
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1 h2 h3
  unfold netExcess
  linear_combination (levels L : ℝ) * h1 + h2 + h3 + 2 * C ^ 3 * N * h4 + h6 +
    ((K + 1) * levels L * Fintype.card ι : ℝ) * ((N : ℝ) * h5 + 7 * r * h7 + C ^ 3 * N * Real.log 2 / 6 * Kk +
      (N ^ 2 : ℝ) * (7 * r * (loss k).1 + 9 / 4 * (loss k).2))

end FontaineMazurTheory.Heights
