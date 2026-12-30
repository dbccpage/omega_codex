import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.ProductMeasure
import Gln.GaussianModel.Foundations.Ideles.Boxes

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles Module Filter
open MeasureTheory hiding integral
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {N k : ℕ} {x u : Adele F}

theorem envelope_nonneg : 0 ≤ envelope N k x := by unfold envelope; positivity

theorem envelope_le : envelope N k x ≤ ((1 + ‖arch x‖) ^ k)⁻¹ := by unfold envelope; split; exacts [le_rfl, by positivity]

theorem envelope_le_one : envelope N k x ≤ 1 := envelope_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp)))

theorem integrable_envelope (n : N ≠ 0) (l : finrank ℚ F < k) : Integrable (envelope (F := F) N k) := by
  have a := (continuous_arch (K := F)).measurable
  have m : Measurable (envelope (F := F) N k) := .ite isOpen_nat_mul.measurableSet (by fun_prop) measurable_const
  refine (preserving_withArch.integrable_comp m.aestronglyMeasurable).1 (((integrable_one_add_norm (r := k) (by rw [mixedEmbedding.finrank]; simpa)).mul_prod
    ((integrableOn_const (C := (1 : ℝ)) (finVol_lt_top n).ne).integrable_indicator isOpen_nat_mul.measurableSet)).congr (.of_forall fun p => ?_))
  simp [envelope, Set.indicator_apply, mem_integral]

theorem envelope_le_near (h : x - u ∈ cube F 1) : envelope N k x ≤ 2 ^ k * envelope N k u := by
  rw [envelope]; split_ifs with m
  · have : ‖arch u‖ - ‖arch x‖ ≤ 1 := by grw [norm_sub_norm_le, norm_sub_rev, ← map_sub, h.1]
    rw [envelope, ite_eq_left (by simpa [mul_sub] using sub_mem m (mul_mem (natCast_mem _ N) h.2)), ← inv_pow, ← inv_pow, ← mul_pow]
    gcongr; field_simp; linarith [norm_nonneg (arch x)]
  · exact mul_nonneg (by positivity) envelope_nonneg

variable (F) in
theorem card_box_le : ∃ C, ∀ (t : Idele F) z, (box t z).card ≤ C * (1 + (inorm t)⁻¹) := by
  obtain ⟨δ, p, h⟩ := eventually_fine.1 (card_box_bounds F)
  refine ⟨2 * volume.real (cube F 1) / min δ 1, fun t z => ?_⟩
  have q := inorm_pos t
  let s := realIdele F (-Real.log (min δ 1 / (inorm t + 1)))
  have e : inorm (s * t) = min δ 1 / (1 + (inorm t)⁻¹) := by rw [map_mul, inorm_realIdele, neg_neg, Real.exp_log (by positivity)]; field_simp
  have m : s.1 ∈ small F 1 1 := ⟨by
    rw [arch_realIdele, norm_algebraMap', Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_neg]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) (div_le_one_of_le₀ (by grind) (by positivity))) (by positivity), fun v => by simp [s]⟩
  have sub : box t z ⊆ box (s * t) (s.1 * z) := fun a k => mem_box.2 (by simpa [site, mul_add, mul_assoc] using mul_mem_small m (mem_box.1 k))
  grw [sub, ← (h (s * t) (e ▸ (div_le_self (by positivity) (by simpa using q.le)).trans (min_le_left ..)) (s.1 * z)).2, e]
  apply le_of_eq; field_simp

variable (F) in
theorem sum_envelope_le (n : N ≠ 0) (l : finrank ℚ F < k) :
    ∃ C ≥ 0, ∀ (t : Idele F) z (S : Finset F), ∑ a ∈ S, envelope N k (z + t.1 * algebraMap F _ a) ≤ C * (1 + (inorm t)⁻¹) := by
  suffices ∃ C, ∀ (t : Idele F) z S, ∑ a ∈ S, envelope N k (site t z a) ≤ C * (1 + (inorm t)⁻¹) from this.imp fun C h => ⟨by simpa using h 1 0 ∅, h⟩
  obtain ⟨C, h⟩ := card_box_le F
  refine ⟨C * 2 ^ k * (∫ x : Adele F, envelope N k x) / volume.real (cube F 1), fun t z S => ?_⟩
  have m := (isCompact_cube (K := F) (r := 1)).measurableSet
  let f (a : F) (x) := (cube F 1).indicator (fun _ => envelope N k (site t z a)) (site t z a - x)
  have i (a) (_ : a ∈ S) : Integrable (f a) := ((integrableOn_const isCompact_cube.measure_ne_top).integrable_indicator m).comp_sub_left _
  have := integral_mono (integrable_finsetSum S i) (((integrable_envelope n l).const_mul (2 ^ k)).const_mul (C * (1 + (inorm t)⁻¹))) fun x => by
    have p := mul_nonneg (pow_nonneg zero_le_two k) (envelope_nonneg (N := N) (k := k) (x := x))
    simp only [f, Set.indicator_apply, ← Finset.sum_filter]
    grw [Finset.sum_le_card_nsmul _ _ _ fun a k => envelope_le_near (Finset.mem_filter.1 k).2, nsmul_eq_mul, ← h t (z - x)]
    gcongr
    exact fun a k => mem_box.2 (by simpa only [site, add_sub_right_comm] using (Finset.mem_filter.1 k).2)
  simp only [integral_finsetSum S i, integral_const_mul] at this
  simp only [f, integral_sub_left_eq_self, integral_indicator_const _ m, smul_eq_mul, ← Finset.mul_sum] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (volume_cube_pos F one_pos)]; linarith

theorem summable_envelope (n : N ≠ 0) (l : finrank ℚ F < k) : Summable fun v : ι → F => ∏ i, envelope N k (algebraMap F (Adele F) (v i)) := by
  obtain ⟨C, -, h⟩ := sum_envelope_le F n l
  refine summable_of_sum_le (c := ∏ _ : ι, C * (1 + 1)) (fun _ => Finset.prod_nonneg fun _ _ => envelope_nonneg) fun S => ?_
  grw [Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => S.image (· i))
    (fun v m => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ m) fun _ _ _ => Finset.prod_nonneg fun _ _ => envelope_nonneg,
    ← Finset.prod_univ_sum _ fun _ a => envelope N k (algebraMap F (Adele F) a)]
  gcongr
  exacts [fun _ _ => Finset.sum_nonneg fun _ _ => envelope_nonneg, by simpa using h 1 0 _]

theorem inorm_mul_envelope (n : N ≠ 0) (t : Idele F) (m) :
    inorm t ^ m * envelope N (k + finrank ℚ F * m) t.1 ≤ N ^ (finrank ℚ F * m) * envelope N k t.1 := by
  unfold envelope; split_ifs with h
  · have := inorm_le (x := diag (.mk0 (N : F) (by simpa)) * t) (r := N * (1 + ‖arch t.1‖))
      (by rw [Units.val_mul, diag_val, Units.val_mk0, map_natCast]; exact ⟨by rw [norm_arch_nat_mul]; gcongr; simp, h⟩) ∅
    rw [map_mul, inorm_diag, one_mul, Finset.prod_empty, mul_one] at this
    have p := inorm_pos t
    grw [this, ← pow_mul, mul_pow, pow_add]; apply le_of_eq; field_simp
  · simp

variable (F) in
theorem sum_envelope_decay (n : N ≠ 0) {A : ℝ} (l : 1 ≤ A) : ∀ᶠ k in atTop,
    ∃ C ≥ 0, ∀ (t : Idele F) (S : Finset F), 0 ∉ S → ∑ a ∈ S, envelope N k (t.1 * algebraMap F _ a) ≤ C * inorm t ^ (-A) := by
  rw [← map_add_atTop_eq_nat (finrank ℚ F * ⌈A⌉₊), eventually_map]
  filter_upwards [eventually_gt_atTop (finrank ℚ F)] with k b
  obtain ⟨C, c, h⟩ := sum_envelope_le F n b
  obtain ⟨D, d, g⟩ := sum_envelope_le F n (b.trans_le (k.le_add_right (finrank ℚ F * ⌈A⌉₊)))
  refine ⟨max (D * 2) (N ^ (finrank ℚ F * ⌈A⌉₊) * (C * (1 + 1))), by positivity, fun t S z => ?_⟩
  have p := inorm_pos t
  specialize h t 0 S; specialize g t 0 S
  simp only [zero_add] at h g
  obtain s | s := le_total (inorm t) 1
  · have : (inorm t)⁻¹ ≤ inorm t ^ (-A) := Real.rpow_neg_one _ ▸ Real.rpow_le_rpow_of_exponent_ge p s (neg_le_neg l)
    grw [g, ← le_max_left, ← this, mul_assoc]; gcongr; linarith [(one_le_inv₀ p).2 s]
  · grw [inv_le_one_of_one_le₀ s] at h
    grw [← le_max_right, ← Real.rpow_le_rpow_of_exponent_le s (neg_le_neg (Nat.le_ceil A)), Real.rpow_neg p.le, Real.rpow_natCast,
      le_mul_inv_iff₀' (by positivity), ← h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a m => ?_
    lift a to Fˣ using (ne_of_mem_of_not_mem m z).isUnit
    simpa using inorm_mul_envelope (k := k) n (t * diag a) ⌈A⌉₊

end Automorphic.Tate
