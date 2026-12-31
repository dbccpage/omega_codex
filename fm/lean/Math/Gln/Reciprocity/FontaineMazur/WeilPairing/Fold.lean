import Gln.Reciprocity.FontaineMazur.WeilPairing.StepFunctions

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {C : ℝ} {D E : ℝ → ℝ} {p : ℕ}

private theorem period_pos (hp : 2 ≤ p) : 0 < log p := log_pos (mod_cast hp)

private theorem envelope_le_pow (hp : 2 ≤ p) {n : ℕ} {u : ℝ} (h : n * log p ≤ |u|) : envelope u ≤ (3 / 4) ^ n := by
  have h1 : log 2 ≤ log p := log_le_log two_pos (mod_cast hp)
  have h2 := one_sub_inv_le_log_of_pos (x := 3 / 4) (by norm_num)
  rw [← exp_log (x := 3 / 4) (by norm_num), ← exp_nat_mul, envelope, exp_le_exp]
  norm_num at h2
  nlinarith [log_two_gt_d9, neg_le_abs u, n.cast_nonneg (α := ℝ)]

private theorem exists_majorant (hD : ∀ u, |D u| ≤ C * envelope u) (hp : 2 ≤ p) (u : ℝ) :
    ∃ g : ℤ → ℝ, HasSum g (8 * C) ∧ ∀ i : ℤ, ‖D (u + i * log p)‖ ≤ g i := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD 0)) (envelope_pos 0)
  obtain ⟨k, ⟨h0, h1⟩, -⟩ := existsUnique_add_zsmul_mem_Ioc (period_pos hp) u 0
  rw [zsmul_eq_mul] at h0 h1
  have geo := hasSum_geometric_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)
  have h := ((Equiv.subRight k).hasSum_iff.2 (geo.int_rec geo)).mul_right C
  rw [show (1 - 3 / 4 : ℝ)⁻¹ + (1 - 3 / 4)⁻¹ = 8 by norm_num] at h
  refine ⟨_, h, fun i => (hD _).trans ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + k := ⟨i - k, by simp⟩
  rw [mul_comm, Function.comp_apply, Equiv.subRight_apply, add_sub_cancel_right]
  gcongr
  rcases j with n | n
  · exact envelope_le_pow hp (le_abs.2 (.inl (by simp only [Int.ofNat_eq_natCast]; push_cast; linarith)))
  · exact envelope_le_pow hp (le_abs.2 (.inr (by push_cast; linarith)))

theorem summable_fold_of_le_envelope (hD : ∀ u, |D u| ≤ C * envelope u) (hp : 2 ≤ p) (u : ℝ) :
    Summable fun i : ℤ => D (u + i * log p) :=
  let ⟨_, hg, h⟩ := exists_majorant hD hp u
  hg.summable.of_norm_bounded h

theorem abs_fold_le_of_le_envelope (hD : ∀ u, |D u| ≤ C * envelope u) (hp : 2 ≤ p) (u : ℝ) : |fold p D u| ≤ 8 * C :=
  let ⟨_, hg, h⟩ := exists_majorant hD hp u
  tsum_of_norm_bounded hg h

theorem Regular.summable_fold (hD : Regular D) (hp : 2 ≤ p) (u : ℝ) : Summable fun i : ℤ => D (u + i * log p) :=
  summable_fold_of_le_envelope hD.choose_spec.abs_le hp u

theorem RegularBy.abs_fold_le (hD : RegularBy C D) (hp : 2 ≤ p) (u : ℝ) : |fold p D u| ≤ 8 * C :=
  abs_fold_le_of_le_envelope hD.abs_le hp u

@[simp] theorem fold_zero (p : ℕ) (u : ℝ) : fold p 0 u = 0 := tsum_zero

theorem fold_add (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) (u : ℝ) : fold p (D + E) u = fold p D u + fold p E u :=
  (hD.summable_fold hp u).tsum_add (hE.summable_fold hp u)

theorem fold_sub (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) (u : ℝ) : fold p (D - E) u = fold p D u - fold p E u :=
  (hD.summable_fold hp u).tsum_sub (hE.summable_fold hp u)

@[simp] theorem fold_smul (p : ℕ) (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : fold p (c • D) u = c * fold p D u :=
  tsum_mul_left

theorem fold_sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, Regular (D i)) (hp : 2 ≤ p) (u : ℝ) :
    fold p (∑ i ∈ s, D i) u = ∑ i ∈ s, fold p (D i) u := by
  simp only [fold, Finset.sum_apply]
  exact Summable.tsum_finsetSum fun i hi => (h i hi).summable_fold hp u

@[simp] theorem fold_translate (p : ℕ) (a : ℝ) (D : ℝ → ℝ) (u : ℝ) : fold p (translate a D) u = fold p D (u - a) := by
  simp [fold, sub_add_eq_add_sub]

theorem periodic_fold (p : ℕ) (D : ℝ → ℝ) : Function.Periodic (fold p D) (log p) := fun u => by
  refine (tsum_congr fun i => ?_).trans ((Equiv.addLeft (1 : ℤ)).tsum_eq _)
  simp [add_mul, add_assoc]

theorem fold_nonneg (h : 0 ≤ D) (p : ℕ) (u : ℝ) : 0 ≤ fold p D u := tsum_nonneg fun _ => h _

theorem fold_mono (hD : Regular D) (hE : Regular E) (h : D ≤ E) (hp : 2 ≤ p) (u : ℝ) : fold p D u ≤ fold p E u :=
  (hD.summable_fold hp u).tsum_le_tsum (fun _ => h _) (hE.summable_fold hp u)

theorem sum_le_fold (hD : Regular D) (h : 0 ≤ D) (hp : 2 ≤ p) (s : Finset ℤ) (u : ℝ) :
    ∑ i ∈ s, D (u + i * log p) ≤ fold p D u :=
  (hD.summable_fold hp u).sum_le_tsum s fun _ _ => h _

theorem le_fold (hD : Regular D) (h : 0 ≤ D) (hp : 2 ≤ p) (u : ℝ) : D u ≤ fold p D u := by
  simpa using sum_le_fold hD h hp {0} u

theorem fold_block_mul {g : ℝ → ℝ} (hg : Function.Periodic g (log p)) (hp : 2 ≤ p) (a u : ℝ) :
    fold p (block a (a + log p) * g) u = g u := by
  obtain ⟨k, hk, uniq⟩ := existsUnique_add_zsmul_mem_Ioc (period_pos hp) u a
  simp only [zsmul_eq_mul] at hk uniq
  rw [fold, tsum_eq_single k fun i hi => by simp [block, mt (uniq i) hi]]
  simp [block, hk, hg.int_mul k u]

theorem fold_block_period (hp : 2 ≤ p) (a u : ℝ) : fold p (block a (a + log p)) u = 1 := by
  simpa using fold_block_mul (g := 1) (fun _ => rfl) hp a u

theorem fold_block_periods (hp : 2 ≤ p) (n : ℕ) (a u : ℝ) : fold p (block a (a + n * log p)) u = n := by
  have := period_pos hp
  induction n with
  | zero => simp [block_eq_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← block_add_block (b := a + n * log p)
      (le_add_of_nonneg_right (by positivity)) (by linarith), fold_add (.block ..) (.block ..) hp, ih,
      fold_block_period hp]

theorem fold_block_le {a b : ℝ} {n : ℕ} (hp : 2 ≤ p) (h : b - a ≤ n * log p) (u : ℝ) : fold p (block a b) u ≤ n :=
  (fold_mono (.block ..) (.block ..) (block_mono le_rfl (by linarith)) hp u).trans (fold_block_periods hp n a u).le

private theorem hasSum_periods (hD : Integrable D) (hp : 2 ≤ p) (a : ℝ) :
    HasSum (fun i : ℤ => ∫ u in Ioc a (a + log p), D (u + i * log p)) (∫ u, D u) := by
  have pos := period_pos hp
  have h := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul a (log p))
    hD.integrableOn
  rw [iUnion_Ioc_add_zsmul pos, setIntegral_univ] at h
  refine h.congr_fun fun i => ?_
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (by linarith)]
  simp only [zsmul_eq_mul]; push_cast; ring_nf

theorem integral_fold_of_integrable (hD : Integrable D) (hp : 2 ≤ p) (a : ℝ) :
    ∫ u in a..a + log p, fold p D u = deg D := by
  rw [intervalIntegral.integral_of_le (by linarith [period_pos hp])]
  exact (hasSum_integral_of_summable_integral_norm (fun i : ℤ => (hD.comp_add_right (i * log p)).integrableOn)
    (hasSum_periods hD.norm hp a).summable).unique (hasSum_periods hD hp a)

theorem integral_fold (hD : Regular D) (hp : 2 ≤ p) (a : ℝ) : ∫ u in a..a + log p, fold p D u = deg D :=
  integral_fold_of_integrable hD.integrable hp a

theorem Regular.measurable_fold (hD : Regular D) (hp : 2 ≤ p) : Measurable (fold p D) :=
  have := hD.measurable
  measurable_of_tendsto_metrizable' atTop (f := fun (s : Finset ℤ) u => ∑ i ∈ s, D (u + i * log p))
    (fun s => by fun_prop) (tendsto_pi_nhds.2 fun u => (hD.summable_fold hp u).hasSum)

theorem Regular.intervalIntegrable_fold (hD : Regular D) (hp : 2 ≤ p) (a b : ℝ) :
    IntervalIntegrable (fold p D) volume a b :=
  (intervalIntegrable_const (c := 8 * hD.choose)).mono_fun' (hD.measurable_fold hp).aestronglyMeasurable
    (.of_forall (hD.choose_spec.abs_fold_le hp))

theorem deg_eq_of_fold_eq (hD : Regular D) (hp : 2 ≤ p) (h : ∀ u, fold p D u = C) : deg D = C * log p := by
  simp [← integral_fold hD hp 0, h, mul_comm]

theorem deg_le_of_fold_le (hD : Regular D) (hp : 2 ≤ p) (h : ∀ u, fold p D u ≤ C) : deg D ≤ C * log p := by
  rw [← integral_fold hD hp 0]
  refine (intervalIntegral.integral_mono (by linarith [period_pos hp]) (hD.intervalIntegrable_fold hp ..)
    intervalIntegrable_const h).trans ?_
  simp [mul_comm]

theorem exists_finset_fold (hD : HasCompactSupport D) (hp : 2 ≤ p) (a b : ℝ) :
    ∃ s : Finset ℤ, ∀ u ∈ Icc a b, ∀ i ∉ s, D (u + i * log p) = 0 := by
  obtain ⟨R, -, h⟩ := exists_eq_zero_of_hasCompactSupport hD
  refine ⟨.Icc ⌈(-R - b) / log p⌉ ⌊(R - a) / log p⌋, fun u hu i hi => h _ ?_⟩
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ (period_pos hp), le_div_iff₀ (period_pos hp)] at hi
  grind

theorem IsStep.block_mul_fold (hD : IsStep D) (hp : 2 ≤ p) (a b : ℝ) : IsStep (block a b * fold p D) := by
  obtain ⟨s, hs⟩ := exists_finset_fold hD.hasCompactSupport hp a b
  convert (IsStep.block a b).mul (.sum s fun i _ => hD.translate (-(i * log p))) using 1
  ext u
  by_cases hu : u ∈ Ioc a b
  · simp [fold, tsum_eq_sum (hs u (Ioc_subset_Icc_self hu))]
  · simp [block, hu]

theorem IsStep.exists_fold_eq (hD : IsStep D) (hp : 2 ≤ p) (h : ∀ u, fold p D u ≤ C) (a : ℝ) :
    ∃ E, IsStep E ∧ D ≤ E ∧ (∀ u ∉ Ioc a (a + log p), E u = D u) ∧ ∀ u, fold p E u = C := by
  have step : IsStep (block a (a + log p) * fun u => C - fold p D u) := by
    convert ((IsStep.block a (a + log p)).smul C).sub (hD.block_mul_fold hp a (a + log p)) using 1
    ext u; simp; ring
  refine ⟨_, hD.add step, le_add_of_nonneg_right (mul_nonneg (block_nonneg _ _) fun u => sub_nonneg.2 (h u)),
    fun u hu => by simp [block, hu], fun u => ?_⟩
  rw [fold_add hD.regular step.regular hp, fold_block_mul (fun u => by simp only [periodic_fold p D u]) hp]
  ring

end FontaineMazurTheory.Weil
