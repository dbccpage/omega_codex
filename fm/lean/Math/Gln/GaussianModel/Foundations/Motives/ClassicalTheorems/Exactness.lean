import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Defs
import Gln.GaussianModel.Foundations.Integers.PrimeIntervals

namespace GaussianFoundations.Motives.Classic
open Finset Filter Topology MeasureTheory Integers

theorem tendsto_mean {w : ℂ} (h : ‖w‖ = 1) :
    Tendsto (fun M : ℕ => (∑ m ∈ range M, w ^ (m + 1)) / M) atTop (𝓝 (if w = 1 then 1 else 0)) := by
  split_ifs with e
  · exact tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun M n => by simp [e, n])
  refine squeeze_zero_norm (fun M => ?_) (tendsto_const_div_atTop_nhds_zero_nat ((1 + 1) / ‖w - 1‖))
  simp only [pow_succ, ← sum_mul, geom_sum_eq e, norm_div, norm_mul, h, mul_one, Complex.norm_natCast]
  gcongr
  exact norm_sub_le_of_le (by simp [h]) (by simp)

theorem le_mean {ι : Type} {T : Finset ι} {c : ι → ℤ} {w : ι → ℂ} (h : ∀ i ∈ T, ‖w i‖ = 1) (ne : ∑ i ∈ T, c i * w i ≠ 0) :
    ∀ᶠ M : ℕ in atTop, M / 2 ≤ ∑ m ∈ range M, ‖∑ i ∈ T, c i * w i ^ (m + 1)‖ := by
  rw [← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem w] at ne
  obtain ⟨z, m, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  have z₁ : ‖z‖ = 1 := by obtain ⟨i, k, rfl⟩ := mem_image.1 m; exact h i k
  rw [sum_congr rfl fun i m => by rw [(mem_filter.1 m).2], ← sum_mul, mul_ne_zero_iff] at ne
  have := (tendsto_finsetSum T fun i m => (tendsto_mean (w := w i / z) (by simp [h i m, z₁])).const_mul (c i : ℂ)).norm
  simp only [div_eq_one_iff_eq ne.2, mul_boole, ← sum_filter, ← Int.cast_sum, Complex.norm_intCast] at this
  filter_upwards [this.eventually_const_le (one_half_lt_one.trans_le (mod_cast Int.one_le_abs (mod_cast ne.1))), eventually_gt_atTop 0] with M l p
  simp only [← mul_div_assoc, Finset.mul_sum, ← sum_div] at l
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ (mod_cast p), sum_comm, one_div_mul_eq_div] at l
  exact l.trans (norm_sum_le_of_le _ fun m _ => by simp [div_pow, ← mul_div_assoc, ← sum_div, z₁])

theorem exists_apart (N : ℕ) : ∃ c > 0, ∀ A B : Set ℂ, A ⊆ Metric.sphere 0 1 → B ⊆ Metric.sphere 0 1 → A.encard ≤ N → B.encard ≤ N → A ≠ B →
    ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, {m : ℕ | ¬NearSets c ((· ^ (m + 1)) '' A) ((· ^ (m + 1)) '' B)}.indicator 1 m := by
  obtain ⟨c, c₀, ec⟩ : ∃ c > (0 : ℝ), 2 ^ N * c = 1 / 4 := ⟨1 / 4 / 2 ^ N, by positivity, by field_simp⟩
  have key {a : ℂ} {B : Set ℂ} {E : Set ℕ} (ha : a ∈ Metric.sphere 0 1) (hB : B ⊆ Metric.sphere 0 1) (le : B.encard ≤ N) (out : a ∉ B)
      (near : ∀ m ∉ E, ∃ b ∈ B, dist (a ^ (m + 1)) (b ^ (m + 1)) < c) : ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, E.indicator 1 m := by
    lift B to Finset ℂ using Set.finite_of_encard_le_coe le
    simp only [Set.subset_def, mem_sphere_zero_iff_norm, mem_coe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at ha hB le out near
    have e (m : ℕ) : ∑ t ∈ B.powerset, ((-1) ^ #t : ℤ) * ((∏ _b ∈ B \ t, a) * ∏ b ∈ t, b) ^ m = ∏ b ∈ B, (a ^ m - b ^ m) := by
      push_cast; simp only [prod_sub, mul_pow, prod_pow, mul_assoc]
    have bound (m : ℕ) {t} (s : t ⊆ B) : ‖∏ b ∈ t, (a ^ m - b ^ m)‖ ≤ 2 ^ N := by
      refine le_trans ?_ (pow_le_pow_right₀ one_le_two ((card_le_card s).trans le))
      rw [norm_prod, ← prod_const, ← one_add_one_eq_two]
      gcongr with b k
      exact norm_sub_le_of_le (by simp [ha]) (by simp [hB b (s k)])
    have ne := (e 1).trans_ne (prod_ne_zero_iff.2 fun b m => by simpa [sub_eq_zero] using (ne_of_mem_of_not_mem m out).symm)
    simp only [pow_one] at ne
    filter_upwards [le_mean (fun t m => by simpa [ha] using prod_eq_one fun b k => hB b (mem_powerset.1 m k)) ne] with M l
    replace l := l.trans (sum_le_sum (g := fun m => 2 ^ N * (c + E.indicator 1 m)) fun m _ => by
      rw [e]
      by_cases k : m ∈ E
      · exact (bound _ subset_rfl).trans (by simp [k, c₀.le])
      obtain ⟨b, mem, l⟩ := near m k
      rw [← prod_erase_mul _ _ mem]
      exact norm_mul_le_of_le (bound _ (erase_subset ..)) (by simpa [k, dist_eq_norm] using l.le))
    rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at l
    exact le_of_mul_le_mul_left (a := 2 ^ N) (by linear_combination l + 2 * M * ec) (by positivity)
  refine ⟨c, c₀, fun A B hA hB lA lB ne => ?_⟩
  obtain ⟨a, m, out⟩ | ⟨a, m, out⟩ := (not_and_or.1 (mt Set.Subset.antisymm_iff.2 ne)).imp Set.not_subset.1 Set.not_subset.1
  · exact key (hA m) hB lB out fun _ k => by simpa using (not_not.1 k).1 _ ⟨a, m, rfl⟩
  · exact key (hB m) hA lA out fun _ k => by simpa [dist_comm] using (not_not.1 k).2 _ ⟨a, m, rfl⟩

theorem exists_le_measure {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {E : ℕ → Set X} (meas : ∀ m, MeasurableSet (E m))
    {S : Set X} {c : ℝ} (c₀ : 0 < c) (h : ∀ x ∈ S, ∀ᶠ M : ℕ in atTop, c * M ≤ ∑ m ∈ range M, (E m).indicator 1 x) :
    ∃ m, μ S ≤ .ofReal (2 / c) * μ (E m) := by
  by_contra! lt
  replace lt (m) : μ.real (E m) < c * (μ.real S / 2) := by
    have := ENNReal.toReal_strict_mono (measure_ne_top _ _) (lt m)
    rw [ENNReal.toReal_ofReal_mul _ _ (by positivity)] at this
    unfold Measure.real; field_simp at this ⊢; linarith
  have int (m) : Integrable ((E m).indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator (meas m)
  let G (K) := {x | ∀ M : ℕ, K ≤ M → c * M ≤ ∑ m ∈ range M, (E m).indicator 1 x}
  have : μ S ≤ .ofReal (μ.real S / 2) := by
    grw [show S ⊆ ⋃ K, G K from fun x m => Set.mem_iUnion.2 (eventually_atTop.1 (h x m)),
      Monotone.measure_iUnion (s := G) fun _ _ l _ k M b => k M (l.trans b)]
    refine iSup_le fun K => ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (a := c * ↑(K + 1)) ?_ (by positivity))
    have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => sum_nonneg fun m _ => Set.indicator_nonneg (by simp) x)
      (integrable_finsetSum (range (K + 1)) fun m _ => int m) (c * ↑(K + 1))
    simp only [integral_finsetSum _ fun m _ => int m, integral_indicator_one (meas _)] at this
    refine le_trans ?_ (this.trans ((sum_le_sum fun m _ => (lt m).le).trans_eq (by simp; ring)))
    exact mul_le_mul_of_nonneg_left (measureReal_mono fun x k => k _ K.le_succ) (by positivity)
  have : μ.real S ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  linarith [pos_of_mul_pos_right (measureReal_nonneg.trans_lt (lt 0)) c₀.le]

variable {n : ℕ}

open scoped Matrix.Norms.L2Operator in
theorem spectrum_subset (U : Matrix.unitaryGroup (Fin n) ℂ) : spectrum ℂ U.1 ⊆ Metric.sphere 0 1 := spectrum.subset_circle_of_unitary U.2

theorem encard_multiset (s : Multiset ℂ) : {z | z ∈ s}.encard ≤ s.card := by
  rw [show {z | z ∈ s} = s.toFinset by ext; simp, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast s.toFinset_card_le

theorem encard_spectrum (U : Matrix (Fin n) (Fin n) ℂ) : (spectrum ℂ U).encard ≤ n := by
  convert encard_multiset U.charpoly.roots
  · ext; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, U.charpoly_monic.ne_zero]
  · simp [IsAlgClosed.card_roots_eq_natDegree]

open scoped Matrix.Norms.L2Operator in
theorem measurable_near {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {U : X → Matrix (Fin n) (Fin n) ℂ}
    (k : Continuous U) (c : ℝ) {B : Set ℂ} (count : B.Countable) : MeasurableSet {x | NearSets c (spectrum ℂ (U x)) B} := by
  have sub {O : Set ℂ} (o : IsOpen O) : Measurable fun x => spectrum ℂ (U x) ⊆ O :=
    ((upperHemicontinuous_iff_isOpen_preimage_Iic.1 (upperHemicontinuous_spectrum ℂ _) O o).preimage k).measurableSet.mem
  have := count.to_subtype
  refine (Measurable.and ?_ ?_).setOf
  · simpa only [Set.subset_def, Metric.mem_thickening_iff] using sub (Metric.isOpen_thickening (δ := c) (E := B))
  convert Measurable.forall fun b : B => .exists fun q : {q : ℚ // q < c} => (sub (Metric.isClosed_closedBall (x := b.1) (ε := q.1)).isOpen_compl).not using 2
  simp only [Subtype.forall, Subtype.exists, Set.not_subset, Set.notMem_compl_iff, Metric.mem_closedBall]
  exact forall₂_congr fun b _ => ⟨fun ⟨a, m, l⟩ => (exists_rat_btwn l).imp fun q h => ⟨h.2, a, m, h.1.le⟩, fun ⟨q, l, a, m, h⟩ => ⟨a, m, h.trans_lt l⟩⟩

theorem most_eq {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {θ : PrimePlace L → Z} (meas : Measurable θ)
    (π : Z →ₜ* Matrix.unitaryGroup (Fin n) ℂ) {B : Nat.Primes → Set ℂ} {r : ℕ} (good : ∀ᶠ p in cofinite, B p ⊆ Metric.sphere 0 1 ∧ (B p).encard ≤ r)
    (near : ∀ ε > 0, ∀ m : Nat.Primes → ℕ, (∀ p, 1 ≤ m p) → HoldsForMostPlaces D fun x => NearSets ε (spectrum ℂ (π (θ x ^ m x.1)).1) ((· ^ m x.1) '' B x.1)) :
    HoldsForMostPlaces D fun x => spectrum ℂ (π (θ x)).1 = B x.1 := fun ℓ => by
  obtain ⟨c, c₀, apart⟩ := exists_apart (n + r)
  obtain ⟨m, le⟩ := Filter.skolem.1 (good.mono fun p ⟨u, l⟩ => exists_le_measure (placesOver D p) (S := {v | spectrum ℂ (π (θ (p, v))).1 ≠ B p})
    (fun m => (meas.comp (measurable_prodMk_left (x := p))) (measurable_near (U := fun z => (π (z ^ (m + 1))).1) (by fun_prop) c
      ((Set.finite_of_encard_le_coe l).countable.image (· ^ (m + 1)))).compl) c₀ fun v ne => by
        classical
        simpa [Set.indicator_apply, spectrum.map_pow_of_pos] using
          apart _ _ (spectrum_subset _) u ((encard_spectrum _).trans (by simp)) (l.trans (by simp)) ne)
  have := ENNReal.Tendsto.const_mul (near c c₀ (m · + 1) (by simp) ℓ) (.inr (ENNReal.ofReal_ne_top (r := 2 / c)))
  rw [mul_zero] at this
  refine tendsto_nhds_bot_mono this ((eventually_primesIn le ℓ).mono fun P h => ?_)
  simp only [window_apply, Finset.mul_sum, mul_left_comm (ENNReal.ofReal (2 / c))]
  exact sum_le_sum fun p k => mul_le_mul' le_rfl (h p k)

end GaussianFoundations.Motives.Classic
