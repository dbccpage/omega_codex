import Gln.Reciprocity.FontaineMazur.Zeros.Spectrum.BochnerSchwartz
import Gln.Reciprocity.FontaineMazur.WeilPairing.NewtonIdentities

noncomputable section

open MeasureTheory Complex Set Filter Topology Metric
open scoped ContDiff FourierTransform ComplexConjugate Real Pointwise

namespace FontaineMazurTheory.Zeros.Spectrum

open Weil (elementary)

variable {T T' : (ℝ → ℂ) → ℂ} {g q : ℝ → ℂ} {Z Z' : Measure ℝ} {A S : Set ℝ}

structure IsMultiset (Z : Measure ℝ) : Prop where
  tempered : Tempered Z
  exists_nat : ∀ t, ∃ n : ℕ, Z.real {t} = n
  isolated : ∀ t, ∃ r > 0, ∀ᵐ s ∂Z, dist s t < r → s = t

def HasSpectrum (T : (ℝ → ℂ) → ℂ) : Prop := ∃ Z, IsMultiset Z ∧ ∀ {g}, IsComplexTest g → T g = ∫ t, 𝓕 g t ∂Z

theorem HasSpectrum.congr (h : HasSpectrum T) (eq : ∀ {g}, IsComplexTest g → T' g = T g) : HasSpectrum T' :=
  h.imp fun _ h => ⟨h.1, fun hg => (eq hg).trans (h.2 hg)⟩

theorem HasSpectrum.zero : HasSpectrum 0 :=
  ⟨0, ⟨integrable_zero_measure, fun _ => ⟨0, by simp⟩, fun _ => ⟨1, by simp⟩⟩, by simp⟩

theorem HasSpectrum.add (h : HasSpectrum T) (h' : HasSpectrum T') : HasSpectrum (T + T') := by
  obtain ⟨Z, hZ, eq⟩ := h
  obtain ⟨Z', hZ', eq'⟩ := h'
  have := hZ.1.isFiniteMeasureOnCompacts
  have := hZ'.1.isFiniteMeasureOnCompacts
  refine ⟨Z + Z', ⟨hZ.1.add_measure hZ'.1, fun t => ?_, fun t => ?_⟩, fun hg => ?_⟩
  · obtain ⟨n, hn⟩ := hZ.2 t
    obtain ⟨n', hn'⟩ := hZ'.2 t
    exact ⟨n + n', by rw [measureReal_add_apply measure_singleton_lt_top.ne measure_singleton_lt_top.ne, hn, hn', Nat.cast_add]⟩
  · obtain ⟨r, pos, hr⟩ := hZ.3 t
    obtain ⟨r', pos', hr'⟩ := hZ'.3 t
    exact ⟨min r r', lt_min pos pos', ae_add_measure_iff.2
      ⟨hr.mono fun _ h lt => h (lt_min_iff.1 lt).1, hr'.mono fun _ h lt => h (lt_min_iff.1 lt).2⟩⟩
  · rw [integral_add_measure (hZ.1.integrable_fourier hg) (hZ'.1.integrable_fourier hg), Pi.add_apply, eq hg, eq' hg]

def squarePower (g : ℝ → ℂ) (l : ℕ) : ℝ → ℂ := (lineConv (lineConv g (adj g)))^[l - 1] (lineConv g (adj g))

theorem squarePower_succ (g : ℝ → ℂ) (l : ℕ) : squarePower g (l + 2) = lineConv (lineConv g (adj g)) (squarePower g (l + 1)) :=
  Function.iterate_succ_apply' ..

protected theorem IsComplexTest.squarePower (hg : IsComplexTest g) (l : ℕ) : IsComplexTest (squarePower g l) := by
  unfold squarePower
  exact Function.Iterate.rec IsComplexTest (hg.lineConv hg.adj) (fun _ => (hg.lineConv hg.adj).lineConv) _

theorem IsComplexTest.fourier_squarePower (hg : IsComplexTest g) (l : ℕ) (t : ℝ) :
    𝓕 (squarePower g (l + 1)) t = (‖𝓕 g t‖ ^ (2 * l + 2) : ℝ) := by
  induction l with
  | zero => exact hg.fourier_square t
  | succ l ih =>
    rw [squarePower_succ, (hg.lineConv hg.adj).fourier_lineConv (hg.squarePower _), ih, hg.fourier_square]
    push_cast
    ring

theorem fourier_inverse_mul {h : ℝ → ℂ} (hh : Integrable h) (hq : IsComplexTest q) (t : ℝ) :
    𝓕 ((fun u => 𝓕 h (-u)) * q) t = ∫ s, h (t - s) * 𝓕 q s := by
  rw [← integral_sub_left_eq_self _ _ t]
  have both : Integrable (Function.uncurry fun u s => realLineCharacter (-(t - s)) u * (q u * h s)) (volume.prod volume) :=
    (hq.integrable.mul_prod hh).bdd_mul (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => (norm_realLineCharacter _ _).le)
  simp only [fourier_eq_integral_wave_mul, Pi.mul_apply, ← integral_mul_const, ← integral_const_mul, sub_sub_cancel, neg_neg]
  refine Eq.trans ?_ ((integral_integral_swap both).trans ?_) <;> congr 1 with u <;> congr 1 with s
  · rw [← wave_mul_wave (t := -t) (u := u) (t' := u) (u' := s) (t'' := -(t - s)) (u'' := u) (by ring)]
    ring
  · ring

theorem exists_tendsto_indicator (hA : MeasurableSet A) (bounded : Bornology.IsBounded A) : ∃ g : ℕ → ℝ → ℂ,
    (∀ n, IsComplexTest (g n) ∧ (-A = A → star (g n) = g n)) ∧ (∃ C ≥ 0, ∀ n t, ‖𝓕 (g n) t‖ ≤ C * ((1 + |t|) ^ 4)⁻¹) ∧
    ∀ t ∉ frontier A, Tendsto (fun n => 𝓕 (g n) t) atTop (𝓝 (A.indicator 1 t)) := by
  obtain ⟨q, hq, one, real⟩ : ∃ q, IsComplexTest q ∧ q 0 = 1 ∧ ∀ u, conj (q u) = q u :=
    ⟨_, .of_bump default, by simp [ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_self (ContDiffBump.rIn_pos _).le)], by simp⟩
  obtain ⟨R, R0, hR⟩ := bounded.exists_pos_norm_le
  let h : ℝ → ℂ := A.indicator 1
  have measurable : Measurable h := measurable_one.indicator hA
  have hh : Integrable h := (integrable_indicator_iff hA).2 (integrableOn_const bounded.measure_lt_top.ne)
  have smooth : ContDiff ℝ ∞ (𝓕 h) := Real.contDiff_fourier fun n _ => (hh.norm.const_mul (R ^ n)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun v => by
      by_cases mem : v ∈ A
      · grw [Real.norm_of_nonneg (by positivity), hR v mem]
      · simp [h, mem])
  let g (n : ℕ) : ℝ → ℂ := (fun u => 𝓕 h (-u)) * fun u => q (u / (n + 1))
  have eq (n : ℕ) (t : ℝ) : 𝓕 (g n) t = ∫ y, h (t - y / (n + 1)) * 𝓕 q y := by
    have pos : (0 : ℝ) < n + 1 := by positivity
    have := Measure.integral_comp_div (fun s => h (t - s) * 𝓕 q ((n + 1) * s)) (n + 1)
    simp only [mul_div_cancel₀ _ pos.ne'] at this
    simp only [g, this, fourier_inverse_mul hh (hq.comp_div pos.ne'), fourier_comp_div _ pos, abs_of_pos pos, real_smul,
      mul_left_comm (h _), integral_const_mul]
  refine ⟨g, fun n => ⟨(hq.comp_div (by positivity)).mul_left (smooth.comp contDiff_neg), fun even => ?_⟩,
    ⟨(∫ y, (1 + |y|) ^ 4 * ‖𝓕 q y‖) * (1 + R) ^ 4, by positivity, fun n t => ?_⟩, fun t ht => ?_⟩
  · have : adj h = h := funext fun u => by
      have : -u ∈ A ↔ u ∈ A := Set.ext_iff.1 even u
      by_cases mem : u ∈ A <;> simp [adj, h, this, mem]
    ext u
    simp [g, real, ← fourier_adj, this]
  · rw [eq, ← integral_mul_const, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((hq.integrable_pow_mul 4).mul_const _).mul_const _) (.of_forall fun y => ?_)
    by_cases mem : t - y / (n + 1) ∈ A
    · have small : |y / (n + 1)| ≤ |y| := by
        rw [abs_div, abs_of_pos (n.cast_add_one_pos (α := ℝ))]
        exact div_le_self (abs_nonneg y) (by simp)
      have : 1 + |t| ≤ (1 + |y|) * (1 + R) := by nlinarith [(abs_sub_abs_le_abs_sub _ _).trans (hR _ mem), abs_nonneg y]
      rw [show h _ = 1 from indicator_of_mem mem _, one_mul, le_mul_inv_iff₀ (by positivity)]
      grw [this]
      exact le_of_eq (by ring)
    · rw [show h _ = 0 from indicator_of_notMem mem _, zero_mul, norm_zero]
      positivity
  · rw [← mul_one (A.indicator 1 t), ← one, ← hq.integral_fourier, ← integral_const_mul]
    simp only [eq]
    have := hq.continuous_fourier.measurable
    refine tendsto_integral_of_dominated_convergence _ (fun n => Measurable.aestronglyMeasurable (by fun_prop))
      hq.integrable_fourier.norm (fun n => .of_forall fun y => ?_) (.of_forall fun y => .mul_const _ ?_)
    · exact (norm_mul_le_of_le (norm_indicator_le_norm_self _ _) le_rfl).trans (by simp)
    · refine (continuous_one.continuousOn.continuousAt_indicator ht).tendsto.comp ?_
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul y).const_sub t

section

variable (hZ : Tempered Z) (eq : ∀ {g}, IsComplexTest g → T g = ∫ t, 𝓕 g t ∂Z) {c : ℝ}
include hZ eq

theorem exists_nat_of_null_frontier (hA : MeasurableSet A) (bounded : Bornology.IsBounded A) (null : Z (frontier A) = 0)
    (theta : ∀ g, IsComplexTest g → (-A = A → star g = g) → ∀ k, 0 ≤ elementary (fun l => (T (squarePower g l)).re / c) k) :
    ∃ n : ℕ, Z.real A / c = n := by
  obtain ⟨g, hg, ⟨C, C0, bound⟩, limit⟩ := exists_tendsto_indicator hA bounded
  refine Weil.exists_nat_of_elementary_nonneg fun k =>
    ge_of_tendsto' (x := atTop) (Weil.tendsto_elementary (fun l => .div_const ?_ c) k) fun n => theta _ (hg n).1 (hg n).2 k
  simp only [eq ((hg _).1.squarePower _), (hg _).1.fourier_squarePower, integral_complex_ofReal, ofReal_re,
    ← integral_indicator_one hA]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ((hg n).1.continuous_fourier.norm.pow _).aestronglyMeasurable)
    (hZ.const_mul (C ^ (2 * l + 2))) (fun n => .of_forall fun t => ?_) ?_
  · grw [norm_pow, norm_norm, bound, mul_pow]
    gcongr _ * ?_
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))) (by simp)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with t ht
    convert (limit t ht).norm.pow (2 * l + 2)
    by_cases mem : t ∈ A <;> simp [mem]

theorem exists_nat_of_isCompact (hc : c ≠ 0) (hS : IsCompact S)
    (theta : ∀ g, IsComplexTest g → (-S = S → star g = g) → ∀ k, 0 ≤ elementary (fun l => (T (squarePower g l)).re / c) k) :
    (∃ n : ℕ, Z.real S / c = n) ∧ ∃ r > 0, ∀ᵐ s ∂Z, s ∈ thickening r S → s ∈ S := by
  have := hZ.isFiniteMeasureOnCompacts
  have finite (r) : Z (thickening r S) ≠ ⊤ := hS.isBounded.thickening.measure_lt_top.ne
  obtain ⟨r, small, hr⟩ := exists_null_frontiers_thickening Z S
  have nat (i) := exists_nat_of_null_frontier hZ eq isOpen_thickening.measurableSet hS.isBounded.thickening (hr i).2
    fun g hg real => theta g hg fun even => real (by rw [neg_thickening, even])
  choose n hn using nat
  have limit : Tendsto (fun i => (n i : ℝ)) atTop (𝓝 (Z.real S / c)) :=
    (((ENNReal.tendsto_toReal hS.measure_ne_top).comp ((tendsto_measure_thickening_of_isClosed ⟨1, one_pos, finite 1⟩ hS.isClosed).comp
      (tendsto_nhdsWithin_iff.2 ⟨small, .of_forall fun i => (hr i).1⟩))).div_const c).congr hn
  obtain ⟨m, hm⟩ := Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto limit (.of_forall fun i => ⟨_, rfl⟩)
  rw [← hm] at limit
  obtain ⟨i, rfl⟩ := (tendsto_pure.1 (nhds_discrete ℕ ▸ (Nat.isClosedEmbedding_coe_real.tendsto_nhds_iff (g := n)).2 limit)).exists
  refine ⟨⟨_, hm.symm⟩, r i, (hr i).1, (ae_eq_of_subset_of_measure_ge (self_subset_thickening (hr i).1 S) ?_
    hS.measurableSet.nullMeasurableSet (finite _)).symm.le⟩
  exact ((measureReal_eq_measureReal_iff (finite _) hS.measure_ne_top).1 ((div_left_inj' hc).1 ((hn i).trans hm))).le

end

theorem HasOrderOne.hasSpectrum_of_complex (hT : HasOrderOne T) (positive : ∀ {q}, IsConvSquare q → T q = ‖T q‖)
    (theta : ∀ g, IsComplexTest g → ∀ k, 0 ≤ elementary (fun l => (T (squarePower g l)).re) k) : HasSpectrum T := by
  obtain ⟨Z, hZ, eq⟩ := hT.exists_measure positive
  have point (t : ℝ) := exists_nat_of_isCompact hZ eq one_ne_zero (isCompact_singleton (x := t)) fun g hg _ => by
    simpa using theta g hg
  exact ⟨Z, ⟨hZ, fun t => by simpa using (point t).1, fun t => by simpa using (point t).2⟩, eq⟩

theorem HasOrderOne.hasSpectrum_of_real (hT : HasOrderOne T) (positive : ∀ {q}, IsConvSquare q → T q = ‖T q‖)
    (real : ∀ {g}, IsComplexTest g → T (star g) = conj (T g))
    (theta : ∀ g, IsComplexTest g → star g = g → ∀ k, 0 ≤ elementary (fun l => (T (squarePower g l)).re / 2) k) :
    HasSpectrum T := by
  obtain ⟨Z, hZ, even, eq⟩ : ∃ Z, Tempered Z ∧ (∀ t, Z {-t} = Z {t}) ∧ ∀ {g}, IsComplexTest g → T g = ∫ t, 𝓕 g t ∂Z := by
    obtain ⟨Z, hZ, eq⟩ := hT.exists_measure positive
    have hN : Tempered Z.neg := measurableEmbedding_neg.integrable_map_iff.2 (hZ.congr (.of_forall fun t => by simp))
    refine ⟨(2⁻¹ : NNReal) • (Z + Z.neg), (hZ.add_measure hN).smul_measure_nnreal, fun t => by simp [add_comm], fun {g} hg => ?_⟩
    have : T g = ∫ t, 𝓕 g t ∂Z.neg := by
      rw [← conj_conj (T g), ← real hg, eq hg.star, ← integral_conj, Measure.neg, measurableEmbedding_neg.integral_map]
      congr with t
      simp only [fourier_eq_integral_wave_mul, ← integral_conj, map_mul, conj_realLineCharacter]
      simp [realLineCharacter]
    rw [integral_smul_nnreal_measure, integral_add_measure (hZ.integrable_fourier hg) (hN.integrable_fourier hg), ← this, ← eq hg]
    simp [NNReal.smul_def]
    ring
  have := hZ.isFiniteMeasureOnCompacts
  have pair (t : ℝ) := exists_nat_of_isCompact hZ eq two_ne_zero (toFinite {t, -t}).isCompact
    fun g hg h => theta g hg (h (by simp [pair_comm]))
  refine ⟨Z, ⟨hZ, fun t => ?_, fun t => ?_⟩, eq⟩ <;> obtain ⟨⟨n, hn⟩, r, pos, hr⟩ := pair t <;> by_cases h : -t = t
  · rw [h, pair_eq_singleton] at hn
    exact ⟨2 * n, by push_cast; linarith⟩
  · rw [insert_eq, measureReal_union (disjoint_singleton.2 (Ne.symm h)) (.singleton _) measure_singleton_lt_top.ne
      measure_singleton_lt_top.ne, measureReal_def Z {-t}, even, ← measureReal_def] at hn
    exact ⟨n, by linarith⟩
  · exact ⟨r, pos, by simpa [h] using hr⟩
  · refine ⟨min r (dist (-t) t), lt_min pos (dist_pos.2 h), hr.mono fun s hs near => ?_⟩
    rw [lt_min_iff] at near
    exact (hs (mem_thickening_iff.2 ⟨t, by simp, near.1⟩)).resolve_right fun h => near.2.ne (by rw [mem_singleton_iff.1 h])

end FontaineMazurTheory.Zeros.Spectrum
