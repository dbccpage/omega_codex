import Gln.Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian

open Filter Topology CatZeroCone MeasureTheory MetricLattice Set
open Real (exp log)
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Window

variable {L : Type*} [CompleteMetricLattice L] {x y f : RealFiltration L}

theorem law_eq_of_coneAdd_eq (h : x ∔ f = y ∔ f) : x.law = y.law := by
  have key (x : RealFiltration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧ x.law = ν.map (fun p => p.1 - p.2) ∧ ν univ = .ofReal (val (⊤ : L)) ∧
      ∀ a b, ν (Ici a ×ˢ Ici b) = .ofReal (val ((x ∔ f).step a ⊓ f.step b)) := by
    obtain ⟨Ω, _, μ, J, X, Y, hx, hf⟩ := exists_jointLaw x f
    have := J.isFiniteMeasure
    have meas := (hx.coneAdd hf).measurable.prodMk hf.measurable
    refine ⟨μ.map fun ω => (X ω + Y ω, Y ω), inferInstance, ?_, (Measure.map_apply meas .univ).trans (J.measure_eq J.top), fun a b =>
      (Measure.map_apply meas (measurableSet_Ici.prod measurableSet_Ici)).trans (((hx.coneAdd hf).step a).inf (hf.step b)).measure_eq⟩
    rw [Measure.map_map (by fun_prop) meas, hx.law_eq]
    simp [Function.comp_def]
  obtain ⟨ν, _, e, total, box⟩ := key x
  obtain ⟨ν', _, e', total', box'⟩ := key y
  have gen := (borel_eq_generateFrom_Ici ℝ).symm
  have span : IsCountablySpanning (range (Ici : ℝ → _)) :=
    ⟨fun n => Ici (-n), fun _ => ⟨_, rfl⟩, iUnion_eq_univ_iff.2 fun a => (exists_nat_ge (-a)).imp fun _ h => mem_Ici.2 (neg_le.1 h)⟩
  rw [e, e', ext_of_generate_finite _ (generateFrom_eq_prod gen gen span span).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (total.trans total'.symm)]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  rw [box, box', h]

def moment (x : RealFiltration L) (t : ℝ) : ℝ := ∫ a, exp (t * a) ∂x.law

theorem moment_conv (h : f.law = x.law.conv y.law) (t : ℝ) : moment f t = moment x t * moment y t := by
  rw [moment, h, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  exact integral_prod_mul (exp <| t * ·) (exp <| t * ·)

theorem moment_smul (c : ℝ≥0) (t : ℝ) : moment (c • x) t = moment x (t * c) := by
  rw [moment, RealFiltration.law_smul, integral_map (by fun_prop) (by fun_prop)]
  simp only [moment, mul_assoc]

theorem moment_of_tails [IsProbabilityMeasure x.law] {C t : ℝ} (ht : |t| ≤ 1 / 2)
    (le : ∀ r, |layerCakeIntegrand val x.step r| ≤ exp (C - |r|)) : moment x t ≠ 0 ∧ moment x t ≤ 1 + 16 * exp C := by
  have bound (a : ℝ) : ‖exp (t * a) * t * layerCakeIntegrand val x.step a‖ ≤ 4 * exp C * (1 + a ^ 2)⁻¹ := by
    have : (1 + a ^ 2) / 8 ≤ exp (|a| / 2) := by linarith [Real.quadratic_le_exp_of_nonneg (x := |a| / 2) (by positivity), abs_nonneg a, sq_abs a]
    calc _ ≤ exp (1 / 2 * |a|) * (1 / 2) * exp (C - |a|) := by
          simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
          grw [le, le_abs_self (t * a), abs_mul]; gcongr
      _ = exp C / exp (|a| / 2) * (1 / 2) := by rw [mul_right_comm, ← Real.exp_add, ← Real.exp_sub]; ring_nf
      _ ≤ _ := by grw [← this]; exact le_of_eq (by field_simp; ring)
  have major := integrable_inv_one_add_sq.const_mul (4 * exp C)
  obtain ⟨int, eq⟩ := x.integral_primitive_law (w := fun a => exp (t * a) * t) (by fun_prop)
    (major.mono' (AEStronglyMeasurable.mul (by fun_prop) x.integrable_layerCakeIntegrand_val.1) (.of_forall bound))
  have primitive (b : ℝ) : ∫ a in 0..b, exp (t * a) * t = exp (t * b) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => (hasDerivAt_const_mul t).exp) (Continuous.intervalIntegrable (by fun_prop) ..)]
    simp
  simp only [primitive] at int eq
  replace int := integrable_add_const_iff.1 int
  have := (Real.le_norm_self _).trans (norm_integral_le_of_norm_le major (.of_forall bound))
  rw [← eq, integral_sub int (integrable_const _), integral_const_mul, integral_univ_inv_one_add_sq] at this
  grw [Real.pi_le_four] at this
  exact ⟨(integral_exp_pos int).ne', by simp at this; rw [moment]; linarith⟩

theorem abs_exp_sub_le {y z θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (le : |y| ≤ θ * |z|) :
    |exp y - (1 + y + y ^ 2 / 2)| ≤ 16 * θ ^ 3 * (exp (2 * z) + exp (-(2 * z)) - 2) := by
  wlog hz : 0 ≤ z
  · simpa [add_comm (exp (2 * z))] using this (z := -z) θ0 θ1 (by simpa) (by linarith)
  rw [abs_of_nonneg hz] at le
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp y 3
  rw [show Complex.exp y - _ = (exp y - (1 + y + y ^ 2 / 2) : ℝ) by simp [Finset.sum_range_succ]] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  have q := Real.quadratic_le_exp_of_nonneg (x := z / 2) (by positivity)
  have e : exp z = exp (z / 2) * exp (z / 2) := by rw [← Real.exp_add, add_halves]
  have low {s} (hs : s ≤ exp (z / 2) - 1) : exp (z / 2) * s ≤ exp z - exp (-z) := by
    grw [hs, show -z ≤ z / 2 by linarith]; linarith
  calc _ ≤ (θ * z) ^ 3 * exp z := h.trans (by gcongr; nlinarith)
    _ = 16 * θ ^ 3 * (exp (z / 2) * (z / 2) * (exp (z / 2) * (z ^ 2 / 8))) := by rw [e]; ring
    _ ≤ 16 * θ ^ 3 * ((exp z - exp (-z)) * (exp z - exp (-z))) := by
      gcongr _ * (?_ * ?_)
      exacts [by simpa, low (by nlinarith), low (by linarith)]
    _ = _ := by simp only [two_mul, Real.exp_neg, Real.exp_add]; field_simp; ring

theorem moment_bounds [IsProbabilityMeasure x.law] (mean : x.mean = 0) (ne : ∀ t, moment x t ≠ 0) (t : ℝ) :
    1 ≤ moment x t ∧ (∀ η > 0, moment x t ≤ 1 + t ^ 2 / (4 * η) * ‖x‖ ^ 2 + η * moment x (2 * t)) ∧
    ∀ T > 0, |t| ≤ T → |moment x t - (1 + t ^ 2 / 2 * ‖x‖ ^ 2)| ≤ 16 * (|t| / T) ^ 3 * (moment x (2 * T) + moment x (-(2 * T)) - 2) := by
  have int (t) := Integrable.of_integral_ne_zero (ne t)
  have i1 := x.memLp_law.integrable one_le_two
  have i2 := x.memLp_law.integrable_sq
  have poly (p q : ℝ) : Integrable (fun a => 1 + p * a + q * a ^ 2) x.law := ((integrable_const _).add (i1.const_mul p)).add (i2.const_mul q)
  have value (p q : ℝ) : ∫ a, (1 + p * a + q * a ^ 2) ∂x.law = 1 + q * ‖x‖ ^ 2 := by
    rw [integral_add (by simpa using poly p 0) (i2.const_mul q), integral_add (integrable_const _) (i1.const_mul p), integral_const_mul,
      integral_const_mul, x.integral_law, x.integral_sq_law, mean]
    simp
  refine ⟨?_, fun η hη => ?_, fun T hT le => ?_⟩
  · exact (integral_mono (poly t 0) (int t) fun a => by linarith [Real.add_one_le_exp (t * a)]).trans_eq' (by rw [value]; ring)
  · rw [← value 0, moment, moment, ← integral_const_mul, ← integral_add (poly ..) ((int _).const_mul _)]
    refine integral_mono (int t) ((poly ..).add ((int _).const_mul _)) fun a => ?_
    have := Real.one_sub_le_exp_neg (t * a)
    simp only [mul_assoc, two_mul (t * a), Real.exp_add, Real.exp_neg] at this ⊢
    have pos := Real.exp_pos (t * a)
    generalize exp (t * a) = e at *
    field_simp at this ⊢
    nlinarith [sq_nonneg (t * a - 2 * η * e)]
  rw [← value t, moment, ← integral_sub (int t) (poly ..), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((((int (2 * T)).add (int (-(2 * T)))).sub (integrable_const 2)).const_mul (16 * (|t| / T) ^ 3))
    (.of_forall fun a => ?_)).trans_eq ?_
  · have := abs_exp_sub_le (y := t * a) (z := T * a) (by positivity) (div_le_one_of_le₀ le hT.le)
      (by rw [abs_mul, abs_mul, abs_of_pos hT, ← mul_assoc, div_mul_cancel₀ _ hT.ne'])
    simpa [mul_assoc, mul_pow, mul_div_right_comm] using this
  · rw [integral_const_mul, integral_sub' ((int _).add (int _)) (integrable_const _), integral_add' (int _) (int _)]
    simp [moment]

theorem isGaussian_of_divisible (one : CompleteMetricLattice.mass L = 1) {x : ℝ → ℝ → RealFiltration L} {A B C C' : ℝ}
    (normal : ∀ u v, A ≤ u → u ≤ v → v ≤ B → (x u v).mean = 0 ∧ ‖x u v‖ ^ 2 = v - u)
    (conv : ∀ u v w, A ≤ u → u ≤ v → v ≤ w → w ≤ B → (x u w).law = (x u v).law.conv (x v w).law)
    (tails : ∀ t, moment (x A B) t ≠ 0 ∧ moment (x A B) t ≤ exp (C * t ^ 2 + C')) {w : ℝ} (hA : A ≤ w) (hB : w ≤ B) : (x A w).IsGaussian := by
  have prob (x : RealFiltration L) := x.isProbabilityMeasure_law one
  have three {u v} (h1 : A ≤ u) (h2 : u ≤ v) (h3 : v ≤ B) (t) : moment (x A B) t = moment (x A u) t * moment (x u v) t * moment (x v B) t := by
    rw [moment_conv (conv A v B le_rfl (h1.trans h2) h3 le_rfl), moment_conv (conv A u v le_rfl h1 h2 h3)]
  have ne {u v} (h1 : A ≤ u) (h2 : u ≤ v) (h3 : v ≤ B) (t) : moment (x u v) t ≠ 0 := fun h => (tails t).1 (by simp [three h1 h2 h3, h])
  have bounds {u v} (h1 h2 h3) := moment_bounds (normal u v h1 h2 h3).1 (ne h1 h2 h3)
  have upper {u v} (h1 : A ≤ u) (h2 : u ≤ v) (h3 : v ≤ B) (t) : moment (x u v) t ≤ exp (C * t ^ 2 + C') := by
    have := (bounds h1 h2 h3 t).1
    have h := (bounds le_rfl h1 (h2.trans h3) t).1
    grw [← (tails t).2, three h1 h2 h3, ← (bounds (h1.trans h2) h3 le_rfl t).1, ← h, mul_one, one_mul]
  let K (u v t) := log (moment (x u v) t)
  have near (t) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, A ≤ u → u ≤ v → v ≤ B → v - u ≤ δ →
      K u v t ≤ moment (x u v) t - 1 ∧ moment (x u v) t - 1 ≤ (1 + ε) * K u v t := by
    obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt (half_pos hε) (exp (C * (2 * t) ^ 2 + C'))
    obtain ⟨δ, hδ, lt'⟩ := exists_pos_mul_lt (half_pos hε) (t ^ 2 / (4 * η))
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' mem u v h1 h2 h3 thin
    obtain ⟨b1, b2, -⟩ := bounds h1 h2 h3 t
    have pos := one_pos.trans_le b1
    have le : moment (x u v) t ≤ 1 + ε := by grw [b2 η hη, (normal u v h1 h2 h3).2, thin, mem.2, upper h1 h2 h3]; linarith
    refine ⟨Real.log_le_sub_one_of_pos pos, le_trans ?_ (mul_le_mul_of_nonneg_right le (Real.log_nonneg b1))⟩
    simp only [K]
    grw [← Real.one_sub_inv_le_log_of_pos pos, mul_sub, mul_one, mul_inv_cancel₀ pos.ne']
  have main (t T : ℝ) (hT : 0 < T) (le : |t| ≤ T) :
      |K A w t - (w - A) * t ^ 2 / 2| ≤ T⁻¹ * K A w t + 32 * (|t| / T) ^ 3 * (K A w (2 * T) + K A w (-(2 * T))) := by
    obtain ⟨δ, hδ : 0 < δ, n1, n2, n3⟩ := (eventually_mem_nhdsWithin.and ((near t (inv_pos.2 hT)).and ((near (2 * T) one_pos).and (near (-(2 * T)) one_pos)))).exists
    have thin {u v} (h1 : A ≤ u) (h2 : u ≤ v) (h3 : v ≤ B) (h4 : v - u ≤ δ) :
        |K u v t - (v - u) * t ^ 2 / 2| ≤ T⁻¹ * K u v t + 32 * (|t| / T) ^ 3 * (K u v (2 * T) + K u v (-(2 * T))) := by
      have b := (bounds h1 h2 h3 t).2.2 T hT le
      grw [(normal u v h1 h2 h3).2, sub_le_iff_le_add.1 (n2 u v h1 h2 h3 h4).2, sub_le_iff_le_add.1 (n3 u v h1 h2 h3 h4).2, abs_le] at b
      obtain ⟨_, _⟩ := n1 u v h1 h2 h3 h4
      exact abs_le.2 ⟨by linarith [b.1], by linarith [b.2]⟩
    obtain ⟨n, short⟩ := Archimedean.arch (w - A) hδ
    induction n generalizing w with
    | zero => exact thin le_rfl hA hB (short.trans (by simpa using hδ.le))
    | succ n ih =>
      obtain h | h := le_total (w - A) δ
      · exact thin le_rfl hA hB h
      have h1 : A ≤ w - δ := by linarith
      have h2 : w - δ ≤ w := by linarith
      have add (t) : K A w t = K A (w - δ) t + K (w - δ) w t := by
        simp only [K, moment_conv (conv _ _ _ le_rfl h1 h2 hB), Real.log_mul (ne le_rfl h1 (h2.trans hB) t) (ne h1 h2 hB t)]
      obtain ⟨_, _⟩ := abs_le.1 (ih h1 (h2.trans hB) (by rw [succ_nsmul] at short; linarith))
      obtain ⟨_, _⟩ := abs_le.1 (thin h1 h2 hB (by simp))
      simp only [add]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have pos (t) := one_pos.trans_le (bounds le_rfl hA hB t).1
  refine RealFiltration.isGaussian_of_law_eq (Measure.map_id.symm.trans
    (JointLaw.map_eq_gaussianReal_of_mgf measurable_id (sub_nonneg.2 hA) fun t => (Real.exp_log (pos t)).symm.trans (congrArg exp ?_)))
  rw [zero_mul, zero_add, ← sub_eq_zero, ← abs_nonpos_iff]
  refine ge_of_tendsto ((Continuous.tendsto' (f := fun e : ℝ => e * K A w t + 64 * |t| ^ 3 * (4 * C * e + C' * e ^ 3))
    (by fun_prop) 0 0 (by simp)).comp tendsto_inv_atTop_zero) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop |t|] with T hT le
  have bound (t) : K A w t ≤ _ := (Real.log_le_iff_le_exp (pos t)).2 (upper le_rfl hA hB t)
  refine (main t T hT le).trans ?_
  grw [bound (2 * T), bound (-(2 * T)), Function.comp_apply]
  exact le_of_eq (by field_simp; ring)

end FontaineMazurTheory.Window
