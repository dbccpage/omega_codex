import Gln.GaussianModel.Foundations.Motives.PolynomialValues.CodesAsValues
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values GaussianFoundations.Flag
open Integers (placesOver PrimePlace primesIn window locDist HoldsForMostPlaces mem_primesIn)
open Rules (mass)
open scoped ENNReal

namespace Values
section
variable {L : Lin} [Ranked L] (X Y : L.Sub Unit)

def centred : L.SubspaceFlag := (ind X).shift (-rk X)

theorem centred_apply (t) : centred X t = if t + rk X ≤ 0 then ⊤ else if t + rk X ≤ 1 then X else ⊥ := by rw [centred, shift_apply, ind_apply, sub_neg_eq_add]

theorem lawSupportedIn_centred : (centred X).LawSupportedIn (Icc (-1) 1) := lawSupportedIn_Icc_iff.2 ⟨by simp [centred_apply, rk_le_one], fun t l => by
  rw [centred_apply, ite_eq_right, ite_eq_right] <;> linarith [rk_nonneg X]⟩

theorem dist_centred : dist (centred X) (centred Y) ≤ 2 * dist X Y := by
  have s (y : L.SubspaceFlag) {a b} (l : a ≤ b) : dist (y.shift a) (y.shift b) = |a - b| := by
    rw [Flag.dist_of_le fun t => by simpa using y.antitone (sub_le_sub_left l t)]; simp [abs_of_nonpos, l]
  have e : dist (ind X) (ind Y) = dist X Y := by
    rw [dist_eq_inf, show ind X ⊓ ind Y = ind (X ⊓ Y) from Flag.ext fun t => by simp only [Flag.inf_apply, ind_apply]; split_ifs <;> simp, dist_eq_rk X]
    simp only [mean_ind]; linarith [rk_sup_add_inf X Y]
  grw [centred, centred, dist_triangle _ ((ind Y).shift (-rk X)), dist_shift, e, two_mul, add_le_add_iff_left, ← abs_rk_sub_le X Y]
  rcases le_total (-rk X) (-rk Y) with l | l
  exacts [by rw [s _ l, neg_sub_neg, abs_sub_comm], by rw [dist_comm, s _ l, neg_sub_neg]]

theorem sq_norm_centred : ‖centred X‖ ^ 2 ≤ 1 := by
  rw [centred, norm_shift_sq, ← pair_self, pair_ind]; simp; nlinarith [rk_le_one X, rk_nonneg X]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {X : L.Sub Unit}

theorem isMark_centred (o : On C.sitesᶜ X) : C.IsMark 1 (centred X) :=
  ⟨lawSupportedIn_centred X, by simp [centred], fun t => by rw [centred_apply]; split_ifs <;> simp [o]⟩

theorem exists_off (o : On C.sitesᶜ X) {Y} (b : Bdl Y) : ∃ Y', Bdl Y' ∧ On C.sitesᶜ Y' ∧ dist Y' X = dist Y X ∧ ht Y' = ht Y := by
  obtain ⟨S, s, cS, o⟩ := On.exists_countable o
  obtain ⟨T, cT, d, k⟩ := exists_on_union S Y
  obtain ⟨g, fix, off⟩ := exists_copy cS cT C.countable d
  exact ⟨perm g Y, by simpa, On.mono (On.copy k fix) (union_subset s off.subset_compl_left), by rw [← (perm g).dist_eq Y, On.fixed o fix], ht_perm g b⟩

theorem rampDist₁_centred [RampLaws L] {v : L.Place} {a b : ℝ} (r : RegularPlace v) (p : 0 < a) (l : 4 * a ≤ b) (X Y : L.Sub Unit) :
    rampDist₁ v a (centred X) (centred Y) ≤ 4 * locDist v b X Y := by
  have q : 0 < b := by linarith
  have e X : (centred X).map (redMap v b) = centred (redAt v b X) := Flag.ext fun t => by simp [centred_apply, apply_ite (redAt v b ·), Spec.rk_eq]
  grw [rampDist₁_le_reduced r (lawSupportedIn_centred X) (lawSupportedIn_centred Y) p q (by linarith), ← flagDist, r.flagDist_eq q, e, e, dist_centred, r.locDist_eq q]
  linarith

theorem exists_place (C : Curve D Z) {Q : PrimePlace L → Prop} (h : HoldsForMostPlaces D Q) {U : Set Z} (o : IsOpen U) {u} (m : u ∈ U) :
    ∀ᶠ t in atTop, ∃ ω, Q ω ∧ LiesOver D ω.1 ω.2 ∧ Z.real (-t) * C.frob ω ∈ U := by
  obtain ⟨f, one, zero, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := u))
    (o.inter ((isOpen_Ioo (a := Z.pos u - 1) (b := Z.pos u + 1)).preimage Z.continuous_pos)).isClosed_compl (by simpa)
  have p : 0 < ∫ z, f z := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero c (fun z => (b z).1) (x := u) (by simp [one rfl])
  filter_upwards [((h 2).comp (tendsto_atTop_add_const_right _ (Z.pos u - 1) tendsto_id)).eventually_lt
    (ENNReal.tendsto_ofReal (C.equidistributed f f.continuous c)) (by simpa)] with t l
  by_contra! n
  have k ω (h : f (Z.real (-t) * C.frob ω) ≠ 0) : (LiesOver D ω.1 ω.2 → ¬Q ω) ∧ Real.log ω.1 ∈ Ico (t + (Z.pos u - 1)) (t + (Z.pos u - 1) + 2) := by
    obtain ⟨a, b, c⟩ := not_not.1 (mt (@zero _) h)
    simp only [Z.pos_mul, Z.pos_real, C.pos_frob] at b c
    exact ⟨fun r q => n ω q r a, by linarith, by linarith⟩
  refine l.not_ge ?_
  rw [Function.comp, Integers.window_apply, tsum_eq_sum (s := primesIn 2 (t + (Z.pos u - 1))) fun p m => ?_]
  · refine (Finset.le_sum_of_subadditive _ (by simp) (fun _ _ => ENNReal.ofReal_add_le) ..).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right ((integral_le_measure (s := {v | f (Z.real (-t) * C.frob (p, v)) ≠ 0}) (fun _ _ => (b _).2) fun v q => (not_not.1 q).le).trans
      (measure_mono_ae ((ae_liesOver D p).mono fun v r h => (k _ h).1 r))) _
  · have this v : f (Z.real (-t) * C.frob (p, v)) = 0 := not_not.1 fun h => m (mem_primesIn.2 (k _ h).2)
    simp [this]

omit [Sheaves L] [Places L] in
theorem dist_middle_le {X : ℝ → L.Sub Unit} (a : Antitone X) (Y) {r : ℝ} (p : 0 ≤ r) (t) : r * dist (X t) Y ≤ ∫ τ in t - r..t + r, dist (X τ) Y := by
  have i {s t : ℝ} (l : s ≤ t) := intervalIntegrable_dist l (a.antitoneOn _) (antitoneOn_const (c := Y))
  have ⟨l, l'⟩ := And.intro (sub_le_self t p) (le_add_of_nonneg_right (a := t) p)
  grw [← intervalIntegral.integral_add_adjacent_intervals (i l) (i l'),
    ← intervalIntegral.integral_mono_on (f := fun _ => exc (X t) Y) l (by simp) (i l) fun _ m => (excess_mono₃ (a m.2) le_rfl).trans (excess_le_dist₂ ..),
    ← intervalIntegral.integral_mono_on (f := fun _ => exc Y (X t)) l' (by simp) (i l') fun _ m => (excess_mono₃ le_rfl (a m.1)).trans ((excess_le_dist₂ ..).trans_eq (dist_comm ..))]
  simp [dist_eq_excess_add_excess, mul_add]

end Values

namespace IsCode
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {x : Z → L.Sub Unit} {η : ℝ}
  (c : IsCode D C.frob x)
include c

theorem exists_bdl_approx_ht_le_mul_exp (o : ∀ z, On C.sitesᶜ (x z)) (p : 0 < η) : ∃ A, ∀ z, ∃ X, Bdl X ∧ On C.sitesᶜ X ∧ dist X (x z) ≤ η ∧ ht X ≤ A * Z.exp z :=
  (c.cheap η p).imp fun _ k z => have ⟨_, b, d, h⟩ := k z; (exists_off (o z) b).imp fun _ e => ⟨e.1, e.2.1, e.2.2.1.trans_le d, e.2.2.2.trans_le h⟩

theorem fades (o : ∀ z, On C.sitesᶜ (x z)) : C.IsAsymptoticallyHeightZero₂ fun z => centred (x z) := by
  refine ⟨(LipschitzWith.of_dist_le_mul (K := 2) dist_centred).uniformContinuous.comp c.1, fun z η p => ?_⟩
  obtain ⟨A, k⟩ := c.exists_bdl_approx_ht_le_mul_exp o (half_pos p)
  filter_upwards [((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Z.exp z)).const_mul A).eventually_le_const (u := η) (by simpa)] with t l
  obtain ⟨X, b, o, d, h⟩ := k (z * Z.real (-t))
  rw [Z.exp_mul, Z.exp_real] at h
  exact ⟨_, isMark_centred o, (dist_centred ..).trans (by linarith), fun τ => by rw [centred_apply]; split_ifs <;> simp [p.le, b, h.trans l]⟩

theorem rk_eq (z z') : rk (x z) = rk (x z') := by
  suffices ∀ z, Tendsto (fun t => rk (x (Z.real (-t)))) atTop (𝓝 (rk (x z))) from tendsto_nhds_unique (this z) (this z')
  refine fun z => Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨h, q, cr⟩ := c.crosses _ (half_pos p)
  obtain ⟨r, r0, uc⟩ := Metric.uniformContinuous_iff.1 c.1 _ (half_pos p)
  filter_upwards [exists_place C (cr z) Metric.isOpen_ball (Metric.mem_ball_self (x := z) r0)] with t ⟨ω, d, o, m⟩
  rw [Metric.mem_ball, ← dist_mul_right _ _ (C.frob ω)⁻¹, mul_inv_cancel_right] at m
  rw [Integers.thickDist, o.regular.locDist_eq (mul_pos (mul_pos q (Z.exp_pos z)) (mul_pos (Integers.weight_pos _) o.1)), dist_comm] at d
  replace d := (abs_rk_sub_le ..).trans d
  rw [Spec.rk_eq, Spec.rk_eq] at d
  exact (abs_sub_le _ (rk (x (z * (C.frob ω)⁻¹))) _).trans_lt (by linarith [(abs_rk_sub_le ..).trans_lt (uc m)])

variable [Averages L] [PrimeWeights]

theorem eventually_matches (o : ∀ z, On C.sitesᶜ (x z)) (p : 0 < η) : ∃ h > 0, ∀ z, ∀ ℓ > 0, ∀ᶠ t in atTop, ∀ s ∈ Ioc 0 (Z.exp z),
    C.Matches (fun z => centred (x z)) z (primeWeightsAtThickness h (primesIn ℓ t)) s (η * (ℓ * h)) fun _ => centred (x z) := by
  obtain ⟨h, q, cr⟩ := c.crosses (η / 8) (by positivity)
  refine ⟨h / 4, by positivity, fun z ℓ hℓ => ?_⟩
  filter_upwards [(((PrimeWeights.tendsto_sum hℓ.le).mul_const (η / 2)).add (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (cr z ℓ)).mul_const
    2)).eventually_le_const (u := η * ℓ) (by simp; nlinarith)] with t le s hs
  let B := toMeasurable (window D ℓ t) {ω | ¬Integers.thickDist D ω (h * Z.exp z) (x z) (x (z * (C.frob ω)⁻¹)) ≤ η / 8}
  have i := (integrable_const (μ := loads D (primeWeightsAtThickness (h / 4) (primesIn ℓ t))) (2 : ℝ)).indicator (s := B) (measurableSet_toMeasurable ..)
  refine ⟨.const _, fun _ => isMark_centred (o z), _, (integrable_const (η / 2)).add i, ?_, ae_loads.2 fun p l => (ae_liesOver D p).mono fun v r => ?_⟩
  · rw [integral_add' (integrable_const _) i, integral_const, loads_real_univ fun p => (primeWeightsAtThickness_mem (by positivity) p).1, degree_primeWeightsAtThickness,
      integral_indicator_const _ (measurableSet_toMeasurable ..), loads_primeWeightsAtThickness (by positivity), Measure.real, Measure.smul_apply, measure_toMeasurable]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal_mul _ _ (by positivity : 0 ≤ h / 4), Function.comp_apply] at le ⊢
    linarith [mul_le_mul_of_nonneg_left le q.le]
  by_cases m : (p, v) ∈ B
  · grw [Pi.add_apply, indicator_of_mem m, rampDist₁_le_dist, dist_centred, dist_eq_rk, rk_le_one, ← rk_nonneg]; linarith
  have d := not_not.1 (mt (subset_toMeasurable _ _ ·) m)
  grw [Pi.add_apply, indicator_of_notMem m, rampDist₁_comm, rampDist₁_centred (b := h * Z.exp z * (Real.log p / p * D.ord p v)) r.regular]
  · unfold Integers.thickDist at d; linarith
  · exact mul_pos (mul_pos hs.1 l) r.1
  · have ⟨_, _⟩ := And.intro r.1 (Z.exp_pos z)
    grw [markOrder, hs.2, (primeWeightsAtThickness_mem (by positivity) p).2]; linarith

variable [Averages.Quotients L]

theorem exists_values (o : ∀ z, On C.sitesᶜ (x z)) (p : 0 < η) : ∃ w > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ (T : Finset Z) (A : Finset (Z → ℝ)), (∀ α ∈ A, C.IsPoint ε α) →
    ∃ X, Bdl X ∧ ht X ≤ 1 ∧ ∀ z ∈ T, ∀ α ∈ A, dist (C.K w (Z.shift z α) ⊔ X) (C.K w (Z.shift z α) ⊔ x z) ≤ η * (mass α / w) := by
  obtain ⟨δ, δ0, δ1⟩ := exists_between (by positivity : 0 < min (1 / 4) (η / 2000))
  rw [lt_min_iff] at δ1
  obtain ⟨A, cheap⟩ := c.exists_bdl_approx_ht_le_mul_exp o (by positivity : 0 < δ / 8)
  obtain ⟨n, n1⟩ := exists_nat_gt (max 0 (2 * A / δ ^ 2))
  rw [max_lt_iff, div_lt_iff₀ (by positivity)] at n1
  obtain ⟨n0, n1⟩ := n1
  obtain ⟨h, q, mt⟩ := c.eventually_matches o (by positivity : 0 < 3 * δ ^ 2 / 2)
  have e : n / h * h = n := div_mul_cancel₀ _ q.ne'
  have sm : δ ^ 2 * n ≤ δ * n / 4 ∧ δ * n ≤ n / 4 := by constructor <;> nlinarith [mul_pos δ0 n0]
  refine ⟨3 * n, by simpa using n0, ?_⟩
  filter_upwards [(c.fades o).exists_values (w := 3 * n) q (div_pos n0 q) ⟨δ0, δ1.1.le⟩ (by push_cast; linarith), Ioc_mem_nhdsGT one_pos] with ε k hε T B P
  obtain ⟨t, ⟨b, hb, X, anti, tr, k⟩, mt⟩ := ((k 1 one_pos T B P).and (T.eventually_all.2 fun z _ =>
    (tendsto_atTop_add_const_right _ (Z.pos z) tendsto_id).eventually (mt z _ (div_pos n0 q)))).exists
  refine ⟨X (b * (1 / 2 - rk (x 1))), (tr _).1, (tr _).ht_le zero_le_one, fun z mz α mα => ?_⟩
  obtain ⟨deg, k⟩ := k z mz
  simp only [e, Nat.cast_mul, Nat.cast_ofNat, id, mem_Icc, abs_le] at hb deg k mt
  have b0 : 0 < b := by linarith
  replace mt := mt z mz (Real.exp (-ε / 2 + Z.pos z)) ⟨Real.exp_pos _, Real.exp_le_exp.2 (by linarith [hε.1])⟩
  have hs : Z.exp z ≤ 2 * Real.exp (-ε / 2 + Z.pos z) := by
    rw [Real.exp_add, ← mul_assoc]; exact le_mul_of_one_le_left (Z.exp_pos z).le (by linarith [Real.add_one_le_exp (-ε / 2), hε.2])
  have av y : Avg D (primeWeightsAtThickness h (primesIn (n / h) (t + Z.pos z))) (Real.exp (-ε / 2 + Z.pos z)) fun _ => y :=
    ⟨fun p => (primeWeightsAtThickness_mem q.le p).1, Real.exp_pos _, .const y⟩
  generalize primeWeightsAtThickness h _ = l, Real.exp (-ε / 2 + Z.pos z) = s at *
  replace k := k _ (b • centred (x z)) (by convert mt using 1; ring) ((isMark_centred (o z)).3.smul (isLat_class _) b) (by
    obtain ⟨Y, bY, -, d, hY⟩ := cheap z
    have eh : (centred Y).height = .ofReal (ht Y) := by simp [centred, extendedHeight, bY]
    have A0 := nonneg_of_mul_nonneg_left ((ht_nonneg bY).trans hY) (Z.exp_pos z)
    have h1 : dist (average D l s fun _ => centred Y) (b • centred Y) ≤ 9 / 4 * δ * n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      grw [(av _).dist_smul_sq_le (by simp [eh]) b0.le, sq_norm_centred, eh, ENNReal.toReal_ofReal (ht_nonneg bY),
        (div_le_iff₀ (av 0).2).2 (by grw [hY, hs, mul_assoc] : ht Y ≤ A * 2 * s), sq_le_sq' (by linarith) (by linarith : l.degree - b ≤ 3 / 2 * δ * n), hb.2]
      nlinarith [mul_pos δ0 n0]
    have d' := (dist_centred ..).trans (mul_le_mul_of_nonneg_left d zero_le_two)
    have h2 := (dist_average_le (av (centred Y)) (.const (centred (x z)))).trans
      ((av 0).integral_le (fun _ => rampDist₁_nonneg ..) (.of_forall fun _ => (rampDist₁_le_dist ..).trans d'))
    grw [dist_triangle_left _ _ (average D l s fun _ => centred Y), h2, dist_triangle _ (b • centred Y), h1, Flag.dist_smul _ _ b0.le, d']
    nlinarith) α mα
  have aX := (antitone_const (c := C.K (3 * n) (Z.shift z α))).sup anti
  have mid := dist_middle_le aX (C.K (3 * n) (Z.shift z α) ⊔ x z) (half_pos b0).le (b * (1 / 2 - rk (x z)))
  rw [intervalIntegral.integral_congr_ae (g := fun τ => dist (C.K (3 * n) (Z.shift z α) ⊔ X τ) (C.K (3 * n) (Z.shift z α) ⊔ (b • centred (x z)) τ))
    (.of_forall fun τ m => by
      rw [uIoc_of_le (by linarith)] at m
      rw [Flag.smul_apply _ b0, centred_apply, ite_eq_right, ite_eq_left]
      exacts [rfl, by rw [← le_sub_iff_add_le, div_le_iff₀ b0]; linarith [m.2], by rw [← le_sub_iff_add_le, div_le_iff₀ b0]; linarith [m.1]])] at mid
  replace mid := mid.trans ((intervalIntegral.integral_mono_interval (by nlinarith [rk_le_one (x z)]) (by linarith) (by nlinarith [rk_nonneg (x z)])
    (.of_forall fun _ => dist_nonneg) (intervalIntegrable_dist (neg_le_self b0.le) (aX.antitoneOn _)
      (((antitone_const (c := C.K (3 * n) (Z.shift z α))).sup (b • centred (x z)).antitone).antitoneOn _))).trans k)
  have μ := (P α mα).1.mass_nonneg ()
  replace mid := (mul_le_mul_of_nonneg_right (by linarith : n / 4 ≤ b / 2) dist_nonneg).trans mid
  rw [c.rk_eq 1 z, ← mul_div_assoc, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
  rw [Pi.sup_apply] at mid
  linarith [mul_le_mul_of_nonneg_left δ1.2.le μ, mul_nonneg δ0.le μ]

end IsCode
end GaussianFoundations.Motives
