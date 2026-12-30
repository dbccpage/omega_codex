import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Zeros.Main
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Convolution
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.OneSheet

open Filter Topology MeasureTheory Real

namespace FontaineMazurTheory.Local.Lipschitz

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {G : Ground Λ} {D : Pt K → ℝ}

namespace Equidistributed

open Zeros (zeroPart)

variable {E : Pt K → ℝ}

theorem trace_conv_reflect (Q : Form K) (hD : IsTest D) (hE : IsTest E) :
    Q.trace (conv D (reflect E)) = ∫ x, D x * zeroPart Q E x := by
  rw [Zeros.trace_eq_zeroPart, Zeros.zeroPart_conv Q hD hE.reflect]
  simp [Zeros.zeroPart_reflect Q hE, (Pt.frequency_pos₂ _).ne']

theorem index (h : G.HasCurve V Q) (hD : IsTest D) (hE : IsTest E) (t : ℝ) :
    0 ≤ t ^ 2 * (∫ x, D x * zeroPart Q D x) + 2 * t * (∫ x, D x * zeroPart Q E x) + ∫ x, E x * zeroPart Q E x := by
  have hF := (hD.smul t).add hE
  have pos : 0 ≤ Q.trace (conv (t • D + E) (reflect (t • D + E))) / 2 := by
    simpa [Form.powerSum] using h.elementary_nonneg hF 1
  have symm := Zeros.trace_reflect Q (Zeros.isTest_conv hD hE.reflect)
  rw [Zeros.reflect_conv, reflect_reflect, trace_conv_reflect Q hD hE, trace_conv_reflect Q hE hD] at symm
  have i {A B : Pt K → ℝ} (hA : IsTest A) (hB : IsTest B) := Zeros.integrable_test_mul hA (Zeros.continuous_zeroPart Q hB)
  have first {B} (hB : IsTest B) : ∫ x, (t • D + E) x * zeroPart Q B x = t * (∫ x, D x * zeroPart Q B x) + ∫ x, E x * zeroPart Q B x := by
    rw [← integral_const_mul, ← integral_add ((i hD hB).const_mul t) (i hE hB)]
    simp [add_mul, mul_assoc]
  simp only [trace_conv_reflect Q hF hF, Zeros.zeroPart_add Q (hD.smul t) hE, Zeros.zeroPart_smul Q hD, mul_add, mul_left_comm _ t] at pos
  rw [integral_add ((i hF hD).const_mul t) (i hF hE), integral_const_mul, first hD, first hE, symm] at pos
  linarith

theorem integrable_term (law : FrobeniusLaw K) (cont : Continuous D) (p : ℕ) (x : Pt K) :
    Integrable (fun g => D ((Pt.frob p g)⁻¹ * x)) (law.measure p) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem eventually_eq_sum (law : FrobeniusLaw K) (hD : IsBump D) (x : Pt K) : ∀ᶠ n in atTop,
    frobeniusSum law.measure D x = ∑ p ∈ Finset.range n, log p / p * ∫ g, D ((Pt.frob p g)⁻¹ * x) ∂law.measure p := by
  obtain ⟨R, -, near⟩ := hD.exists_livesNear
  filter_upwards [eventually_forall_ge_atTop.2 ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (R + x.u))] with n hn
  refine tsum_eq_sum fun p hp => ?_
  have lt : R + x.u < log p := hn p (by simpa using hp)
  have (g : K) : D ((Pt.frob p g)⁻¹ * x) = 0 := near.eq_zero (lt_of_lt_of_le (by simp; linarith) (neg_le_abs _))
  simp [this]

theorem sum_sub (law : FrobeniusLaw K) (hD : IsBump D) (hE : IsBump E) (le : D ≤ E) (x : Pt K) :
    frobeniusSum law.measure (E - D) x = frobeniusSum law.measure E x - frobeniusSum law.measure D x := by
  obtain ⟨n, a, b, c⟩ := ((eventually_eq_sum law hD x).and ((eventually_eq_sum law hE x).and (eventually_eq_sum law (hE.sub hD le) x))).exists
  simp only [a, b, c, Pi.sub_apply, integral_sub (integrable_term law hE.continuous _ x) (integrable_term law hD.continuous _ x), mul_sub,
    Finset.sum_sub_distrib]

theorem eventually_base (law : FrobeniusLaw K) {c : ℝ → ℝ} (cpt : HasCompactSupport c) : ∀ᶠ u in atTop,
    frobeniusSum law.measure (base c) (.central u) = ∑' p : ℕ, if p.Prime then log p / p * c (-log p + u) else 0 := by
  obtain ⟨R, -, near⟩ := exists_livesNear (hasCompactSupport_base (K := K) cpt)
  filter_upwards [(eventually_all_finset law.bad).2 fun p _ => eventually_gt_atTop (R + log (p : ℕ))] with u hu
  refine tsum_congr fun p => ?_
  by_cases bad : p ∈ law.bad
  · have : c (-log p + u) = 0 := near.eq_zero (x := .central _) (lt_of_lt_of_le (by simp; linarith [hu p bad]) (le_abs_self _))
    simp [this]
  · by_cases prime : p.Prime <;> simp [Measure.real, law.measure_univ, bad, prime]

theorem eventually_le (h : G.HasCurve V Q) (hD : IsBump D) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in atTop, frobeniusSum law.measure D (.central u) ≤ deg D + 3 * ε := by
  obtain ⟨E, hE, -, -, degree, -, θ, hθ, above⟩ := hD.exists_test_above pos
  obtain ⟨χ, hχ, -, one, small⟩ := exists_plateau_ball (1 : Pt K) hθ
  obtain ⟨R, -, near⟩ := hE.exists_livesNear
  have w : 0 < wt χ := by simpa using hχ.isBump.reflect.deg_pos (x := 1) (by simp [one 1])
  obtain ⟨t, t0, ht⟩ := exists_pos_mul_lt (mul_pos pos w) (∫ x, χ x * zeroPart Q χ x)
  filter_upwards [eventually_gt_atTop (R + θ), (tendsto_exp_atTop.atTop_mul_const (by positivity : 0 < t * wt χ * ε)).eventually_ge_atTop
    (2 * t * (wt E * deg χ) + ∫ x, E x * zeroPart Q E x)] with u far large
  have hX := hχ.left (.central u)
  have each y (hy : left (.central u) χ y ≠ 0) : y.freq * frobeniusSum law.measure D (.central u) ≤ Q E y := by
    have close : dist y (.central u) ≤ θ := (Pt.dist_inv_mul_one (.central u) y).ge.trans (small _ hy).le
    have zero : E y = 0 := near.eq_zero (lt_of_lt_of_le (by
      have : -θ ≤ y.u - u := (abs_le.1 ((Pt.abs_u_sub_le ..).trans close)).1
      linarith) (le_abs_self _))
    obtain ⟨n, e⟩ := (eventually_eq_sum law hD (.central u)).exists
    refine le_trans ?_ (h.choose_spec.sum_le_pairing hE zero (Finset.range n ×ˢ {-1}))
    rw [e, Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [Finset.sum_singleton, zpow_neg_one, min_eq_right (Nat.cast_inv_le_one p)]
    rw [← mul_assoc, div_eq_mul_inv, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (integral_mono (integrable_term law hD.continuous ..) (integrable_term law hE.continuous ..)
      fun g => ?_) (by positivity)
    by_cases z : D ((Pt.frob p g)⁻¹ * .central u) = 0
    · exact z.trans_le (hE.nonneg _)
    · exact (le_add_of_nonneg_right hθ.le).trans (above _ _ z ((dist_mul_left ..).trans_le close))
  generalize frobeniusSum law.measure D (.central u) = s at *
  have mean : ∫ y, left (.central u) χ y * (-wt E + (s - deg E) * y.freq + zeroPart Q E y) ≤ 0 := integral_nonpos fun y => by
    by_cases z : left (.central u) χ y = 0
    · simp only [z, zero_mul, Pi.zero_apply, le_rfl]
    · exact mul_nonpos_of_nonneg_of_nonpos (hX.nonneg y) (by rw [zeroPart]; linarith [each y z])
  rw [Zeros.integral_test_affine hX.1 (Zeros.continuous_zeroPart Q hE.1), deg_left, wt_left, Pt.frequency_central] at mean
  have self : ∫ x, left (.central u) χ x * zeroPart Q (left (.central u) χ) x = exp u * ∫ x, χ x * zeroPart Q χ x := by
    simp only [left_apply, Zeros.zeroPart_left Q hχ.1, Pt.frequency_central, mul_left_comm _ (exp u), integral_const_mul]
    rw [integral_mul_left_eq_self fun x => χ x * zeroPart Q χ x]
  have idx := index h hX.1 hE.1 t
  rw [self] at idx
  have : s - deg E ≤ ε := le_of_mul_le_mul_left (a := 2 * t * exp u * wt χ)
    (by linarith [mul_le_mul_of_nonneg_left mean t0.le, mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ t * exp u)]) (by positivity)
  linarith

end Equidistributed

open Equidistributed

theorem tendsto_frobeniusSum (h : G.HasCurve V Q) (hD : IsBump D) :
    Tendsto (fun u => frobeniusSum law.measure D (.central u)) atTop (𝓝 (deg D)) := by
  obtain ⟨d, -, adm⟩ := hD.exists_admissible
  obtain ⟨c, hc, c0, le, -⟩ := hD.exists_test_base adm
  have hB := (isTestDivisor_base (K := K) hc c0).isBump
  have line := isTest_base (K := OneSheet) hc
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have pos' : 0 < ε / 4 := by positivity
  filter_upwards [eventually_le h hD pos', eventually_le h (hB.sub hD le) pos', eventually_base law hc.hasCompactSupport,
    eventually_base lineLaw hc.hasCompactSupport,
    Metric.tendsto_nhds.1 (tendsto_frobeniusSum_line line.continuous line.hasCompactSupport) _ pos'] with u upper lower e e' total
  have same : frobeniusSum lineMeasure (base c) (.central u) = _ := e'.trans e.symm
  rw [sum_sub law hD hB le, deg_sub hB.integrable hD.integrable, deg_base] at lower
  rw [same, deg_base] at total
  exact abs_lt.2 ⟨by linarith [(abs_lt.1 total).1], by linarith⟩

end FontaineMazurTheory.Local.Lipschitz
