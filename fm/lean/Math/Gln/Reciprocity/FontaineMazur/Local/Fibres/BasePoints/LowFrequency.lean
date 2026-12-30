import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePoints.LeadingTerms
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SmoothMarkingFibres
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.Curve.Divisors
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.BasePoints

open Cover FontaineMazurTheory.Fibres

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {𝒞 : T.Curves G g} {z : Marking G g} {M d w : ℝ} {f : Pt K → ℝ} {x : Pt K}

theorem size_depth_inf_le (hf : IsWeight f) {c : ℝ} (hc : 0 ≤ c) (le : ∀ y, y.freq * f y ≤ c) {𝒱 : Set T.Place}
    (m : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) (t : ℝ) :
    size (t • T.depth 𝒱 ⊓ T.markDepth f x) ≤ c * volume.real 𝒱 := by
  have i (a : ℝ) : Integrable (𝒱.indicator fun _ => a) := (integrableOn_const fin).integrable_indicator m
  have j := (hf.integrable_weight T x).const_mul x.freq
  rw [Sites.depth, ← T.chart.indicator_const m fin, T.markDepth_eq_chart _ hf, ← T.chart.map_inf (i t) j,
    T.chart.size_eq ((i t).inf j)]
  refine (integral_mono ((i t).inf j) (i c) fun v => ?_).trans (by simp [integral_indicator m, mul_comm])
  by_cases h : v ∈ 𝒱
  · refine inf_le_right.trans (?_ : x.freq * T.weight f x v ≤ _)
    rw [indicator_of_mem h, Sites.weight]
    by_cases p : T.prime v = 0
    · simpa [p]
    · grw [← le ((T.frob v)⁻¹ * x), T.frequency_frob_inv_mul _ p]; exact le_of_eq (by ring)
  · simp [h]

theorem frequency_mul_strip_le_exp (a b : ℝ) (y : Pt K) : y.freq * (strip a b).indicator 1 y ≤ exp b := by
  by_cases h : y ∈ strip a b
  · simpa [h, Pt.freq] using h.2
  · simp [h, exp_nonneg]

theorem exists_flat (pos : 0 < w) (lt : w < 1 / 2) : ∃ B, Weil.IsTest B ∧ 0 ≤ B ∧ Weil.deg B = 1 ∧
    (∀ u, 1 ≤ u → B u = 0) ∧ ∀ u ∈ Icc w (1 - w), 1 ≤ B u := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - w, 1 / 2, by linarith, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed, b.integral_normed,
    fun u h => ?_, fun u h => ?_⟩
  · rw [b.normed_def, b.zero_of_le_dist (le_trans (by simp only [b]; linarith) (le_abs_self _)), zero_div]
  · rw [b.normed_def, b.one_of_mem_closedBall (x := u) (by
        simp only [b, Real.closedBall_eq_Icc]; constructor <;> linarith [h.1, h.2]),
      one_le_div b.integral_pos]
    exact (b.integral_le_measure_closedBall volume).trans (by simp [b])

theorem red_le_of_low (hM : 𝒞.BoundedBy M) (hd : 0 < d) {L B ξ : Pt K → ℝ} {k a b : ℝ} (hL : g.IsDivisor L)
    (hB : g.IsDivisor B) (hξ : g.IsDivisor ξ) (adm : Admissible d (L + ξ)) (hk : w ≤ k)
    (le : ∀ y, ξ y ≤ w) (near : ∀ y, 0 < ξ y → g.dist x y ≤ w) (flat : ∀ y ∈ strip (a - w) (b + w), k ≤ B y)
    (far : M * exp b < x.freq) :
    (𝒞.curve d (L + B)).red (T.markDepth (((k - w) * (1 - w)) • (strip a b).indicator 1) x) ≤
      (𝒞.curve d (L + ξ)).red (T.markDepth (((k - w) * (1 - w)) • (strip a b).indicator 1) x) := by
  have hf := (isWeight_strip (K := K) a b).smul ((k - w) * (1 - w))
  rw [T.markDepth_eq_chart _ hf]
  refine (𝒞.isCurve hd).red_le ((hf.integrable_weight T x).const_mul _) hL hB hξ adm fun v pos => ?_
  have p : T.prime v ≠ 0 := fun h => by simp [Sites.weight, h] at pos
  have mem : (T.frob v)⁻¹ * x ∈ strip a b := by_contra fun h => by simp [Sites.weight, h] at pos
  have p1 : (1 : ℝ) ≤ T.prime v := mod_cast Nat.pos_of_ne_zero p
  refine ⟨(T.prime_or v).resolve_left p, fun bad => ?_, -1, by simp, fun y hy => ?_⟩
  · have : ((T.frob v)⁻¹ * x).freq ≤ exp b := exp_le_exp.2 mem.2
    grw [T.frequency_frob_inv_mul _ p, div_le_iff₀' (by positivity), hM.bad_le _ bad] at this
    linarith
  · have u := Gauge.u_mem_of_dist_le ((g.dist_mul_left x y (T.frob v)⁻¹).trans_le (near y hy))
    have := flat ((T.frob v)⁻¹ * y) ⟨by linarith [u.1, mem.1], by linarith [u.2, mem.2]⟩
    rw [zpow_neg_one, T.frequency_frob_inv_mul _ p, min_eq_right (div_le_self y.frequency_pos₂.le p1)]
    simp only [Sites.weight, Pi.smul_apply, indicator_of_mem mem, Pi.one_apply, smul_eq_mul]
    grw [← this, le y, ← le_sub_iff_add_le', ← mul_div_assoc, div_div_div_cancel_right₀ (by positivity),
      div_le_iff₀ y.frequency_pos₂]
    linear_combination mul_le_mul_of_nonneg_left (Gauge.le_frequency_of_dist_le (near y hy)) (sub_nonneg.2 hk)

variable (𝒞 z) in
def Divides (M d : ℝ) (V : G.Sub) (k θ : ℝ) : Prop :=
  ∀ {x L ξ}, M * exp z.high < x.freq → g.IsDivisor L → (∀ y, y.u ≤ z.high → L y = 0) → g.IsDivisor ξ →
    Admissible d (L + ξ) → (∀ y, ξ y ≤ θ) → (∀ y, 0 < ξ y → g.dist x y ≤ θ) →
    ∃ η δ₀ : Λ, Maps G.tensor (V ⊓ G.tensor.left (𝒞.curve d L)) (𝒞.curve d (L + ξ)) (η +ᵥ z.lat T x) ∧
      size η ≤ -(k * x.freq) ∧ -δ₀ +ᵥ G.o ≤ η +ᵥ z.lat T x ∧ ∀ {𝒱}, MeasurableSet 𝒱 → volume 𝒱 ≠ ⊤ →
        ∀ t : ℝ, size (t • T.depth 𝒱 ⊓ δ₀) ≤ 4 * M * exp z.high * volume.real 𝒱

theorem divides_of_low (hM : 𝒞.BoundedBy M) (hz : z.HasSize M) (hd : 0 < d) {V : G.Sub} {B : Pt K → ℝ} {k k' a b : ℝ}
    (hV : z.IsSections (𝒞.curve d) V) (le : V ≤ G.tensor.left (𝒞.curve d B)) (hB : g.IsDivisor B)
    (zero : ∀ y, z.high ≤ y.u → B y = 0) (hw : w ∈ Icc (0 : ℝ) 1) (hk : w ≤ k)
    (flat : ∀ y ∈ strip (a - w) (b + w), k ≤ B y) (low : b < z.low - 1) (shallow : k * exp b ≤ exp z.high)
    (total : ∀ x : Pt K, z.high ≤ x.u →
      k' + 3 * M ^ 2 * w ≤ (k - w) * (1 - w) * ∫ v, T.weight ((strip a b).indicator 1) x v) :
    Divides 𝒞 z M d V k' w := by
  intro x L ξ far hL vanish hξ adm small near
  have two := hM.two_le
  have h := 𝒞.isCurve hd
  have w0 := hw.1
  have κ0 := mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hw.2)
  have κ1 : (k - w) * (1 - w) ≤ k := by nlinarith
  have red := red_le_of_low hM hd hL hB hξ adm hk small near flat
    (lt_of_le_of_lt (by gcongr; linarith [z.low_le]) far)
  generalize (k - w) * (1 - w) = κ at *
  have hf := (isWeight_strip (K := K) a b).smul κ
  have hR := (isWeight_strip (K := K) (z.low - 1) (z.high + 1)).smul M
  have f0 : 0 ≤ T.markDepth (κ • (strip a b).indicator 1) x :=
    T.markDepth_nonneg _ hf (smul_nonneg κ0 (indicator_nonneg (by simp)))
  have eqR : M • z.rangeDepth T x = T.markDepth (M • (strip (z.low - 1) (z.high + 1)).indicator 1) x :=
    (T.markDepth_smul _ (isWeight_strip ..) _).symm
  have maps := Marking.IsSections.maps (V := V ⊓ G.tensor.left (𝒞.curve d L))
    (fun i σ m => inf_le_left.trans (hV i σ m)) h hz.toHasOrder hL
    (fun i y => or_iff_not_imp_left.2 fun ne => vanish y (z.mem_range ne).2) inf_le_right hξ adm
    (fun p hp => by grw [hM.bad_le p hp]; exact far) hw small near
  have ge : -(M • z.rangeDepth T x) +ᵥ G.o ≤ (w + (M + M) * w) • z.rangeDepth T x +ᵥ z.lat T x :=
    (hz.toHasOrder.vadd_le_lat T x).trans (Bundle.Lat.le_vadd (smul_nonneg (by positivity) (z.rangeDepth_nonneg T x)) _)
  have apart : T.markDepth (κ • (strip a b).indicator 1) x ⊓ M • z.rangeDepth T x = 0 := by
    rw [eqR, T.markDepth_eq_chart _ hf, T.markDepth_eq_chart _ hR]
    refine T.chart.inf_eq_zero ((hf.integrable_weight T x).const_mul _) ((hR.integrable_weight T x).const_mul _) ?_
    ext v
    simp only [Pi.inf_apply, Sites.weight]
    generalize (T.frob v)⁻¹ * x = y
    by_cases h₁ : y ∈ strip a b <;> by_cases h₂ : y ∈ strip (z.low - 1) (z.high + 1)
    · linarith [h₁.2, h₂.1]
    all_goals simp [h₁, h₂] <;> positivity
  have more := mapLength_twist_le maps f0 ge
  rw [apart, zero_sub, vadd_vadd] at more
  refine ⟨_, T.markDepth (κ • (strip a b).indicator 1) x + M • z.rangeDepth T x,
    mapLength_nonpos_iff.1 (more.trans (relVal_nonpos_iff.2 ?_)), ?_, ?_, fun m fin t => ?_⟩
  · refine (Bundle.Sub.cut_mono_left (T := G.tensor.left (𝒞.curve d (L + B))) ?_ _ _).trans ?_
    · rw [h.map_add hL hB fun y => (le_total z.high y.u).imp (zero y) (vanish y), InfHomClass.map_inf, inf_comm]
      exact inf_le_inf_left _ le
    · change Bundle.Sub.red _ _ ≤ _
      rw [G.tensor.red_left, G.tensor.red_left, ← inf_eq_left, ← G.tensor.inf_lat, inf_eq_left.2 red]
  · have := mul_le_mul_of_nonneg_right (total x (exp_le_exp.1 (by
      nlinarith [exp_pos z.high, show x.freq = exp x.u from rfl]))) x.frequency_pos₂.le
    rw [T.markDepth_smul _ (isWeight_strip ..)]
    simp only [size_add, size_neg, size_smul, T.size_markDepth _ (isWeight_strip ..)]
    grw [z.size_rangeDepth_le, hz.span_le, show w + (M + M) * w ≤ 3 * M * w by nlinarith]
    linarith
  · rw [neg_add, add_vadd, add_vadd, ← inf_eq_left, ← Bundle.Lat.vadd_inf, inf_eq_left.2 ge]
  · rw [eqR, ← T.markDepth_add _ hf hR]
    refine size_depth_inf_le (hf.add hR) (by positivity) (fun y => ?_) m fin t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm y.freq]
    grw [frequency_mul_strip_le_exp, frequency_mul_strip_le_exp, κ1, shallow, exp_add, exp_one_lt_three]
    nlinarith [exp_pos z.high]

theorem exists_low (hM : 𝒞.BoundedBy M) (hz : z.HasSize M) (hd : 0 < d) : ∃ θ > 0, ∀ k ∈ Icc 1 d, ∃ N,
    Weil.IsTest N ∧ 0 ≤ N ∧ z.Avoids (base N) ∧ Weil.deg N = k ∧ Weil.wt N ≤ exp z.high ∧ Weil.Q N ≤ exp z.high ∧
    (∀ u, Weil.zeroTerm N u ≤ M⁻¹ * exp u + exp z.high) ∧ ∀ {V}, z.IsSections (𝒞.curve d) V →
      V ≤ G.tensor.left (𝒞.curve d (base N)) → Divides 𝒞 z M d V (k - M⁻¹) θ := by
  have two := hM.two_le
  obtain ⟨w, w0, w1, fine⟩ : ∃ w > (0 : ℝ), w < 1 / 5 ∧ (3 * M ^ 2 + 7 * d) * w < M⁻¹ :=
    ((eventually_lt_nhds (by simp)).and <|
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; linarith)).exists_gt
  obtain ⟨B, hB, B0, deg, zero, flat⟩ := exists_flat w0 (by linarith)
  obtain ⟨c, c0, pnt⟩ := abs_integral_weight_strip_sub_le
  obtain ⟨A, A0, hA⟩ : ∃ A ≥ (0 : ℝ), ∀ u, Weil.zeroTerm B u ≤ exp (u / 2) * A :=
    ⟨_, integral_nonneg fun _ => norm_nonneg _, fun u => le_of_abs_le (hB.isSmooth.abs_zeroTerm_le_integral u)⟩
  have small (a : ℝ) : ∀ᶠ l in atBot, a * exp l ≤ exp z.high :=
    (tendsto_exp_atBot.const_mul a).eventually_le_const (by simp [exp_pos])
  obtain ⟨l, low, l₁, l₂, l₃, l₄, l₅⟩ := ((eventually_le_atBot (z.low - 2)).and <| (small (d * |Weil.wt B|)).and <|
    (small (d ^ 2 * |Weil.Q B|)).and <| (small ((d * A) ^ 2 / M⁻¹)).and <| (small (d * exp 1)).and <|
    eventually_le_atBot (20 * log (w / c) + z.high - 1)).exists
  refine ⟨w, w0, fun k ⟨k1, kd⟩ => ?_⟩
  have hN : Weil.IsTest (k • translate l B) := (hB.translate l).smul k
  have N0 : 0 ≤ k • translate l B := smul_nonneg (by positivity) fun u => B0 (u - l)
  have vanish (y : Pt K) (h : z.low ≤ y.u) : base (k • translate l B) y = 0 := by
    simp [base, zero (y.u - l) (by linarith)]
  refine ⟨_, hN, N0, fun i y => or_iff_not_imp_left.2 fun ne => vanish y (z.mem_range ne).1, by simp [deg], ?_, ?_,
    fun u => ?_, fun hV le => ?_⟩
  · grw [Weil.wt_smul, Weil.wt_translate, le_abs_self (Weil.wt B), kd]; linarith
  · grw [Weil.Q_smul, Weil.Q_translate, le_abs_self (Weil.Q B), kd]; linarith
  · have := mul_le_mul_of_nonneg_right (mul_exp_half_le (θ := M⁻¹) (by positivity) (d * A) (u - l)) (exp_nonneg l)
    rw [add_mul, mul_assoc M⁻¹, ← exp_add, sub_add_cancel] at this
    grw [Weil.zeroTerm_smul, Weil.zeroTerm_translate, hA, kd]; linarith
  refine divides_of_low (k := k) (a := l + 2 * w) (b := l + 1 - 2 * w) hM hz hd hV le (Gauge.isDivisor_base hN N0)
    (fun y h => vanish y (z.low_le.trans h)) ⟨w0.le, by linarith⟩ (by linarith)
    (fun y h => le_mul_of_one_le_right (by linarith) (flat (y.u - l) ⟨by linarith [h.1], by linarith [h.2]⟩))
    (by linarith) (by rw [mul_assoc, ← exp_add] at l₄; grw [← l₄]; gcongr; linarith) fun x hx => ?_
  have := pnt T (a := l + 2 * w) (b := l + 1 - 2 * w) x (by linarith)
  grw [show (l + 1 - 2 * w - x.u) / 20 ≤ log (w / c) by linarith, exp_log (by positivity),
    mul_div_cancel₀ _ c0.ne'] at this
  calc _ ≤ k * (1 - 2 * w) * (1 - 5 * w) := by nlinarith [(by positivity : 0 ≤ k * w ^ 2)]
    _ ≤ _ := mul_le_mul (by nlinarith) (by linarith [(abs_le.1 this).1]) (by linarith)
      (mul_nonneg (by linarith) (by linarith))

end FontaineMazurTheory.Local.BasePoints
