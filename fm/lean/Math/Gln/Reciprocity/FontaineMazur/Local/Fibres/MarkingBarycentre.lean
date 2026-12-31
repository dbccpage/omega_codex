import Gln.Reciprocity.FontaineMazur.Local.Fibres.Marking
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.PlaceSums
import Gln.Reciprocity.FontaineMazur.Fibres.SlopesToLengths

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} (T : Sites K Λ)
  {D : Pt K → ℝ} {τ A a b : ℝ}

theorem Sites.integrable_weight (h : g.IsDivisor D) (X : Pt K) : Integrable (T.weight D X) :=
  h.isWeight.integrable_weight T X

theorem Sites.integrable_weight_strip (a b : ℝ) (X : Pt K) : Integrable (T.weight ((strip a b).indicator 1) X) :=
  (isWeight_strip a b).integrable_weight T X

theorem Gauge.Lipschitz.abs_sub_le_strip (h : g.Lipschitz A D) (hA : 0 ≤ A) (mem : ∀ x, D x ≠ 0 → x.u ∈ Icc a b)
    {x y : Pt K} {r : ℝ} (near : g.dist x y ≤ r) (le : r ≤ 1) :
    |D x - D y| ≤ A * r * (strip (a - 1) (b + 1)).indicator 1 x := by
  by_cases m : x ∈ strip (a - 1) (b + 1)
  · grw [h x y, near]; simp [m]
  have zero w (hw : g.dist x w ≤ 1) : D w = 0 := by_contra fun ne =>
    m ⟨by linarith [(mem w ne).1, (Gauge.u_mem_of_dist_le hw).2], by linarith [(mem w ne).2, (Gauge.u_mem_of_dist_le hw).1]⟩
  simp [m, zero x (by simp), zero y (near.trans le)]

theorem Sites.tendsto_integral_weight_sub (h : g.IsDivisor D) {ι : Type*} {l : Filter ι} {X Y : ι → Pt K}
    (near : Tendsto (fun i => g.dist (X i) (Y i)) l (𝓝 0)) :
    Tendsto (fun i => dist (∫ v, T.weight D (X i) v) (∫ v, T.weight D (Y i) v)) l (𝓝 0) := by
  obtain ⟨a, b, le, sub⟩ := exists_subset_strip h.hasCompactSupport
  obtain ⟨A, lip⟩ := h.lipschitz
  have lim := (near.const_mul |A|).mul_const (10 * (b + 1 - (a - 1) + 1))
  rw [mul_zero, zero_mul] at lim
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((near.eventually_le_const one_pos).mono fun i small => ?_) lim
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.integral_weight_strip_le (X i) (by linarith))
    (mul_nonneg (abs_nonneg A) (g.dist_nonneg ..)))
  rw [dist_eq_norm, ← integral_sub (T.integrable_weight h _) (T.integrable_weight h _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((T.integrable_weight_strip ..).const_mul _) (.of_forall fun v => ?_)
  simp only [weight, ← sub_div, norm_div, norm_natCast, ← mul_div_assoc]
  gcongr
  exact (lip.mono (le_abs_self A)).abs_sub_le_strip (abs_nonneg A) (fun x ne => sub (subset_tsupport _ ne)) (by simp) small

theorem Sites.continuous_integral_weight (h : g.IsDivisor D) : Continuous fun X => ∫ v, T.weight D X v :=
  continuous_iff_continuousAt.2 fun X => tendsto_iff_dist_tendsto_zero.2 <| T.tendsto_integral_weight_sub h <|
    (by fun_prop : Continuous fun Y => g.dist Y X).tendsto' _ _ (by simp)

def Sites.taking (B : Set (Pt K)) (X : Pt K) : Set T.Place := {v | (T.prime v).Prime ∧ (T.frob v)⁻¹ * X ∈ B}

theorem Sites.measurableSet_taking {B : Set (Pt K)} (h : MeasurableSet B) (X : Pt K) : MeasurableSet (T.taking B X) :=
  (T.measurable_prime (.of_discrete (s := {p : ℕ | p.Prime}))).inter
    (T.measurable_frob_inv_mul.comp (measurable_prodMk_left (x := X)) h)

theorem Sites.volume_taking_ne_top {B : Set (Pt K)} (sub : B ⊆ strip a b) (X : Pt K) : volume (T.taking B X) ≠ ⊤ := by
  refine measure_ne_top_of_subset (s := ⋃ p ∈ Primes.between (exp (X.u - b)) (exp (X.u - a)), {v | T.prime v = p})
    (fun v ⟨p, m⟩ => mem_iUnion₂.2 ⟨_, Primes.mem_between_exp.2 ⟨p, ?_, ?_⟩, rfl⟩)
    (measure_biUnion_ne_top (Finset.finite_toSet _) fun p hp => by simp [T.volume_prime (Primes.mem_between.1 hp).1])
  all_goals linarith [(sub m).1, (sub m).2, T.u_frob_inv_mul X v]

theorem Sites.frequency_mul_weight {B : Set (Pt K)} (sub : ∀ x, D x ≠ 0 → x ∈ B) (X : Pt K) (v : T.Place) :
    X.freq * T.weight D X v = (T.taking B X).indicator (fun v => ((T.frob v)⁻¹ * X).freq * D ((T.frob v)⁻¹ * X)) v := by
  by_cases m : v ∈ T.taking B X
  · rw [indicator_of_mem m, T.frequency_frob_inv_mul X m.1.ne_zero, weight]; ring
  obtain e | p := T.prime_or v
  · simp [m, weight, e]
  · simp [m, weight, not_imp_comm.1 (sub _) fun h => m ⟨p, h⟩]

theorem Sites.frequency_mul_weight_le {B : Set (Pt K)} (sub : ∀ x, D x ≠ 0 → x ∈ B) (le : ∀ x ∈ B, x.freq * D x ≤ a) (X : Pt K)
    (v : T.Place) : X.freq * T.weight D X v ≤ (T.taking B X).indicator (fun _ => a) v :=
  (T.frequency_mul_weight sub X v).trans_le (indicator_le_indicator' fun m => le _ m.2)

theorem sum_le_of_disjoint {ι : Type*} [Fintype ι] {f : ι → ℝ} (disj : ∀ {i j}, i ≠ j → f i = 0 ∨ f j = 0) (ha : 0 ≤ a)
    (le : ∀ i, f i ≤ a) : ∑ i, f i ≤ a := by
  by_cases! h : ∀ i, f i = 0
  · simpa [h]
  · obtain ⟨i, ne⟩ := h
    exact (Fintype.sum_eq_single i fun j hj => (disj hj).resolve_right ne).trans_le (le i)

theorem Sites.Curves.tendsto_weight {T : Sites K Λ} (C : T.Curves G g) (h : g.IsDivisor D) :
    Tendsto (fun X => ∫ v, T.weight D X v) (comap Pt.u atTop) (𝓝 (∫ x, D x)) := by
  refine (tendsto_iff_ultrafilter ..).2 fun U le => ?_
  obtain ⟨κ, -, lim⟩ := isCompact_univ.ultrafilter_le_nhds (U.map Pt.sheet) (by simp)
  have moved : g.IsDivisor fun x => D (x * ⟨0, κ⟩) := ⟨fun x => h.nonneg (x * ⟨0, κ⟩),
    h.hasCompactSupport.comp_homeomorph (.mulRight _), h.lipschitz.imp fun A lip x y => by simpa using lip (x * ⟨0, κ⟩) (y * ⟨0, κ⟩)⟩
  have eq (u : ℝ) (κ : K) : Pt.central u * ⟨0, κ⟩ = ⟨u, κ⟩ := by ext <;> simp
  have first : Tendsto (fun X : Pt K => ∫ v, T.weight D ⟨X.u, κ⟩ v) U (𝓝 (∫ x, D x)) := by
    simpa only [integral_mul_right_eq_self, weight, Function.comp_def, mul_assoc, eq] using
      (C.equidistributed moved).comp (tendsto_comap.mono_left le)
  refine first.congr_dist (T.tendsto_integral_weight_sub h ?_)
  have cont : Continuous fun k : K => g.dist ⟨0, κ⟩ ⟨0, k⟩ :=
    g.continuous_dist continuous_const (TowerGroup.continuous_mk continuous_const continuous_id)
  refine ((cont.tendsto' κ 0 (by simp)).comp (f := Pt.sheet) lim).congr fun X => ?_
  rw [Function.comp, ← g.dist_mul_left _ _ (.central X.u), eq, eq]

theorem Sites.Curves.exists_places {T : Sites K Λ} (C : T.Curves G g) (x : Pt K) {r : ℝ} (hr : 0 < r) (m : ℝ) :
    ∀ᶠ X in comap Pt.u atTop, ∃ B : Set T.Place, MeasurableSet B ∧ volume B ≠ ⊤ ∧ m ≤ volume.real B ∧
      ∀ v ∈ B, (T.prime v).Prime ∧ T.prime v ∉ C.bad ∧ g.dist (T.frob v * x) X ≤ r := by
  have hD := Gauge.isDivisor_plateau (g := g) (x := x) (half_pos hr)
  have pos := hD.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hD.hasCompactSupport hD.nonneg
    (x := x) (by rw [Gauge.plateau_eq_one (half_pos hr) (by simpa using (half_pos hr).le)]; simp)
  have sub : g.ball x r ⊆ strip (x.u - r) (x.u + r) := fun _ h => Gauge.u_mem_of_dist_le (le_of_lt h)
  filter_upwards [((tendsto_exp_atTop.comp tendsto_comap).atTop_mul_pos pos (C.tendsto_weight hD)).eventually_ge_atTop
    (m * exp (x.u + r)), C.bad.eventually_all.2 fun p _ => tendsto_comap.eventually_gt_atTop (x.u + r + log p)] with X large good
  have meas := T.measurableSet_taking (g.isOpen_ball x r).measurableSet X
  have fin := T.volume_taking_ne_top sub X
  refine ⟨_, meas, fin, le_of_mul_le_mul_right (large.trans ?_) (exp_pos _), fun v ⟨p, near⟩ => ⟨p, fun bad => ?_, ?_⟩⟩
  · rw [← integral_const_mul, ← smul_eq_mul (volume.real _), ← integral_indicator_const _ meas]
    exact integral_mono ((T.integrable_weight hD X).const_mul _) ((integrableOn_const fin).integrable_indicator meas) <|
      T.frequency_mul_weight_le (B := g.ball x r) (fun y ne => (Gauge.dist_lt_of_plateau_ne (half_pos hr) ne).trans_eq (by ring))
        (fun y hy => (mul_le_of_le_one_right y.frequency_pos₂.le Gauge.plateau_le_one).trans (exp_le_exp.2 (sub hy).2)) X
  · linarith [good _ bad, (sub near).2, T.u_frob_inv_mul X v]
  · rw [← g.dist_mul_left _ _ (T.frob v)⁻¹, inv_mul_cancel_left]; exact le_of_lt near

namespace Marking

variable (z : Marking G g) (X : Pt K)

theorem value_le_const_zero (i : z.Cell) : z.value i ≤ const 0 := (z.le_const i).trans (Fibres.const_mono (by norm_num))

theorem thirty_le_span : 30 ≤ z.span := by rw [span]; linarith [z.low_le]

theorem isBounded_value (i : z.Cell) : (z.value i).IsBounded 1 :=
  Fibres.isBounded_of_le zero_le_one (z.const_le i) (z.value_le_const_zero i)

theorem apart : Depth.Apart Finset.univ fun i => T.markDepth (z.divisor i) X :=
  T.apart_markDepth X (fun i _ => (z.isDivisor i).isWeight) (fun i _ => (z.isDivisor i).nonneg) fun _ _ _ _ => z.disjoint

theorem rangeDepth_nonneg : 0 ≤ z.rangeDepth T X :=
  T.markDepth_nonneg X (isWeight_strip ..) (indicator_nonneg fun _ _ => zero_le_one)

theorem size_rangeDepth_le : size (z.rangeDepth T X) ≤ z.span * X.freq := by
  grw [rangeDepth, T.size_markDepth X (isWeight_strip ..), T.integral_weight_strip_le X (by linarith [z.low_le]), span]
  linarith

theorem size_rangeDepth_inf_le {B : Set T.Place} (hB : MeasurableSet B) (fin : volume B ≠ ⊤) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    size (a • z.rangeDepth T X ⊓ b • T.depth B) ≤ 3 * a * exp z.high * volume.real B := by
  have i := (T.integrable_weight_strip (z.low - 1) (z.high + 1) X).const_mul X.freq
  have j (c : ℝ) : Integrable (B.indicator fun _ => c) := (integrableOn_const fin).integrable_indicator hB
  rw [rangeDepth, T.markDepth_eq_chart X (isWeight_strip ..), ← T.chart.fun_const_mul a i, Sites.depth,
    ← T.chart.indicator_const hB fin, ← T.chart.map_inf (i.const_mul a) (j b), T.chart.size_eq ((i.const_mul a).inf (j b)),
    mul_comm _ (volume.real B), ← smul_eq_mul (volume.real B), ← integral_indicator_const _ hB]
  refine integral_mono ((i.const_mul a).inf (j b)) (j _) fun v => ?_
  by_cases m : v ∈ B
  swap; · simp [m]
  have := (T.frequency_mul_weight_le (D := (strip (z.low - 1) (z.high + 1)).indicator 1) (a := exp (z.high + 1))
    (fun _ => mem_of_indicator_ne_zero) (fun y hy => by simpa [hy, Pt.freq] using hy.2) X v).trans
    (indicator_le_self' (fun _ _ => (exp_pos _).le) v)
  refine inf_le_left.trans ?_
  beta_reduce
  grw [indicator_of_mem m, this, exp_add, exp_one_lt_three]
  linarith

theorem le_lat_iff_forall {Y : G.Lat} :
    Y ≤ z.lat T X ↔ Y ≤ G.o ∧ ∀ i, Y ≤ filtLat (T.markDepth (z.divisor i) X) (z.value i) :=
  (le_dataLat_iff (z.apart T X) (fun i _ => z.isBounded_value i) fun i _ => (z.value_le_const_zero i).trans_eq const_zero).trans
    (by simp)

theorem lat_le_o : z.lat T X ≤ G.o := ((z.le_lat_iff_forall T X).1 le_rfl).1

theorem eta_le_zero : z.eta T X ≤ const 0 := le_const_iff.2 fun c hc => by
  rw [eta, Fibres.step_inv_smul X.frequency_pos₂]
  exact le_const_iff.1 (Bundle.Lat.harderNarasimhan_le_const (δ := 0) (by simpa using z.lat_le_o T X)) _ (by simpa using mul_pos X.frequency_pos₂ hc)

theorem step_eta (c : ℝ) : (z.eta T X).step c = (z.lat T X).hn.step (X.freq * c) := Fibres.step_inv_smul X.frequency_pos₂ _ _

theorem val_lat : val (z.lat T X) = X.freq * (z.eta T X).mean := by
  rw [eta, Fibres.mean_inv_smul X.frequency_pos₂, Bundle.Lat.mean_harderNarasimhan]

theorem mean_eta_eq_sum : (z.eta T X).mean = ∑ i, (∫ v, T.weight (z.divisor i) X v) * (z.value i).mean := by
  refine mul_left_cancel₀ X.frequency_pos₂.ne' ?_
  rw [← val_lat, lat, val_dataLat (z.apart T X) fun i _ => z.isBounded_value i, Finset.mul_sum]
  simp only [T.size_markDepth X (z.isDivisor _).isWeight, mul_assoc]

theorem continuous_mean_eta : Continuous fun X => (z.eta T X).mean := by
  simp only [mean_eta_eq_sum]
  exact continuous_finsetSum _ fun i _ => (T.continuous_integral_weight (z.isDivisor i)).mul continuous_const

theorem tendsto_mean_eta {T : Sites K Λ} (C : T.Curves G g) :
    Tendsto (fun X => (z.eta T X).mean) (comap Pt.u atTop) (𝓝 z.mean) := by
  simp only [mean_eta_eq_sum]
  exact tendsto_finsetSum _ fun i _ => (C.tendsto_weight (z.isDivisor i)).mul_const _

theorem tendsto_limitAbove (c : ℝ) :
    Tendsto (fun n : ℕ => weightAbove (z.eta T (.central n)) c) (hyperfilter ℕ) (𝓝 (z.limitAbove T c)) := by
  have mem X : weightAbove (z.eta T X) c ∈ Icc ((const c : RealFiltration G.Sub).mean - c) (weightAbove (G := G) (const 0) c) :=
    ⟨sub_le_sub_right (mean_mono le_sup_right) c, sub_le_sub_right (mean_mono (sup_le_sup_right (z.eta_le_zero T X) _)) c⟩
  obtain ⟨l, -, lim⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n : ℕ => weightAbove (z.eta T (.central n)) c)
    (Ultrafilter.mem_map.2 (univ_mem' fun n : ℕ => mem (.central n)))
  exact tendsto_nhds_limUnder ⟨l, lim⟩

variable {z}

theorem HasOrder.le_strip (h : z.HasOrder τ A) (i : z.Cell) (x : Pt K) :
    z.divisor i x ≤ τ * (strip (z.low - 1) (z.high + 1)).indicator 1 x := by
  by_cases e : z.divisor i x = 0
  · exact e.trans_le (mul_nonneg h.nonneg (indicator_nonneg (fun _ _ => zero_le_one) x))
  · have : x ∈ strip (z.low - 1) (z.high + 1) := ⟨by linarith [(z.mem_range e).1], by linarith [(z.mem_range e).2]⟩
    simpa [this] using h.le i x

theorem HasOrder.sum_integral_le (h : z.HasOrder τ A) : ∑ i, ∫ x, z.divisor i x ≤ τ * z.span := by
  have int i (_ : i ∈ Finset.univ) := (z.isDivisor i).integrable
  rw [← integral_finsetSum _ int]
  refine (integral_mono (integrable_finsetSum _ int) ((integrable_strip ..).const_mul τ) fun x =>
    sum_le_of_disjoint (z.disjoint · x) (mul_nonneg h.nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)) (h.le_strip · x)).trans ?_
  rw [integral_const_mul, integral_indicator_one measurableSet_strip, volume_real_strip (by linarith [z.low_le]), span]
  exact mul_le_mul_of_nonneg_left (by linarith [z.low_le]) h.nonneg

theorem neg_vadd_le_lat {Y : G.Lat} {δ : Λ} (hδ : 0 ≤ δ) (le_o : Y ≤ G.o)
    (le : ∀ i, ∃ d, 0 ≤ d ∧ Y ≤ filtLat d (z.value i) ∧ T.markDepth (z.divisor i) X ≤ δ + d) : -δ +ᵥ Y ≤ z.lat T X := by
  refine (z.le_lat_iff_forall T X).2 ⟨?_, fun i => ?_⟩
  · calc _ ≤ (0 : Λ) +ᵥ G.o := by gcongr; simpa
      _ = _ := zero_vadd ..
  obtain ⟨d, hd, hY, le⟩ := le i
  have := hY.trans <| filtLat_le_vadd_of_Icc (η := δ) hd ((z.apart T X).nonneg i (by simp)) (z.isBounded_value i) (by norm_num)
    (z.const_le i) (z.value_le_const_zero i) fun a ha => by
      have := add_nonneg (smul_nonneg (neg_nonneg.2 ha.2) (sub_nonneg.2 le)) (smul_nonneg (sub_nonneg.2 ha.1) hδ)
      exact sub_nonneg.1 (this.trans_eq (by module))
  grw [this, neg_vadd_vadd]

theorem HasOrder.vadd_le_lat (h : z.HasOrder τ A) : -(τ • z.rangeDepth T X) +ᵥ G.o ≤ z.lat T X := by
  refine neg_vadd_le_lat T X (smul_nonneg h.nonneg (z.rangeDepth_nonneg T X)) le_rfl fun i =>
    ⟨0, le_rfl, (filtLat_zero_depth (z.isBounded_value i)).ge, ?_⟩
  rw [add_zero, rangeDepth, ← T.markDepth_smul X (isWeight_strip ..)]
  exact T.markDepth_mono X (z.isDivisor i).isWeight ((isWeight_strip ..).smul τ) (h.le_strip i)

theorem HasOrder.const_le_eta (h : z.HasOrder τ A) : const (-(τ * z.span)) ≤ z.eta T X := const_le_iff.2 fun c hc => by
  rw [step_eta]
  refine const_le_iff.1 (Bundle.Lat.const_le_harderNarasimhan (h.vadd_le_lat T X)) _ ?_
  have := mul_le_mul_of_nonneg_left (z.size_rangeDepth_le T X) h.nonneg
  grw [hc]; simp; linarith

theorem HasOrder.eta_le (h : z.HasOrder τ A) {X X' : Pt K} {r : ℝ} (near : g.dist X X' ≤ r) (le : r ≤ 1) :
    z.eta T X' ≤ (z.eta T X).translate (5 * (τ + A) * z.span * r) := by
  have r0 := (g.dist_nonneg ..).trans near
  have τ0 := h.nonneg
  have A0 := h.lipschitz_nonneg
  have n0 : 0 ≤ z.span := by linarith [z.thirty_le_span]
  have old := (z.le_lat_iff_forall T X').1 le_rfl
  have key := neg_vadd_le_lat (z := z) T X (δ := ((τ + A) * r) • z.rangeDepth T X)
    (smul_nonneg (by positivity) (z.rangeDepth_nonneg T X)) old.1 fun i => ⟨_, (z.apart T X').nonneg i (by simp), old.2 i, by
      have i₁ := (T.integrable_weight_strip (z.low - 1) (z.high + 1) X).const_mul X.freq
      have i₂ (X : Pt K) := (T.integrable_weight (z.isDivisor i) X).const_mul X.freq
      simp only [T.markDepth_eq_chart _ (z.isDivisor i).isWeight]
      rw [rangeDepth, T.markDepth_eq_chart X (isWeight_strip ..), ← T.chart.fun_const_mul _ i₁,
        ← T.chart.map_add (i₁.const_mul _) (i₂ X')]
      refine T.chart.mono (i₂ X) ((i₁.const_mul _).add (i₂ X')) fun v => ?_
      simp only [Pi.add_apply, Sites.weight, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h₁ := (abs_le.1 ((h.lipschitz i).abs_sub_le_strip A0 (fun _ => z.mem_range)
        ((g.dist_mul_left X X' (T.frob v)⁻¹).trans_le near) le)).2
      have h₂ := h.le_strip i ((T.frob v)⁻¹ * X)
      have h₃ : (0 : ℝ) ≤ (strip (z.low - 1) (z.high + 1)).indicator 1 ((T.frob v)⁻¹ * X) :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have h₄ : 0 ≤ z.divisor i ((T.frob v)⁻¹ * X') := (z.isDivisor i).nonneg _
      have r1 := sub_nonneg.2 le
      linear_combination (1 - r) * X.freq * h₁ + r * X.freq * h₂ + A * r * r * X.freq * h₃ +
        z.divisor i ((T.frob v)⁻¹ * X') * Gauge.le_frequency_of_dist_le near⟩
  refine le_def.2 fun c => ?_
  rw [step_translate]
  obtain pos | neg := lt_or_ge 0 c
  · rw [le_const_iff.1 (z.eta_le_zero T X') c pos]; exact bot_le
  obtain low | high := le_total c (-(τ * z.span))
  · rw [const_le_iff.1 (h.const_le_eta T X) _ ((sub_le_self _ (by positivity)).trans low)]; exact le_top
  rw [step_eta, step_eta]
  refine le_trans ?_ (le_def.1 (Bundle.Lat.harderNarasimhan_mono key) _)
  rw [Bundle.Lat.harderNarasimhan_vadd, step_translate]
  refine antitone_step _ ?_
  have c0 := neg_nonneg.2 neg
  have slack : 0 ≤ (2 * τ + 4 * A) * z.span * r * X.freq := by positivity
  rw [show size (-(((τ + A) * r) • z.rangeDepth T X)) = -((τ + A) * r * size (z.rangeDepth T X)) by simp]
  linear_combination (τ + A) * r * z.size_rangeDepth_le T X + -c * Gauge.frequency_le_of_dist_le₂ near le +
    2 * r * X.freq * high + slack

end Marking

theorem abs_integral_mean_eta_sub_le : ∃ c > (0 : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace}
    {G : Ground Λ} {g : Gauge K} (T : Sites K Λ) {z : Marking G g} {τ A B : ℝ} {N : ℝ → ℝ}, z.HasOrder τ A →
    Weil.IsTest N → (∀ u, |N u| ≤ B) → ∫ u, |deriv N u| ≤ B → ∀ {u₀ : ℝ}, (∀ u, N u ≠ 0 → u₀ ≤ u) →
    |(∫ x, N x.u * (z.eta T x).mean) - Weil.deg N * z.mean| ≤ c * B * (τ * z.span) * exp ((z.high - u₀) / 20) := by
  obtain ⟨c, pos, pnt⟩ := abs_integral_mul_integral_weight_sub_le
  refine ⟨c, pos, fun {K _ _ Λ G g} T z τ A B N order test le var u₀ low => ?_⟩
  obtain ⟨b, high⟩ := test.hasCompactSupport.isCompact.bddAbove
  have mem u (ne : N u ≠ 0) : u ∈ Icc u₀ b := ⟨low u ne, high (subset_tsupport _ ne)⟩
  have m := test.contDiff.continuous.measurable
  have B0 := (abs_nonneg _).trans (le 0)
  have mean i : |(z.value i).mean| ≤ 1 := by
    have h₁ := mean_mono (z.const_le i)
    have h₂ := mean_mono (z.le_const i)
    rw [Fibres.mean_const_of G.dim_eq] at h₁ h₂
    exact abs_le.2 ⟨h₁, by linarith⟩
  grw [← order.sum_integral_le]
  simp only [Marking.mean_eta_eq_sum, Marking.mean, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [integral_finsetSum _ fun i _ => (T.integral_mul_integral_weight (z.isDivisor i).isWeight m le mem).1.mul_const _,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  grw [integral_mul_const, ← sub_mul, abs_mul, mean i, mul_comm (Weil.deg N), pnt T (z.isDivisor i).isWeight (z.isDivisor i).nonneg
    (fun _ ne => (z.mem_range ne).2) m le mem (test.isSmooth.variationLE.mono var)]
  linarith

end FontaineMazurTheory.Local
