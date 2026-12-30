import Gln.Reciprocity.FontaineMazur.Local.Fibres.SectionCount
import Gln.Reciprocity.FontaineMazur.Local.Fibres.FibreLaw

noncomputable section

open MeasureTheory Set Real MetricLattice RealFiltration

namespace FontaineMazurTheory.Local.Core

open Cover FontaineMazurTheory.Fibres Bundle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {z : Marking G g} {N : ℝ → ℝ} {U : G.Sub}
  {𝒞 : T.Curves G g} {M d w E r t s δ X₀ : ℝ} {V : ℝ → G.Sub} {x X : Pt K}

structure Setup (𝒞 : T.Curves G g) (z : Marking G g) (M d w E : ℝ) (N : ℝ → ℝ) (U : G.Sub) (V : ℝ → G.Sub) : Prop where
  bounded : 𝒞.BoundedBy M
  hasSize : z.HasSize M
  le_degree : M ^ 2 ≤ d
  pos : 0 < w
  small : 32 * M * w ≤ 1
  error_nonneg : 0 ≤ E
  isTest : Weil.IsTest N
  nonneg : 0 ≤ N
  deg_eq : Weil.deg N = 1
  level : ∀ t ∈ Icc (0 : ℝ) 1, z.IsLevel (𝒞.curve d) (V t) ((t * d) • N) w E
  steps : ∃ m : ℕ, 1 ≤ m * w ∧ (∀ u, d * N u ≤ m * w ^ 2) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    V t ≤ G.tensor.left (𝒞.curve d (base ((t * d) • N))) ⊓ U ∧
    val (G.tensor.left (𝒞.curve d (base ((t * d) • N))) ⊓ U) ≤ val (V t) + w / m

abbrev jets (𝒞 : T.Curves G g) (d w : ℝ) (N : ℝ → ℝ) (x : Pt K) (t : ℝ) : G.Sub :=
  𝒞.curve d (base ((t * d) • N) + w ^ 2 • g.plateau x w)

theorem maps_bot (B : G.Sub) (Y : G.Lat) : Maps G.tensor ⊥ B Y := mapsInto_of_le bot_le _ _

theorem smul_inv_smul (d0 : 0 < d) (y : RealFiltration G.Sub) : d.toNNReal • d⁻¹.toNNReal • y = y := by
  rw [smul_smul, ← toNNReal_mul d0.le, mul_inv_cancel₀ d0.ne']; simp

namespace Setup

variable (H : Setup 𝒞 z M d w E N U V)
include H

theorem two_mul_le : 2 * M ≤ d := by nlinarith [H.le_degree, H.bounded.two_le]

theorem degree_pos : 0 < d := by linarith [H.two_mul_le, H.bounded.two_le]

theorem tiny : w ≤ 1 / 64 := by nlinarith [H.small, H.pos, H.bounded.two_le]

theorem isCurve : T.IsCurve 𝒞.bad 𝒞.form d (𝒞.curve d) := 𝒞.isCurve H.degree_pos

theorem clears (h : M * exp z.high < X.freq) : z.Clears 𝒞.bad X := fun p hp => by grw [H.bounded.bad_le p hp]; exact h

theorem room (ht : t ∈ Icc (0 : ℝ) 1) (ne : V t ≠ ⊥) (r0 : 0 < r) (hr : 4 * M * r ≤ 1) (hs : s ≤ 2) :
    4 * r * s < d - Weil.deg ((t * d) • N) := by
  have L := H.level t ht
  have := lt_of_not_ge (mt (L.isSections.eq_bot H.isCurve L.isTest L.nonneg L.avoids L.le) ne)
  have : 4 * r ≤ M⁻¹ := by rw [← one_div, le_div_iff₀ (by linarith [H.bounded.two_le])]; linarith
  grw [hs]; linarith [H.hasSize.le_room]

theorem room_thin (ht : t ∈ Icc (0 : ℝ) 1) (ne : V t ≠ ⊥) : 4 * w * w ^ 2 < d - Weil.deg ((t * d) • N) :=
  H.room ht ne H.pos (by linarith [H.small]) (by nlinarith [H.tiny, H.pos])

theorem steep (x : Pt K) : Steep G.tensor (Icc 0 1) V (jets 𝒞 d w N x) (d * x.freq) (6 * w * (d * x.freq) + 2 * E) := by
  have d0 := H.degree_pos; have w0 := H.pos; have E0 := H.error_nonneg
  refine ⟨G.dim_eq, by positivity, by positivity, fun _ h => h.2, fun t ht Y maps => ?_⟩
  obtain e | ne := eq_or_ne (V t) ⊥
  · simp [e]
  refine le_sup_step ((H.level t ht).le_step_harderNarasimhan_of_plateau H.isCurve H.bounded.conductor H.hasSize.nonneg w0.le
    ⟨w0, by linarith [H.tiny]⟩ (sq_nonneg w) (H.room_thin ht ne) maps) ?_
  rw [Weil.deg_smul, H.deg_eq, show M * w ^ 2 / w = M * w by field_simp]
  have : 2 + 2 * M ≤ 2 * d + 4 * (t * d) := by linarith [H.two_mul_le, H.bounded.two_le, mul_nonneg ht.1 d0.le]
  linear_combination w * x.freq * this

theorem maps_lat (far : M * exp z.high < x.freq) (ht : t ∈ Icc (0 : ℝ) 1) :
    Maps G.tensor (V t) (jets 𝒞 d w N x t) ((5 * M * w) • z.rangeDepth T x +ᵥ z.lat T x) := by
  obtain e | ne := eq_or_ne (V t) ⊥
  · exact e ▸ maps_bot _ _
  exact ((H.level t ht).maps H.isCurve H.hasSize.toHasOrder (H.clears far) ⟨H.pos, by linarith [H.tiny]⟩ (sq_nonneg w)
    (H.room_thin ht ne)).mono_vadd (smul_le_smul_of_nonneg_right (by nlinarith [H.tiny, H.pos, H.bounded.two_le])
      (z.rangeDepth_nonneg T x))

theorem isBounded (X : Pt K) : (d⁻¹.toNNReal • z.eta T X).IsBounded 1 :=
  ((isBounded_eta H.hasSize X).smul _).mono (by
    rw [coe_toNNReal _ (inv_pos.2 H.degree_pos).le, inv_mul_le_one₀ H.degree_pos]; exact H.le_degree)

theorem le_step (far : M * exp z.high < X.freq) (hE : E ≤ r * X.freq) (wr : w ≤ r) (hr : 8 * M * r ≤ 1) (s0 : 0 ≤ s)
    (hs : s ≤ 2) (ht : t ∈ Icc (0 : ℝ) 1) : V t ≤ G.tensor.left (𝒞.curve d (base ((t * d) • N) + s • g.plateau X r)) ⊔
      G.tensor.right ((d⁻¹.toNNReal • z.eta T X).step (t - 1 - 17 * r - s / r)) := by
  obtain e | ne := eq_or_ne (V t) ⊥
  · simp [e]
  have r0 := H.pos.trans_le wr; have two := H.bounded.two_le; have d0 := H.degree_pos
  have r1 : r ≤ 1 / 16 := by nlinarith
  rw [step_inv_smul d0]
  refine le_sup_step ((H.level t ht).le_step_eta H.isCurve H.bounded.conductor H.hasSize.nonneg H.pos.le H.hasSize.toHasOrder
    (H.clears far) (r := 2 * r) ⟨by linarith, by linarith⟩ (H.room ht ne (by linarith) (by linarith) hs)
    ((Gauge.isDivisor_plateau r0).smul s0) (smul_plateau_le s0) (dist_le_of_smul_plateau_pos r0)) ?_
  grw [Weil.deg_smul, H.deg_eq, (div_le_iff₀ X.frequency_pos₂).2 hE, H.hasSize.span_le, wr]
  have four : 4 ≤ d + 8 * (t * d) := by linarith [H.two_mul_le, mul_nonneg ht.1 d0.le]
  linear_combination r * four + 8 * r * H.le_degree + s / r * H.two_mul_le + M * le_div_self s0 r0 (by linarith : r ≤ 1)

theorem maps_far (far : M * exp z.high < X.freq) (hE : E ≤ r * X.freq) (wr : 4 * w ≤ r) (hr : 8 * M * r ≤ 1) (δ0 : 0 ≤ δ)
    (hδ : 2 * δ ≤ r * x.freq) {A : Set T.Place} (hA : MeasurableSet A) (fin : volume A ≠ ⊤)
    (near : ∀ v ∈ A, (T.prime v).Prime ∧ T.prime v ∉ 𝒞.bad ∧ ∃ j : ℕ, 1 ≤ j ∧ g.dist (T.frob v ^ j * x) X ≤ r / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) : Maps G.tensor (V t) (jets 𝒞 d w N x t)
      ((1 - t + 18 * r) • δ • T.depth A +ᵥ filtLat (δ • T.depth A) (d⁻¹.toNNReal • z.eta T X)) := by
  obtain e | ne := eq_or_ne (V t) ⊥
  · exact e ▸ maps_bot _ _
  have w0 := H.pos; have tiny := H.tiny; have L := H.level t ht
  have r0 : 0 < r := by linarith
  have r1 : r ≤ 1 := by nlinarith [H.bounded.two_le]
  have nonneg := smul_nonneg δ0 (depth_nonneg hA fin)
  rw [← filtLat_translate nonneg (H.isBounded X)]
  refine maps_filtLat nonneg (isBounded_translate (H.isBounded X) _) fun a (a0 : 0 ≤ a) => ?_
  rw [step_translate]
  rcases le_total 1 a with a1 | a1
  · rw [(H.isBounded X).top _ (by linarith [ht.2])]
    exact (maps_o _).mono (by simp [Sub.red])
  refine maps_red (smul_nonneg a0 nonneg) (le_sup_step (H.le_step (s := w ^ 2 + a * r) far hE (by linarith) hr
    (by positivity) (by nlinarith) ht) ?_) ?_
  · linarith [show (w ^ 2 + a * r) / r ≤ r + a by rw [div_le_iff₀ r0]; nlinarith]
  rw [smul_smul, Sites.depth, ← T.chart.indicator_const hA fin]
  refine H.isCurve.red_le ((integrableOn_const fin).integrable_indicator hA) (Gauge.isDivisor_base L.isTest L.nonneg)
    ((Gauge.isDivisor_plateau r0).smul (by positivity)) ((Gauge.isDivisor_plateau w0).smul (sq_nonneg w))
    (admissible_base_add_plateau L.isTest w0 (sq_nonneg w) (H.room_thin ht ne)) fun v pos => ?_
  have mem := mem_of_indicator_ne_zero pos.ne'
  obtain ⟨prime, good, j, hj, close⟩ := near v mem
  refine ⟨prime, good, j, by omega, fun y hy => ?_⟩
  replace hy := dist_le_of_smul_plateau_pos w0 y hy
  have up (j : ℕ) : y.u ≤ (T.frob v ^ j * y).u := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc]; exact le_add_of_nonneg_of_le (log_natCast_nonneg _) ih
  rw [zpow_natCast, min_eq_left (show y.freq ≤ (T.frob v ^ j * y).freq from exp_le_exp.2 (up j)), indicator_of_mem mem]
  grw [smul_plateau_le (sq_nonneg w), Pi.smul_apply, Gauge.plateau_eq_one r0 (by
    grw [g.dist_triangle X (T.frob v ^ j * x), g.dist_mul_left, g.dist_comm X]; linarith), smul_eq_mul, mul_one, mul_div_assoc]
  gcongr
  grw [div_le_iff₀ y.frequency_pos₂, ← Gauge.le_frequency_of_dist_le hy, tiny]
  linarith

theorem isFibre {h h₀ : RealFiltration G.Sub} {μ a b ρ ε κ : ℝ} {Y : G.Lat}
    (least : ∀ h', Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h' → μ ≤ h'.mean)
    (holds : Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h) (nonpos : h ≤ const 0) (le : h₀ ≤ h) (bdd : h₀.IsBounded 1)
    (a0 : 0 ≤ a) (aM : a ≤ M) (b0 : 0 ≤ b) (ge : -(a • z.rangeDepth T x) +ᵥ G.o ≤ Y)
    (maps : ∀ t ∈ Icc (0 : ℝ) 1, Maps G.tensor (V t) (jets 𝒞 d w N x t) (b • z.rangeDepth T x +ᵥ Y))
    (far : M * exp z.high < X₀) (hE : E ≤ r * X₀) (wr : 4 * w ≤ r) (hr : 8 * M * r ≤ 1) (hρ : ρ ≤ r / 2) (δ0 : 0 ≤ δ)
    (hδ : 2 * (d * δ) ≤ r * x.freq) (hε : d * δ * (h.mean - μ + 18 * r) + 3 * a * exp z.high ≤ δ * ε)
    (hκ : val Y + b * (M * x.freq) + d * x.freq * (6 * w - μ) + 2 * E ≤ δ * κ) :
    z.IsFibre T 𝒞.bad x (d.toNNReal • h₀) ρ X₀ δ ε κ := by
  intro ι s A X disj hA
  choose meas fin hX near using hA
  have d0 := H.degree_pos; have M0 := H.hasSize.nonneg; have dδ := mul_nonneg d0.le δ0
  have r0 : 0 < r := by linarith [H.pos]
  have range : size (z.rangeDepth T x) ≤ M * x.freq := by grw [z.size_rangeDepth_le, H.hasSize.span_le]
  have apart : Depth.Apart s fun i => (d * δ) • T.depth (A i) := by
    refine Depth.Apart.smul ?_ fun _ _ => dδ
    refine T.chart.apart (fun i hi => integrable_one (meas i hi) (fin i hi)) (fun _ _ => indicator_nonneg (by simp))
      fun i hi j hj ne v => ?_
    simpa [imp_iff_not_or] using fun h : v ∈ A i => disjoint_left.1 (disj hi hj ne) h
  have key := (H.steep x).sum_relVal_le least holds nonpos apart (fun i _ => H.isBounded (X i)) (ε := 18 * r) (by positivity)
    (fun t ht i hi => H.maps_far (far.trans_le (hX i hi)) (by grw [hE, hX i hi]) wr hr dδ hδ (meas i hi) (fin i hi)
      (fun v hv => (near i hi v hv).imp_right <| .imp_right <| .imp fun _ => .imp_right hρ.trans') ht)
    (smul_nonneg a0 (z.rangeDepth_nonneg T x)) (smul_nonneg b0 (z.rangeDepth_nonneg T x)) ge
    (by grw [size_smul, range, aM, ← H.le_degree, sq, mul_assoc]) maps
  have measU := s.measurableSet_biUnion meas
  have finU : volume (⋃ i ∈ s, A i) ≠ ⊤ := measure_biUnion_ne_top s.finite_toSet fin
  have union : ∑ i ∈ s, T.depth (A i) = T.depth (⋃ i ∈ s, A i) := by
    simp only [Sites.depth]
    rw [← T.chart.fun_sum fun i hi => integrable_one (meas i hi) (fin i hi), Finset.indicator_biUnion s A disj]
  grw [← Finset.smul_sum, union, z.size_rangeDepth_inf_le T x measU finU a0 dδ, size_smul, size_smul, range,
    size_depth measU finU] at key
  rw [← measureReal_biUnion_finset disj meas fin]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (key.trans (by linear_combination hκ + volume.real (⋃ i ∈ s, A i) * hε))
  have k := smul_nonneg δ0 (depth_nonneg (meas i hi) (fin i hi))
  conv_lhs => rw [← smul_inv_smul d0 (z.eta T (X i)), filtLat_smul k bdd, filtLat_smul k (H.isBounded _), smul_smul,
    coe_toNNReal _ d0.le]
  exact relVal_mono (filtLat_mono (apart.nonneg i hi) bdd (isBounded_of_le zero_le_one holds.const_le nonpos) le) le_rfl

theorem exists_fibre (x : Pt K) : ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧ h.IsBounded 1 ∧
    HtLE h ((2 * d * x.freq + 2 * E) / w) ∧ ∀ {r ρ X₀ δ ε κ : ℝ}, M * exp z.high < X₀ → E ≤ r * X₀ → 4 * w ≤ r →
      8 * M * r ≤ 1 → ρ ≤ r / 2 → 0 ≤ δ → 2 * (d * δ) ≤ r * x.freq → 19 * d * r ≤ ε → 2 * d * x.freq + 2 * E ≤ δ * κ →
      z.IsFibre T 𝒞.bad x (d.toNNReal • h) ρ X₀ δ ε κ := by
  obtain ⟨h, holds, nonpos, ht, least⟩ := (H.steep x).exists_fibre H.pos
  have bdd := isBounded_of_le zero_le_one holds.const_le nonpos
  have w0 := H.pos; have d0 := H.degree_pos; have l0 := (H.steep x).pos
  refine ⟨h, holds, bdd, ht.mono (by gcongr ?_ / _; nlinarith [H.tiny]), fun {r _ _ δ _ _} far hE wr hr hρ δ0 hδ hε hκ =>
    H.isFibre (Y := G.o) least holds nonpos le_rfl bdd le_rfl H.hasSize.nonneg le_rfl (by simp)
      (fun _ _ => by simpa using maps_o _) far hE wr hr hρ δ0 hδ ?_ ?_⟩
  · linear_combination δ * hε + d * δ * (by linarith : 2 * w ≤ r)
  · have := mean_mono holds.const_le
    rw [mean_const_of G.dim_eq] at this
    rw [show val G.o = 0 by simp]
    nlinarith [H.tiny]

theorem exists_holds_law (x : Pt K) (c : ℝ) : ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧
    h.mean ≤ z.mean / d + 76 * w ∧ (h ⊓ const c).mean ≤ (z.mean - z.limitAbove T (d * c)) / d + 76 * w := by
  obtain ⟨h, holds, bdd, -, fibre⟩ := H.exists_fibre x
  have w0 := H.pos; have d0 := H.degree_pos
  have δ0 : 0 < 2 * w * x.freq / d := by positivity
  obtain ⟨h₁, -, h₂⟩ := Marking.IsFibre.law_le (fibre (r := 4 * w) (X₀ := max (M * exp z.high + 1) (E / (4 * w))) (by simp)
    ((div_le_iff₀' (by positivity)).1 (le_max_right ..)) le_rfl (by linarith [H.small]) le_rfl δ0.le
    (le_of_eq (by field_simp; ring)) le_rfl (mul_div_cancel₀ _ δ0.ne').ge) H.hasSize (bdd.smul _) (by positivity) δ0 (d * c)
  have : d.toNNReal • h ⊓ const (d * c) = d.toNNReal • (h ⊓ const c) := by
    ext a; simp [step_smul (toNNReal_pos.2 d0).ne', step_inf, step_const, d0.le, div_le_iff₀' d0]
  rw [this] at h₂
  rw [mean_smul, coe_toNNReal _ d0.le] at h₁ h₂
  refine ⟨h, holds, ?_, ?_⟩ <;> rw [← sub_le_iff_le_add, le_div_iff₀ d0] <;> linarith

theorem integral_const (a : ℝ) : ∫ x : Pt K, N x.u * a = a := by
  rw [integral_mul_const, show ∫ x : Pt K, N x.u = 1 from (integral_base N).trans H.deg_eq, one_mul]

theorem limitAbove_le (ht : t ∈ Ioc (0 : ℝ) 1) : z.limitAbove T (d * (t - 1)) + d * val U ≤
    d * val (G.tensor.left (𝒞.curve d (base ((t * d) • N))) ⊓ U) + d + z.mean + 78 * d * w := by
  obtain ⟨m, many, thin, hV⟩ := H.steps
  have := H.isCurve.count H.isTest H.nonneg H.deg_eq H.pos many thin ht hV continuous_const (s := ∅) one_pos le_rfl (by simp)
    (fun x _ => (H.exists_holds_law x (t - 1)).imp fun _ h => ⟨h.1, fun _ _ => h.2.2⟩) (by simp)
  rw [H.integral_const] at this
  have d0 := H.degree_pos
  linear_combination d * this + mul_div_cancel₀ (z.mean - z.limitAbove T (d * (t - 1))) d0.ne'

theorem volume_le {f : Pt K → ℝ} {c ε u u' : ℝ} (hU : 1 + z.mean / d - w ≤ val U) (hf : Continuous f) (c0 : 0 < c)
    (ε0 : 0 < ε) (large : ∀ v ∈ Icc u u', c ≤ N v) (int : ∫ x, N x.u * f x ≤ z.mean / d + w)
    (vary : ∀ x x', g.dist x x' ≤ 2 * w → f x ≤ f x' + 20 * w)
    (all : ∀ x : Pt K, N x.u ≠ 0 → ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧ h.mean ≤ f x + 76 * w) :
    volume {x ∈ strip u u' | ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧ h.mean < f x - ε} ≤
      .ofReal (100 * w / (ε * c)) := by
  obtain ⟨m, many, thin, hV⟩ := H.steps
  have hN : g.IsDivisor (base N) := Gauge.isDivisor_base H.isTest H.nonneg
  have := H.isCurve.count H.isTest H.nonneg H.deg_eq H.pos many thin ⟨one_pos, le_rfl⟩ hV (f := fun x => f x + 96 * w)
    (by fun_prop) (s := {x ∈ strip u u' | ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧ h.mean < f x - ε}) c0 ε0.le
    (fun x hx => large _ hx.1)
    (fun x ne => (all x ne).imp fun _ h => ⟨h.1, fun x' near => (mean_mono inf_le_left).trans (by linarith [h.2, vary x x' near])⟩)
    fun x hx => hx.2.imp fun _ h => ⟨h.1, fun x' near => (mean_mono inf_le_left).trans (by linarith [h.2, vary x x' near, H.pos])⟩
  simp only [mul_add] at this
  rw [one_mul, H.isCurve.eq_bot (D := base (d • N)) (hN.smul H.degree_pos.le) (by rw [integral_base, Weil.deg_smul, H.deg_eq, mul_one]),
    map_bot, bot_inf_eq, CompleteMetricLattice.val_bot, integral_add (by
      exact (hN.continuous.mul hf).integrable_of_hasCompactSupport hN.hasCompactSupport.mul_right)
      (by exact hN.integrable.mul_const _), H.integral_const] at this
  rw [← ofReal_measureReal (measure_ne_top_of_subset (sep_subset _ _) volume_strip_ne_top)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 (by linarith))

theorem mean_smul_eta (x : Pt K) : (d⁻¹.toNNReal • z.eta T x).mean = (z.eta T x).mean / d :=
  eq_div_of_mul_eq H.degree_pos.ne' ((mul_comm ..).trans (mean_inv_smul H.degree_pos _))

theorem holds_eta (far : M * exp z.high < x.freq) (hE : E ≤ w * x.freq) :
    ∃ h, Holds G.tensor (Icc 0 1) V (jets 𝒞 d w N x) h ∧ h ≤ const 0 ∧ d⁻¹.toNNReal • z.eta T x ≤ h ∧
      h.mean ≤ (z.eta T x).mean / d + 18 * w := by
  have w0 := H.pos
  have le := (d⁻¹.toNNReal • z.eta T x).le_translate_of_nonneg (c := 18 * w) (by positivity)
  refine ⟨_, Holds.inf_zero ⟨(H.isBounded x).1.trans le, fun t ht => ?_⟩ fun _ h => h.2, inf_le_right,
    le_inf le (le_const_iff.2 fun a ha => ?_), (mean_mono inf_le_left).trans_eq ?_⟩
  · rw [step_translate]
    exact le_sup_step (H.le_step far hE le_rfl (by linarith [H.small]) (sq_nonneg w) (by nlinarith [H.tiny]) ht)
      (le_of_eq (by field_simp; ring))
  · rw [step_inv_smul H.degree_pos]; exact le_const_iff.1 (z.eta_le_zero T x) _ (mul_pos H.degree_pos ha)
  · rw [mean_translate_of G.dim_eq, H.mean_smul_eta]

theorem far {c e u ρ ε κ : ℝ} (hU : 1 + z.mean / d - w ≤ val U) (c0 : 0 < c) (large : ∀ v ∈ Icc u (u + 1), c ≤ N v)
    (far : ∀ v, N v ≠ 0 → M * exp z.high < exp v ∧ E ≤ w * exp v)
    (int : ∫ x, N x.u * (z.eta T x).mean ≤ z.mean + d * w) (we : 18 * w ≤ e) (er : e ≤ r) (hr : 8 * M * r ≤ 1)
    (hρ : ρ ≤ r / 2) (δ0 : 0 ≤ δ) (hδ : 2 * (d * δ) ≤ r * exp u) (hε : 20 * d * δ * r + 3 * M * exp z.high ≤ δ * ε)
    (hκ : 6 * d * e * exp u ≤ δ * κ) :
    volume {x ∈ strip u (u + 1) | ¬z.IsFibre T 𝒞.bad x (z.eta T x) ρ (exp u) δ ε κ} ≤ .ofReal (100 * w / (e * c)) := by
  have w0 := H.pos; have d0 := H.degree_pos; have M0 := H.hasSize.nonneg
  have e0 : 0 < e := by linarith
  have r0 := e0.trans_le er
  refine le_trans (measure_mono fun x hx => ?_) (H.volume_le hU ((z.continuous_mean_eta T).div_const d) c0 e0 large ?_
    (fun x x' near => ?_) fun x ne => (H.holds_eta (far _ ne).1 (far _ ne).2).imp fun _ h => ⟨h.1, by linarith [h.2.2.2]⟩)
  rotate_left
  · simp only [← mul_div_assoc, integral_div]
    grw [int, add_div, mul_div_cancel_left₀ _ d0.ne']
  · grw [mean_mono (H.hasSize.toHasOrder.eta_le T ((g.dist_comm ..).trans_le near) (by linarith [H.tiny])),
      mean_translate_of G.dim_eq, add_div, H.hasSize.span_le, add_le_add_iff_left, div_le_iff₀ d0]
    linear_combination 20 * w * H.le_degree
  refine ⟨hx.1, ?_⟩
  by_contra! least
  obtain ⟨f₁, f₂⟩ := far _ (c0.trans_le (large _ hx.1)).ne'
  obtain ⟨f₃, f₄⟩ := far u (c0.trans_le (large _ (by simp))).ne'
  obtain ⟨h, holds, nonpos, le, mean⟩ := H.holds_eta f₁ f₂
  refine hx.2 ?_
  conv => arg 5; rw [← smul_inv_smul d0 (z.eta T x)]
  refine H.isFibre least holds nonpos le (H.isBounded x) M0 le_rfl (by positivity) (H.hasSize.toHasOrder.vadd_le_lat T x)
    (fun _ => H.maps_lat f₁) f₃ (f₄.trans (by gcongr; linarith)) (by linarith) hr hρ δ0
    (by grw [hδ, Pt.freq, hx.1.1]) (by linear_combination hε + d * δ * (mean + we + 2 * er)) ?_
  have up : x.freq ≤ 3 * exp u := by grw [Pt.freq, hx.1.2, exp_add, exp_one_lt_three.le, mul_comm]
  have : 5 * M ^ 2 + 2 ≤ 12 * d := by linarith [H.le_degree, H.two_mul_le, H.bounded.two_le]
  rw [z.val_lat]
  change E ≤ w * x.freq at f₂
  linear_combination hκ + 2 * f₂ + w * x.freq * this + d * x.freq * we + 2 * d * e * up -
    x.freq * mul_div_cancel₀ (z.eta T x).mean d0.ne'

end Setup

end FontaineMazurTheory.Local.Core
