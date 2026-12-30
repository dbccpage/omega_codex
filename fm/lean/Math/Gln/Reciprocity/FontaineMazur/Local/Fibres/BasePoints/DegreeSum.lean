import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePoints.LowFrequency
import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePoints.LevelChoice
import Gln.Reciprocity.FontaineMazur.Local.Fibres.FinePaths

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.BasePoints

open Cover Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {𝒞 : T.Curves G g} {z : Marking G g} {M d A θ θ₀ a t : ℝ} {L D : Pt K → ℝ} {𝒱 : Set T.Place}

theorem divisor_le (p : Principle.Path g A θ D) {j : ℕ} (h : j ≤ p.length) : p.divisor j ≤ D := by
  induction h using Nat.decreasingInduction with
  | self => exact p.last.le
  | of_succ j lt ih => exact (sub_nonneg.1 (p.isThin j lt).nonneg).trans ih

def coarsen (p : Principle.Path g A θ D) (le : θ ≤ θ₀) : Principle.Path g A θ₀ D :=
  { p with isThin := fun j lt =>
      have h := p.isThin j lt
      ⟨⟨h.nonneg, h.hasCompactSupport, h.lipschitz.mono le⟩, fun y => (h.le y).trans le,
        fun _ m => lt_of_lt_of_le (h.support_subset m) le⟩ }

theorem exists_lip (h : g.IsDivisor D) : ∃ A, 0 ≤ A ∧ IsLip g A D :=
  ⟨_, le_max_left .., h.nonneg, h.hasCompactSupport, h.lipschitz.choose_spec.mono (le_max_right ..)⟩

theorem divisor_of_lip (h : IsLip g A D) : g.IsDivisor D := ⟨h.nonneg, h.hasCompactSupport, _, h.lipschitz⟩

theorem integrable_mul (h : g.IsDivisor D) {W : Pt K → ℝ} (hW : LocallyIntegrable W) : Integrable fun y => D y * W y :=
  hW.integrable_smul_left_of_hasCompactSupport h.continuous h.hasCompactSupport

variable (𝒞) in
def potential (d w m : ℝ) (V : G.Sub) (W L : Pt K → ℝ) : ℝ :=
  d * ((V ⊓ G.tensor.left (𝒞.curve d L)).deg + w * val (V ⊓ G.tensor.left (𝒞.curve d L)) - m * (𝒞.curve d L).deg) +
    ∫ y, L y * W y

variable (𝒞 z) in
def loss (d c : ℝ) (δ : Λ) (V : G.Sub) (L : Pt K → ℝ) (p : Principle.Path g A θ D) : ℝ :=
  d * ∑ j ∈ Finset.range p.length, shortfall G δ (𝒞.curve d (L + p.divisor j)) (𝒞.curve d (L + p.divisor (j + 1)))
    ((z.eta T (p.point j)).step c) (V ⊓ G.tensor.left (𝒞.curve d (L + p.divisor j)))

theorem exists_potential_le {w : ℝ} (hd : 0 < d) (M0 : 0 < M) (pos : 0 < θ) (le : θ ≤ θ₀) (hL : g.IsDivisor L)
    (hA : 0 ≤ A) (hD : IsLip g A D) (adm : Admissible d (L + D)) (vanish : ∀ y, y.u ≤ z.high → (L + D) y ≤ 0)
    (m𝒱 : MeasurableSet 𝒱) (fin𝒱 : volume 𝒱 ≠ ⊤) (ht : 0 ≤ t)
    (drift : ∀ x ∈ tsupport D, M * exp z.high < x.freq ∧ |w - 𝒞.form L x| ≤ a * x.freq ∧
      |w - 𝒞.form (L + D) x| ≤ a * x.freq) :
    ∃ p : Principle.Path g (A + 1) θ D, ∀ {c c' m V W}, Divides 𝒞 z M d V (d + c - M⁻¹) θ₀ → V.FinDeg →
      m ∈ Icc (0 : ℝ) 1 → LocallyIntegrable W → (∀ x ∈ tsupport D, t * volume.real 𝒱 ≤ x.freq * (c' - c - a)) →
      (∀ x ∈ tsupport D, ∀ y ∈ tsupport D, g.dist x y ≤ θ → ∀ s, |s| ≤ a →
        x.freq * (weightAbove (z.eta T x) (c - s) - m * s + M⁻¹ - m * d) + m * w + 2 * θ +
          4 * M * exp z.high * volume.real 𝒱 ≤ W y) →
      loss 𝒞 z d c' (t • T.depth 𝒱) V L p ≤ potential 𝒞 d w m V W (L + D) - potential 𝒞 d w m V W L := by
  have h := 𝒞.isCurve hd
  obtain ⟨p, fine⟩ := h.exists_path hL hA hD adm pos
  refine ⟨p, fun {c c' m V W} div fin hm hW gap price => ?_⟩
  have tele := Finset.sum_range_sub (fun j => potential 𝒞 d w m V W (L + p.divisor j)) p.length
  rw [p.last, p.first, add_zero] at tele
  rw [← tele, loss, Finset.mul_sum]
  refine Finset.sum_le_sum fun j lt => ?_
  rw [Finset.mem_range] at lt
  obtain ⟨r, hr, slopes, deg⟩ := fine j lt
  have thin := p.isThin j lt
  have mem := p.point_mem j lt
  have hL' := hL.add (divisor_of_lip (p.isLip j lt.le))
  have below : L + p.divisor (j + 1) ≤ L + D := add_le_add le_rfl (divisor_le p lt)
  have ξD : p.divisor (j + 1) - p.divisor j ≤ D := (sub_le_self _ (p.isLip j lt.le).nonneg).trans (divisor_le p lt)
  rw [show L + p.divisor (j + 1) = L + p.divisor j + (p.divisor (j + 1) - p.divisor j) by abel] at slopes deg below ⊢
  generalize p.divisor (j + 1) - p.divisor j = ξ at *
  generalize L + p.divisor j = L' at *
  generalize p.point j = x at *
  have hξ := divisor_of_lip thin.toIsLip
  have up : L' ≤ L' + ξ := le_add_of_nonneg_right hξ.nonneg
  have near y (hy : 0 < ξ y) : g.dist x y ≤ θ := le_of_lt (thin.support_subset hy.ne')
  obtain ⟨far, d₀, d₁⟩ := drift x mem
  obtain ⟨s, hs, eq⟩ : ∃ s, |s| ≤ a ∧ 𝒞.form L x + r * 𝒞.form D x = w - x.freq * s := by
    refine ⟨(w - (𝒞.form L x + r * 𝒞.form D x)) / x.freq, ?_, by field_simp; ring⟩
    rw [𝒞.form.map_add hL (divisor_of_lip hD)] at d₁
    rw [abs_div, abs_of_pos x.frequency_pos₂, div_le_iff₀ x.frequency_pos₂]
    rw [abs_le] at d₀ d₁ ⊢
    have r0 := hr.1
    have r1 := sub_nonneg.2 hr.2
    exact ⟨by linear_combination mul_le_mul_of_nonneg_left d₀.1 r1 + r * d₁.1,
      by linear_combination mul_le_mul_of_nonneg_left d₀.2 r1 + r * d₁.2⟩
  rw [eq] at slopes deg
  obtain ⟨η, δ₀, maps, hη, ge, shallow⟩ := div far hL'
    (fun y hy => le_antisymm (((up.trans below) y).trans (vanish y hy)) (hL'.nonneg y)) hξ
    (adm.imp fun _ k => ⟨k.1, below.trans k.2.1, k.2.2⟩) (fun y => (thin.le y).trans le) fun y hy => (near y hy).trans le
  have i𝒱 : Integrable (𝒱.indicator (1 : T.Place → ℝ)) := (integrableOn_const fin𝒱).integrable_indicator m𝒱
  have key := deg_leading_le (δ := t • T.depth 𝒱) (a := x.freq * (c - s)) (b := x.freq * c') (w := w)
    (e := θ + M⁻¹ * x.freq + 4 * M * exp z.high * volume.real 𝒱) G.dim_eq slopes
    (fin.inf (G.tensor.finDeg_left slopes.finDeg_right)) inf_le_right maps
    (smul_nonneg ht (T.chart.nonneg i𝒱 (indicator_nonneg (by simp)))) ge
    (by rw [size_smul, Sites.depth, T.chart.size_eq i𝒱, integral_indicator_one m𝒱]
        linear_combination gap x mem + x.freq * (abs_le.1 hs).1)
    (by positivity) (by linarith [shallow m𝒱 fin𝒱 t])
  rw [inf_assoc, inf_eq_right.2 (OrderHomClass.mono G.tensor.left slopes.le), ← z.step_eta, slopeExcess_lat] at key
  have dim := h.relVal_le hL' (hL'.add hξ) up
  rw [relVal_of_ge slopes.le, integral_add' hL'.integrable hξ.integrable] at dim
  have paid : ∫ y, ξ y * (x.freq * (weightAbove (z.eta T x) (c - s) - m * s + M⁻¹ - m * d) + m * w + 2 * θ +
      4 * M * exp z.high * volume.real 𝒱) ≤ ∫ y, ξ y * W y :=
    integral_mono (hξ.integrable.mul_const _) (integrable_mul hξ hW) fun y => by
      obtain e | hy := (show 0 ≤ ξ y from hξ.nonneg y).eq_or_lt
      · simp [← e]
      · exact mul_le_mul_of_nonneg_left
          (price x mem y (subset_tsupport _ (hy.trans_le (ξD y)).ne') (near y hy) s hs) hy.le
  rw [integral_mul_const] at paid
  have := above_nonneg (z.eta T x) (c - s)
  have m0 := hm.1
  have ξ0 : 0 ≤ ∫ y, ξ y := integral_nonneg hξ.nonneg
  simp only [potential, shortfall, Pi.add_apply, add_mul (L' _)]
  rw [integral_add (integrable_mul hL' hW) (integrable_mul hξ hW)]
  linear_combination d * key + m * deg + paid + (θ * ∫ y, ξ y) * hm.2 +
    (x.freq * weightAbove (z.eta T x) (c - s) + (θ + M⁻¹ * x.freq + 4 * M * exp z.high * volume.real 𝒱)) * dim

theorem potential_ends {N : ℝ → ℝ} (hd : 0 < d) (hN : Weil.IsTest N) (N0 : 0 ≤ N) (lt : Weil.deg N < d) {V : G.Sub}
    (fin : V.FinDeg) (m : ℝ) (W : Pt K → ℝ) :
    potential 𝒞 d (Weil.wt N) m V W (base N) - potential 𝒞 d (Weil.wt N) m V W 0 ≤
      m * ((d - Weil.deg N) * Weil.wt N + Weil.Q N) + (∫ y, base N y * W y) - d * (V.deg + Weil.wt N * val V) := by
  have h := 𝒞.isCurve hd
  have s := G.tensor.slopesLE_left (h.slopesLE_base hN N0 lt)
  rw [BotHomClass.map_bot] at s
  have := s.bound (fin.inf s.finDeg_right) bot_le inf_le_right
  simp only [Bundle.Sub.deg_bot, Bundle.val_bot] at this
  simp only [potential, h.map_zero, TopHomClass.map_top, inf_top_eq, Bundle.IsNeutral.deg_top, Pi.zero_apply, zero_mul,
    integral_zero]
  linear_combination d * this - m * h.deg_base hN N0 lt

theorem price_integral_base_mul_le (g : Gauge K) {N : ℝ → ℝ} (hN : Weil.IsTest N) (N0 : 0 ≤ N) {n R : ℝ} (le : ∀ u, N u ≤ n)
    (hR : 0 ≤ R) {B : Set (Pt K)} (m : MeasurableSet B) (fin : volume B ≠ ⊤) (a b : ℝ) :
    (LocallyIntegrable fun y : Pt K => y.freq * a + b + B.indicator (fun _ => R) y) ∧
    ∫ y, base N y * (y.freq * a + b + B.indicator (fun _ => R) y) ≤
      Weil.wt N * a + Weil.deg N * b + n * (volume.real B * R) := by
  have h := g.isDivisor_base hN N0
  have i₁ : LocallyIntegrable fun y : Pt K => y.freq * a := (TowerGroup.continuous_frequency₂.mul_const a).locallyIntegrable
  have i₃ : Integrable (B.indicator fun _ => R) := (integrableOn_const fin).integrable_indicator m
  refine ⟨(i₁.add (locallyIntegrable_const b)).add i₃.locallyIntegrable, ?_⟩
  simp only [mul_add]
  rw [integral_add ((integrable_mul h i₁).fun_add (h.integrable.mul_const b)) (integrable_mul h i₃.locallyIntegrable),
    integral_add (integrable_mul h i₁) (h.integrable.mul_const b), integral_mul_const, Local.integral_base]
  refine add_le_add_three (le_of_eq ?_) le_rfl ?_
  · rw [show Weil.wt N = _ from (Local.integral_base (K := K) fun u => exp u * N u).symm, ← integral_mul_const]
    congr 1; ext y; simp only [base, Pt.freq]; ring
  · refine (integral_mono (integrable_mul h i₃.locallyIntegrable) (i₃.const_mul n) fun y =>
      mul_le_mul_of_nonneg_right (le _) (indicator_nonneg (fun _ _ => hR) _)).trans ?_
    rw [integral_const_mul, integral_indicator_const _ m, smul_eq_mul]

theorem exists_loss_le {N : ℝ → ℝ} {n X μ : ℝ} {B : Set (Pt K)} (hd : 0 < d) (M1 : 1 ≤ M) (hz : z.HasSize n)
    (pos : 0 < θ) (pos₀ : 0 < θ₀) (X0 : 0 < X) (μ0 : 0 ≤ μ) (hN : Weil.IsTest N) (lt : Weil.deg N < d)
    (le : ∀ u, N u ≤ n) (hA : 0 ≤ A) (hD : IsLip g A D) (below : D ≤ base N) (m𝒱 : MeasurableSet 𝒱)
    (fin𝒱 : volume 𝒱 ≠ ⊤) (ht : 0 ≤ t) (mB : MeasurableSet B) (finB : volume B ≠ ⊤)
    (range : ∀ x : Pt K, x ∈ tsupport (base N) → x.freq ∈ Ioc (M * exp z.high) X)
    (drift : ∀ x ∈ tsupport (base N), Weil.wt N + |𝒞.form D x| + |𝒞.form (base N) x| ≤ a * x.freq)
    (law : ∀ x ∈ tsupport (base N), x ∉ B → ∀ c, weightAbove (z.eta T x) c ≤ z.limitAbove T c + M⁻¹) :
    ∃ p : Principle.Path g (A + 1) θ D, ∀ {c c' m V}, Divides 𝒞 z M d V (d + c - M⁻¹) θ₀ → V.FinDeg →
      z.limitAbove T c - M⁻¹ ≤ d * val V → m ∈ Icc (0 : ℝ) 1 →
      (∀ s, |s| ≤ a → z.limitAbove T (c - s) ≤ z.limitAbove T c + m * s + μ) →
      (∀ x ∈ tsupport D, t * volume.real 𝒱 ≤ x.freq * (c' - c - a)) →
      loss 𝒞 z d c' (t • T.depth 𝒱) V 0 p ≤ Weil.Q N + (μ + M⁻¹) * Weil.wt N - d * V.deg +
        Weil.deg N * (5 * (M⁻¹ * X) + 4 * M * exp z.high * volume.real 𝒱) + n ^ 3 * X * volume.real B := by
  have N0 : 0 ≤ N := fun u => (hD.nonneg.trans below) (.central u)
  have w0 : 0 ≤ Weil.wt N := integral_nonneg fun u => mul_nonneg (exp_nonneg u) (N0 u)
  have n0 := hz.nonneg
  have span : 0 ≤ z.span := by unfold Marking.span; linarith [z.low_le]
  have small (k : ℝ) {e : ℝ} (he : 0 < e) : ∀ᶠ r : ℝ in 𝓝 0, k * r ≤ e :=
    (tendsto_id.const_mul k).eventually_le_const (by simpa)
  obtain ⟨r, r0, r₁, r₂, r₃, r₄, r₅, r₆⟩ := ((eventually_le_nhds pos).and <| (eventually_le_nhds pos₀).and <|
    (eventually_le_nhds one_pos).and <| (small (5 * (n + n) * z.span) (e := M⁻¹) (by positivity)).and <|
    (small (1 + 3 * d + μ) (e := M⁻¹) (by positivity)).and <| small 2 (e := M⁻¹ * X) (by positivity)).exists_gt
  obtain ⟨A', hA', hD'⟩ := exists_lip ((g.isDivisor_base hN N0).sub (divisor_of_lip hD) below)
  have sub {E : Pt K → ℝ} (h : 0 ≤ E) (le : E ≤ base N) : tsupport E ⊆ tsupport (base N) :=
    closure_mono fun x ne e => ne (le_antisymm ((le x).trans e.le) (h x))
  have sub₁ := sub hD.nonneg below
  have sub₂ := sub hD'.nonneg (sub_le_self _ hD.nonneg)
  have iN : Integrable N := hN.contDiff.continuous.integrable_of_hasCompactSupport hN.hasCompactSupport
  have vanish (y : Pt K) (hy : y.u ≤ z.high) : N y.u = 0 := image_eq_zero_of_notMem_tsupport (f := base N) (x := y) fun m =>
    (range y m).1.not_ge ((exp_le_exp.2 hy).trans (le_mul_of_one_le_left (exp_nonneg _) M1))
  obtain ⟨p, hp⟩ := exists_potential_le (𝒞 := 𝒞) (z := z) (M := M) (a := a) (w := Weil.wt N) hd (by positivity) r0 r₂
    .zero hA hD ⟨N, iN, by simpa, lt⟩ (fun y hy => by simpa [vanish y hy] using below y) m𝒱 fin𝒱 ht fun x hx =>
      ⟨(range x (sub₁ hx)).1, by
        have := drift x (sub₁ hx)
        rw [zero_add, 𝒞.form.map_zero]
        clear * - this w0; grind⟩
  obtain ⟨p', hp'⟩ := exists_potential_le (𝒞 := 𝒞) (z := z) (M := M) (a := a) (w := Weil.wt N) hd (by positivity) r0 r₂
    (divisor_of_lip hD) hA' hD' ⟨N, iN, by simp, lt⟩ (fun y hy => by simp [vanish y hy]) m𝒱 fin𝒱 le_rfl fun x hx =>
      ⟨(range x (sub₂ hx)).1, by
        have := drift x (sub₂ hx)
        rw [add_sub_cancel]
        clear * - this w0; grind⟩
  refine ⟨coarsen p r₁, fun {c c' m V} div fin dim hm affine gap => ?_⟩
  obtain ⟨hW, total⟩ := price_integral_base_mul_le g hN N0 le (R := X * (n * n)) (by positivity) mB finB
    (z.limitAbove T c + μ - m * d) (m * Weil.wt N + 5 * (M⁻¹ * X) + 4 * M * exp z.high * volume.real 𝒱)
  have price x (hx : x ∈ tsupport (base N)) y (hy : y ∈ tsupport (base N)) (near : g.dist x y ≤ r) s (hs : |s| ≤ a) :
      x.freq * (weightAbove (z.eta T x) (c - s) - m * s + M⁻¹ - m * d) + 2 * r ≤
        y.freq * (z.limitAbove T c + μ - m * d) + 5 * (M⁻¹ * X) + B.indicator (fun _ => X * (n * n)) y := by
    have top := (range x hx).2
    have k : x.freq * weightAbove (z.eta T x) (c - s) ≤
        x.freq * (z.limitAbove T (c - s) + 2 * M⁻¹) + B.indicator (fun _ => X * (n * n)) y := by
      by_cases bad : y ∈ B
      · grw [indicator_of_mem bad, above_le_limit T _ hz.toHasOrder (by positivity), hz.span_le]
        linear_combination n * n * top + (by positivity : 0 ≤ 2 * x.freq * M⁻¹)
      · grw [indicator_of_notMem bad, above_le_add _ (by positivity)
          (hz.toHasOrder.eta_le T ((g.dist_comm y x).trans_le near) r₃), law y hy bad, r₄]
        linarith
    have F0 := limit_nonneg T z c
    have F1 : z.limitAbove T c ≤ 1 + d := by
      linear_combination dim + d * (val_mono (le_top (a := V))).trans_eq G.dim_eq + inv_le_one_of_one_le₀ M1
    have m0 := hm.1
    linear_combination k + x.freq * affine s hs + (z.limitAbove T c + μ) * Gauge.le_frequency_of_dist_le near +
      m * d * Gauge.frequency_le_of_dist_le₂ near r₃ + r * x.freq * F1 + 2 * r * x.freq * d * hm.2 + x.freq * r₅ + r₆ +
      4 * M⁻¹ * top
  have h₁ := hp div fin hm hW gap fun x hx y hy near s hs => by
    linear_combination price x (sub₁ hx) y (sub₁ hy) near s hs
  have h₂ := hp' (c' := c + a) div fin hm hW (by simp) fun x hx y hy near s hs => by
    linear_combination price x (sub₂ hx) y (sub₂ hy) near s hs
  replace h₂ := (mul_nonneg hd.le (Finset.sum_nonneg fun _ _ => relVal_nonneg _ _)).trans h₂
  rw [add_sub_cancel, sub_nonneg] at h₂
  grw [zero_add, h₂, potential_ends hd hN N0 lt fin, total] at h₁
  have := Weil.Q_nonneg N
  refine h₁.trans ?_
  linear_combination Weil.wt N * dim + Weil.Q N * hm.2

end FontaineMazurTheory.Local.BasePoints
