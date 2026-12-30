import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Basic

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology MeasureTheory
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {K : Lin} [Tensor K] [ValuedField K]
  {𝒜 : Ordinary Q R K} {a b e m s σ ω η : ℝ} {A : Adele → α → K.Sub Unit} {D : α →₀ ℝ} {x : Row α 𝒜}

theorem eventually_forall_ball {β : Type*} {l : Filter β} {P : β → Adele → Prop} (h : ∀ θ, ∀ᶠ p in l ×ˢ 𝓝 θ, P p.1 p.2) (a : ℝ) :
    ∀ᶠ D in l, ∀ θ, ‖θ‖ ≤ a → P D θ :=
  (Eventually.curry ((isCompact_closedBall 0 a).mem_prod_nhdsSet_of_forall fun θ _ => h θ)).mono fun _ h θ l => h.self_of_nhdsSet θ (mem_closedBall_zero_iff.2 l)

theorem norm_add_cell (θ₀) {θ} (m : θ ∈ Adele.cell 1) : ‖θ₀ + θ‖ ≤ ‖θ₀‖ + Adele.cellSize :=
  norm_add_le_of_le le_rfl (by simpa using Adele.norm_le_of_mem_cell le_rfl m)

theorem eventually_forall_cell {β : Type*} {l : Filter β} {P : β → Adele → Prop} (h : ∀ θ, ∀ᶠ p in l ×ˢ 𝓝 θ, P p.1 p.2) (θ₀) :
    ∀ᶠ D in l, ∀ θ ∈ Adele.cell 1, P D (θ₀ + θ) := (eventually_forall_ball h _).mono fun _ h _ m => h _ (norm_add_cell θ₀ m)

theorem _root_.Continuous.onCell {f : Adele → ℝ} (c : Continuous f) : IntegrableOn f (Adele.cell 1) :=
  (c.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set fun _ h => mem_closedBall_zero_iff.2 (Adele.norm_le_of_mem_cell le_rfl h)

theorem _root_.Continuous.onCellAt {f : Adele → ℝ} (c : Continuous f) (θ₀) : IntegrableOn (fun θ => f (θ₀ + θ)) (Adele.cell 1) := Continuous.onCell (by fun_prop)

theorem exists_share {δ : ℝ} (p : 0 < δ) : ∃ c, 0 < (volume.restrict (Adele.cell 1)).real (Metric.closedBall c δ) := by
  obtain ⟨c, -, h⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (μ := volume.restrict (Adele.cell 1)) (s := .univ) (by simp)
  exact ⟨c, ENNReal.toReal_pos (h _ (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds c p))).ne' (measure_ne_top _ _)⟩

namespace Circle
variable (h : x.Circle A σ b)
include h

theorem eventually_near (θ) (p : 0 < ω) : ∀ᶠ θ' in 𝓝 θ, ∀ k, dist (A θ k) (A θ' k) ≤ ω := by
  obtain ⟨δ, d, n⟩ := h.near ω p
  filter_upwards [Metric.closedBall_mem_nhds θ d] with θ' m using n θ θ' (mem_closedBall_iff_norm'.1 m)

theorem continuous_of {β : Type} [PseudoMetricSpace β] {g : Adele → β} (C : ℝ) (l : ∀ θ θ' ω, (∀ k, dist (A θ k) (A θ' k) ≤ ω) → dist (g θ) (g θ') ≤ C * ω) :
    Continuous g := Metric.continuous_iff'.2 fun θ _ p =>
  have ⟨ω, q, e⟩ := exists_pos_mul_lt p C
  (h.eventually_near θ q).mono fun θ' n => dist_comm (g θ) _ ▸ (l θ θ' ω n).trans_lt e

theorem continuous_of_le {g : Adele → ℝ} (C : ℝ) (l : ∀ θ θ' ω, (∀ k, dist (A θ k) (A θ' k) ≤ ω) → g θ' ≤ g θ + C * ω) : Continuous g :=
  h.continuous_of C fun θ θ' ω n => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (l θ' θ ω (by simpa only [dist_comm] using n)), sub_le_iff_le_add'.2 (l θ θ' ω n)⟩

theorem continuous_totalRankDeviation (z : 0 ≤ D) : Continuous fun θ => totalRankDeviation (A θ) D σ := h.continuous_of_le _ fun _ _ _ n => totalRankDeviation_le_add z fun k _ => n k

theorem mem [Infinite α] : σ ∈ Set.Icc 0 1 :=
  Set.Icc.mem_iff_one_sub_mem.2 (isClosed_Icc.mem_of_tendsto (h.tendsto_rk 0) (.of_forall fun _ => ⟨rk_nonneg _, rk_le_one _⟩))

variable [PolyClosed R] [Q.Linear]

theorem continuous_fibre (z : 0 ≤ D) : Continuous fun θ => x.fibre (A θ) D := h.continuous_of (mass D) fun θ θ' ω n => by
  refine (Spec.dist_le ..).trans ((add_le_add (x.excess_relations_le (h.on θ) z (h.on θ') (le_card_ceil _))
    (x.excess_relations_le (h.on θ') z (h.on θ) (le_card_ceil _))).trans ?_)
  rw [← Finset.sum_add_distrib, mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (mul_add ..).symm.trans_le (mul_le_mul_of_nonneg_left (n k) (z k))

theorem continuous_window (z : 0 ≤ D) (a m) : Continuous fun θ => x.window κ (A θ) D a m :=
  (Lin.Map.continuous_preimage _).comp ((h.continuous_fibre z).sup continuous_const)

variable [Infinite α]

theorem continuous_torsion (z : 0 ≤ D) : Continuous fun θ => x.torsion (A θ) D σ :=
  h.continuous_of_le _ fun θ θ' _ n => x.torsion_le_add (h.on θ) z h.mem.1 (h.on θ') fun k _ => (excess_le_dist₂ ..).trans (n k)

theorem continuous_error (z : 0 ≤ D) : Continuous fun θ => x.error (A θ) D σ := (h.continuous_torsion z).add (h.continuous_totalRankDeviation z)

theorem integral_error_le {θ₀} (z : 0 ≤ D) (l : ∀ θ ∈ Adele.cell 1, totalRankDeviation (A (θ₀ + θ)) D σ ≤ η) :
    ∫ θ in Adele.cell 1, x.error (A (θ₀ + θ)) D σ ≤ (∫ θ in Adele.cell 1, x.torsion (A (θ₀ + θ)) D σ) + η := by
  have i := (h.continuous_totalRankDeviation z).onCellAt θ₀
  unfold error; rw [integral_add ((h.continuous_torsion z).onCellAt _) i]
  simpa using setIntegral_mono_on i (integrable_const _) Adele.measurableSet_cell l

theorem bound_error (M : ℝ) (θ₀) (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∫ θ in Adele.cell 1, x.error (A (θ₀ + θ)) D σ ≤ b + η := by
  have q := half_pos (half_pos p)
  obtain ⟨ω, w, l⟩ := exists_pos_mul_lt q M
  have := eventually_forall_cell (l := 𝓝[>] 0) (P := fun ε θ => ∀ D, Thin ε D → mass D ≤ M → totalRankDeviation (A θ) D σ ≤ η / 2) fun θ =>
    ((eventually_totalRankDeviation (M := M) h.mem (h.tendsto_rk θ) q).prod_mk (h.eventually_near θ w)).mono fun _ ⟨e, n⟩ D t m => by
      linarith [e D t m, totalRankDeviation_le_add (σ := σ) t.nonneg fun k _ => n k, mul_le_mul_of_nonneg_right m w.le]
  filter_upwards [this θ₀, h.bound M θ₀ _ (half_pos p)] with ε u v D t m using by linarith [v D t m, h.integral_error_le t.nonneg fun θ i => u θ i D t m]

theorem exists_good (θ) (p : 0 < ω) : ∃ e, ∀ M, ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M →
    ∃ θ', (∀ k, dist (A θ' k) (A θ k) ≤ ω) ∧ x.error (A θ') D σ ≤ e := by
  obtain ⟨δ, d, n⟩ := h.near ω p
  obtain ⟨a, q⟩ := exists_share d
  refine ⟨(b + 1) / (volume.restrict (Adele.cell 1)).real (Metric.closedBall a δ), fun M => (h.bound_error M (θ - a) one_pos).mono fun ε k D t m => ?_⟩
  have c := (h.continuous_error t.nonneg).comp' (continuous_const_add (θ - a))
  obtain ⟨θ', i, least⟩ := (isCompact_closedBall a δ).exists_isMinOn (Metric.nonempty_closedBall.2 d.le) c.continuousOn
  refine ⟨θ - a + θ', n _ _ (by convert mem_closedBall_iff_norm.1 i using 2; ring), (le_div_iff₀ q).2 (le_trans ?_ (k D t m))⟩
  exact (setIntegral_ge_of_const_le_real measurableSet_closedBall (measure_ne_top _ _) (isMinOn_iff.1 least) (Integrable.integrableOn c.onCell)).trans
    (setIntegral_le_integral c.onCell (.of_forall fun _ => x.error_nonneg t.nonneg h.mem.1))

attribute [local irreducible] window jets error mass

theorem tendsto_error (θ) : Tendsto (fun D => x.error (A θ) D σ / mass D) (heavy α) (𝓝 0) :=
  Metric.tendsto_nhds.2 fun η p => by
    obtain ⟨e, k⟩ := h.exists_good θ (ω := η / 4) (by positivity)
    refine eventually_fineOrdersLargeMass_iff.2 ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 * e / η)] with M z l
    refine eventually_fine.2 ((k M).mono fun ε k D t m => ?_)
    obtain ⟨θ', n, i⟩ := k D t m.le
    rw [Real.dist_0_eq_abs, m, abs_of_nonneg (div_nonneg (x.error_nonneg t.nonneg h.mem.1) z.le), div_lt_iff₀ z]
    linarith [m ▸ x.error_le_add (h.on θ') t.nonneg h.mem.1 (h.on θ) fun k _ => n k, (div_lt_iff₀ p).1 l]

theorem exists_tendsto (θ) (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) : ∃ J, Tendsto (fun D => x.window κ (A θ) D (mass D / 2) m) (heavy α) (𝓝 J) :=
  exists_tendsto_largeMassFilter fun η p => by
    obtain ⟨ω, w, l⟩ := exists_pos_mul_lt p (16 * m)
    obtain ⟨e, k⟩ := h.exists_good θ w
    have lim := ((((tendsto_id.const_div_atTop m).mul_const e).const_mul 12).add_const (16 * m * ω)).eventually_lt_const (u := η) (by simpa)
    obtain ⟨s, i, hs, ms⟩ := (lim.and ((eventually_gt_atTop 0).and (eventually_ge_atTop m))).exists
    refine ⟨2 * s, by positivity, fun M => (eventually_thin_add (k (M + 2 * s))).mono fun ε k D D' t t' u v => lt_of_le_of_lt ?_ i⟩
    obtain ⟨θ', n, i⟩ := k D D' t t' (by simp [v, u.2])
    have near {E} (z : 0 ≤ E) (l : E ≤ D + D') (g : s ≤ mass E / 2) :
        dist (x.window κ (A θ') E (mass E / 2) m) (x.window κ (A θ) E (mass E / 2) m) ≤ 4 * (m / s * e + 2 * m * ω) := by
      refine (x.dist_window_near (h.on θ') z h.mem.1 hm fit (hs.trans_le g) (ms.trans g) le_rfl (add_halves _).le (h.on θ) fun k _ => n k).trans ?_
      have : 0 < mass E := by linarith
      rw [mul_add (m / _)]; gcongr 4 * (m / ?_ * ?_ + ?_)
      exacts [x.error_nonneg z h.mem.1, (x.error_mono (h.on θ') z h.mem.1 l).trans i, le_of_eq (by field_simp)]
    refine (dist_triangle4_left (x.window κ (A θ') D (mass D / 2) m) (x.window κ (A θ') D' (mass D' / 2) m) _ _).trans ?_
    dsimp only [id]
    linarith [near t.nonneg (le_add_of_nonneg_right t'.nonneg) (by linarith [u.1]), near t'.nonneg (le_add_of_nonneg_left t.nonneg) (by linarith),
      mul_le_mul_of_nonneg_left i (div_nonneg hm hs.le), x.dist_window_le (a := mass D / 2) (a' := mass D' / 2) (h.on θ') t.nonneg h.mem.1 hm fit hs ms t'.nonneg
        (by linarith [u.1]) (by linarith [u.1]) (by linarith) (by linarith)]

theorem hasJets (θ) : x.HasJets (A θ) σ :=
  ⟨h.on θ, h.mem, h.tendsto_error θ, fun hm fit => by unfold jets; exact tendsto_nhds_limUnder (h.exists_tendsto θ hm fit)⟩

variable (hm : 0 ≤ m) (fit : m ≤ Nat.card κ)
include hm fit

theorem continuous_jets : Continuous fun θ => x.jets κ (A θ) m := h.continuous_of _ fun θ θ' _ => (h.hasJets θ).dist_le hm fit (h.hasJets θ')

theorem uniform (p : 0 < η) (a : ℝ) : ∀ᶠ D in heavy α, ∀ θ, ‖θ‖ ≤ a → dist (x.window κ (A θ) D (mass D / 2) m) (x.jets κ (A θ) m) ≤ η := by
  refine eventually_forall_ball (fun θ => ?_) ..
  obtain ⟨ω, w, l⟩ := exists_pos_mul_lt p (16 * m)
  have j := h.hasJets θ
  have := (((tendsto_iff_dist_tendsto_zero.1 (j.tendsto hm fit)).add (j.error.const_mul (8 * m))).add_const (16 * m * ω)).eventually_le_const (u := η) (by simpa)
  filter_upwards [(this.and (eventually_le_half_mass α m)).prod_mk (h.eventually_near θ w)] with ⟨D, θ'⟩ ⟨⟨e, z, q, l⟩, n⟩
  refine (dist_triangle4_left (x.window κ (A θ) D (mass D / 2) m) (x.jets κ (A θ) m) _ _).trans (le_trans ?_ e)
  dsimp only at *
  have : 0 < mass D := by linarith
  grw [x.dist_window_near j.on z h.mem.1 hm fit q l le_rfl (add_halves _).le (h.on θ') fun k _ => n k, j.dist_le hm fit (h.hasJets θ') n]
  exact le_of_eq (by field_simp; ring)

theorem integral_dist_window {D' a' θ₀} (hs : 0 < s) (l : m ≤ s) (z : 0 ≤ D) (z' : 0 ≤ D') (i : s ≤ a) (k : a + s ≤ mass D) (i' : s ≤ a') (k' : a' + s ≤ mass D')
    (good : ∫ θ in Adele.cell 1, x.error (A (θ₀ + θ)) (D + D') σ ≤ e) :
    ∫ θ in Adele.cell 1, dist (x.window κ (A (θ₀ + θ)) D a m) (x.window κ (A (θ₀ + θ)) D' a' m) ≤ 4 * (m / s * e) := by
  have c := h.continuous_error (add_nonneg z z')
  refine (integral_mono (((h.continuous_window z ..).dist (h.continuous_window z' ..)).onCellAt _)
    (((c.onCellAt θ₀).const_mul _).const_mul _) fun θ => x.dist_window_le (h.on (θ₀ + θ)) z h.mem.1 hm fit hs l z' i k i' k').trans ?_
  simp only [integral_const_mul]; gcongr

theorem integral_dist_le {θ₀ ε} (hs : 0 < s) (l : m ≤ s) (p : 0 < ε) (t : Thin ε D) (i : s ≤ a) (k : a + s ≤ mass D)
    (good : ∀ D', Thin (ε + ε) D' → mass D' ≤ 2 * mass D → ∫ θ in Adele.cell 1, x.error (A (θ₀ + θ)) D' σ ≤ e) (lt : b < e) :
    ∫ θ in Adele.cell 1, dist (x.window κ (A (θ₀ + θ)) D a m) (x.jets κ (A (θ₀ + θ)) m) ≤ 8 * (m / s * e) := by
  refine le_of_forall_pos_le_add fun η q => ?_
  have tri {f g u : Adele → K.Res.Sub κ} (a : Continuous f) (b : Continuous g) (c : Continuous u) : ∫ θ in Adele.cell 1, dist (f (θ₀ + θ)) (u (θ₀ + θ)) ≤
      (∫ θ in Adele.cell 1, dist (f (θ₀ + θ)) (g (θ₀ + θ))) + ∫ θ in Adele.cell 1, dist (g (θ₀ + θ)) (u (θ₀ + θ)) := by
    rw [← integral_add ((a.dist b).onCellAt _) ((b.dist c).onCellAt _)]
    exact integral_mono ((a.dist c).onCellAt _) (((a.dist b).add (b.dist c)).onCellAt _) fun _ => dist_triangle ..
  obtain ⟨M, u, g⟩ := ((eventually_fineOrdersLargeMass_iff.1 (h.uniform hm fit q (‖θ₀‖ + Adele.cellSize))).and (eventually_ge_atTop (2 * s))).exists
  obtain ⟨δ, v, d⟩ := ((eventually_thin_add (h.bound_error (mass D + M) θ₀ (sub_pos.2 lt))).and self_mem_nhdsWithin).exists
  have := fine_neBot (α := α) (M := M) (by linarith); have := fine_neBot (α := α) (mass_nonneg t.nonneg)
  obtain ⟨E, w, te, rfl⟩ := (u.and (fine_thin d)).exists
  obtain ⟨F, ⟨tf, mf⟩, tf', -⟩ := ((fine_thin (α := α) (M := mass D) d).and (fine_thin p)).exists
  have j := h.continuous_jets hm fit; have c := h.continuous_window (κ := κ) te.nonneg (mass E / 2) m; have c' := h.continuous_window (κ := κ) tf.nonneg a m
  have last := setIntegral_mono_on ((c.dist j).onCellAt θ₀) (integrable_const _) Adele.measurableSet_cell fun _ m => w _ (norm_add_cell θ₀ m)
  simp only [integral_const, probReal_univ, one_smul] at last
  linarith [tri (h.continuous_window t.nonneg a m) c' j, tri c' c j,
    h.integral_dist_window hm fit hs l t.nonneg tf.nonneg i k i (mf ▸ k) (good _ (t.add tf') (by simp [mf, two_mul])),
    add_sub_cancel b e ▸ h.integral_dist_window (a' := mass E / 2) hm fit hs l tf.nonneg te.nonneg i (mf ▸ k) (by linarith) (by linarith) (v F E tf te (by simp [mf]))]

end Circle

structure Circles {β : Type*} (x : Row α 𝒜) (A : β → Adele → α → K.Sub Unit) (σ : β → ℝ) (b : ℝ) : Prop where
  circle (y) : x.Circle (A y) (σ y) b
  bound (M : ℝ) : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∀ y θ₀, ∫ θ in Adele.cell 1, x.torsion (A y (θ₀ + θ)) D (σ y) ≤ b + 1
  misfit (M : ℝ) : ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∀ y θ₀, ∫ θ in Adele.cell 1, Orbits.totalRankDeviation (A y (θ₀ + θ)) D (σ y) ≤ η

variable [PolyClosed R] [Q.Linear] [Infinite α] {β : Type*} {A : β → Adele → α → K.Sub Unit} {σ : β → ℝ}

theorem Circles.bound_error (h : x.Circles A σ b) (M : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∀ y θ₀, ∫ θ in Adele.cell 1, x.error (A y (θ₀ + θ)) D (σ y) ≤ b + 2 := by
  filter_upwards [h.bound M, h.misfit M 1 one_pos] with ε k f D t m y θ₀
  unfold error; rw [integral_add (((h.circle y).continuous_torsion t.nonneg).onCellAt _) (((h.circle y).continuous_totalRankDeviation t.nonneg).onCellAt _)]
  linarith [k D t m y θ₀, f D t m y θ₀]

theorem Circles.uniform (h : x.Circles A σ b) (M : ℝ) : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → mass D ≤ M → ∀ {κ : Type} [Finite κ] {m s a : ℝ}, 0 ≤ m →
    m ≤ Nat.card κ → 0 < s → m ≤ s → s ≤ a → a + s ≤ mass D →
      ∀ y θ₀, ∫ θ in Adele.cell 1, dist (x.window κ (A y (θ₀ + θ)) D a m) (x.jets κ (A y (θ₀ + θ)) m) ≤ 8 * (m / s * (b + 2)) := by
  obtain ⟨δ, k, p⟩ := ((h.bound_error (2 * M)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (half_pos p)] with ε e D t g κ _ m s a hm fit hs l i j y θ₀
  exact (h.circle y).integral_dist_le hm fit hs l e.1 t i j (fun D' t m => k D' (t.mono (by linarith [e.2])) (by linarith) y θ₀) (by simp)

end RankTwoForms.Integers.Orbits.Row
