import Gln.Reciprocity.FontaineMazur.Local.Lipschitz.PathContacts

noncomputable section

open MeasureTheory Set Filter Topology MetricLattice Function

namespace FontaineMazurTheory.Local.Lipschitz

open Principle

variable {K : Type} [Group K] [TowerGroup K] {g : Gauge K} {A d : ℝ} {D E w : Pt K → ℝ} {Λ : DepthSpace} {W : Bundle Λ}
  {T : Sites K Λ} {bad : Finset ℕ} {Q : g.Form} {S : (Pt K → ℝ) → W.Sub} {q : Pt K → Λ} {δ₀ : Λ}

theorem tendsto_contact (c : T.IsCurve bad Q d S) (hD : IsLip g A D) (one : 1 ≤ A) (hE : g.IsDivisor E)
    (apart : Disjoint (tsupport D) (tsupport E)) (large : ∫ x, (D + E) x ≤ d) (nonneg : 0 ≤ δ₀)
    (lim : ∀ x ∈ tsupport D, Tendsto (fun t : ℝ => size (t • δ₀ ⊓ q x)) atTop (𝓝 (w x)))
    (cont : ContinuousOn w (tsupport D))
    (thin : ∀ ε > (0 : ℝ), ∃ θ > 0, ∀ {L ξ x}, IsLip g (A + A) L → IsLip g (A + A) ξ → (∀ y, ξ y ≤ θ) →
      support ξ ⊆ g.ball x θ → L + ξ ≤ D → x ∈ tsupport D → ∀ δ : Λ, 0 ≤ δ →
      |d * contact δ (S (L + E)) (S (L + ξ)) - (∫ y, ξ y) * size (δ ⊓ q x)| ≤ ε * ∫ y, ξ y) :
    Tendsto (fun t : ℝ => d * contact (t • δ₀) (S D) (S E)) atTop (𝓝 (∫ x, D x * w x)) := by
  have sub {L} (h : g.IsDivisor L) (le : L ≤ D) : support L ⊆ tsupport D := fun x hx =>
    subset_tsupport _ fun z => hx (le_antisymm ((le x).trans z.le) (h.nonneg x))
  have int {L} (h : g.IsDivisor L) (le : L ≤ D) : Integrable fun x => L x * w x :=
    (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_left ..).trans (sub h le))).1
      ((h.continuous.continuousOn.mul cont).integrableOn_compact hD.hasCompactSupport)
  have meet {L} (h : g.IsDivisor L) (le : L ≤ D) : S (L + E) = S L ⊓ S E := c.map_add h hE fun x =>
    or_iff_not_imp_right.2 fun hx => image_eq_zero_of_notMem_tsupport (disjoint_left.1 apart (sub h le hx))
  have dim {L} (h : g.IsDivisor L) (le : L ≤ D + E) : d * val (S L) = d - ∫ x, L x := (c.val_eq h).trans
    (max_eq_left (by linarith [integral_mono h.integrable ((isDivisor_of_isLip hD).add hE).integrable le]))
  have span {L} (h : g.IsDivisor L) (le : L ≤ D) : S L ⊔ S E = ⊤ := by
    refine eq_of_le_of_val_le le_top (le_of_mul_le_mul_left ?_ c.pos)
    have h1 := dim (h.add hE) (add_le_add le le_rfl)
    rw [meet h le, integral_add' h.integrable hE.integrable] at h1
    rw [show val (⊤ : W.Sub) = 1 from c.dim_eq]
    linarith [congrArg (d * ·) (val_sup_add_val_inf (S L) (S E)), dim h (le_add_of_le_of_nonneg le hE.nonneg),
      dim hE (le_add_of_nonneg_left hD.nonneg)]
  refine Metric.tendsto_nhds.2 fun e he => ?_
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt he (4 * ∫ x, D x)
  suffices ∀ᶠ t : ℝ in atTop, |d * contact (t • δ₀) (S D) (S E) - ∫ x, D x * w x| ≤ 4 * ε * ∫ x, D x from
    this.mono fun _ h => h.trans_lt (by linarith)
  obtain ⟨θ, hθ, thin⟩ := thin ε pos
  refine thin_induction hD one (half_pos hθ) (p := fun L =>
    ∀ᶠ t : ℝ in atTop, |d * contact (t • δ₀) (S L) (S E) - ∫ x, L x * w x| ≤ 4 * ε * ∫ x, L x) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    simp [c.map_zero, contact_comm (smul_nonneg ht nonneg) ⊤, contact_of_le le_top]
  intro L ξ x hL hξ small near le hx ih
  have dL := isDivisor_of_isLip hL
  have dξ := isDivisor_of_isLip hξ
  have LD := (le_add_of_nonneg_right hξ.nonneg).trans le
  have ξD := (le_add_of_nonneg_left hL.nonneg).trans le
  have at_ {y} (hy : y ∈ tsupport D) (h : g.dist x y ≤ θ / 2) {t : ℝ} (ht : 0 ≤ t) :=
    thin hL hξ (fun y => by linarith [small y]) (fun z hz => show g.dist y z < θ by
      linarith [g.dist_triangle y x z, g.dist_comm x y, show g.dist x z < _ from near hz]) le hy _ (smul_nonneg ht nonneg)
  have self : g.dist x x ≤ θ / 2 := by simp; positivity
  have mean : |(∫ y, ξ y * w y) - (∫ y, ξ y) * w x| ≤ (∫ y, ξ y) * (2 * ε) := by
    rw [← integral_mul_const, ← integral_mul_const, ← integral_sub (int dξ ξD) (dξ.integrable.mul_const _)]
    refine norm_integral_le_of_norm_le (G := ℝ) (dξ.integrable.mul_const _) (.of_forall fun y => ?_)
    by_cases hy : ξ y = 0
    · simp [hy]
    have : 0 < ∫ y, ξ y := dξ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hξ.hasCompactSupport hξ.nonneg hy
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hξ.nonneg y)]
    refine mul_le_mul_of_nonneg_left (le_of_tendsto ((lim y (sub dξ ξD hy)).sub (lim x hx)).abs ?_) (hξ.nonneg y)
    filter_upwards [eventually_ge_atTop 0] with t ht
    obtain ⟨_, _⟩ := abs_le.1 (at_ hx self ht)
    obtain ⟨_, _⟩ := abs_le.1 (at_ (sub dξ ξD hy) (le_of_lt (near hy)) ht)
    exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) this, le_of_mul_le_mul_left (by linarith) this⟩
  have step : ∀ᶠ t : ℝ in atTop,
      |d * contact (t • δ₀) (S (L + ξ)) (S L ⊓ S E) - ∫ y, ξ y * w y| ≤ 4 * ε * ∫ y, ξ y := by
    filter_upwards [eventually_ge_atTop 0, Metric.tendsto_nhds.1 (lim x hx) ε pos] with t ht close
    rw [← meet dL LD, contact_comm (smul_nonneg ht nonneg)]
    obtain ⟨_, _⟩ := abs_le.1 (at_ hx self ht)
    obtain ⟨_, _⟩ := abs_le.1 mean
    obtain ⟨a, b⟩ := abs_le.1 close.le
    have : 0 ≤ ∫ y, ξ y := integral_nonneg hξ.nonneg
    exact abs_le.2 ⟨by linarith [mul_le_mul_of_nonneg_left a this], by linarith [mul_le_mul_of_nonneg_left b this]⟩
  filter_upwards [eventually_ge_atTop 0, ih, step, (tendsto_id.atTop_div_const two_pos).eventually (ih.and step)]
    with t ht a b ⟨a', b'⟩
  have flag := c.anti dL (dL.add dξ) (le_add_of_nonneg_right hξ.nonneg)
  have half : 0 ≤ (t / 2) • δ₀ := smul_nonneg (by positivity) nonneg
  have upper := mul_le_mul_of_nonneg_left (contact_le_add_inf (smul_nonneg ht nonneg) flag (S E)) c.pos.le
  have lower := mul_le_mul_of_nonneg_left (add_le_contact_add half half flag (le_top.trans (span (dL.add dξ) le).ge)) c.pos.le
  rw [← add_smul, add_halves] at lower
  simp only [Pi.add_apply, add_mul, id] at a' b' ⊢
  rw [integral_add (int dL LD) (int dξ ξD), integral_add dL.integrable dξ.integrable]
  exact abs_le.2 ⟨by linarith [(abs_le.1 a').1, (abs_le.1 b').1], by linarith [(abs_le.1 a).2, (abs_le.1 b).2]⟩

variable (T)

theorem integrable_green (hE : g.IsDivisor E) {x : Pt K} (hx : x ∉ tsupport E) : Integrable (T.green E x) :=
  (T.integrable_kernel (f := fun φ => E (φ * x)) ⟨fun φ => hE.nonneg (φ * x), hE.continuous.comp (continuous_mul_const x),
    hE.hasCompactSupport.comp_homeomorph (.mulRight x), notMem_tsupport_iff_eventuallyEq.2
      ((notMem_tsupport_iff_eventuallyEq.1 hx).comp_tendsto ((continuous_mul_const x).tendsto' 1 x (one_mul x)))⟩).const_mul _

theorem integrable_indicator_one {𝒱 : Set T.Place} (h : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) :
    Integrable (𝒱.indicator 1 : T.Place → ℝ) := (integrable_indicator_iff h).2 (integrableOn_const fin)

theorem tendsto_size_inf {𝒱 : Set T.Place} (h : MeasurableSet 𝒱) (fin : volume 𝒱 ≠ ⊤) {f : T.Place → ℝ}
    (hf : Integrable f) (nonneg : ∀ v, 0 ≤ f v) :
    Tendsto (fun t : ℝ => size (t • T.depth 𝒱 ⊓ T.chart f)) atTop (𝓝 (∫ v in 𝒱, f v)) := by
  have i := integrable_indicator_one T h fin
  have eq (t : ℝ) : size (t • T.depth 𝒱 ⊓ T.chart f) = ∫ v, (t • 𝒱.indicator 1 ⊓ f) v :=
    (congrArg size ((T.chart.map_inf (i.smul t) hf).trans (congrArg (· ⊓ _) (T.chart.map_smul t i)))).symm.trans
      (T.chart.size_eq ((i.smul t).inf hf))
  simp only [eq, ← integral_indicator h]
  refine tendsto_integral_filter_of_dominated_convergence f (.of_forall fun t => ((i.smul t).inf hf).1)
    ((eventually_ge_atTop 0).mono fun t ht => .of_forall fun v => ?_) hf (.of_forall fun v => tendsto_const_nhds.congr' ?_)
  · by_cases hv : v ∈ 𝒱 <;> simp [hv, nonneg v, abs_of_nonneg, ht]
  · filter_upwards [eventually_ge_atTop (f v)] with t ht
    by_cases hv : v ∈ 𝒱 <;> simp [hv, nonneg v, ht]

end FontaineMazurTheory.Local.Lipschitz
