import Gln.Reciprocity.FontaineMazur.Local.Fibres.Parameters

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover

structure SmoothFibres (C C' : ℕ) {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    (T : Sites K Λ) (bad : Finset ℕ) (z : Marking G g) (M : ℝ) : Prop where
  far : ∀ {M' u : ℝ}, M ≤ M' → M' ^ C' * exp z.high ≤ exp u →
    volume {x ∈ strip u (u + 1) | ¬z.IsFibre T bad x (z.eta T x) (M ^ C)⁻¹ (exp u) (exp u / M ^ C) M⁻¹ M'⁻¹} ≤
      .ofReal M'⁻¹
  near : ∀ {u u' : ℝ}, u' ≤ u + 1 → (∀ i x, x.u ∈ Icc (u - M⁻¹) (u' + M⁻¹) → z.divisor i x = 0) →
    volume {x ∈ strip u u' | ¬∃ h : RealFiltration G.Sub, h.IsBounded (M ^ 2) ∧ z.mean - M⁻¹ ≤ h.mean ∧
      HtLE h (M ^ C' * (exp u + exp z.high)) ∧ z.IsFibre T bad x h (M ^ C)⁻¹ (M ^ C' * (exp u + exp z.high))
        (exp u / M ^ C) M⁻¹ (M ^ C' * (1 + exp (z.high - u)))} ≤ .ofReal M⁻¹
  law : ∀ {u : ℝ}, M ^ C' * exp z.high ≤ exp u →
    volume {x ∈ strip u (u + 1) | ∃ c, z.limitAbove T c + M⁻¹ < weightAbove (z.eta T x) c} ≤ .ofReal M⁻¹

theorem exists_smoothFibres : ∃ C C' : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M : ℝ}, 𝒞.BoundedBy M → z.HasSize M →
    SmoothFibres C C' T 𝒞.bad z M := by
  obtain ⟨W, H⟩ := eventually_atTop.1 (Core.eventually_far.and Core.eventually_near)
  obtain ⟨k, large, hk⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop W).and
    (eventually_ge_atTop 38)).exists
  replace H {M : ℝ} (two : 2 ≤ M) := H (M ^ k) (large.trans (by gcongr))
  have pow {M : ℝ} (two : 2 ≤ M) : M ^ 38 ≤ M ^ k := pow_le_pow_right₀ (by linarith) hk
  refine ⟨12, k * 600, fun {K _ _ Λ G g T 𝒞 z M} bounded size => ?_⟩
  have two := bounded.two_le
  have far {M' u : ℝ} (le : M ≤ M') (h : M' ^ (k * 600) * exp z.high ≤ exp u) :=
    (H (two.trans le)).1 (u := u) bounded size le (pow (two.trans le)) (by rwa [← pow_mul])
  refine ⟨far, fun short avoids => ?_, fun h => le_trans (measure_mono ?_) (far le_rfl h)⟩
  · rw [pow_mul]; exact (H two).2 bounded size (pow two) short avoids
  · exact fun x ⟨mem, c, lt⟩ => ⟨mem, fun fibre => lt.not_ge
      (Marking.IsFibre.law_le fibre size (Core.isBounded_eta size x) (by positivity) (by positivity) c).2.1⟩

theorem exists_sections_limitAbove : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M d : ℝ} {N : ℝ → ℝ}, 𝒞.BoundedBy M →
    z.HasSize M → 2 * M ^ 2 < d → Weil.IsTest N → 0 ≤ N → z.Avoids (base N) →
    d - Weil.deg N ∈ Ioc 0 (2 * M ^ 2) → Weil.Q N ≤ exp z.high →
    (∀ u, Weil.zeroTerm N u ≤ M⁻¹ * exp u + exp z.high) →
    ∃ V, z.IsLevel (𝒞.curve d) V N M⁻¹ (M ^ C * exp z.high) ∧ z.limitAbove T (Weil.deg N - d) - M⁻¹ ≤ d * val V := by
  refine ⟨6 * 7, fun {K _ _ Λ G g T 𝒞 z M d N} bounded size hd test nonneg avoids deg hQ null => ?_⟩
  have two := bounded.two_le; have sq := sq_nonneg M
  obtain ⟨U, levels, dim⟩ := z.exists_hasLevels (𝒞.isCurve (d := d) (by linarith)) bounded.conductor size two (R := M ^ 6)
    (le_self_pow₀ (by linarith) (by simp))
  obtain ⟨V, -, level, le⟩ := levels le_rfl test nonneg avoids (deg.2.trans (Core.mul_pow_le two 2 4))
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩ le_rfl hQ null
  have key := Core.limitAbove_le bounded size (by linarith) levels test nonneg avoids (by linarith [deg.2])
    (by linarith [deg.1])
  have : 4 * M ^ 2 / M ^ 6 + (M ^ 6)⁻¹ ≤ M⁻¹ := by
    have : 8 * M ^ 2 ≤ M ^ 5 := Core.mul_pow_le two 2 3
    field_simp; linarith only [this, one_le_pow₀ (n := 2) (one_le_two.trans two)]
  exact ⟨V, by rwa [pow_mul], by linarith⟩

end FontaineMazurTheory.Local
