import Gln.Reciprocity.FontaineMazur.Local.Fibres.LongMarking
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePointsCutoff

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal

namespace FontaineMazurTheory.Local

open Cover Principle

namespace Long

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ} {ε M V ω r : ℝ}
  {y : Pt K → RealFiltration G.Sub}

def HasLongSections (𝒞 : T.Curves G g) (A ω r : ℝ) : Prop :=
  ∀ {B : Set (Pt K)} {A' D} {𝒱 : Set T.Place} {t e : ℝ}, IsCompact B → IsLip g A' D → tsupport D ⊆ B →
    MeasurableSet 𝒱 → volume 𝒱 ≠ ⊤ → 0 < t → 0 < e → ∀ᶠ n : ℝ in atTop, ∀ z : Marking G g, z.HasOrder 1 A → z.room = 1 →
    z.high - z.low = n → (∀ i, ∃ H, HtLE (z.value i) H) → ∀ᶠ l : ℝ in atTop,
    HasSections g 𝒞.curve (z.eta T) (ω * n) r ((Pt.central l * ·) '' B) (Cover.left (.central l) D)
      ((exp l * t) • T.depth 𝒱) (exp l * e)

theorem hasSections_affine {S B D δ e} {k : ℝ≥0} (pos : 0 < k) (h : HasSections g S y (ω / k) r B D δ e) (b : ℝ) :
    HasSections g S (fun x => (k • y x).translate b) ω r B D δ e := by
  refine h.imp fun A h => h.mono fun d h θ hθ => (h θ hθ).imp fun p h c => ?_
  simpa only [step_translate, step_smul pos.ne', ← sub_div, ← add_div, sub_right_comm c b, sub_add_eq_add_sub c b] using h ((c - b) / k)

theorem hasFarSections (h : T.IsRegular g ε M y) {𝒞 : T.Curves G g} (doubling : g.Doubling V) (ε_le : ε ≤ 1) (hω : 0 < ω)
    (long : HasLongSections 𝒞 (1088 * V ^ 2 * M ^ 2 / ε) (ω / (3 * M)) r) :
    HasFarSections T g 𝒞.curve y (40 * ε) (60 * M) ω r := by
  intro B A D 𝒱 t e hB hD sub meas fin ht he
  have hM := h.one_le
  obtain ⟨n, hn, long, z, order, room, length, heights, near⟩ := ((eventually_ge_atTop 3).and
    ((long hB hD sub meas fin ht he).and (h.eventually_exists_marking 𝒞 doubling ε_le))).exists
  have hk : ((3 * M / n).toNNReal : ℝ) = 3 * M / n := coe_toNNReal _ (by positivity)
  have pos : 0 < (3 * M / n).toNNReal := toNNReal_pos.2 (by positivity)
  generalize (3 * M / n).toNNReal = k at hk pos near
  obtain ⟨a, b, -, inside⟩ := exists_subset_strip hB
  obtain ⟨u, far⟩ := eventually_atTop.1 <| eventually_comap.1 <| near.and <|
    (((z.tendsto_mean_eta 𝒞).const_mul (k : ℝ)).add_const (2 * M)).eventually (Metric.closedBall_mem_nhds _ hω)
  filter_upwards [long z order room length heights, eventually_ge_atTop (u - a)] with l long hl
  refine ⟨fun X => (k • z.eta T X).translate (2 * M), k * z.mean + 2 * M, ?_, hasSections_affine pos ?_ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨near, mean⟩ := far (l + x.u) (by linarith [(inside hx).1]) (.central l * x) rfl
    refine ⟨⟨const_le_affine pos (order.const_le_eta T _) ?_, affine_le_const pos (z.eta_le_zero T _) (by linarith)⟩, near, ?_⟩
    · rw [hk, Marking.span, length]; field_simp; linarith
    · rw [Fibres.mean_translate_of G.dim_eq, mean_smul]; exact mean
  · rwa [hk, div_div_eq_mul_div, mul_div_right_comm]

end Long

theorem Long.exists_hasLongSections : ∃ c ≥ (1 : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {N A ω r : ℝ}, 𝒞.BoundedBy N → 1 ≤ A → ω ≤ 1 → 0 < r → c * A * r ≤ ω →
    Long.HasLongSections 𝒞 A ω r := by
  refine ⟨1200, by norm_num, fun {K _ _ Λ G g T 𝒞 γ A ω r} bounded hA ω_le hr small B A' D 𝒱 t e hB hD sub meas fin ht he => ?_⟩
  have hω : 0 < ω := lt_of_lt_of_le (by positivity) small
  have hγ := bounded.two_le
  have rA : r ≤ A * r := le_mul_of_one_le_left hr.le hA
  have ev (a : ℝ) : ∀ᶠ P : ℝ in atTop, a / P ≤ e / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const (by positivity)
  have ge := eventually_ge_atTop (α := ℝ)
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn TowerGroup.continuous_u.continuousOn
  obtain ⟨c, hc, C, main⟩ := exists_hasSections_strip R
  obtain ⟨s, sup⟩ := hD.lipschitz.continuous.bounded_above_of_compact_support hD.hasCompactSupport
  obtain ⟨σ, hσ, σs, σA⟩ := ((eventually_gt_atTop 0).and ((ge s).and (ge A'))).exists
  obtain ⟨P, γP, e₁⟩ := ((ge γ).and (ev (σ ^ 2))).exists
  have lim : Tendsto (fun n : ℝ => ω * n) atTop atTop := tendsto_id.const_mul_atTop hω
  filter_upwards [ge 0, lim.eventually (ge (3 + 8 * γ)), lim.eventually (ge (c * P * σ)),
    lim.eventually (ge (c * t * volume.real 𝒱)), lim.eventually (ev (c * P ^ 2 * σ ^ 3))]
    with n hn source drift depth e₂ z order _ length heights
  obtain ⟨M, size, γM, PM, σM, vol, e₃⟩ := ((eventually_hasSize order heights).and <| (ge γ).and <| (ge (c * P)).and <|
    (ge (c * σ)).and <| (ge (volume.real 𝒱)).and (ev 1)).exists
  filter_upwards [tendsto_exp_atTop.eventually (ge (M ^ C * exp z.high))] with l far
  refine main (boundedBy_mono bounded γM) size far ((inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)) order
    bounded.conductor (by linarith) hr le_rfl (by linarith) ?_ ?_
    ⟨fun x => hD.nonneg ((Pt.central l)⁻¹ * x), hD.hasCompactSupport.comp_homeomorph (.mulLeft _), fun x y => ?_⟩ hσ
    (fun x => (le_of_abs_le (sup _)).trans σs) (fun x ne => ?_) γP PM σM drift meas
    ((ENNReal.le_ofReal_iff_toReal_le fin (by linarith)).2 vol) ht.le depth (by rw [← one_div]; linarith)
  · rw [Marking.span, length, mul_div_cancel_right₀ _ hr.ne']
    linear_combination (n + 3) / 2 * small + 400 * (n + 3) * rA + source / 2 + 3 / 2 * ω_le
  · rintro _ ⟨x, hx, rfl⟩
    change l - R ≤ l + x.u
    linarith [(abs_le.1 (hR x hx)).1]
  · exact (hD.lipschitz.mono σA _ _).trans_eq (by rw [g.dist_mul_left])
  · simpa [neg_add_eq_sub] using hR _ (sub (subset_tsupport D ne))

theorem exists_hasFarSections : ∃ c ≥ (1 : ℝ), ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {y : Pt K → RealFiltration G.Sub} {N V ε M ω r : ℝ}, 𝒞.BoundedBy N →
    g.Doubling V → T.IsRegular g ε M y → ε ≤ 1 → ω ≤ 1 → 0 < r → c * V ^ 2 * M ^ 3 * r ≤ ε * ω →
    HasFarSections T g 𝒞.curve y (40 * ε) (60 * M) ω r := by
  obtain ⟨c, hc, long⟩ := Long.exists_hasLongSections
  refine ⟨3264 * c, by linarith, fun {K _ _ Λ G g T 𝒞 y N V ε M ω r} bounded doubling h ε_le ω_le hr small => ?_⟩
  have hM := h.one_le
  have hε := h.pos
  have hV := doubling.one_le
  have hω : 0 < ω := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) small) hε.le
  have hA : 1 ≤ 1088 * V ^ 2 * M ^ 2 / ε := by grw [← hM, ← hV, ε_le]; norm_num
  intro B A D 𝒱 t e
  exact Long.hasFarSections h doubling ε_le hω
    (long bounded hA (div_le_one_of_le₀ (by linarith) (by positivity)) hr (by field_simp; linarith))

end FontaineMazurTheory.Local
