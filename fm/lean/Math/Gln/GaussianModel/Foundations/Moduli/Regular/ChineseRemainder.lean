import Gln.GaussianModel.Foundations.Moduli.Regular.Transverse

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Filter Topology Set MeasureTheory Rules GaussianFoundations.Flow

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {x : c.Valued Ω} {α α' φ ψ : line → ℝ} {ε : ℝ}

theorem exists_compact_part (p : IsProfile α) (hε : 0 < ε) : ∃ S ⊆ α.support, IsCompact S ∧ mass α ≤ mass (S.indicator α) + ε := by
  obtain ⟨T, l, m, e⟩ := p.2.1.nullMeasurableSet_support.exists_measurable_subset_ae_eq
  choose S s k h using fun n : ℕ => m.exists_isCompact_sdiff_lt ((measure_mono (l.trans (subset_tsupport _))).trans_lt p.3.measure_lt_top).ne
    (μ := volume) (ε := (n : ENNReal)⁻¹) (by simp)
  obtain ⟨n, small⟩ := ((p.2.tendsto_setIntegral_nhds_zero (s := (T \ S ·))
    (tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (h n).le)).eventually_le_const hε).exists
  refine ⟨S n, (s n).trans l, k n, ?_⟩
  rwa [setIntegral_sdiff (k n).measurableSet p.2.integrableOn (s n), setIntegral_congr_set e, setIntegral_support, sub_le_iff_le_add',
    ← integral_indicator (k n).measurableSet] at small

variable (r : c.IsRegular x)
include r

theorem map_K_inf_T (p : IsProfile φ) (k w) : x (c.K k φ ⊓ c.σ.T k w) = x (c.K k φ) ⊓ x (c.σ.T k w) := by
  obtain rfl | pos := k.eq_zero_or_pos
  · ext z; obtain rfl : z = 0 := Subsingleton.elim ..; exact iff_of_true (zero_mem _) (zero_mem _)
  obtain ⟨f, rfl, -⟩ := exists_frame c.toCurve pos countable_empty
  have a := c.alg_K f.k φ; have a' := x.le (c.σ.const_T f.k w)
  have i := f.indep (f.off (c.on_K f.k φ)); have i' := f.indep (f.off (c.σ.on_T f.k w))
  have q := x.isPacking f.const f.packing; have n := x.le f.const
  have e : x (pack f.Φ _ ⊓ pack f.Φ _) = x (pack f.Φ _) ⊓ x (pack f.Φ _) := map_K_T r (c.isLeg_factor f) p w
  rw [← f.packing.packs.pack_inf, x.map_pack f.const f.packing a i, x.map_pack f.const f.packing a' i',
    x.map_pack f.const f.packing (Class.inf _ a a') (i.inf_left i'), ← q.packs.pack_inf] at e
  exact (x.inf_le a a').antisymm ((q.packs.pack_le_iff ((x.indep a n i).inf_left (x.indep a' n i')).base
    (x.indep (Class.inf _ a a') n (i.inf_left i')).base q.base_ne_bot).1 e.ge)

theorem comap_widen_K (p : IsProfile φ) {j k} (l : j ≤ k) : (x (c.K k φ)).comap (.widen l) = x (c.K j φ) := by
  have a := c.alg_K k φ; have t := c.σ.const_T k j
  have e : Lin.Sub.map (.widen l) ⊤ = x (c.σ.T k j) := by rw [c.σ.T_nat l, x.map_map _ (Class.top _), x.map_top]
  rw [← c.comap_widen_K l]
  refine (eq_of_le_of_rk_le (x.comap_le _ a) ?_).symm
  rw [x.rk_eq (Class.comap _ a), rk_comap, rk_comap, e, ← c.σ.T_nat l, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm, ← map_K_inf_T r p, x.rk_const t,
    x.rk_eq (Class.inf _ a (x.le t)), inf_comm]

theorem rk_inf_K_le (p : IsProfile φ) (a : IsProfile α) (a' : IsProfile α') {S S' : Set line} (k : IsCompact S) (k' : IsCompact S')
    (s : α.support ⊆ S) (s' : α'.support ⊆ S') (h : ∀ s ∈ S, ∀ t ∈ S', s⁻¹ * t ∉ c.periods x) (j) :
    rk (x (c.K j (φ + α)) ⊓ x (c.K j (φ + α'))) ≤ rk (c.K j (φ + α + α')) := by
  have off {α S} (a : IsProfile α) (s : α.support ⊆ S) : (c.graph (φ + α)).EqOff (c.graph φ) S := by
    simpa [c.graph_add p a] using (Curve.Div.EqOff.rfl (D := c.graph φ)).add (c.pureOn_graph a s)
  have le {α} (a : IsProfile α) := c.graph_mono p (p.add a) (le_add_of_nonneg_right a.1)
  have q := (p.add a).add a'
  refine sub_nonpos.1 (ge_of_tendsto (c.tendsto_overlap (x := x) (x' := x) (by simp) (le a) (le a') k k' (off a s) (off a' s')
    (by simpa only [c.meet_self])) ?_)
  filter_upwards [eventually_ge_atTop j, tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (φ + α + α'))] with n l big
  have anti {φ ψ} (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) := x.mono (c.alg_K _ _) (c.alg_K _ _) (c.K_anti p q l n)
  have e {ψ} (p : IsProfile ψ) (l : ψ ≤ φ + α + α') : rk (x (c.K n ψ)) = n - mass ψ :=
    (x.rk_eq (c.alg_K _ _)).trans ((c.rk_K p n).trans (max_eq_left (sub_nonneg.2 ((mass_mono p q l).trans big))))
  have l₀ : φ ≤ φ + α := le_add_of_nonneg_right a.1
  have l₁ : φ + α ≤ φ + α + α' := le_add_of_nonneg_right a'.1
  have l₂ : φ + α' ≤ φ + α + α' := by gcongr
  have := excess_comap_le₄ (.widen l) (x (c.K n (φ + α)) ⊓ x (c.K n (φ + α'))) (x (c.K n (φ + α + α')))
  rw [excess_of_ge₂ (le_inf (anti (p.add a) q l₁) (anti (p.add a') q l₂)), Lin.Sub.comap_inf, comap_widen_K r q, comap_widen_K r (p.add a),
    comap_widen_K r (p.add a')] at this
  change _ ≤ Fibres.overlap (x (c.K n _)) (x (c.K n _)) (x (c.K n _)) (x (c.K n _))
  rw [Fibres.overlap, inf_idem, inf_eq_left.2 (anti p (p.add a) l₀), inf_eq_right.2 (anti p (p.add a') (le_add_of_nonneg_right a'.1)),
    ← x.rk_eq (c.alg_K _ _)]
  linarith [rk_le_rk_add_excess (x (c.K j (φ + α)) ⊓ x (c.K j (φ + α'))) (x (c.K j (φ + α + α'))), rk_sup_add_inf (x (c.K n (φ + α))) (x (c.K n (φ + α'))),
    e p (l₀.trans l₁), e (p.add a) l₁, e (p.add a') l₂, e q le_rfl, mass_add (p.add a) a', mass_add p a']

theorem map_K_sup (p : IsProfile φ) (q : IsProfile ψ) (h : ∀ s t, ψ s < φ s → φ t < ψ t → s⁻¹ * t ∉ c.periods x) (k) :
    x (c.K k (φ ⊔ ψ)) = x (c.K k φ) ⊓ x (c.K k ψ) := by
  refine eq_of_le_of_rk_le (c.K_sup p q k ▸ x.inf_le (c.alg_K _ _) (c.alg_K _ _)) (le_of_forall_pos_le_add fun ε hε => ?_)
  have i := p.inf q; have a := p.sub i inf_le_left; have a' := q.sub i inf_le_right
  obtain ⟨S, s, n, m⟩ := exists_compact_part a (half_pos hε); obtain ⟨S', s', n', m'⟩ := exists_compact_part a' (half_pos hε)
  have b := a.indicator n.measurableSet; have b' := a'.indicator n'.measurableSet
  have anti {χ S} (p : IsProfile χ) (l : φ ⊓ ψ ≤ χ) (b : IsProfile (indicator S (χ - φ ⊓ ψ))) := x.mono (c.alg_K _ _) (c.alg_K _ _)
    (c.K_anti (i.add b) p (le_sub_iff_add_le'.1 (indicator_le_self' fun z _ => sub_nonneg.2 (l z))) k)
  grw [anti p inf_le_left b, anti q inf_le_right b', rk_inf_K_le r i b b' n n' support_indicator_subset support_indicator_subset
    fun u m v m' => h u v (by simpa [sub_eq_zero] using s m) (by simpa [sub_eq_zero] using s' m')]
  rw [x.rk_eq (c.alg_K _ _), c.rk_K ((i.add b).add b'), c.rk_K (p.sup q), ← mass, ← mass, mass_add (i.add b) b', mass_add i b, ← max_add_add_right]
  exact max_le_max (by linarith [mass_sup_add_inf p q, mass_sub p i, mass_sub q i]) (by positivity)

end GaussianFoundations.Moduli.Regular
