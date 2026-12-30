import Gln.Motives.AbelianVarieties.Covers.Curve.Gluing

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable [Arith c] {p q : Nat.Primes} {π : Onto 𝒵 𝒵'} {θ : L.Place → 𝒵'} (f : IsFrob c π q θ) {j : ℕ} {O : Set 𝒵'}
include f

theorem Glue.ae_pow : ∀ᵐ v, 0 < c.ord q v → ∀ (n : ℕ), ∀ u ∈ c.stab v, 𝒵.pos u = n * Real.log q → π u = θ v ^ n := by
  filter_upwards [ae_over c q, f.2] with v o h p n u k d
  obtain ⟨x, m, e⟩ := (o p).length.mem
  simpa [h p x m e, div_eq_one] using h p (u / x ^ n * x) (mul_mem (div_mem k (pow_mem m n)) m) (by simp [e, d])

theorem ae_real_colour (nz : j ≠ 0) : ∀ᵐ v, (c.κ v).real (π ⁻¹' O ∩ level 𝒵 (j * Real.log q)) =
    Real.log q * {v | θ v ^ j ∈ O}.indicator (c.ord q) v := by
  have P := log_pos q
  filter_upwards [ae_over c q, Glue.ae_pow f, level_eq c q nz] with v o h e
  obtain z | z := (Crossings.ord_nonneg c q v).eq_or_lt
  · rw [indicator_apply_eq_zero.2 fun _ => z.symm, z, ← e]
    exact le_antisymm (measureReal_mono inter_subset_right ((c.radon_κ v).level (by positivity))) (by rw [e, ← z, mul_zero]; positivity)
  rw [measureReal_congr (s := π ⁻¹' O ∩ _) (t := {_z | θ v ^ j ∈ O} ∩ level 𝒵 (j * Real.log q))
    ((o z).ae_mem.mono fun u m => propext (and_congr_left fun k => by rw [← h z j u m k]; rfl))]
  by_cases m : θ v ^ j ∈ O <;> simp [m, e]

theorem regular_colour (m : MeasurableSet O) {u : ℝ} (n : 0 ≤ u) : c.Regular (u • (θ ⁻¹' O).indicator (c.ord q)) := by
  have P := log_pos q
  refine c.C.regularLaws.congr (regular_real c (S := π ⁻¹' O ∩ _) ((π.hom.continuous.measurable m).inter (measurableSet_level (Real.log q)))
    (measure_ne_top_of_subset inter_subset_right (c.crosses_total.radon.level P.ne')) (div_nonneg n P.le)) ?_
  filter_upwards [ae_real_colour f (O := O) one_ne_zero] with v e
  simp only [Nat.cast_one, one_mul, pow_one] at e
  rw [e, Pi.smul_apply, smul_eq_mul]; field_simp; exact mul_comm ..

theorem ae_kills_lift (nz : j ≠ 0) (o : MeasurableSet O) : ∀ᵐ v ∂above c q, ∀ (u h ξ) (U : Set 𝒵'), MeasurableSet U → 0 ≤ h →
    (∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ (ξ + Real.log q)) → (∀ z ∈ U, z * θ v ^ j * z⁻¹ ∈ O) → (1 + ((q : ℝ) ^ j)⁻¹) * (h * Real.log q) < u →
    Kills c (u • {v | θ v ^ j ∈ O}.indicator (c.ord q)) (lift π h U) v
      ((u - (1 + ((q : ℝ) ^ j)⁻¹) * (h * Real.log q)) * Real.exp ξ * c.ord q v) := by
  have P := log_pos q; have pt : 0 < j * Real.log q := by positivity
  have ex : Real.exp (j * Real.log q) = q ^ j := by rw [Real.exp_nat_mul, exp_log]
  refine ae_above_iff.2 ?_
  filter_upwards [ae_over c q, Glue.ae_pow f, level_eq c q nz] with v ov pw e pos u h ξ U m n s mem lt
  have nu : 0 ≤ u := lt.le.trans' (by positivity)
  have := sub_pos.2 lt
  have py : 𝒵'.pos (θ v ^ j) = j * Real.log q := by
    obtain ⟨x, k, d⟩ := (ov pos).length.mem
    rw [← pw pos j (x ^ j) (pow_mem k j) (by simp [d]), π.pos_hom]; simp [d]
  refine Glue.kills_lift_of_inner m s n (by positivity) fun ε ne => ?_
  obtain ⟨T, sub, cpt, near⟩ := (m.inter (𝒵'.measurable_pos (measurableSet_Ioo (a := ξ) (b := ξ + Real.log q)))).exists_isCompact_sdiff_lt
    (Glue.volume_ne_top fun z i => s z i.1) ne
  refine ⟨T, sub.trans inter_subset_left, cpt.measurableSet, near.trans_le' (measure_mono_ae ?_), fun k w => excTo_eq_zero.2 fun d l => ?_⟩
  · filter_upwards [𝒵'.measurePreserving_pos.quasiMeasurePreserving.ae (Ioo_ae_eq_Icc (μ := volume) (a := ξ) (b := ξ + Real.log q))] with z e i
    exact ⟨⟨i.1, e.mpr (s z i.1)⟩, i.2⟩
  obtain ⟨x, lt', ge, big⟩ := ((le_mem_nhds (show h < u / Real.log q - h / Real.exp (j * Real.log q) by
    rw [ex, lt_sub_iff_add_lt, lt_div_iff₀ P]; convert lt using 1; ring)).and
    (Continuous.tendsto' (f := fun x => (x - h) * Real.exp ξ * (Real.log q * c.ord q v)) (by fun_prop) _ _ (by rw [ex]; field_simp; ring)
      (lt_mem_nhds l.2))).exists_lt
  have cS := π.isProperMap.isCompact_preimage (cpt.image (f := fun z => z * θ v ^ j * z⁻¹) (by fun_prop))
  have sS : π ⁻¹' ((fun z => z * θ v ^ j * z⁻¹) '' T) ⊆ π ⁻¹' O ∩ level 𝒵 (j * Real.log q) := fun b ⟨z, i, d⟩ =>
    ⟨show π b ∈ O from mem_of_eq_of_mem d.symm (mem z (sub i).1), show 𝒵.pos b = _ by rw [← π.pos_hom, ← d, ← py]; simp⟩
  have lev := sS.trans inter_subset_right
  have := Glue.kills_anti (Glue.kills_part (ξ := ξ) (ov pos) pt n ge (lt_sub_iff_add_lt.1 lt') py (fun u m e => by simpa using pw pos 0 u m (by simpa))
    (pw pos j) cpt (fun z i => (sub i).2) cS lev fun z i b d => ⟨z, i, d.symm⟩)
    (regular_real c cS.measurableSet (measure_ne_top_of_subset lev (c.crosses_total.radon.level pt.ne')) (div_nonneg nu P.le))
    (regular_colour f ((continuous_pow j).measurable o) nu) (by
      filter_upwards [ae_real_colour f (O := O) nz] with v' e'
      grw [measureReal_mono sS (measure_ne_top_of_subset inter_subset_right ((c.radon_κ v').level pt.ne')), e', Pi.smul_apply, smul_eq_mul]
      apply le_of_eq; field_simp; exact mul_comm ..) k w
  rw [e] at this
  exact excTo_eq_zero.1 this d ⟨l.1, big⟩

theorem ae_kills_colour (nz : j ≠ 0) (o : IsOpen O) : ∀ᵐ v ∂above c q, ∀ (u h ξ) (B : 𝒵' → ℝ), InPeriod q ξ h B →
    (∀ z, B z ≠ 0 → z * θ v ^ j * z⁻¹ ∈ O) → (1 + ((q : ℝ) ^ j)⁻¹) * (h * Real.log q) < u →
    Kills c (u • {v | θ v ^ j ∈ O}.indicator (c.ord q)) (B ∘ π) v
      ((u - (1 + ((q : ℝ) ^ j)⁻¹) * (h * Real.log q)) * Real.exp ξ * c.ord q v) := by
  filter_upwards [ae_kills_lift f nz o.measurableSet] with v k u h ξ B i mem lt
  have n := (i.profile.nonneg 1).trans (i.le 1)
  have m : MeasurableSet (𝒵'.pos ⁻¹' Icc ξ (ξ + Real.log q) ∩ (fun z => z * θ v ^ j * z⁻¹) ⁻¹' O) :=
    (𝒵'.measurable_pos measurableSet_Icc).inter (o.preimage (by fun_prop)).measurableSet
  refine Glue.kills_mono (k u h ξ _ m n (fun _ i => i.1) (fun _ i => i.2) lt) ⟨fun _ => i.profile.nonneg _,
    π.measurePreserving.integrable_comp_of_integrable i.profile.integrable, .intro (π.isProperMap.isCompact_preimage i.profile.compact)
      fun z m => image_eq_zero_of_notMem_tsupport (f := B) m⟩ (profile_lift m (fun _ i => i.1) n) fun z => ?_
  rw [lift, constIndicatorProfile]
  exact le_indicator_apply (fun _ => i.le _) fun m => le_of_eq (by_contra fun e => m ⟨i.mem e, mem _ e⟩)

theorem horizontal (ne : q ≠ p) {A : Set 𝒵'} (cl : IsClosed A) {ε : ℝ} (pos : 0 < ε) : ∃ K : ℝ → L.Sub Unit,
    (∀ u, Neutral (K u)) ∧ Antitone K ∧ (∀ u ≥ 0, 1 - ((above c q).real (θ ⁻¹' A) + ε) * u ≤ rk (K u)) ∧
    ∀ᵐ v ∂above c q, ∀ u ξ U h w Δ, MeasurableSet U → (∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ (ξ + 1 / 2)) → 0 ≤ h →
      w ∈ Icc (h * Real.log q) 1 → 0 < Δ → Δ ≤ (u - 2 * (h * Real.log q)) * Real.exp ξ → (∀ z ∈ U, z * θ v * z⁻¹ ∈ A) →
      excessUpToDepth (K u ⊓ fil c p w) (kf c p (lift π h U) w) v (Δ * c.ord q v) = 0 := by
  have reg u := regular_colour f cl.measurableSet (le_max_right u 0)
  have two := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (two_le q))
  refine ⟨fun u => (c.factor 1).van (⟨_, reg u⟩ : c.regulars), fun u => Factor.neutral_van .., fun a b l => ?_, fun u n => ?_, ?_⟩
  · obtain ⟨g, -, e⟩ := c.exists_frame_eq one_pos
    simp only [e]
    exact pack_mono (c.σ.van_anti (reg a) (reg b) (.of_forall fun v =>
      mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (indicator_nonneg (fun _ _ => Crossings.ord_nonneg ..) v)) _)
  · have r : _ = max (_ - ∫ v, max u 0 * (θ ⁻¹' A).indicator (c.ord q) v) 0 := (c.factor 1).rk_van (⟨_, reg u⟩ : c.regulars)
    have m := f.1 cl.measurableSet
    have e : (above c q).real (θ ⁻¹' A) = ∫ v, (θ ⁻¹' A).indicator (c.ord q) v := by
      rw [integral_indicator m, above, Measure.real, withDensity_apply _ m, integral_eq_lintegral_of_nonneg_ae (.of_forall (Crossings.ord_nonneg c q))
        (Crossings.measurable_ord c q).aestronglyMeasurable]
    rw [c.width_factor one_pos, Nat.cast_one, one_mul, integral_const_mul, ← e] at r
    refine le_of_le_of_eq (le_max_of_le_left ?_) r.symm
    rw [max_eq_left n]; nlinarith
  filter_upwards [ae_kills_lift f one_ne_zero cl.measurableSet, ae_unit (c := c) ne.symm, ae_ord_pos] with v k un po u ξ U h w Δ m s n i pΔ le mem
  simp only [pow_one] at k
  have s' z (j : z ∈ U) : 𝒵'.pos z ∈ Icc ξ (ξ + Real.log q) := ⟨(s z j).1, by linarith [(s z j).2]⟩
  have hl : 0 ≤ h * Real.log q := by positivity
  have lo : (1 + (q : ℝ)⁻¹) * (h * Real.log q) ≤ 2 * (h * Real.log q) :=
    mul_le_mul_of_nonneg_right (by linarith [inv_le_one_of_one_le₀ (one_le_two.trans (two_le q))]) hl
  have lt := sub_pos.1 (pos_of_mul_pos_left (pΔ.trans_le le) (Real.exp_pos ξ).le)
  have ms : mass (lift π h U) < 1 := by
    have : volume.real U ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num)
      ((measure_mono (t := {z | ξ ≤ 𝒵'.pos z ∧ 𝒵'.pos z ≤ ξ + 1 / 2}) s).trans_eq (by rw [𝒵'.volume_pos_mem_Icc, add_sub_cancel_left]))
    rw [mass_lift m]; nlinarith [i.1.trans i.2]
  have z := excTo_of_kills (J := ⟨_, reg u⟩) (profile_lift m s n) ms (by
    have := k u h ξ U m n s' mem (lo.trans_lt lt)
    nth_rw 1 [← max_eq_left (show 0 ≤ u by linarith)] at this; exact this)
  refine le_antisymm (((un ξ h w _ (inPeriod_lift m s' n) i).2.excTo_cut ..).trans_eq
    (excTo_eq_zero.2 fun d l => excTo_eq_zero.1 z d ⟨l.1, l.2.trans_le ?_⟩)) (excessUpToDepth_nonneg ..)
  grw [le, lo]

end AbelianMotives.Cloth
