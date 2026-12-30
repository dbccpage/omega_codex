import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Pointwise
import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.Ideals
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Parseval
import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Orthonormality

noncomputable section

open NumberField Filter Real Matrix MeasureTheory
open FontaineMazurTheory.Automorphy.Hecke hiding degree_mul degree_dual degree_one degree_levi
open scoped Classical ENNReal

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n d N M m : ℕ} {X E : ℝ} {w W : G K n → ℂ} {g : G K n} {S : Set (G K n)}
  {a : Place K → Fin d → ℂ}

def energy (W : G K n → ℂ) : ℝ≥0∞ := ∫⁻ g, ‖W g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K)

def fibre (N : ℕ) (e : Place K →₀ ℕ) : Set (G K n) := {g | ∀ v, ¬Divides v N → detOrder v g = e v}

@[fun_prop] theorem measurable_detOrder (v : Place K) : Measurable (detOrder v : G K n → ℤ) :=
  Continuous.measurable <| continuous_iff_continuousAt.2 fun g => tendsto_nhds_of_eventually_eq <|
    (eventually_inv_mul_mem_near one_pos g).mono fun y hy => by
      rw [← mul_inv_cancel_left g y, detOrder_mul, detOrder_of_mem (mem_unitsOff_of_hasLevel (N := 1) hy.1 v
        (by simp [← norm_natCast_lt_one_iff])), add_zero]

theorem measurableSet_fibre (N : ℕ) (e : Place K →₀ ℕ) : MeasurableSet (fibre N e : Set (G K n)) :=
  measurableSet_setOf.2 (.forall fun v => .imp measurable_const (measurableSet_setOf.1 (measurable_detOrder v (.singleton _))))

theorem measurableSet_low : MeasurableSet (low N M X : Set (G K n)) := measurableSet_le (by fun_prop) measurable_const

theorem compact_indicator (hW : IsCompactWhittaker W) (meas : MeasurableSet S) (hS : ∀ x g, upper x * g ∈ S ↔ g ∈ S) :
    IsCompactWhittaker (S.indicator W) :=
  ⟨isWhittaker_indicator hW.1 hS, ⟨hW.2.1.indicator meas, fun A hA => (hW.2.2 A hA).imp fun _ h g hg =>
    (norm_indicator_le_norm_self ..).trans (h g hg)⟩,
    hW.3.imp fun _ h => ⟨h.1, fun g hg => h.2 g (Set.indicator_apply_ne_zero.1 hg).2⟩⟩

theorem energy_le {ι : Type} {s : Finset ι} {A : ι → Set (G K n)} {I : Set ℝ} (hI : MeasurableSet I)
    (hW : IsCompactWhittaker ((degree ⁻¹' I).indicator W)) (meas : ∀ i, MeasurableSet (A i)) (hA : ∀ i x g, upper x * g ∈ A i ↔ g ∈ A i)
    (small : ∀ h y, degree h ∈ I →
      ‖series W ((h⁻¹).val *ᵥ y) h‖ ≤ 2 ∨ ∃ i ∈ s, ‖series ((A i).indicator W) ((h⁻¹).val *ᵥ y) h‖ ≤ 2) :
    energy ((degree ⁻¹' I).indicator W) ≤ 8 * quotientMeasure ⊤ {g : G K n | degree g ∈ I} +
      2 * ∑ i ∈ s, energy ((A i)ᶜ.indicator ((degree ⁻¹' I).indicator W)) := by
  set V := (degree ⁻¹' I).indicator W
  have tail (i) := compact_indicator hW (meas i).compl fun x g => (hA i x g).not
  let Φ (W : G K n → ℂ) (z : G K n × (Fin n → Adele K)) := ‖series W ((z.1⁻¹).val *ᵥ z.2) z.1‖ₑ ^ 2
  have mΦ {W} (hW : IsCompactWhittaker W) : Measurable (Φ W) := (hW.measurable_series
    ((Units.continuous_coe_inv.comp continuous_fst).matrix_mulVec continuous_snd) continuous_fst).enorm.pow_const 2
  have eq {W} (hW : IsCompactWhittaker W) : energy W = ∫⁻ z, Φ W z ∂(quotientMeasure ⊤).prod (vectorMeasure K n) :=
    ((lintegral_prod _ (mΦ hW).aemeasurable).trans hW.parseval).symm
  have mI : MeasurableSet ({g : G K n | degree g ∈ I} ×ˢ (.univ : Set (Fin n → Adele K))) := (continuous_degree.measurable hI).prod .univ
  simp only [eq hW, eq (tail _)]
  rw [← lintegral_finsetSum _ fun i _ => mΦ (tail i), ← lintegral_const_mul' _ _ (by simp), ← mul_one (quotientMeasure ⊤ _),
    ← measure_univ (μ := vectorMeasure K n), ← Measure.prod_prod, ← lintegral_indicator_const mI,
    ← lintegral_add_left (measurable_const.indicator mI)]
  refine lintegral_mono fun ⟨h, y⟩ => ?_
  by_cases! hh : degree h ∉ I
  · simp [Φ, series, V, hh]
  have key {z : ℂ} (hz : ‖z‖ ≤ 2) (z' : ℂ) : ‖z + z'‖ₑ ^ 2 ≤ 8 + 2 * ‖z'‖ₑ ^ 2 := by
    have : ‖z + z'‖ ^ 2 ≤ 8 + 2 * ‖z'‖ ^ 2 := by grw [norm_add_le, hz]; nlinarith [sq_nonneg (‖z'‖ - 2)]
    simp only [enorm_eq_nnnorm]; exact_mod_cast this
  rw [Set.indicator_of_mem (by simpa)]
  rcases small h y hh with le | ⟨i, hi, le⟩
  · rw [series_congr (W' := V) fun g hg => by simp [V, hg, hh]] at le
    exact le_add_right (by simpa [Φ] using key le 0)
  · rw [series_congr (W' := (A i).indicator V) fun g hg => by simp [V, hg, hh, Set.indicator_apply]] at le
    have := key le (series ((A i)ᶜ.indicator V) ((h⁻¹).val *ᵥ y) h)
    simp only [← (compact_indicator hW (meas i) (hA i)).series_add (tail i), Set.indicator_self_add_compl_apply] at this
    grw [← Finset.single_le_sum (fun _ _ => zero_le) hi]
    exact this

structure IsGoodSeed (N m : ℕ) (E : ℝ) (w : G K n → ℂ) : Prop extends IsSeed N m w where
  order_pos : 0 < m
  pos : 0 < N
  dvd : (discr K).natAbs ∣ N
  degree_le : ∀ g ∈ ball K n N, |degree g| ≤ E

theorem IsGoodSeed.fibre_eq (seed : IsGoodSeed N m E w) {e : Place K →₀ ℕ} (he : ∀ v, Divides v N → e v = 0) :
    ∫⁻ g in fibre N e, ‖lower (off N a) w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) = .ofReal (mass n (off N a) e) * energy w :=
  lintegral_lower (hasCells_of_isSeed seed.1 seed.order_pos) seed.whittaker (seed.osc.continuous seed.order_pos seed.pos)
    (degreeGE_seed seed.1 seed.degree_le) (omits_off N a) seed.dvd he

variable (n d) in
theorem exists_fibre_le : ∃ C : ℕ, ∀ {N m E} {w : G K n → ℂ} {a : Place K → Fin d → ℂ}, IsGoodSeed N m E w → (∀ v i, ‖a v i‖ ≤ 1) →
    ∀ e : Place K →₀ ℕ, (∀ v, Divides v N → e v = 0) → ∫⁻ g in fibre N e, ‖lower (off N a) w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) ≤
      .ofReal (e.prod fun _ m => ((m : ℝ) + 1) ^ C) * energy w := by
  obtain ⟨C, le⟩ := exists_mass_le (K := K) (n := n) (k := d)
  exact ⟨C, fun seed ha e he => by grw [seed.fibre_eq he, le _ (norm_off_le ha _)]⟩

namespace IsGoodSeed

variable (seed : IsGoodSeed N m E w)
include seed

theorem fibre_single (hn : 0 < n) {v : Place K} (hv : ¬Divides v N) :
    ∫⁻ g in fibre N (.single v 1), ‖lower (off N a) w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) =
      .ofReal (‖∑ i, a v i‖ ^ 2) * energy w := by
  rw [seed.fibre_eq fun u hu => Finsupp.single_eq_of_ne fun e : u = v => hv (e ▸ hu), mass_single hn, off, if_neg hv]

theorem exists_inCell (ne : lower (off N a) w g ≠ 0) : ∃ e, (∀ v, Divides v N → e v = 0) ∧ InCell N e g := by
  rw [lower_eq_act (x := E + degree g) (degreeGE_seed seed.1 seed.degree_le) _ (by simp)] at ne
  exact (MeanSquare.exists_inCell seed.1 ne).imp fun e h => ⟨fun v hv => h.2.1 v (omits_off N a v hv), h.2.2⟩

theorem compact (ha : ∀ v i, ‖a v i‖ ≤ 1) (s t : ℝ) : IsCompactWhittaker ((degree ⁻¹' Set.Icc s t).indicator (lower (off N a) w)) := by
  obtain ⟨C, wide⟩ := exists_isWide K n d
  rw [Set.indicator_congr (g := act (truncated n (off N a) (max 1 (E + t))) w) fun g hg =>
    lower_eq_act (degreeGE_seed seed.1 seed.degree_le) _ (by linarith [hg.2, le_max_right 1 (E + t)])]
  exact compact_indicator ((wide N m w _ seed.1 seed.order_pos (omits_off N a) (norm_off_le ha N) _ (le_max_left ..)).compact
    seed.order_pos seed.pos) (continuous_degree.measurable measurableSet_Icc) (by simp)

theorem le_energy (hn : 0 < n) {s : Finset (Place K)} {x y : ℝ} (hs : ∀ v ∈ s, ¬Divides v N ∧ log (RamanujanSelberg.q v) ∈ Set.Icc (x + E) (y - E)) :
    .ofReal (∑ v ∈ s, ‖∑ i, a v i‖ ^ 2) * energy w ≤ energy ((degree ⁻¹' Set.Icc x y).indicator (lower (off N a) w)) := by
  refine le_trans ?_ (setLIntegral_le_lintegral (⋃ v ∈ s, fibre N (.single v 1)) _)
  rw [lintegral_biUnion_finset (fun v hv v' _ ne => Set.disjoint_left.2 fun g h h' => by
    simpa [ne] using (h v (hs v hv).1).symm.trans (h' v (hs v hv).1)) fun _ _ => measurableSet_fibre _ _,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv => (seed.fibre_single hn (hs v hv).1).ge.trans (setLIntegral_mono' (measurableSet_fibre _ _) fun g hg => ?_)
  by_cases ne : lower (off N a) w g = 0
  · simp [ne]
  obtain ⟨e, zero, cell⟩ := seed.exists_inCell ne
  obtain rfl : e = .single v 1 := Finsupp.ext fun u => by
    by_cases hu : Divides u N
    · rw [zero u hu, Finsupp.single_eq_of_ne fun e : u = v => (hs v hv).1 (e ▸ hu)]
    · exact mod_cast (cell.detOrder_eq hu).symm.trans (hg u hu)
  have := abs_le.1 (cell.abs_degree_le seed.degree_le)
  rw [logNorm_single, Nat.cast_one] at this
  rw [Set.indicator_of_mem (show g ∈ degree ⁻¹' Set.Icc x y from ⟨by linarith [this.1, (hs v hv).2.1], by linarith [this.2, (hs v hv).2.2]⟩)]

end IsGoodSeed

variable (n) in
theorem exists_energy_tail_le (ha : ∀ v i, ‖a v i‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∃ A, ∀ {N m E} {w : G K n → ℂ}, IsGoodSeed N m E w →
    ∀ M > 0, ∀ x s t, energy ((low N M x)ᶜ.indicator ((degree ⁻¹' Set.Icc s t).indicator (lower (off N a) w))) ≤
      .ofReal (exp ((1 + δ) * (t + E) - x / 2 + (A + 2 * (Module.finrank ℚ K * log M)))) * energy w := by
  obtain ⟨C, mass⟩ := exists_fibre_le (K := K) n d
  obtain ⟨A, sum⟩ := exists_sum_divisor_le K C hδ
  refine ⟨A, fun {N m E w} seed M hM x s t => ?_⟩
  let T := {e ∈ below K (t + E) | (∀ v, Divides v N → e v = 0) ∧ x ≤ ∑ v ∈ Poles.above K M, e v * log (RamanujanSelberg.q v)}
  grw [← sum M hM (t + E) x T fun e he => (Finset.mem_filter.1 he).imp mem_below.1 (·.2),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by unfold Finsupp.prod; positivity, Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun e he => mass seed ha e (Finset.mem_filter.1 he).2.1)
  rw [← Finset.tsum_subtype]
  refine le_trans (le_trans (lintegral_mono fun g => ?_) (lintegral_indicator_le _ _)) (lintegral_iUnion_le _ _)
  by_cases ne : (low N M x)ᶜ.indicator ((degree ⁻¹' Set.Icc s t).indicator (lower (off N a) w)) g = 0
  · simp only [ne]; simp
  obtain ⟨high, ne⟩ := Set.indicator_apply_ne_zero.1 ne
  obtain ⟨deg, ne⟩ := Set.indicator_apply_ne_zero.1 ne
  obtain ⟨e, zero, cell⟩ := seed.exists_inCell ne
  rw [Set.indicator_of_mem high, Set.indicator_of_mem deg, Set.indicator_of_mem]
  exact Set.mem_iUnion.2 ⟨⟨e, Finset.mem_filter.2 ⟨mem_below.2 (by linarith [deg.2, (abs_le.1 (cell.abs_degree_le seed.degree_le)).1]),
    zero, le_of_not_ge (mt (cell.mem_low zero).2 high)⟩⟩, fun _ => cell.detOrder_eq⟩

end FontaineMazurTheory.Automorphy.MeanSquare
