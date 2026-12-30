import Gln.Motives.AbelianVarieties.Shtukas.Average.Flags
import Gln.Motives.AbelianVarieties.Shtukas.Average.MarkingDefs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

section
variable (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω]

theorem measurable_ht (y : W.Flag Ω) : Measurable fun t => W.ht (Ω := Ω) (y t) := by
  borelize (W.L Ω)
  exact (W.height_lowerSemicontinuous Ω).measurable.comp (StronglyMeasurable.measurable (β := W.L Ω) (measurable_cut y))

theorem ht_cut_bot : W.ht (Ω := Ω) (⊥ : (W.L Ω)) = 0 := W.ht_bot Ω
theorem ht_cut_top : W.ht (Ω := Ω) (⊤ : (W.L Ω)) = 0 := W.ht_top Ω

variable (Ω) in
def bundles : Set ((W.L Ω)) := {X | W.ht (Ω := Ω) X ≠ ∞}

theorem isSublattice : IsSublattice (bundles W Ω) :=
  ⟨fun X a Y b => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a, b⟩) (le_add_self.trans (W.ht_submod (Ω := Ω) X Y)),
    fun X a Y b => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a, b⟩) (le_self_add.trans (W.ht_submod (Ω := Ω) X Y))⟩

theorem height_simple {y : W.Flag Ω} (h : SimpleOn (bundles W Ω) y) :
    W.height y = .ofReal (spread (fun X => (W.ht (Ω := Ω) X).toReal) y) := by
  rw [spread_eq_integral (by simp [ht_cut_top]), ofReal_integral_eq_lintegral_ofReal
    (FiniteCoverTheory.Flags.Simple.integrable h.simple (f := fun X => (W.ht (Ω := Ω) X).toReal) (by simp [ht_cut_bot]) (by simp [ht_cut_top]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun t => (ENNReal.ofReal_toReal (h.mem t)).symm

end

theorem height_eq_zero (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) :
    W.height y = 0 ↔ ∀ t, W.ht (Ω := Ω) (y t) = 0 := by
  refine ⟨fun h t => ?_, fun h => by simp [Preworld.height, h]⟩
  have d := Measure.dense_of_ae ((lintegral_eq_zero_iff (measurable_ht W y)).1 h)
  have : t ∈ closure (Iio t ∩ {t | W.ht (Ω := Ω) (y t) = 0}) :=
    closure_minimal (d.open_subset_closure_inter isOpen_Iio) isClosed_closure (by simp)
  exact le_zero_iff.1 (((W.height_lowerSemicontinuous Ω).isClosed_preimage 0).closure_subset
    (((cut_left y t).mono (inter_subset_left.trans Iio_subset_Iic_self)).mem_closure this fun _ a => a.2.le))

theorem height_zero (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] :
    W.height (0 : W.Flag Ω) = 0 :=
  (height_eq_zero W _).2 fun t => by rw [GaussianFoundations.Flag.zero_apply]; split_ifs; exacts [ht_cut_top W, ht_cut_bot W]

theorem height_chart (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {ι : Type} [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ) :
    IsChart q → W.height (W.chart q c) = 0 := fun h => (height_eq_zero W _).2 fun t => W.ht_chart c t h

theorem height_whole (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (b : ℝ) :
    W.height (W.whole Ω b) = 0 :=
  height_chart W _ ⟨fun _ _ h => Quotient.exact (congrFun h ()), fun f => ⟨(f ()).out, funext fun _ => Quotient.out_eq _⟩⟩

theorem height_quot (W : HeightedPlaceSystem) {X : Type} [AddCommGroup X] [Finite X] (D : AddSubgroup X) :
    W.height (W.quot D) = 0 := by
  obtain ⟨ι, _, q, h, -, k⟩ := W.exists_chart_quot (A := {D}) (B := {D}) subsingleton_singleton.isChain subsingleton_singleton.isChain
  obtain ⟨c, e⟩ := k D (by simp)
  exact e ▸ height_chart W c h

theorem height_move (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} (e : Ω ≃ Ω') (y : W.Flag Ω) :
    W.height (W.move e y) = W.height y :=
  lintegral_congr fun t => by rw [System.cut_move]; exact W.ht_map e _

theorem height_inl (W : HeightedPlaceSystem) {Ω : Type} (Ω' : Type) [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (y : W.Flag Ω) :
    W.height (GaussianFoundations.Flag.map y (W.inlFlagMap₃ Ω')) = W.height y :=
  lintegral_congr fun t => by rw [GaussianFoundations.Flag.map_apply]; exact W.ht_inl Ω' (y t)

theorem height_along (W : HeightedPlaceSystem) {X X' : Type} [AddCommGroup X] [Finite X] [AddCommGroup X'] [Finite X'] (j : X →+ X') (y : W.Flag X) :
    W.height (W.along j y) ≤ W.height y := by
  unfold Spaces.along
  split_ifs
  · rw [height_move, System.pushforward_inl_eq_map_inlFlagMap, height_inl]
  · simp [height_zero]

theorem height_dil (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (t : ℝ) (y : W.Flag Ω) :
    W.height ((t : ℝ) • y) = .ofReal t * W.height y := by
  rcases le_or_gt t 0 with h | h
  · simp [dil_nonpos h, height_zero, ENNReal.ofReal_of_nonpos h]
  simp only [Preworld.height, GaussianFoundations.Flag.smul_apply _ h, div_eq_mul_inv]
  rw [← lintegral_map (measurable_ht W y) (measurable_mul_const _), Real.map_volume_mul_right (inv_ne_zero h.ne'),
    lintegral_smul_measure, inv_inv, abs_of_pos h, smul_eq_mul]

theorem height_shift (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (t : ℝ) :
    W.height (GaussianFoundations.Flag.shift y t) = W.height y := by
  simp only [Preworld.height, GaussianFoundations.Flag.shift_apply]
  exact lintegral_sub_right_eq_self (fun t => W.ht (Ω := Ω) (y t)) t

theorem height_clip_le_height (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y : W.Flag Ω) (a b : ℝ) :
    W.height (clip y a b) ≤ W.height y :=
  lintegral_mono fun t => by simp only [clip_apply_eq_ite]; split_ifs <;> simp [ht_cut_top, ht_cut_bot]

theorem height_submod (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) :
    W.height (y ⊓ z) + W.height (y ⊔ z) ≤ W.height y + W.height z := by
  simp only [Preworld.height, ← lintegral_add_left (measurable_ht W _)]
  exact lintegral_mono fun t => by simp only [GaussianFoundations.Flag.inf_apply, GaussianFoundations.Flag.sup_apply]; exact W.ht_submod (Ω := Ω) _ _

theorem height_lowerSemicontinuous₂ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] :
    LowerSemicontinuous (W.height : W.Flag Ω → _) := by
  refine lowerSemicontinuous_iff_le_liminf.2 fun y => le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le (measurable_ht W))
  filter_upwards [(countable_cut y).ae_notMem volume] with t h
  have c : ContinuousAt (fun z : W.Flag Ω => z t) y :=
    (continuousAt_cut (not_not.1 h)).comp (f := fun z : W.Flag Ω => (z, t)) (by fun_prop)
  exact LowerSemicontinuousAt.le_liminf (f := fun z : W.Flag Ω => W.ht (Ω := Ω) (z t))
    fun a ha => c.eventually (W.height_lowerSemicontinuous Ω _ a ha)

section
variable (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y : W.Flag Ω} {a b ε : ℝ}

theorem exists_round (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (fin : W.height y ≠ ∞) (hε : 0 < ε) :
    ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) ∧ SimpleOn (bundles W Ω) z ∧ W.height z ≤ W.height y ∧ dist y z ≤ ε := by
  obtain ⟨g, rfl, rfl, mesh⟩ := LTSeries.exists_fine (a := a) (b := b) (by simpa using len_mono (h.1.trans h.2)) hε
  let J (i : Fin g.length) := Ioc (g i.castSucc) (g i.succ)
  have pos (i) : volume (J i) ≠ 0 := by simpa [J] using g.lt_succ i
  choose t ht le using fun i => exists_le_setLAverage (pos i) measure_Ioc_lt_top.ne (measurable_ht W y).aemeasurable
  have sep {i j : Fin g.length} (l : i < j) : g i.succ ≤ g j.castSucc := g.strictMono.monotone (Fin.succ_le_castSucc_iff.2 l)
  have anti : Antitone fun i => y (t i) := (GaussianFoundations.Flag.antitone y).comp_monotone
    (StrictMono.monotone fun i j l => ((ht i).2.trans (sep l)).trans_lt (ht j).1)
  have s := g.supports_flag fun i => y (t i)
  have e (i u) (hu : u ∈ J i) := (s.gap i hu.1 hu.2).trans (g.cut_flag anti i)
  generalize (g.flag fun i => y (t i) : W.Flag Ω) = z at s e
  have jump (i : Fin g.length) : g i.succ - g i.castSucc ≤ ε := (g.jump_le i).trans mesh
  refine ⟨z, s.cap, ⟨s.simple, s.cases_cut (by simp [bundles, ht_cut_top]) (by simp [bundles, ht_cut_bot]) fun i => ?_⟩, ?_, ?_⟩
  · rw [e i _ ⟨g.lt_succ i, le_rfl⟩]
    exact ((le i).trans_lt (setLAverage_lt_top (ne_top_of_le_ne_top fin (setLIntegral_le_lintegral _ _)))).ne
  · have dj : Pairwise (Function.onFun Disjoint J) := (pairwise_disjoint_on J).2 fun i j l => Ioc_disjoint_Ioc_of_le (sep l)
    refine le_trans ?_ (setLIntegral_le_lintegral (⋃ i, J i) _)
    rw [Preworld.height, ← setLIntegral_eq_of_support_subset (s := ⋃ i, J i), lintegral_iUnion (fun _ => measurableSet_Ioc) dj,
      lintegral_iUnion (fun _ => measurableSet_Ioc) dj]
    · refine ENNReal.tsum_le_tsum fun i => ?_
      rw [← lintegral_laverage (volume.restrict (Ioc (g i.castSucc) (g i.succ))) fun t => W.ht (Ω := Ω) (y t)]
      exact setLIntegral_mono' measurableSet_Ioc fun u hu => by rw [e i u hu]; exact le i
    · intro u hu
      refine mem_iUnion.2 (g.exists_Ioc (not_le.1 fun l => hu ?_) (not_lt.1 fun l => hu ?_))
      · simp only [s.lo l, ht_cut_top]
      · simp only [s.hi l, ht_cut_bot]
  · refine (dist_le_of_shift hε.le (GaussianFoundations.Flag.le_def.2 fun u => ?_) (GaussianFoundations.Flag.le_def.2 fun u => ?_)).trans (by simp)
    · rw [GaussianFoundations.Flag.shift_apply]
      rcases le_or_gt (u - ε) g.head with l | l
      · rw [s.lo l]; exact le_top
      rcases le_or_gt (u - ε) g.last with r | r
      · obtain ⟨i, hi⟩ := g.exists_Ioc l r
        rw [e i _ hi]
        exact GaussianFoundations.Flag.antitone y (by linarith [(ht i).2, jump i, hi.1])
      · rw [FiniteCoverTheory.Flags.InCap.cut_bot h (by linarith)]; exact bot_le
    · rw [GaussianFoundations.Flag.shift_apply]
      rcases le_or_gt u g.head with l | l
      · rw [FiniteCoverTheory.Flags.InCap.cut_top h (t := u - ε) (by linarith)]; exact le_top
      rcases le_or_gt u g.last with r | r
      · obtain ⟨i, hi⟩ := g.exists_Ioc l r
        rw [e i _ hi]
        exact GaussianFoundations.Flag.antitone y (by linarith [(ht i).1, jump i, hi.2])
      · rw [s.hi r]; exact bot_le

theorem exists_simple (fin : W.height y ≠ ∞) : y ∈ closure {z | SimpleOn (bundles W Ω) z ∧ W.height z ≤ W.height y} := by
  refine isClosed_closure.mem_of_tendsto (tendsto_truncate_flag y) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨z, -, s, l, d⟩ := exists_round W (clip_mem_Icc_const y (neg_le_self ht))
    (ne_top_of_le_ne_top fin (height_clip_le_height W y _ _)) (half_pos hε)
  exact ⟨z, ⟨s, l.trans (height_clip_le_height W y _ _)⟩, by linarith⟩

end

theorem exists_finite (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y : W.Flag Ω} {a b ε : ℝ} :
    (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → 0 < ε →
    ∃ z : W.Flag Ω, (z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) ∧ (Set.range (⇑z)).Finite ∧ (∀ t, W.ht (Ω := Ω) (z t) ≠ ∞) ∧
      W.height z ≠ ∞ ∧ W.height z ≤ W.height y ∧ dist y z ≤ ε := by
  intro h hε
  obtain ⟨x, cap, fin, le, d⟩ : ∃ x : W.Flag Ω, (x ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) ∧ W.height x ≠ ∞ ∧ W.height x ≤ W.height y ∧ dist y x ≤ ε / 2 := by
    by_cases fin : W.height y = ∞
    · obtain ⟨x, s, d⟩ := (IsBasisLattice.dense_simpleOn (D := bundles W Ω)
        ⟨isSublattice W, by simp [bundles, ht_cut_bot, ht_cut_top], by simp [bundles, ht_cut_bot, ht_cut_top]⟩
        (W.ht_dense Ω)).exists_dist_lt y (half_pos hε)
      refine ⟨clip x a b, clip_mem_Icc_const x (by simpa using len_mono (h.1.trans h.2)),
        ne_top_of_le_ne_top (by simp [height_simple W s]) (height_clip_le_height W x a b), by simp [fin], ?_⟩
      simpa only [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h] using (dist_truncation_le y x a b).trans d.le
    · exact ⟨y, h, fin, le_rfl, by simpa using (half_pos hε).le⟩
  obtain ⟨z, cap, s, l, d'⟩ := exists_round W cap fin (half_pos hε)
  exact ⟨z, cap, s.simple, s.mem, ne_top_of_le_ne_top fin l, l.trans le, by linarith [dist_triangle y x z]⟩

theorem height_add_le₂ (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) :
    W.height (y + z) ≤ W.height y + W.height z := by
  by_cases hy : W.height y = ∞
  · simp [hy]
  by_cases hz : W.height z = ∞
  · simp [hz]
  refine ((height_lowerSemicontinuous₂ W).isClosed_preimage _).closure_subset
    (map_mem_closure₂ (f := fun a b : W.Flag Ω => a + b) (continuous_fst.cadd continuous_snd) (exists_simple W hy) (exists_simple W hz) fun a ha b hb => ?_)
  refine le_trans ?_ (add_le_add ha.2 hb.2)
  rw [height_simple W (ha.1.simpleOn_add hb.1 (isSublattice W)), height_simple W ha.1, height_simple W hb.1]
  refine (ENNReal.ofReal_le_ofReal (ha.1.spread_add_le_of_submodular hb.1 (isSublattice W) (by simp [ht_cut_bot]) fun X hX Y hY => ?_)).trans
    ENNReal.ofReal_add_le
  rw [← ENNReal.toReal_add ((isSublattice W).2 hX hY) ((isSublattice W).1 hX hY), ← ENNReal.toReal_add hX hY]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hX, hY⟩) (W.ht_submod (Ω := Ω) X Y)

theorem height_oplus (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {Ω' : Type} [Finite Ω'] [Nonempty Ω'] (y : W.Flag Ω) (z : W.Flag Ω') :
    W.height (W.oplus y z) ≤ W.height y + W.height z := by
  rw [System.oplus_eq_map]
  refine (height_add_le₂ W _ _).trans ?_
  rw [height_inl, ← System.zero_oplus, ← System.oplus_comm, height_move, System.oplus_zero, height_inl]

theorem antitone_pair (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω) :
    Antitone fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun _ _ h => pair_le_pair ((W.red ω _).grade Ω) ((W.red ω _).grade Ω) fun s t => W.antitone_meet ω (y s) (z t) h

theorem monotone_dist (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω) :
    Monotone fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun _ _ h => dist_le_dist ((W.red ω _).grade Ω) ((W.red ω _).grade Ω) fun s t => W.antitone_meet ω (y s) (z t) h

theorem monotone_d1 (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω) :
    Monotone fun Δ => dist₁ ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun _ _ h => d1_le_d1 ((W.red ω _).grade Ω) ((W.red ω _).grade Ω) fun s t => W.antitone_meet ω (y s) (z t) h

theorem tendsto_dist_red (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω) :
    Tendsto (fun Δ => dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (dist ((W.red ω 0).flag y) ((W.red ω 0).flag z))) := by
  simp only [System.Hom.flag_eq_map]
  exact tendsto_dist (fun Δ => (W.red ω Δ).grade Ω) ((W.red ω 0).grade Ω) (fun X Y => W.tendsto_meet ω X Y le_rfl) y z

theorem tendsto_pair (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (y z : W.Flag Ω) :
    Tendsto (fun Δ => GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)) (𝓝[>] 0) (𝓝 (GaussianFoundations.Flag.pair ((W.red ω 0).flag y) ((W.red ω 0).flag z))) := by
  simp only [pair_eq, System.Hom.size_flag]
  exact (((tendsto_dist_red W ω y z).pow 2).const_sub _).div_const 2

theorem measurable_pair_red (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ} :
    Measurable Δ →
    Measurable fun ω => GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun h => measurable_pair (fun ω => (W.red ω (Δ ω)).grade Ω) (fun X Y => (W.measurable_meet X Y).comp (measurable_id.prodMk h)) y z

theorem measurable_dist_red (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ} :
    Measurable Δ →
    Measurable fun ω => dist ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun h => measurable_dist (fun ω => (W.red ω (Δ ω)).grade Ω) (fun X Y => (W.measurable_meet X Y).comp (measurable_id.prodMk h)) y z

theorem measurable_d1_red (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (y z : W.Flag Ω) {Δ : W.Place → ℝ} :
    Measurable Δ →
    Measurable fun ω => dist₁ ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact fun h => measurable_d1 (fun ω => (W.red ω (Δ ω)).grade Ω) (fun X Y => (W.measurable_meet X Y).comp (measurable_id.prodMk h)) y z

theorem pair_neutral (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (Δ : ℝ) {y z : W.Flag Ω} :
    W.height y = 0 → W.height z = 0 → GaussianFoundations.Flag.pair ((W.red ω Δ).flag y) ((W.red ω Δ).flag z) = GaussianFoundations.Flag.pair y z := by
  intro hy hz
  refine le_antisymm ?_ ((W.red ω Δ).le_pair_flag y z)
  have := pair_le_pair ((W.red ω Δ).grade Ω) GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec (y := y) (z := z) fun s t =>
    (W.meet_neutral ω Δ ((height_eq_zero W y).1 hy s) ((height_eq_zero W z).1 hz t)).le
  simp only [System.Hom.flag_eq_map]
  exact this.trans (congrArg₂ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map_id y) (GaussianFoundations.Flag.map_id z)).le

theorem liouville_pos (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : W.Flag Ω} {b b' : ℝ} {Δ : W.Place → ℝ}
    (h : y ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const b)) (k : z ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const b')) (m : Measurable Δ) :
    ∫⁻ ω, .ofReal (Δ ω * (GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) - GaussianFoundations.Flag.pair y z)) ≤
      .ofReal b' * W.height y + .ofReal b * W.height z := by
  let ν := (volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 b'))
  let G (ω) (x : ℝ × ℝ) := Δ ω * (W.meet (Ω := Ω) ω (Δ ω) (y x.1) (z x.2) - GaussianFoundations.rk (y x.1 ⊓ z x.2))
  have g (ω) := (W.red ω (Δ ω)).grade Ω
  calc _ ≤ ∫⁻ ω, ∫⁻ x, .ofReal (G ω x) ∂ν := lintegral_mono fun ω => ?_
    _ = ∫⁻ x, (∫⁻ ω, .ofReal (G ω x)) ∂ν := lintegral_lintegral_swap (Measurable.aemeasurable (.ennreal_ofReal ?_))
    _ ≤ ∫⁻ x, W.ht (Ω := Ω) (y x.1) + W.ht (Ω := Ω) (z x.2) ∂ν := lintegral_mono fun x => W.liouville (Ω := Ω) _ _ m
    _ ≤ _ := ?_
  · rcases le_total (Δ ω) 0 with l | l
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.2 ((W.red ω _).le_pair_flag y z)))]
      exact bot_le
    have i := ((integrable_cuts ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) b b').sub (integrable_cuts y z b b')).const_mul (Δ ω)
    have c {x : W.Flag Ω} {d : ℝ} (h : x ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const d)) :
        (W.red ω (Δ ω)).flag x ∈ Set.Icc (GaussianFoundations.Flag.const 0) (GaussianFoundations.Flag.const d) := by
      rw [System.Hom.flag_eq_map]; exact inCap_push (g ω) h
    rw [hoeffding h k, hoeffding (y := (W.red ω (Δ ω)).flag y) (z := (W.red ω (Δ ω)).flag z) (c h) (c k),
      ← integral_sub (integrable_cuts _ _ _ _) (integrable_cuts _ _ _ _), ← integral_const_mul]
    simp only [System.Hom.cut_flag] at i ⊢
    refine (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => mul_nonneg l (sub_nonneg.2 ?_))).le
    exact ((W.red ω (Δ ω)).len_sub (Ω := Ω) (y x.1 ⊓ z x.2)).ge.trans
      (FiniteCoverTheory.Flags.rk_monotone (((W.red ω (Δ ω)).subFlagMap₂ (Ω := Ω)).inf_le (y x.1) (z x.2)))
  · exact (m.comp measurable_fst).mul ((measurable_cuts g (fun X Y => (W.measurable_meet X Y).comp (measurable_id.prodMk m)) y z).sub
      (measurable_cuts (fun _ : W.Place => GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec) (fun _ _ => measurable_const) y z))
  · rw [lintegral_add_left (f := fun x : ℝ × ℝ => W.ht (Ω := Ω) (y x.1)) ((measurable_ht W y).comp measurable_fst),
      ← lintegral_map (measurable_ht W y) measurable_fst, ← lintegral_map (measurable_ht W z) measurable_snd]
    simp only [ν, Measure.map_fst_prod, Measure.map_snd_prod, lintegral_smul_measure, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    gcongr <;> exact setLIntegral_le_lintegral _ _

theorem liouville_pair (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : W.Flag Ω} {a b a' b' : ℝ} {Δ : W.Place → ℝ} :
    (y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) → (z ∈ Set.Icc (GaussianFoundations.Flag.const a') (GaussianFoundations.Flag.const b')) → Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (GaussianFoundations.Flag.pair ((W.red ω (Δ ω)).flag y) ((W.red ω (Δ ω)).flag z) - GaussianFoundations.Flag.pair y z)) ≤
      .ofReal (b' - a') * W.height y + .ofReal (b - a) * W.height z := by
  intro h k m
  have := liouville_pos W (y := GaussianFoundations.Flag.shift y (-a)) (z := GaussianFoundations.Flag.shift z (-a')) (b := b - a) (b' := b' - a')
    (by simpa [sub_eq_add_neg] using FiniteCoverTheory.Flags.InCap.shift h (-a)) (by simpa [sub_eq_add_neg] using FiniteCoverTheory.Flags.InCap.shift k (-a')) m
  simp only [height_shift, System.Hom.flag_shift, GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.pair_shift_right, GaussianFoundations.Flag.mean_shift, System.Hom.len_flag,
    System.rate_eq, add_sub_add_right_eq_sub] at this
  exact this

end Average
end ShtukaTheory
