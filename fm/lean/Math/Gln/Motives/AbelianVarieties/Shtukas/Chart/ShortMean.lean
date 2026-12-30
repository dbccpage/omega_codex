import Gln.Motives.AbelianVarieties.Shtukas.Chart.Grading
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Short
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Chart

variable (W : HeightedPlaceSystem) {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} {w : Weight}

theorem simple_marks {α β : Type*} [Zero β] {C : AlgebraicPrime → α} (h : w.Marks C) (φ : ℝ → α → β) (z : ∀ a, φ 0 a = 0) :
    AlgebraicPrime.Simple fun v => φ (w.d v) (C v) := by
  obtain ⟨H, k⟩ := h
  obtain ⟨H', k'⟩ := w.simple.loc
  refine ⟨⟨H ⊓ H', fun g m v => ?_⟩, w.simple.supp.imp fun S h v m => by rw [h v m, z]⟩
  by_cases e : w.d v = 0
  · simp only [k' g m.2, e, z]
  · simp only [k' g m.2, k g m.1 v e]

theorem integrable_marks {f : AlgebraicPrime → ℝ} (h : w.Marks f) : Integrable f w.law :=
  (w.integrable_law (simple_marks h (fun d a => if d = 0 then 0 else a) (by simp)).loc).congr
    (w.ae_ne_zero.mono fun v h => by simp [h])

theorem exists_split (hq : IsChart q) (ρ : ι → ℝ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : n ≠ 0) :
    ∃ P : ℕ → W.L Ω, (∀ k, W.ht (P k) = 0) ∧ (∀ k, (Finset.range k).sup P = steps (W.chart q ρ) a h n k) ∧
      ∀ c t (X : W.L Ω), X = (W.chart q c) t → ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X := by
  obtain ⟨ev, hlen, hom, hcut⟩ := W.events hq
  have : IsProbabilityMeasure (gauss q) := by unfold gauss; infer_instance
  have meas (c : ι → ℝ) (t : ℝ) : MeasurableSet {g | t ≤ c ⬝ᵥ g} :=
    measurableSet_le measurable_const (continuous_const.dotProduct continuous_id).measurable
  have bot : ev ∅ = ⊥ := by
    by_contra ne
    simpa [hlen] using GaussianFoundations.rk_strictMono (bot_lt_iff_ne_bot.2 ne)
  have top : ev .univ = ⊤ := by
    by_contra ne
    simpa [hlen, W.total_eq] using GaussianFoundations.rk_strictMono (lt_top_iff_ne_top.2 ne)
  have neutral (c t) : W.ht (ev {g | t ≤ c ⬝ᵥ g}) = 0 := hcut c t ▸ W.ht_chart c t hq
  have neutral' (t) : W.ht (ev {g | t ≤ ρ ⬝ᵥ g}ᶜ) = 0 := by
    let G (j : ℕ) := {g | -t + 1 / (j + 1 : ℝ) ≤ -ρ ⬝ᵥ g}
    have union : ⋃ j, G j = {g | t ≤ ρ ⬝ᵥ g}ᶜ := by
      ext g
      simp only [G, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, neg_dotProduct]
      exact ⟨fun ⟨j, h⟩ => by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := j)],
        fun h => (exists_nat_one_div_lt (sub_pos.2 h)).imp fun _ _ => by linarith⟩
    have mono : Monotone G := fun i j le g m => (show -t + 1 / (j + 1 : ℝ) ≤ -t + 1 / (i + 1 : ℝ) by gcongr).trans m
    have lim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop (μ := gauss q) mono)
    have mU : MeasurableSet (⋃ j, G j) := .iUnion fun _ => meas _ _
    rw [← union]
    suffices h : Tendsto (fun j => ev (G j)) atTop (𝓝 (ev (⋃ j, G j))) by
      have := ((W.height_lowerSemicontinuous Ω).isClosed_preimage 0).mem_of_tendsto h (.of_forall fun j => (neutral _ _).le)
      exact le_bot_iff.1 this
    rw [tendsto_iff_dist_tendsto_zero]
    convert lim.const_sub ((gauss q).real (⋃ j, G j)) using 2 with j
    · rw [GaussianFoundations.dist_eq_excess_add_excess, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_comm (ev (⋃ j, G j)), ← (hom _ _ (meas _ _) mU).2,
        Set.inter_eq_left.2 (Set.subset_iUnion G j), hlen _ mU, hlen _ (meas _ _), sub_self, zero_add]; rfl
    · exact (sub_self _).symm
  let E (k : ℕ) : Set (ι → ℝ) := if k = 0 then ∅ else if k < n then {g | a - k * h ≤ ρ ⬝ᵥ g} else .univ
  have mE (k) : MeasurableSet (E k) := by unfold E; split_ifs; exacts [.empty, meas _ _, .univ]
  have sub (k) : E k ⊆ E (k + 1) := by
    unfold E
    split_ifs <;> first | omega | exact Set.empty_subset _ | exact Set.subset_univ _ | contradiction | skip
    exact fun g m => (show a - (k + 1 : ℕ) * h ≤ a - k * h by push_cast; linarith).trans m
  refine ⟨fun k => ev (E (k + 1) \ E k), fun k => ?_, fun k => ?_, ?_⟩
  · have a : W.ht (ev (E (k + 1))) = 0 := by
      unfold E; split_ifs <;> simp only [bot, top, W.ht_bot, W.ht_top, neutral]
    have b : W.ht (ev (E k)ᶜ) = 0 := by
      unfold E; split_ifs <;> simp only [Set.compl_empty, Set.compl_univ, bot, top, W.ht_bot, W.ht_top, neutral']
    have := W.ht_submod (ev (E (k + 1))) (ev (E k)ᶜ)
    rw [a, b, add_zero, ← (hom _ _ (mE _) (mE _).compl).2] at this
    exact le_bot_iff.1 (le_self_add.trans this)
  · trans ev (E k)
    · induction k with
      | zero => exact bot.symm
      | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih, ← (hom _ _ ((mE _).diff (mE _)) (mE _)).1,
          Set.sdiff_union_of_subset (sub k)]
    · unfold E steps; split_ifs; exacts [bot, (hcut _ _).symm, top]
  · intro c t X e
    rw [e.trans (hcut c t)]
    have step (k) : GaussianFoundations.rk (ev {g | t ≤ c ⬝ᵥ g} ⊓ ev (E (k + 1) \ E k)) =
        (gauss q).real ({g | t ≤ c ⬝ᵥ g} ∩ E (k + 1)) - (gauss q).real ({g | t ≤ c ⬝ᵥ g} ∩ E k) := by
      rw [← (hom _ _ (meas _ _) ((mE _).diff (mE _))).2, hlen _ ((meas _ _).inter ((mE _).diff (mE _))),
        Set.inter_sdiff_distrib_left, measureReal_sdiff (Set.inter_subset_inter_right _ (sub k)) ((meas _ _).inter (mE _))]
    simp only [step]
    rw [Finset.sum_range_sub fun k => (gauss q).real ({g | t ≤ c ⬝ᵥ g} ∩ E k), hlen _ (meas _ _)]
    simp [E, hn]

abbrev at' (w : Weight) (s b : ℝ) (ω : W.Place) := W.red ω (2 * (s * w.d (W.pri ω) * b))

variable [HeightAverageLaws] {s b δ : ℝ}

theorem size_avg_le (hq : IsChart q) (ρ : ι → ℝ) (hs : 0 < s) (hb : 0 < b) {C : AlgebraicPrime → W.Flag Ω} {c : AlgebraicPrime → ι → ℝ}
    (mC : w.Marks C) (mc : w.Marks c) (clipC : ∀ v, w.d v ≠ 0 → dist (C v) (clip (C v) (-b) b) ≤ δ)
    (clipc : ∀ v, w.d v ≠ 0 → dist (W.chart q (c v)) (clip (W.chart q (c v)) (-b) b) ≤ δ)
    {f : W.Place → ℝ} (int : Integrable f (W.weighted w))
    (hf : ∀ ω, w.d (W.pri ω) ≠ 0 →
      dist (((W.R ω (2 * (s * w.d (W.pri ω) * b))).chart q ρ) + ((at' W w s b ω).flag (C (W.pri ω))))
        (((W.R ω _).chart q ρ) + ((W.R ω _).chart q (c (W.pri ω)))) ≤ f ω) :
    ‖W.avg w s C‖ ≤ ‖W.avg w s fun v => W.chart q (c v)‖ + 2 * δ +
      √(1000 * b * √(b * ((∫ ω, f ω ∂W.weighted w) + 1))) := by
  have bb := neg_le_self hb.le
  obtain ⟨a, h, n, hh, hn, grade⟩ := exists_steps (W.total_eq Ω) (W.chart q ρ) bb one_pos
  obtain ⟨P, neutral, chain, split⟩ := exists_split W hq ρ a hh.le (n := n) (by omega)
  have nn (v) : 0 ≤ s * w.d v := mul_nonneg hs.le (w.nonneg v)
  have simple {C : AlgebraicPrime → W.Flag Ω} (m : w.Marks C) : AlgebraicPrime.Simple fun v => ((s * w.d v : ℝ) • clip (C v) (-b) b) :=
    simple_marks m (fun d y => ((s * d : ℝ) • clip y (-b) b : GaussianFoundations.Flag _)) (by simp)
  have cap (y : W.Flag Ω) (v) : ((s * w.d v : ℝ) • clip y (-b) b : GaussianFoundations.Flag _) ∈ Set.Icc (GaussianFoundations.Flag.const (-(s * w.d v * b))) (GaussianFoundations.Flag.const (s * w.d v * b)) := by
    simpa only [mul_neg] using FiniteCoverTheory.Flags.InCap.dil (clip_mem_Icc_const y bb) (nn v)
  have splitTop : ∑ k ∈ .range n, GaussianFoundations.rk (⊤ ⊓ P k) = GaussianFoundations.rk (⊤ : W.L Ω) :=
    split 0 0 ⊤ (by rw [W.chart_zero hq, GaussianFoundations.Flag.zero_apply, ite_eq_left le_rfl])
  have main := W.size_harderNarasimhan (simple mC) (simple (mc.comp (W.chart q))) (b := fun v => s * w.d v * b) (n := n) (P := P)
    (w.simple.map (fun d => s * d * b) (by simp)) (fun v => cap _ v) (fun v => cap _ v) (fun k _ => neutral k)
    ((chain n).trans (isGrading_steps _ _ hh.le (by omega)).top) (by simpa [W.total_eq] using splitTop) fun v t X e => by
      rw [smul_clip_of_nonneg (nn v), W.dil_chart hq _ (nn v), clip_apply_eq_ite] at e
      split_ifs at e
      · exact e ▸ ⟨W.ht_top Ω, splitTop⟩
      · exact ⟨e ▸ W.ht_chart _ _ hq, split _ _ X e⟩
      · rw [show X = ⊥ from e]; exact ⟨W.ht_bot Ω, by simp⟩
  rw [integral_mul_const, integral_const_mul, w.total, mul_one] at main
  set A := (∫ ω, f ω ∂W.weighted w) + 1
  have int' : Integrable (fun ω => w.d (W.pri ω) * (f ω + 1)) := by
    have := (integrable_withDensity_iff_integrable_smul' (W.measurable_density w).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).1 (int.add (integrable_const 1))
    simpa [ENNReal.toReal_ofReal (w.nonneg _)] using this
  replace main := main.trans (c := ‖W.hn fun v => ((s * w.d v : ℝ) • clip (W.chart q (c v)) (-b) b)‖ ^ 2 +
      1000 * (s * b) * √(s * b * ∫ ω, s * (w.d (W.pri ω) * (f ω + 1)))) <| by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (integral_mono_of_nonneg (.of_forall fun _ => grD1_nonneg _ _) (int'.const_mul s) (.of_forall fun ω => ?_))
      (by positivity))) (by positivity))
    simp only [System.Hom.flag_dil, System.Hom.flag_truncate, System.Hom.flag_chart _ hq, chain]
    rw [grD1_smul _ _ (nn _), ← mul_assoc s _ (_ + _)]
    by_cases d : w.d (W.pri ω) = 0
    · exact (mul_eq_zero_of_left (by rw [d, mul_zero]) _).trans_le (by simp [d])
    have cuts (t) : ((W.R ω (2 * (s * w.d (W.pri ω) * b))).chart q ρ) t = (at' W w s b ω).sub ((W.chart q ρ) t) := by
      rw [← (at' W w s b ω).flag_chart hq, System.Hom.cut_flag]
    have e : (fun k => (at' W w s b ω).sub (steps (W.chart q ρ) a h n k)) = steps ((W.R ω _).chart q ρ) a h n := by
      ext k; unfold steps; split_ifs
      exacts [(at' W w s b ω).subFlagMap₂.bot, (cuts _).symm, (at' W w s b ω).subFlagMap₂.top]
    rw [e]
    refine mul_le_mul_of_nonneg_left ((grade ((W.R ω _).total_eq Ω) _
      (fun t => (congrArg GaussianFoundations.rk (cuts t)).trans (System.Hom.len_sub _ _)) _ _).trans (add_le_add ((d1_le _ _).trans ?_) le_rfl)) (nn _)
    rw [System.rate_eq, Real.sqrt_one, one_mul]
    exact hf ω d
  rw [integral_const_mul, ← W.integral_weighted w fun ω => f ω + 1, integral_add int (integrable_const _), integral_const,
    probReal_univ, one_smul, show s * b * (s * A) = s ^ 2 * (b * A) by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le] at main
  have key : ‖W.avg w s fun v => clip (C v) (-b) b‖ ≤
      ‖W.avg w s fun v => clip (W.chart q (c v)) (-b) b‖ + √(1000 * b * √(b * A)) := by
    have e (C : AlgebraicPrime → W.Flag Ω) : ‖W.hn fun v => ((s * w.d v : ℝ) • C v)‖ = s * ‖W.avg w s C‖ := by
      rw [Preworld.avg, GaussianFoundations.Flag.norm_smul _ (inv_pos.2 hs).le, mul_inv_cancel_left₀ hs.ne']
    rw [e, e] at main
    rw [← sq_le_sq₀ (GaussianFoundations.Flag.norm_nonneg _) (add_nonneg (GaussianFoundations.Flag.norm_nonneg _) (Real.sqrt_nonneg _)), add_sq, Real.sq_sqrt (by positivity)]
    refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
    linarith [mul_nonneg (sq_nonneg s) (mul_nonneg (GaussianFoundations.Flag.norm_nonneg (W.avg w s fun v => clip (W.chart q (c v)) (-b) b))
      (Real.sqrt_nonneg (1000 * b * √(b * A))))]
  have x := abs_le.1 ((abs_size_sub _ _).trans (W.dist_avg_le hs mC (mC.comp fun y => clip y (-b) b) clipC))
  have y := abs_le.1 ((abs_size_sub _ _).trans
    (W.dist_avg_le hs (mc.comp (W.chart q)) (mc.comp fun c => clip (W.chart q c) (-b) b) clipc))
  linarith [x.2, y.1]

theorem exists_bound (w : Weight) {b' H : ℝ} (hs : 0 < s) (hb : 0 < b) (hb' : 0 < b') (hδ : 0 < δ) (hH : 0 ≤ H)
    {y x Λ : W.Flag Ω} (close : dist y x ≤ δ) (height : W.height x ≤ .ofReal H) (neutral : W.height Λ = 0)
    (clipY : dist y (clip y (-b') b') ≤ δ) (clipΛ : dist Λ (clip Λ (-b') b') ≤ δ) :
    ∃ f : W.Place → ℝ, Integrable f (W.weighted w) ∧
      (∀ ω, ‖((at' W w s b ω).flag y) + ((at' W w s b ω).flag Λ)‖ ≤ f ω) ∧
      ∫ ω, f ω ∂W.weighted w ≤ ‖y + Λ‖ + 7 * δ + b' * H / (s * b) / δ := by
  have bb := neg_le_self hb'.le
  have meas : Measurable fun ω => 2 * (s * w.d (W.pri ω) * b) := by have := W.measurable_density w; fun_prop
  have liou := W.liouville_pair (clip_mem_Icc_const x bb) (clip_mem_Icc_const Λ bb) meas
  replace liou := liou.trans (add_le_add (mul_le_mul' le_rfl ((W.height_clip_le₂ _ _ _).trans height))
    (mul_le_mul' le_rfl ((W.height_clip_le₂ _ _ _).trans neutral.le)))
  rw [mul_zero, add_zero, ← ENNReal.ofReal_mul' hH] at liou
  have near : dist y (clip x (-b') b') ≤ 2 * δ := by
    linarith [dist_triangle y (clip y (-b') b') (clip x (-b') b'), dist_truncation_le y x (-b') b']
  generalize clip x (-b') b' = y' at liou near
  generalize clip Λ (-b') b' = Λ' at liou clipΛ
  let rise ω := GaussianFoundations.Flag.pair ((at' W w s b ω).flag y') ((at' W w s b ω).flag Λ') - GaussianFoundations.Flag.pair y' Λ'
  have nn (ω) : 0 ≤ rise ω := sub_nonneg.2 (System.Hom.le_pair_flag _ _ _)
  have mr : Measurable rise := (W.measurable_pair y' Λ' meas).sub_const _
  have bound : ∫⁻ ω, .ofReal (rise ω) ∂W.weighted w ≤ .ofReal (b' * H / (s * b)) := by
    have := mul_le_mul' (le_refl (ENNReal.ofReal (2 * s * b)⁻¹)) liou
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul (by positivity)] at this
    rw [W.lintegral_weighted]
    refine (lintegral_congr fun ω => ?_).trans_le (this.trans_eq (congrArg _ (by field_simp; ring)))
    rw [← ENNReal.ofReal_mul (w.nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg _ (show _ = (2 * s * b)⁻¹ * (2 * (s * w.d (W.pri ω) * b) * rise ω) by field_simp)
  have int : Integrable rise (W.weighted w) :=
    ⟨mr.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall nn)).2 (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨fun ω => ‖y + Λ‖ + 7 * δ + rise ω / δ, (integrable_const _).add (int.div_const _), fun ω => ?_, ?_⟩
  · set r := at' W w s b ω
    have a := abs_le.1 ((abs_size_sub _ _).trans (dist_coneAdd_le₂ y Λ y' Λ'))
    have c := abs_le.1 ((abs_size_sub _ _).trans (dist_coneAdd_le₂ (r.flag y) (r.flag Λ) (r.flag y') (r.flag Λ')))
    have p := div_nonneg (nn ω) hδ.le
    have z := GaussianFoundations.Flag.norm_nonneg (y' + Λ')
    have : ‖r.flag y' + r.flag Λ'‖ ≤ ‖y' + Λ'‖ + (δ + rise ω / δ) := by
      have e : ‖r.flag y' + r.flag Λ'‖ ^ 2 = ‖y' + Λ'‖ ^ 2 + 2 * (δ * (rise ω / δ)) := by
        rw [mul_div_cancel₀ _ hδ.ne', size_sq_coneAdd, size_sq_coneAdd, r.size_flag, r.size_flag]; unfold rise; ring
      rw [← sq_le_sq₀ (GaussianFoundations.Flag.norm_nonneg _) (by positivity), e]
      nlinarith [mul_nonneg z p, mul_nonneg z hδ.le, sq_nonneg δ, sq_nonneg (rise ω / δ)]
    linarith [a.1, c.2, r.dist_flag_le y y', r.dist_flag_le Λ Λ']
  · rw [integral_add (integrable_const _) (int.div_const _), integral_const, probReal_univ, one_smul, integral_div,
      integral_eq_lintegral_of_nonneg_ae (.of_forall nn) mr.aestronglyMeasurable]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal (by positivity) bound) hδ.le)

end ShtukaTheory.Short
