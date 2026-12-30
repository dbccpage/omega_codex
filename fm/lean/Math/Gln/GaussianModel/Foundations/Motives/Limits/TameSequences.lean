import Gln.GaussianModel.Foundations.Motives.Limits.Flags
import Gln.GaussianModel.Foundations.Motives.Limits.Existence
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs

noncomputable section
namespace GaussianFoundations.Motives.SubspaceLimitRule
open Filter Topology MeasureTheory Set GaussianFoundations.Flag
open scoped ENNReal
variable {𝒰 : Ultrafilter ℕ} {L L' : Lin} [World L] [World L'] {Λ : SubspaceLimitRule 𝒰 L L'} {ι : Type} [Finite ι]
  {y z : ℕ → Flag (L.Sub ι)} {v w : Flag (L'.Sub ι)}

theorem exists_step_near {y z : Flag (L.Sub ι)} {δ ε : ℝ} (p : 0 < δ) (h : dist y z < δ * ε) (a : ℝ) :
    ∃ u ∈ Icc a (a + δ), dist (y u) (z u) < ε := by
  by_contra! k
  have i := integrates_dist y z
  have l := (setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) k i.1.integrableOn).trans
    (setIntegral_le_integral i.1 (.of_forall fun _ => dist_nonneg))
  simp [i.2, p.le] at l; linarith

variable (𝒰 y) in
theorem ae_near_step : ∀ᵐ t, ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in 𝒰, ∀ z s, dist z (y n) ≤ δ → |s - t| ≤ δ → dist (z s) (y n t) ≤ ε := by
  have ex t : ∃ r, Tendsto (fun n => rk (y n t)) 𝒰 (𝓝 r) := ((isCompact_Icc (a := 0) (b := (Nat.card ι : ℝ))).ultrafilter_le_nhds'
    (𝒰.map fun n => rk (y n t)) (Eventually.of_forall (f := 𝒰.1) fun _ => ⟨rk_nonneg _, rk_le_card _⟩)).imp fun _ h => h.2
  choose r h using ex
  have anti : Antitone r := fun s t l => le_of_tendsto_of_tendsto' (h t) (h s) fun n => rk_mono ((y n).antitone l)
  filter_upwards [anti.countable_not_continuousAt.ae_notMem volume] with t c ε e
  obtain ⟨δ, p, l⟩ := exists_sub_lt (not_not.1 c) (half_pos e)
  refine ⟨min (δ / 2) (δ * ε / 9), by positivity, (((h _).sub (h _)).eventually_le_const l).mono fun n l z s d a => ?_⟩
  have d : dist z (y n) < δ / 2 * (ε / 4) := (le_min_iff.1 d).2.trans_lt (by nlinarith)
  obtain ⟨a₁, a₂⟩ := abs_le.1 (le_min_iff.1 a).1
  obtain ⟨u, ⟨_, _⟩, du⟩ := exists_step_near (half_pos p) d (t - δ)
  obtain ⟨u', ⟨_, _⟩, du'⟩ := exists_step_near (half_pos p) d (t + δ / 2)
  have : exc (z s) (y n t) ≤ exc (z u) (y n t) := by gcongr; linarith
  have : exc (y n t) (z s) ≤ exc (y n t) (z u') := by gcongr; linarith
  have : rk (y n u) ≤ rk (y n (t - δ)) := by gcongr
  have : rk (y n (t + δ)) ≤ rk (y n u') := by gcongr; linarith
  linarith [dist_eq_excess_add_excess (z s) (y n t), excess_triangle₄ (z u) (y n u) (y n t), excess_triangle₄ (y n t) (y n u') (z u'), excess_le_dist₂ (z u) (y n u),
    excess_le_dist₂ (y n u') (z u'), dist_comm (y n u') (z u'), excess_of_ge₂ ((y n).antitone (show u ≤ t by linarith)),
    excess_of_ge₂ ((y n).antitone (show t ≤ u' by linarith))]

theorem exists_tends_of_rat (U : UnifSq 𝒰 y) {θ : ℝ} (h : ∀ q : ℚ, ∃ Y, Λ.To (y · (q - θ)) Y) : ∃ w, Λ.Tends y w := by
  wlog e : θ = 0 generalizing y θ
  · obtain ⟨w, t⟩ := this (y := fun n => (y n).shift θ) (θ := 0) (unifSq_comp U _) (by simpa using h) rfl
    exact ⟨_, by simpa using t.shift (-θ)⟩
  simp only [e, sub_zero] at h
  choose Q h using h
  let Y (t : ℝ) := glb fun q : {q : ℚ // q ≤ t} => Q q
  have lim (q : ℚ) : Λ.To (y · q) (Y q) := by
    convert h q
    exact (glb_le (fun p : {p : ℚ // (p : ℝ) ≤ q} => Q p) ⟨q, le_rfl⟩).antisymm (le_glb fun p => (h q).le (h p) fun n => (y n).antitone p.2)
  obtain ⟨R, b⟩ := U 1 one_pos
  have pos (k : ℕ) : 0 ≤ k * tails Y k := mul_nonneg (by simp) (tails_nonneg ..)
  have tame : Flag.Tame Y := by
    refine ⟨fun s t l => le_glb fun q => glb_le (fun p : {p : ℚ // p ≤ t} => Q p) ⟨q, q.2.trans l⟩,
      summable_of_sum_range_le (c := 1 + rk (⊤ : L.Sub ι) * R) pos fun n => ?_⟩
    refine (le_add_of_nonneg_right (pos n)).trans ((Finset.sum_range_succ _ n).ge.trans ?_)
    refine le_of_tendsto (tendsto_finsetSum _ fun (k : ℕ) _ => ?_)
      (b.mono fun i b => (sum_tails_le (y i) n).trans (by linarith [norm_sq_le_sqTail (y i) R]))
    simpa [tails] using ((lim k).tendsto_rk.add ((lim (-k)).tendsto_rk.const_sub (Nat.card ι : ℝ))).const_mul (k : ℝ)
  exact ⟨_, .of_dense U (near_reg tame) (Rat.denseRange_cast.mono (range_subset_iff.2 lim))⟩

theorem exists_tends_of_near (U : UnifSq 𝒰 y) (h : ∀ ε > 0, ∃ z v, Λ.Tends z v ∧ ∀ᶠ n in 𝒰, dist (z n) (y n) ≤ ε) : ∃ w, Λ.Tends y w := by
  suffices ∀ᵐ t, ∃ Y, Λ.To (y · t) Y from let ⟨_, k⟩ := exists_shift this; exists_tends_of_rat U k
  refine (ae_near_step 𝒰 y).mono fun t k => Λ.complete fun ε e => ?_
  obtain ⟨δ, p, k⟩ := k ε e
  obtain ⟨z, v, l, d⟩ := h δ p
  obtain ⟨s, m, a⟩ := (Measure.dense_of_ae l.step).inter_nhds_nonempty (Metric.closedBall_mem_nhds t p)
  exact ⟨_, _, m, (k.and d).mono fun n h => h.1 _ s h.2 a⟩

def flag (Λ : SubspaceLimitRule 𝒰 L L') (y : ℕ → Flag (L.Sub ι)) : Flag (L'.Sub ι) := Classical.epsilon (Λ.Tends y)

theorem tends_flag (h : ∃ w, Λ.Tends y w) : Λ.Tends y (Λ.flag y) := Classical.epsilon_spec h
theorem Tends.flag_eq (h : Λ.Tends y w) : Λ.flag y = w := (tends_flag ⟨_, h⟩).unique h

theorem dist_le_d2 (y z : L.SubspaceFlag) : dist y z ≤ d2 y z := le_of_sq_le_sq (by simpa using dist_sq_le y z) (d2_nonneg ..)

theorem unifSq_of_near (h : ∀ ε > 0, ∃ z, UnifSq 𝒰 z ∧ ∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) : UnifSq 𝒰 y := fun ε e => by
  obtain ⟨z, U, d⟩ := h √(ε / 4) (by positivity)
  obtain ⟨R, r⟩ := U (ε / 4) (by positivity)
  refine ⟨2 * R, (d.and r).mono fun n ⟨d, r⟩ => ?_⟩
  rw [Real.le_sqrt (by simp) (by positivity)] at d
  suffices (y n).sqTail (2 * R) ≤ 2 * ((z n).sqTail R + d2 (z n) (y n) ^ 2) by linarith
  have i := ((memLp_fst (z n) (y n)).integrable_sq.sub' (integrable_const R)).pos_part
  have j := (memLp_sub (z n) (y n)).integrable_sq
  rw [sqTail, sqTail, ← integral_snd (z n) (y n) _, ← integral_fst (z n) (y n) _, d2_sq_eq_integral, ← integral_add i j, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) ((i.add j).const_mul _) (.of_forall fun p => max_le ?_ (by positivity))
  nlinarith [le_max_left (p.1 ^ 2 - R) 0, sq_nonneg (2 * p.1 - p.2)]

theorem Tends.of_near {y : ℕ → L.SubspaceFlag} {w} (h : ∀ ε > 0, ∃ z v, Λ.Tends z v ∧ (∀ᶠ n in 𝒰, d2 (z n) (y n) ≤ ε) ∧ d2 v w ≤ ε) : Λ.Tends y w := by
  obtain ⟨u, l⟩ := exists_tends_of_near (Λ := Λ) (unifSq_of_near fun ε e => let ⟨z, _, t, d, _⟩ := h ε e; ⟨z, t.unifSq, d⟩)
    fun ε e => let ⟨z, _, t, d, _⟩ := h ε e; ⟨z, _, t, d.mono fun _ => (dist_le_d2 ..).trans⟩
  convert l
  refine d2_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε e => ?_) (by simp))
  obtain ⟨z, v, t, a, b⟩ := h _ (half_pos e)
  linarith [le_of_tendsto (t.d2 l) a, d2_triangle w v u, d2_comm v w]

theorem Tends.congr_d2 {y z : ℕ → L.SubspaceFlag} {w} (h : Λ.Tends y w) (e : Tendsto (fun n => d2 (y n) (z n)) 𝒰 (𝓝 0)) : Λ.Tends z w :=
  of_near fun _ p => ⟨_, _, h, e.eventually_le_const p, by simpa using p.le⟩

variable (𝒰) in
structure IsTameFlag (y : ℕ → Flag (L.Sub ι)) : Prop where
  unifSq : UnifSq 𝒰 y
  near : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ n in 𝒰, ∃ z, dist z (y n) ≤ ε ∧ z.height ≤ .ofReal C

theorem IsTameFlag.of_height_le (U : UnifSq 𝒰 y) {C : ℝ} (h : ∀ᶠ n in 𝒰, (y n).height ≤ .ofReal C) : IsTameFlag 𝒰 y :=
  ⟨U, fun _ e => ⟨C, h.mono fun n h => ⟨y n, by simpa using e.le, h⟩⟩⟩

theorem finiteHeight_of_eht_le {X : L.Sub ι} {C : ℝ} (p : 0 ≤ C) (h : extendedHeight X ≤ .ofReal C) : Bdl X ∧ ht X ≤ C := by
  unfold extendedHeight at h; split at h <;> simp_all

theorem IsTameFlag.step (h : IsTameFlag 𝒰 y) : ∀ᵐ t, IsTame 𝒰 (y · t) := (ae_near_step 𝒰 y).mono fun t k ε e => by
  obtain ⟨δ, p, k⟩ := k ε e
  obtain ⟨C, c⟩ := h.near δ p
  refine ⟨(|C| + 1) / δ, (k.and c).mono fun n ⟨k, z, d, c⟩ => ?_⟩
  obtain ⟨s, m, l⟩ : ∃ s ∈ Icc t (t + δ), extendedHeight (z s) ≤ .ofReal ((|C| + 1) / δ) := by
    by_contra! l
    have := ((setLIntegral_mono' measurableSet_Icc fun s m => (l s m).le).trans (setLIntegral_le_lintegral ..)).trans c
    rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul' p.le, div_mul_cancel₀ _ p.ne', ENNReal.ofReal_le_ofReal_iff'] at this
    grind
  obtain ⟨b, l⟩ := finiteHeight_of_eht_le (by positivity) l
  exact ⟨_, b, k z s d (by grind), l⟩

theorem eventually_tends (h : IsTameFlag 𝒰 y) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Tends y (Λ.flag y) :=
  let ⟨_, k⟩ := exists_shift h.step
  (eventually_countable_forall.2 fun q => eventually_to (k q)).mono fun _ l => tends_flag (exists_tends_of_rat h.unifSq fun q => ⟨_, l q⟩)

theorem unifSq_const (y : Flag (L.Sub ι)) : UnifSq 𝒰 fun _ : ℕ => y := fun _ e =>
  (y.tendsto_sqTail.eventually_le_const e).exists.imp fun _ h => .of_forall fun _ => h

theorem tends_const {y : Flag (L.Sub ι)} (h : Dense {t | Λ.To (fun _ => y t) (w t)}) : Λ.Tends (fun _ => y) w :=
  .of_dense (unifSq_const y) (near_self w) h

variable (𝒰) in
theorem eventually_tends_const (y : Flag (L.Sub ι)) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.Tends (fun _ => y) y :=
  (eventually_countable_forall.2 fun q : ℚ => eventually_const 𝒰 (y q)).mono fun _ h => tends_const (Rat.denseRange_cast.mono (range_subset_iff.2 h))

theorem eventually_forall_tends {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] {y : T → ℕ → Flag (L.Sub ι)}
    (h : ∀ t, IsTameFlag 𝒰 (y t)) (c : ∀ t, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ᶠ n in 𝒰, dist (y s n) (y t n) ≤ ε) :
    ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.Tends (y t) (Λ.flag (y t)) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_tends (h t)] with Λ k t
  exact tends_flag (exists_tends_of_near (h t).unifSq fun ε e => let ⟨u, m, a⟩ := d.inter_nhds_nonempty (c t ε e); ⟨_, _, k u m, a⟩)

theorem Tends.height_le_of_tendsto (h : Λ.Tends y w) {a : ℕ → ℝ≥0∞} {C} (e : ∀ᶠ n in 𝒰, (y n).height ≤ a n) (l : Tendsto a 𝒰 (𝓝 C)) :
    w.height ≤ C := by
  let cell (k : ℕ) (t : ℝ) : ℤ := ⌊t * (k + 1)⌋
  have mc k : Measurable (cell k) := by fun_prop
  let f k j n := ⨅ s ∈ cell k ⁻¹' {j}, extendedHeight (y n s)
  have ex k j : ∃ g, Tendsto (f k j) 𝒰 (𝓝 g) := ⟨_, (𝒰.map (f k j)).le_nhds_lim⟩
  choose g hg using ex
  have int k : ∫⁻ t, g k (cell k t) ≤ C := by
    have sum (u : ℤ → ℝ≥0∞) : ∫⁻ t, u (cell k t) = ∑' j, u j * volume (cell k ⁻¹' {j}) := by
      rw [← lintegral_map .of_discrete (mc k), lintegral_countable']; simp [Measure.map_apply (mc k)]
    have fin j : volume (cell k ⁻¹' {j}) ≠ ∞ := by
      change volume ((· * (k + 1 : ℝ)) ⁻¹' (Int.floor ⁻¹' {j})) ≠ ∞
      rw [Real.volume_preimage_mul_right (by positivity)]; simp [Int.preimage_floor_singleton]
    rw [sum, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => le_of_tendsto_of_tendsto (tendsto_finsetSum s fun j _ => ENNReal.Tendsto.mul_const (hg k j) (.inr (fin j))) l ?_
    refine e.mono fun n e => (ENNReal.sum_le_tsum s).trans ((sum (f k · n)).ge.trans (le_trans ?_ e))
    exact lintegral_mono fun t => iInf₂_le t (show t ∈ cell k ⁻¹' {cell k t} from rfl)
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) fun k => (Measurable.of_discrete (f := g k)).comp (mc k)).trans
    (liminf_le_of_frequently_le' (.of_forall int)))
  filter_upwards [h.step, ae_near_step 𝒰 y] with t lim near
  refine le_of_forall_gt_imp_ge_of_dense fun B lt => ?_
  induction B with
  | top => exact le_top
  | coe B =>
  suffices Bdl (w t) ∧ ht (w t) ≤ B by simp [extendedHeight, this]
  refine Λ.ht_le lim fun ε p => ?_
  obtain ⟨δ, d, near⟩ := near ε p
  obtain ⟨k, lt, small⟩ := ((frequently_lt_of_liminf_lt (h := lt)).and_eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d)).exists
  filter_upwards [near, (hg _ _).eventually_lt_const lt] with n near lt
  simp only [f, iInf_lt_iff] at lt
  obtain ⟨s, m, lt⟩ := lt
  obtain ⟨b, le⟩ := finiteHeight_of_eht_le (X := y n s) B.coe_nonneg (by simpa using lt.le)
  refine ⟨_, b, near _ s (by simpa using d.le) (le_trans ?_ small), by linarith⟩
  have := (Int.abs_sub_lt_one_of_floor_eq_floor m).le
  rwa [← sub_mul, abs_mul, abs_of_pos (a := (k + 1 : ℝ)) (by positivity), ← le_div_iff₀ (by positivity)] at this

theorem Tends.height_le (h : Λ.Tends y w) {C} (e : ∀ᶠ n in 𝒰, (y n).height ≤ C) : w.height ≤ C := h.height_le_of_tendsto e tendsto_const_nhds

theorem Tends.lintegral_joint_le (h : Λ.Tends y v) (h' : Λ.Tends z w) {f : ℝ × ℝ → ℝ} (c : Continuous f) {C}
    (e : ∀ᶠ n in 𝒰, ∫⁻ p, .ofReal (f p) ∂joint (y n) (z n) ≤ C) : ∫⁻ p, .ofReal (f p) ∂joint v w ≤ C := by
  let g (k : ℕ) p := max (min (f p) k) 0
  have bd k p : |g k p| ≤ k := by have : (0 : ℝ) ≤ k := k.cast_nonneg; grind
  have eq (k : ℕ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] : .ofReal (∫ p, g k p ∂μ) = ∫⁻ p, min (.ofReal (f p)) k ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) _ (.of_forall (bd k))) (.of_forall fun _ => le_max_right ..)]; simp [g]
  have le (k : ℕ) : ∫⁻ p, min (.ofReal (f p)) k ∂joint v w ≤ C := by
    rw [← eq]
    refine le_of_tendsto (ENNReal.tendsto_ofReal (h.integral_joint h' (f := g k) (by fun_prop) k fun p => ?_)) (e.mono fun n e => ?_)
    · exact (bd k p).trans (le_mul_of_one_le_right (by simp) (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
    · exact (eq ..).trans_le ((lintegral_mono fun _ => min_le_left ..).trans e)
  refine le_of_eq_of_le ?_ (iSup_le le)
  rw [← lintegral_iSup (fun _ => by fun_prop) fun _ _ l _ => by dsimp only; gcongr]
  simp [← inf_iSup_eq, ENNReal.iSup_natCast]

theorem Tends.cost_meanDeviation_le_of_tends (h : Λ.Tends y v) (h' : Λ.Tends z w) {φ : ℝ → ℝ} (c : Continuous φ) {C} (e : ∀ᶠ n in 𝒰, cost φ (y n) (z n) ≤ C) :
    cost φ v w ≤ C := h.lintegral_joint_le h' (by fun_prop) e

theorem Tends.lintegral_le (h : Λ.Tends y v) {φ : ℝ → ℝ} (c : Continuous φ) {C} (e : ∀ᶠ n in 𝒰, ∫⁻ x, .ofReal (φ x) ∂(y n).law ≤ C) :
    ∫⁻ x, .ofReal (φ x) ∂v.law ≤ C := by
  have k {L : Lin} [World L] (y : Flag (L.Sub ι)) : ∫⁻ x, .ofReal (φ x) ∂y.law = ∫⁻ p, .ofReal (φ p.1) ∂joint y y := by
    rw [← joint_fst y y, lintegral_map (by fun_prop) measurable_fst]
  simp only [k] at e ⊢; exact h.lintegral_joint_le h (by fun_prop) e

end GaussianFoundations.Motives.SubspaceLimitRule
