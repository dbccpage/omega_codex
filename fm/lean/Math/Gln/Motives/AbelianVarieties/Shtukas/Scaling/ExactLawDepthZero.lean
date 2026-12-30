import Gln.Motives.AbelianVarieties.Shtukas.Scaling.HorizontalMarks
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
open Filter Topology

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω]

theorem shift_neg_shift {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (y : GaussianFoundations.Flag L) (t : ℝ) : GaussianFoundations.Flag.shift (GaussianFoundations.Flag.shift y (-t)) t = y := by
  rw [GaussianFoundations.Flag.shift_shift, neg_add_cancel, GaussianFoundations.Flag.shift_zero]

theorem Marked.affine {d : AlgebraicPrime → ℝ} {C : AlgebraicPrime → W.Flag Ω} (m : Marked W d C) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (b : ℝ) :
    mean W d s (fun v => GaussianFoundations.Flag.shift ((a : ℝ) • C v) b) = GaussianFoundations.Flag.shift ((a : ℝ) • mean W d (s * a) C) b := by
  have e (v) : ((s * d v : ℝ) • GaussianFoundations.Flag.shift ((a : ℝ) • C v) b) = GaussianFoundations.Flag.shift ((s * a * d v : ℝ) • C v) (s * b * d v) := by
    have := mul_nonneg hs.le (m.nonneg v)
    rw [GaussianFoundations.Flag.smul_shift _ this, GaussianFoundations.Flag.smul_smul _ this ha.le, mul_right_comm, mul_right_comm s _ b]
  simp only [mean, e]
  rw [W.harderNarasimhan_shift (m.marks _) (simple_map m.simple (s * b * ·) (mul_zero _)), integral_const_mul, m.total,
    GaussianFoundations.Flag.smul_shift _ (by positivity), GaussianFoundations.Flag.smul_smul _ ha.le (by positivity)]
  congr 2 <;> field_simp

theorem HasStages.theoremC [HeightAverageLaws] (h : HasStages W) : TheoremC W := by
  intro Ω _ _ K w C p sd sees neutral good out ω hω s hs σ
  obtain ⟨κ, law⟩ := h.hor.exists
  obtain ⟨T⟩ := h.staged.choose_spec.2 Ω (K := K) ∅ (by simp) (le_max_left _ _) (le_max_right 2 K.cost)
  have p0 : (0 : ℝ) < p := mod_cast good.1.pos
  have capped (C : AlgebraicPrime → W.Flag Ω) (sees : K.Sees C) (neutral : ∀ v, W.height (C v) = 0) (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)))
      {s : ℝ} (hs : 0 < s) :
      (W.red ω 0).flag (horizontal W w C s σ) = (W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) := by
    classical
    obtain ⟨S, supp⟩ := w.simple.supp
    let A := {q ∈ S | K.Good q ∧ q ≠ p}
    have : ∫ σ, distOneAt W ω 0 (horizontal W w C s σ) (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) ∂haar ≤ 0 := by
      refine ge_of_tendsto tendsto_inv_atTop_zero ?_
      filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop K.cost, eventually_ge_atTop (log p),
        eventually_ge_atTop (∑ q ∈ A, log q)] with M a b c d
      have m : Marks W K p M 0 w C := ⟨a, b, good, c, sd, sees, ⟨A, fun v n => by_contra fun z =>
        n (mem_filter.2 ⟨not_imp_comm.1 (supp v) z, out v z⟩), fun q h => (mem_filter.1 h).2.1, by simp [A], d⟩, cap, by simp [neutral]⟩
      obtain ⟨E, -, -, e, k⟩ := law m hs (by positivity)
      simpa using k ω (by simp [e rfl]) hω 1 0 (by positivity)
    have col := coloured_horizontal (fun g h => sd g ((T.ker g).1 h)) fun g h => sees g ((T.ker g).1 h)
    rw [T.col.integral fun σ τ e => congrArg₂ _ (col _ e) (col _ (by simp [e]))] at this
    have := (expect_eq_zero_iff_of_nonneg fun _ _ => distOneAt_nonneg _ _).1
      (this.antisymm (expect_nonneg fun _ _ => distOneAt_nonneg _ _)) (T.r σ) (mem_univ _)
    rwa [col s (T.col.r_lift _), col (p * s) (τ := (W.frob ω)⁻¹ * σ) (by simp), distOneAt, d1_eq_zero] at this
  have push := (W.red ω 0).grade Ω
  have loc : AlgebraicPrime.LocConst C := ⟨K.H.toOpenSubgroup, sees⟩
  have lim {s : ℝ} (hs : 0 < s) (σ : GalQ) : Tendsto (fun b : ℝ => (W.red ω 0).flag (horizontal W w (fun v => clip (C v) (-b) b) s σ))
      atTop (𝓝 ((W.red ω 0).flag (horizontal W w C s σ))) := by
    simp only [System.Hom.flag_eq_map]
    refine (push.continuous_map.tendsto _).comp
      (Metric.tendsto_nhds.2 fun ε hε => ?_)
    have m := marked_smul w loc σ
    obtain ⟨S, supp⟩ := w.simple.supp
    have one (y : W.Flag Ω) : ∀ᶠ b : ℝ in atTop, dist (clip y (-b) b) y ≤ ε / 2 := by
      obtain ⟨z, hz, d⟩ := Metric.mem_closure_iff.1 (FlagTightness.tight y) (ε / 4) (by positivity)
      filter_upwards [Capped.eventually hz] with b h
      have := dist_truncation_le y z (-b) b
      rw [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h] at this
      linarith [dist_triangle_right (clip y (-b) b) y z]
    filter_upwards [(loc.finite_image S).eventually_all.2 fun y _ => one y] with b hb
    have mk : Weight.Marks ⟨_, m.nonneg, m.simple, m.total⟩ fun v => C (σ⁻¹ • v) := m.loc.imp fun _ k g h v _ => k g h v
    exact (W.dist_avg_le hs (mk.comp fun y => clip y (-b) b) mk fun v n =>
      hb _ ⟨_, not_imp_comm.1 (supp _) n, rfl⟩).trans_lt (half_lt_self hε)
  refine tendsto_nhds_unique_of_eventuallyEq (lim (mul_pos p0 hs) _) (lim hs σ) ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  let φ (y : W.Flag Ω) := (((2 * b)⁻¹ : ℝ) • GaussianFoundations.Flag.shift (clip y (-b) b) (-b) : GaussianFoundations.Flag _)
  have e {s : ℝ} (hs : 0 < s) (σ) : (W.red ω 0).flag (horizontal W w (fun v => clip (C v) (-b) b) s σ) =
      GaussianFoundations.Flag.shift ((2 * b : ℝ) • ((W.red ω 0).flag (horizontal W w (fun v => φ (C v)) (s * (2 * b)) σ))) b := by
    have := (marked_smul w (loc.map φ) σ).affine (show 0 < 2 * b by positivity) hs b
    conv_lhs at this => simp only [φ, dil_inv_dil (show 0 < 2 * b by positivity), shift_neg_shift]
    rw [horizontal, this, System.Hom.flag_eq_map, System.Hom.flag_eq_map]
    exact (GaussianFoundations.Flag.map_shift ..).trans
      (congrArg (GaussianFoundations.Flag.shift · b) (GaussianFoundations.Flag.map_smul ..))
  rw [e hs, e (mul_pos p0 hs), mul_assoc, ← capped (fun v => φ (C v)) (fun g h v => congrArg φ (sees g h v)) ?_ ?_ (by positivity)]
  · intro v
    simp [φ, W.height_dil, W.height_shift, nonpos_iff_eq_zero.1 ((W.height_clip_le₂ _ (-b) b).trans (neutral v).le)]
  · intro v
    have c : clip (C v) (-b) b ∈ Set.Icc (GaussianFoundations.Flag.const (-b)) (GaussianFoundations.Flag.const b) := by apply clip_mem_Icc_const; linarith
    refine InCap.mono (cap_dil (InCap.shift c (-b)) (show 0 ≤ (2 * b)⁻¹ by positivity)) (le_of_eq ?_) (by simp)
    field_simp; ring

end ShtukaTheory.Scaling
