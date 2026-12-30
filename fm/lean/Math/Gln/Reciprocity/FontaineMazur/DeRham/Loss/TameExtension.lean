import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Defs

noncomputable section

open Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped BigOperators NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham

namespace Loss

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R R' : ℝ≥0} {a : ℝ}

def gap (x y : RealFiltration L) : ℝ := (x ⊔ y).mean - (x ⊓ y).mean

theorem gap_nonneg (x y : RealFiltration L) : 0 ≤ gap x y := sub_nonneg.2 (mean_mono inf_le_sup)

theorem integrable_gap (x y : RealFiltration L) : Integrable fun s => dist (x.step s) (y.step s) :=
  ((x ⊔ y).integrable_layerCakeIntegrand_val.sub (x ⊓ y).integrable_layerCakeIntegrand_val).congr
    (.of_forall fun s => by simp [layerCakeIntegrand, MetricLattice.dist_eq, step_sup, step_inf])

theorem gap_eq (x y : RealFiltration L) : gap x y = ∫ s, dist (x.step s) (y.step s) := by
  simp only [gap, mean_sub_mean_eq_integral, MetricLattice.dist_eq, step_sup, step_inf]

theorem gap_le_dist (one : mass L = 1) (x y : RealFiltration L) : gap x y ≤ dist x y := by
  have := EuclideanCone.inner_le_inner_add_of_dist_le (IsSortingLattice.dist_inf_sup x y).le (const 1)
  simp only [inner_const_right, norm_const, one, abs_one, Real.sqrt_one] at this
  unfold gap; linarith

theorem truncate_eq (h : x.IsBounded a) (le : a ≤ R) : x.truncate R = x := by
  have h : x.IsBounded R := h.mono le
  ext s; rw [step_truncate]; split_ifs with p q
  exacts [(h.top s p).symm, rfl, (h.bot s (not_le.1 q)).symm]

theorem truncate_truncate (x : RealFiltration L) (le : R ≤ R') : (x.truncate R').truncate R = x.truncate R := by
  have : (R : ℝ) ≤ R' := le
  ext s; simp only [step_truncate]; split_ifs <;> first | rfl | (exfalso; linarith)

theorem dist_truncate_truncate (x y : RealFiltration L) (R : ℝ≥0) : dist (x.truncate R) (y.truncate R) ≤ dist x y := by
  refine (IsSortingLattice.dist_sup_le ..).trans ?_
  simpa using IsSortingLattice.dist_inf_le x y (const R) (const R)

theorem continuous_truncate (R : ℝ≥0) : Continuous fun x : RealFiltration L => x.truncate R := by
  unfold truncate; fun_prop

theorem gap_add (x : RealFiltration L) (h : y.IsBounded R) : gap x (x.truncate R) + gap (x.truncate R) y = gap x y := by
  simp only [gap_eq]
  rw [← integral_add (integrable_gap _ _) (integrable_gap _ _)]
  congr 1; ext s; rw [step_truncate]; split_ifs with p q
  · simp [h.top s p]
  · simp
  · simp [h.bot s (not_le.1 q)]

theorem dist_truncate_le (x : RealFiltration L) (h : y.IsBounded R) : dist x (x.truncate R) ≤ dist x y := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq_integral, dist_sq_eq_integral]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_levelGap _ _) (integrable_levelGap _ _) fun q => ?_) zero_le_two
  by_cases p : q.2 ≤ -R
  · simp [levelGap, step_truncate, p, h.top _ p]
  by_cases p' : q.2 ≤ R
  · refine le_trans ?_ (levelGap_nonneg x y q)
    simp only [levelGap, step_truncate, if_neg p, if_pos p']
    split_ifs with lt <;> exact relVal_nonpos_iff.2 (x.antitone_step (by linarith))
  · simp [levelGap, step_truncate, p, p', h.bot _ (not_le.1 p')]

theorem mul_gap_le (x : RealFiltration L) (R θ : ℝ≥0) :
    2 * (θ * gap x (x.truncate (R + θ))) + dist x (x.truncate (R + θ)) ^ 2 ≤ dist x (x.truncate R) ^ 2 := by
  have int (R : ℝ≥0) : Integrable fun s : ℝ => (|s| - R)⁺ * |layerCakeIntegrand val x.step s| := by
    refine x.integrable_mul.mono ((Continuous.aestronglyMeasurable (by simp only [posPart_def]; fun_prop)).mul
      x.integrable_layerCakeIntegrand_val.abs.1) (.of_forall fun s => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_abs, abs_of_nonneg (posPart_nonneg (|s| - R))]
    exact mul_le_mul_of_nonneg_right (max_le (by simp) (abs_nonneg _)) (abs_nonneg _)
  have int' := (integrable_gap x (x.truncate (R + θ))).const_mul (θ : ℝ)
  rw [dist_truncate_sq_eq_integral, dist_truncate_sq_eq_integral, gap_eq, ← integral_const_mul, ← mul_add,
    ← integral_add int' (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono (int'.add (int _)) (int _) fun s => ?_) zero_le_two
  have hR := R.coe_nonneg
  have hθ := θ.coe_nonneg
  have far (le : R + θ ≤ |s|) (t : ℝ) : θ * t + (|s| - (R + θ))⁺ * t ≤ (|s| - R)⁺ * t := by
    rw [posPart_of_nonneg (by linarith), posPart_of_nonneg (by linarith)]; linarith
  dsimp only
  rw [step_truncate, NNReal.coe_add]
  split_ifs with p q
  · rw [abs_layerCakeIntegrand_val, if_pos (by linarith), dist_of_le le_top, relVal_of_ge le_top]
    exact far (by linarith [neg_le_abs s]) _
  · simp only [dist_self, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (posPart_mono (by linarith)) (abs_nonneg _)
  · rw [abs_layerCakeIntegrand_val, if_neg (by linarith), dist_comm, dist_of_le bot_le, relVal_of_ge bot_le]
    exact far (by linarith [le_abs_self s]) _

theorem bounded_inf (hx : x.IsBounded a) (hy : y.IsBounded a) : (x ⊓ y).IsBounded a := ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

theorem bounded_sup (hx : x.IsBounded a) (hy : y.IsBounded a) : (x ⊔ y).IsBounded a := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

theorem bounded_translate (h : x.IsBounded a) (c : ℝ) : (x.translate c).IsBounded (a + |c|) :=
  IsInterleaved.trans (y := x) ⟨translate_le_translate le_rfl (neg_abs_le c), translate_le_translate le_rfl (le_abs_self c)⟩ h

theorem bounded_const {c : ℝ} (le : |c| ≤ a) : (const c : RealFiltration L).IsBounded a :=
  (bounded_translate (isInterleaved_self 0 le_rfl) c).mono (by simpa)

theorem tendsto_marks {K : Type} (y : K → RealFiltration L) : Tendsto (fun R κ => (y κ).truncate R) atTop (𝓝 y) :=
  tendsto_pi_nhds.2 fun κ => (y κ).tendsto_truncate

@[elab_as_elim] theorem of_bounded {K : Type} {p : (K → RealFiltration L) → Prop} (y : K → RealFiltration L)
    (closed : IsClosed {y | p y}) (bounded : ∀ (R : ℝ≥0) y, (∀ κ, (y κ).IsBounded R) → p y) : p y :=
  closed.mem_of_tendsto (tendsto_marks y) (.of_forall fun R => bounded R _ fun _ => isBounded_truncate _ _)

end Loss

open Loss

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Fintype K] {Δ a b ε : ℝ} {g : (K → RealFiltration G.Sub) → ℝ}
  {y y' : K → RealFiltration G.Sub}

theorem extend_eq (bounded : ∀ κ, (y κ).IsBounded a) : extend g y = g y :=
  (tendsto_const_nhds.congr' <| (eventually_ge_atTop a.toNNReal).mono fun R le => by
    simp only [truncate_eq (bounded _) (Real.toNNReal_le_iff_le_coe.1 le)]).limUnder_eq

namespace IsTame

variable (h : IsTame Δ g)
include h

theorem mono {Δ' : ℝ} (le : Δ ≤ Δ') : IsTame Δ' g :=
  ⟨h.const_nonneg.trans le, fun ha p q l => (h.of_le ha p q l).trans <| mul_le_mul_of_nonneg_right (by gcongr)
    (Finset.expect_nonneg fun κ _ => sub_nonneg.2 (mean_mono (l κ)))⟩

theorem le_gap (ha : 0 ≤ a) (p : ∀ κ, (y κ).IsBounded a) (q : ∀ κ, (y' κ).IsBounded a) :
    |g y - g y'| ≤ Δ * 𝔼 κ, a * gap (y κ) (y' κ) := by
  have r (κ) : ((y ⊓ y') κ).IsBounded a := bounded_inf (p κ) (q κ)
  refine (abs_sub_le _ (g (y ⊓ y')) _).trans ?_
  rw [abs_sub_comm _ (g y')]
  refine (add_le_add (h.of_le ha r p inf_le_left) (h.of_le ha r q inf_le_right)).trans_eq ?_
  rw [← mul_add, ← Finset.expect_add_distrib, ← Finset.mul_expect, mul_assoc]
  congr 3; ext κ
  simp only [gap, Pi.inf_apply]
  linarith [mean_sup_add_mean_inf (y κ) (y' κ)]

theorem le_tail (p : ∀ κ, (y κ).IsBounded b) (R : ℝ≥0) {θ : ℝ≥0} (pos : 0 < θ) :
    |g y - g fun κ => (y κ).truncate R| ≤
      Δ * 𝔼 κ, ((R + θ) * gap (y κ) ((y κ).truncate R) + dist (y κ) ((y κ).truncate R) ^ 2 / 2) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul (show (0 : ℝ) < θ from pos) (b - R)
  induction n generalizing R with
  | zero => simp [truncate_eq (p _) (show b ≤ R by simp at hn; linarith), gap]
  | succ n ih =>
    have q (κ) : ((y κ).truncate R).IsBounded (R + θ : ℝ≥0) := (isBounded_truncate _ _).mono (by simp)
    refine (abs_sub_le _ (g fun κ => (y κ).truncate (R + θ)) _).trans <|
      (add_le_add (ih (R + θ) (by simp at hn ⊢; linarith)) (h.le_gap (R + θ).coe_nonneg (fun _ => isBounded_truncate _ _) q)).trans ?_
    rw [← mul_add, ← Finset.expect_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun κ _ => ?_) h.const_nonneg
    rw [← gap_add (y κ) (q κ)]
    push_cast
    linarith [mul_gap_le (y κ) R θ]

theorem dist_truncate_le (y : K → RealFiltration G.Sub) {R T : ℝ≥0} (pos : 0 < R) (le : R + R ≤ T) :
    dist (g fun κ => (y κ).truncate T) (g fun κ => (y κ).truncate (R + R)) ≤ Δ * 𝔼 κ, 2 * dist (y κ) ((y κ).truncate R) ^ 2 := by
  have := h.le_tail (fun κ => (y κ).isBounded_truncate T) (R + R) pos
  conv_lhs at this => simp only [truncate_truncate _ le]
  refine this.trans (mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun κ _ => ?_) h.const_nonneg)
  have near := dist_truncate_truncate (y κ) ((y κ).truncate R) T
  rw [truncate_eq ((y κ).isBounded_truncate R) (R := T) (le_self_add.trans le : R ≤ T)] at near
  have := mul_gap_le ((y κ).truncate T) R R
  rw [truncate_truncate _ (le_self_add.trans le)] at this
  push_cast
  linarith [pow_le_pow_left₀ dist_nonneg near 2, sq_nonneg (dist (y κ) ((y κ).truncate R)),
    sq_nonneg (dist ((y κ).truncate T) (((y κ).truncate T).truncate (R + R)))]

omit h in
theorem exists_small (Δ : ℝ) (y : K → RealFiltration G.Sub) (pos : 0 < ε) :
    ∃ R > 0, Δ * 𝔼 κ, 2 * dist (y κ) ((y κ).truncate R) ^ 2 < ε := by
  have : Continuous fun z : K → RealFiltration G.Sub => Δ * 𝔼 κ, 2 * dist (y κ) (z κ) ^ 2 := by
    simp only [Finset.expect_eq_sum_div_card]; fun_prop
  exact ((eventually_gt_atTop 0).and (((this.tendsto y).comp (tendsto_marks y)).eventually_lt_const (by simpa))).exists

theorem tendsto_extend (y : K → RealFiltration G.Sub) :
    Tendsto (fun R => g fun κ => (y κ).truncate R) atTop (𝓝 (extend g y)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε pos => ?_)
  obtain ⟨R, hR, lt⟩ := exists_small Δ y pos
  exact ⟨R + R, fun T le => (h.dist_truncate_le y hR le).trans_lt lt⟩

variable [Nonempty K]

theorem abs_extend_sub_le (ha : 0 ≤ a) (p : ∀ κ, (y κ).IsBounded a) (near : ∀ κ, dist (y' κ) (y κ) ≤ ε) :
    |extend g y' - g y| ≤ Δ * (a + ε) * ε := by
  obtain rfl | pos := (dist_nonneg.trans (near Classical.ofNonempty)).eq_or_lt
  · simp [show y' = y from funext fun κ => dist_le_zero.1 (near κ), extend_eq p]
  lift a to ℝ≥0 using ha
  lift ε to ℝ≥0 using pos.le
  refine le_of_tendsto ((h.tendsto_extend y').sub_const _).abs ((eventually_ge_atTop a).mono fun T le => ?_)
  refine (abs_sub_le _ _ _).trans <| (add_le_add (h.le_tail (fun κ => (y' κ).isBounded_truncate T) a (θ := ε / 2) (half_pos pos))
    (h.le_gap a.coe_nonneg (fun _ => isBounded_truncate _ _) p)).trans ?_
  rw [← mul_add, ← Finset.expect_add_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty fun κ _ => ?_) h.const_nonneg
  have d := (dist_truncate_truncate _ _ T).trans (near κ)
  rw [truncate_eq (p κ) le] at d
  generalize (y' κ).truncate T = x at d
  have sum := (gap_add x (p κ)).trans_le ((gap_le_dist G.dim_eq _ _).trans d)
  have := pow_le_pow_left₀ dist_nonneg ((Loss.dist_truncate_le x (p κ)).trans d) 2
  push_cast
  nlinarith [gap_nonneg (x.truncate a) (y κ), mul_le_mul_of_nonneg_left sum a.coe_nonneg]

theorem continuous_extend : Continuous (extend g) := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun y u hu => ?_
  obtain ⟨ε, pos, mem⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨R, hR, lt⟩ := exists_small Δ y pos
  have cont : Continuous fun z : K → RealFiltration G.Sub => Δ * 𝔼 κ, 2 * dist (z κ) ((z κ).truncate R) ^ 2 := by
    simp only [Finset.expect_eq_sum_div_card, truncate]; fun_prop
  refine ⟨_, (cont.tendsto y).eventually_lt_const lt, fun z => g fun κ => (z κ).truncate (R + R), ?_, fun z hz => mem ?_⟩
  · refine (LipschitzWith.of_dist_le' (K := Δ * (R + R : ℝ≥0)) fun z z' => ?_).continuous.continuousAt
    refine (h.le_gap (R + R).coe_nonneg (fun _ => isBounded_truncate _ _) fun _ => isBounded_truncate _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty fun κ _ => ?_) h.const_nonneg
    gcongr
    exact (gap_le_dist G.dim_eq _ _).trans ((dist_truncate_truncate ..).trans (dist_le_pi_dist z z' κ))
  · exact (le_of_tendsto ((h.tendsto_extend z).dist tendsto_const_nhds)
      ((eventually_ge_atTop (R + R)).mono fun T le => h.dist_truncate_le z hR le)).trans_lt hz

end IsTame

theorem extend_of_continuous (cont : Continuous g) : extend g = g :=
  funext fun y => ((cont.tendsto y).comp (tendsto_marks y)).limUnder_eq

@[simps] def IsEnergy.extend [G.Perms] [Nonempty K] {ϖ : Λ} (h : IsEnergy ϖ Δ g) : Energy G K ϖ Δ where
  toFun := DeRham.extend g
  continuous := h.continuous_extend
  isEnergy :=
  { const_nonneg := h.const_nonneg
    of_le ha p q le := by rw [extend_eq p, extend_eq q]; exact h.of_le ha p q le
    pos := h.pos
    fixed p := (extend_eq fun _ => p).trans (h.fixed p)
    translate p c := by rw [extend_eq p, extend_eq fun κ => bounded_translate (p κ) c, h.translate p]
    perm {a y} p k := by rw [extend_eq p, extend_eq (y := k • y) fun κ => (G.perm k).isBounded_filt (p κ), h.perm p]
    rename p f := by rw [extend_eq p, extend_eq fun κ => (G.rename f).isBounded_filt (p κ), h.rename p]
    submodular {a y y'} p q := by
      rw [extend_eq p, extend_eq q, extend_eq (y := y ⊓ y') fun κ => bounded_inf (p κ) (q κ),
        extend_eq (y := y ⊔ y') fun κ => bounded_sup (p κ) (q κ)]
      exact h.submodular p q }

end FontaineMazurTheory.DeRham
