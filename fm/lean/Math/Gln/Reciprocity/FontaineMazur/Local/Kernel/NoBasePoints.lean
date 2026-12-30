import Gln.Reciprocity.FontaineMazur.Local.Kernel.TameDivisors
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.NearlyNull

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {C a b d e m s η ϱ : ℝ} {L L' D ξ : Pt K → ℝ} {x : Pt K}
  {S : (Pt K → ℝ) → G.Sub} {W : G.Sub} {Y : Pt K → G.Sub}

open Lowering (fibreSlope exactDegree)

structure IsHomogeneous (Y : Pt K → G.Sub) (ϱ a b m : ℝ) : Prop where
  val_eq : ∀ x, val (Y x) = ϱ
  deg_eq : ∀ x, (Y x).deg = -a * x.freq
  slopesGE : ∀ x, SlopesGE Bundle.Sub.deg ⊥ (Y x) (-b * x.freq)
  slopesLE : ∀ x, SlopesLE Bundle.Sub.deg (Y x) ⊤ (m * x.freq)

structure AreSections (d : ℝ) (S : (Pt K → ℝ) → G.Sub) (W : G.Sub) (Y : Pt K → G.Sub) (ϱ a b m : ℝ) : Prop extends
    IsHomogeneous Y ϱ a b m where
  degGE : W.DegGE 0
  le_val : d * ϱ - a ≤ d * val W
  leads : ∀ ε > 0, ∃ θ > 0, ∀ {x ξ L}, IsBump ξ → Thin θ x ξ → IsDivisor L →
    relVal (W ⊓ G.tensor.left (S L)) (G.tensor.left (S (L + ξ)) ⊔ G.tensor.right (Y x)) ≤ ε * deg ξ

theorem IsHomogeneous.height_nonneg (h : IsHomogeneous Y ϱ a b m) : 0 ≤ a := by
  simpa [h.deg_eq] using Bundle.IsNeutral.deg_nonpos (h.slopesGE 1).finDeg_right

def slack (d : ℝ) (S : (Pt K → ℝ) → G.Sub) (W : G.Sub) (ϱ a s : ℝ) (L : Pt K → ℝ) : ℝ :=
  d * ((W ⊓ G.tensor.left (S L)).deg + s * val (W ⊓ G.tensor.left (S L))) - ϱ * (d * (S L).deg - s * deg L) - a * wt L

theorem slack_sub (h : IsCurve V Q d S) (hL : IsBump L) (hξ : IsBump ξ) :
    slack d S W ϱ a s L - slack d S W ϱ a s (L + ξ) =
      d * ((W ⊓ G.tensor.left (S L)).deg - (W ⊓ G.tensor.left (S L) ⊓ G.tensor.left (S (L + ξ))).deg +
        s * relVal (W ⊓ G.tensor.left (S L)) (G.tensor.left (S (L + ξ)))) -
      ϱ * (d * ((S L).deg - (S (L + ξ)).deg) + s * deg ξ) + a * wt ξ := by
  rw [slack, slack, relVal, inf_assoc, inf_of_le_right (G.tensor.left_mono (h.add_le_left hL.isDivisor hξ.isDivisor)),
    hL.deg_add hξ, hL.wt_add hξ]
  ring

theorem val_jets (h : IsCurve V Q d S) (hL : IsDivisor L) (hξ : IsDivisor ξ) (adm : Admissible d (L + ξ)) :
    d * (val (S L) - val (S (L + ξ))) = deg ξ := by
  rw [← h.relVal_add_of_admissible hL hξ adm, relVal_of_ge (h.add_le_left hL hξ)]

namespace AreSections

variable (w : AreSections d S W Y ϱ a b m) (h : IsCurve V Q d S)
include w h

theorem slack_step {M M' : ℝ} (hL : IsTestDivisor L) (hξ : IsTestDivisor ξ) (adm : Admissible d (L + ξ))
    (slopes : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, 0 < ξ y → b * x.freq - s ≤ fibreSlope Q d L ξ t y ∧ fibreSlope Q d L ξ t y ≤ M)
    (near : ∀ y, 0 < ξ y → y.freq ≤ x.freq + e) (bound : |M + m * x.freq + s| ≤ M')
    (leads : relVal (W ⊓ G.tensor.left (S L)) (G.tensor.left (S (L + ξ)) ⊔ G.tensor.right (Y x)) ≤ e * deg ξ) :
    slack d S W ϱ a s L ≤ slack d S W ϱ a s (L + ξ) + (d * M' + a) * e * deg ξ := by
  have lo := h.slopesGE hL hξ adm fun t ht y hy => (slopes t ht y hy).1
  have hi := h.slopesLE hL hξ adm fun t ht y hy => (slopes t ht y hy).2
  have key := deg_leading_le (s := s) (w.degGE.finDeg.inf (G.tensor.finDeg_left lo.finDeg_right)) inf_le_right lo hi
    (w.slopesGE x) (w.slopesLE x) (by linarith)
  have key := mul_le_mul_of_nonneg_left (key.trans (add_le_add le_rfl
    (mul_le_mul ((le_abs_self _).trans bound) leads (relVal_nonneg ..) ((abs_nonneg _).trans bound)))) h.pos.le
  rw [w.val_eq, w.deg_eq] at key
  have weight : wt ξ ≤ _ := hξ.isDivisor.integral_mul_le hξ.integrable_wt near
  linear_combination key + slack_sub (W := W) (ϱ := ϱ) (a := a) (s := s) h hL.isBump hξ.isBump +
    (-a * x.freq + s * ϱ) * val_jets h hL.isDivisor hξ.isDivisor adm + mul_le_mul_of_nonneg_left weight w.height_nonneg

theorem slack_mono (b0 : 0 ≤ b) (hL : IsTestDivisor L) (hL' : IsTestDivisor L') (le : L ≤ L') (adm : Admissible d L') (pos : 0 < η)
    (h₀ : ∀ x, Q L x + η ≤ (d - b) * x.freq + s) (h₁ : ∀ x, Q L' x + η ≤ (d - b) * x.freq + s) :
    slack d S W ϱ a s L ≤ slack d S W ϱ a s L' := by
  obtain ⟨D, hD, rfl⟩ : ∃ D, IsTestDivisor D ∧ L' = L + D := ⟨_, hL'.sub hL le, by abel⟩
  have cpt := hD.hasCompactSupport.isCompact
  obtain ⟨M, hM⟩ := (Lowering.exists_abs_fibreSlope_le Q d hL.toIsTest hD.toIsTest).exists
  obtain ⟨M', hM'⟩ := cpt.exists_bound_of_continuousOn (f := fun x => M + η + m * x.freq + s) (by fun_prop)
  have lim : Tendsto (fun e : ℝ => slack d S W ϱ a s (L + D) + (d * M' + a) * e * deg D) (𝓝[>] 0) (𝓝 (slack d S W ϱ a s (L + D))) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have small (c : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ e : ℝ in 𝓝[>] 0, e * c ≤ r :=
    ((Continuous.tendsto' (f := fun e : ℝ => e * c) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_le_const hr
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, small b (half_pos pos)] with e (he : 0 < e) eb
  obtain ⟨θ, hθ, leads⟩ := w.leads e he
  obtain ⟨r, hr, unif⟩ := Metric.uniformContinuousOn_iff.1 (cpt.uniformContinuousOn_of_continuous Pt.continuous_frequency.continuousOn) e he
  refine hD.path_induction (p := fun X => slack d S W ϱ a s L ≤ slack d S W ϱ a s (L + X) + (d * M' + a) * e * deg X)
    (lt_min hθ hr) (by simp) fun B F x hB hF BF Fx near => ?_
  have inD {y} (hy : 0 < F y) : 0 < D y := (add_pos_of_nonneg_of_pos (hB.apply_nonneg y) hy).trans_le (BF y)
  obtain ⟨A, -, hA⟩ := hF.isBump.exists_le
  obtain ⟨A', hA'⟩ := (Lowering.exists_abs_fibreSlope_le Q 0 hB.toIsTest hF.toIsTest).exists
  filter_upwards [self_mem_nhdsWithin, small A hθ, small A' (half_pos pos)] with σ (hσ : 0 < σ) σA σA' t t0 t1 below ih
  have hX := (hD.smul t0).add (hB.smul hσ.le)
  have hξ := hF.smul hσ.le
  have inF {y} (hy : 0 < (σ • F) y) : 0 < F y := (mul_pos_iff_of_pos_left hσ).1 hy
  have freq {y} (hy : 0 < F y) := abs_lt.1 (unif y (subset_tsupport _ (inD hy).ne') x (subset_tsupport _ (inD Fx).ne')
    (lt_min_iff.1 (near y hy.ne')).2)
  have step := w.slack_step h (s := s) (x := x) (hL.add hX) hξ (adm.mono (by rw [add_assoc]; exact add_le_add le_rfl below))
    (fun τ hτ y hy => by
      have hy := inF hy
      have e : fibreSlope Q d (L + (t • D + σ • B)) (σ • F) τ y = fibreSlope Q d L D t y + σ * fibreSlope Q 0 B F τ y := by
        simp only [fibreSlope, Q.map_add hL.toIsTest hX.toIsTest, Q.map_add (hD.toIsTest.smul t) (hB.toIsTest.smul σ),
          Q.map_smul hD.toIsTest, Q.map_smul hB.toIsTest, Q.map_smul hF.toIsTest]
        ring
      obtain ⟨lo, hi⟩ := abs_le.1 (hA' τ hτ y hy)
      have top := h₁ y
      rw [Q.map_add hL.toIsTest hD.toIsTest] at top
      rw [e]
      constructor
      · rw [fibreSlope]
        linarith [mul_le_mul_of_nonneg_left lo hσ.le, mul_le_mul_of_nonneg_left top t0,
          mul_le_mul_of_nonneg_left (h₀ y) (by linarith : 0 ≤ 1 - t), mul_le_mul_of_nonneg_left (freq hy).1.le b0]
      · linarith [mul_le_mul_of_nonneg_left hi hσ.le, (abs_le.1 (hM t ⟨t0, by linarith⟩ y (inD hy))).2])
    (fun y hy => by linarith [(freq (inF hy)).2]) (hM' x (subset_tsupport _ (inD Fx).ne'))
    (leads hξ.isBump ⟨fun y => (mul_le_mul_of_nonneg_left (hA y) hσ.le).trans σA,
      fun y hy => (lt_min_iff.1 (near y (right_ne_zero_of_mul hy))).1.le⟩ (hL.add hX).isDivisor)
  rw [hX.deg_add hξ, ← add_assoc L]
  linarith

theorem slack_le {N : ℝ → ℝ} (hN : Weil.IsNullDivisor N) (b0 : 0 ≤ b) (hL : Tame Q C L) (hL' : Tame Q C L')
    (le : L ≤ base N) (le' : L' ≤ base N) (heavy : C < Weil.wt N) (large : C ≤ d - b) (large' : Weil.deg N < d - b) :
    slack d S W ϱ a (Weil.wt N) L' ≤ slack d S W ϱ a (Weil.wt N) L := by
  obtain ⟨η, η0, null⟩ := Zeros.exists_nearlyNull_cutoff (Q := Q) hN
  obtain ⟨A, -, hA⟩ := hN.regular.exists_deg_cutoff
  obtain ⟨B, -, hB⟩ := hN.isNull.exists_Q_cutoff_le hN.smooth
  have decay {c : ℝ} (hc : c < 0) (A : ℝ) : Tendsto (fun n : ℕ => A * exp (c * n)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc)).const_mul A
  have squeeze {f : ℕ → ℝ} {c : ℝ} (h : ∀ n : ℕ, |c - f n| ≤ A * exp (-n / 2)) : Tendsto f atTop (𝓝 c) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm ..).trans_le ((h n).trans_eq (by congr 2; ring))) (decay (c := -1 / 2) (by norm_num) A))
  have ldeg := squeeze fun n => (hA n).1
  have lwt := squeeze fun n => (hA n).2
  have ls := (lwt.add η0).add (decay neg_one_lt_zero 1)
  let Φ (z : ℝ × ℝ × ℝ × ℝ) := slack d S W ϱ a z.1 L' - slack d S W ϱ a z.1 L + z.1 * (d * ϱ - a) -
    (d * (z.1 - z.2.2.1) + ϱ * ((d - z.2.1) * z.2.2.1 + z.2.2.2 + z.1 * z.2.1) - a * z.2.2.1)
  have cont : Continuous Φ := by unfold Φ slack; fun_prop
  have lim := (cont.tendsto _).comp (ls.prodMk_nhds (ldeg.prodMk_nhds (lwt.prodMk_nhds (decay (c := -2) (by norm_num) B))))
  have := le_of_tendsto (b := 0) lim ?_
  · simp only [Φ, add_zero] at this; linarith
  filter_upwards [lwt.eventually_const_le heavy, (ldeg.add η0).eventually_lt_const (u := d - b) (by simpa using large'),
    Zeros.eventually_le_base_cutoff hL'.toIsTest hN.nonneg le'] with n h₁ h₂ h₃
  have test : Weil.IsTest (Weil.cutoff n N) := hN.smooth.isTest_cutoff n
  have c0 : 0 ≤ Weil.cutoff n N := Weil.cutoff_nonneg hN.nonneg n
  have η0 := (null n).bound_nonneg
  have margin : 0 < 1 * exp (-1 * n) := by positivity
  have pair x := (abs_le.1 (null n x)).1
  have hQ := hB n
  simp only [Φ, Function.comp, deg_base, wt_base] at pair ⊢
  generalize Weil.cutoff n N = c at *
  generalize 1 * exp (-1 * (n : ℝ)) = e at *
  have lt : Weil.deg c < d := by linarith
  have C0 := hL.zero_le
  have tame {X} (hX : Tame Q C X) (x : Pt K) : Q X x + e ≤ (d - b) * x.freq + (Weil.wt c + η n + e) := by
    nlinarith [(abs_le.1 (hX.pairing x)).2, x.frequency_pos₂]
  have first := w.slack_mono h b0 .zero hL.1 hL.nonneg (.of_le_base le hN.integrable (by linarith)) margin (tame (.zero C0)) (tame hL)
  have second := w.slack_mono h b0 hL'.1 (isTestDivisor_base test c0) h₃ (admissible_base test.regular.integrable lt) margin (tame hL')
    fun x => by nlinarith [pair x, x.frequency_pos₂]
  have slopes := (G.tensor.slopesLE_left (h.slopesLE_bot_base test.regular c0))
  have low := slopes.bound (w.degGE.finDeg.inf slopes.finDeg_right) (by simp) inf_le_right
  simp only [BotHomClass.map_bot, Bundle.Sub.deg_bot, Bundle.val_bot] at low
  have one : val (W ⊓ G.tensor.left (S (base c))) ≤ 1 := (val_mono le_top).trans G.dim_eq.le
  have ϱ0 : 0 ≤ ϱ := w.val_eq 1 ▸ CompleteMetricLattice.val_nonneg _
  conv_lhs at first => simp only [slack, h.map_zero, TopHomClass.map_top, inf_top_eq, w.degGE.deg_eq_zero, Bundle.IsNeutral.deg_top, deg_zero, wt_zero]
  conv_rhs at second => rw [slack, h.deg_base test.isSmooth c0 lt, BaseCurve.exactHeight, deg_base, wt_base]
  linarith [mul_le_mul_of_nonneg_left low h.pos.le, mul_le_mul_of_nonneg_left one (mul_nonneg h.pos.le (by linarith : 0 ≤ η n + e)),
    mul_le_mul_of_nonneg_left hQ ϱ0, mul_le_mul_of_nonneg_left w.le_val (by linarith : 0 ≤ Weil.wt c + η n + e)]

end AreSections

end FontaineMazurTheory.Local.Kernel
