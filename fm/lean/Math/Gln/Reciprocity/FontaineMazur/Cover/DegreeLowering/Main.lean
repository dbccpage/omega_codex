import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Limit
import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Amplification
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Shift
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle Lowering

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {Q : Form K}

theorem Lowering.exists_low_null {a : ℝ} (ha : 0 ≤ a) :
    ∃ c, Weil.IsNullDivisor c ∧ Weil.deg c = a ∧ ∀ v, 2 ≤ v → c v = 0 := by
  have test := Weil.isTest_plateau one_pos 0 1
  obtain ⟨r, smooth, r0, zero, -, null⟩ := test.exists_low_completion one_pos 2
  have pos : 0 < Weil.deg (Weil.plateau 1 0 1 + r) := by
    refine lt_of_lt_of_le ?_ (integral_mono test.regular.integrable null.regular.integrable (le_add_of_nonneg_right r0))
    rw [← Weil.deg, Weil.deg_plateau] <;> norm_num
  refine ⟨_, Weil.IsNullDivisor.smul ⟨test.isSmooth.add smooth, null.1,
    add_nonneg (Weil.plateau_nonneg one_pos zero_le_one) r0⟩ (div_nonneg ha pos.le), ?_, fun v hv => ?_⟩
  · rw [Weil.deg_smul, div_mul_cancel₀ _ pos.ne']
  · simp [zero v hv, Weil.plateau_of_ge (u := v) one_pos zero_le_one (by linarith)]

theorem HasSlopes.eventually_slopesLE (h : HasSlopes G V Q) {L D : Pt K → ℝ} (hL : IsTestDivisor L)
    (hD : IsTestDivisor D) : ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsWeakCurveIn G V d S →
    ∀ {c}, Weil.IsNullDivisor c → (∀ v, 2 ≤ v → c v = 0) → ∀ {a ε : ℝ}, 0 < ε →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → fibreSlope Q (d - Weil.deg c) L D t x ≤ a) → ∀ᶠ u in atTop,
      SlopesLE Sub.deg (S (base c + left (.central u) (L + D))) (S (base c + left (.central u) L)) ((a + 2 * ε) * exp u) := by
  obtain ⟨R, R0, lives⟩ := (hL.add hD).isBump.exists_livesNear
  obtain ⟨σ, σ0, nL⟩ := hL.exists_normLE
  obtain ⟨τ, τ0, nD⟩ := hD.exists_normLE
  have sL : IsSmall 0 R σ L := ⟨hL, lives.of_le hL.2 (le_add_of_nonneg_right hD.2), nL⟩
  have sD : IsSmall 0 R τ D := ⟨hD, lives.of_le hD.2 (le_add_of_nonneg_left hL.2), nD⟩
  obtain ⟨C, -, slopes⟩ := h R
  filter_upwards [eventually_gt_atTop (C * (σ + τ + 1)), eventually_gt_atTop (2 * R * (σ + τ))]
    with d large room S hS c hc zero a ε pos le
  have slopes : ∀ {B F b}, IsSmall 0 R (σ + τ + 1) B → IsSmall 0 R (σ + τ + 1) F →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < F x → fibreSlope Q d B F t x ≤ b) → ∀ u,
      SlopesLE Sub.deg (S (left (.central u) (B + F))) (S (left (.central u) B)) (b * exp u) := fun hB hF le u =>
    slopes hS (by positivity) (hB.left (.central u)) (hF.left _) large fun t ht x hx =>
      (fibreSlope_left Q d hB.toIsTest hF.toIsTest t _ x).trans_le (mul_le_mul_of_nonneg_right (le t ht _ hx) (exp_pos u).le)
  have split : ∀ᶠ u in atTop, ∀ {τ B}, IsSmall 0 R τ B →
      S (base c + left (.central u) B) = S (base c) ⊓ S (left (.central u) B) := by
    filter_upwards [eventually_ge_atTop (R + 2)] with u hu τ B hB
    exact hS.map_add (isDivisor_base hc.nonneg hc.regular.integrable) (hB.isDivisor.left _) fun x =>
      (le_or_gt 2 x.u).imp (zero _) fun lt => hB.livesNear.eq_zero (lt_abs.2 (.inr (by simp; linarith)))
  have fin := hS.finDeg_base hc.regular hc.nonneg
  obtain ⟨κ, κ0, hκ⟩ := exists_pos_mul_lt pos (exp (0 + R))
  obtain ⟨θ, θ0, touch⟩ := exists_touches_atTop V hc.continuous hc.regular.integrable hc.nonneg (sub_lt_self _ κ0)
  obtain ⟨η, η0, η1, ηθ, ηε⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧ η ≤ θ ∧ η ≤ ε := ⟨min 1 (min θ ε), by positivity, by simp⟩
  refine slab_induction Q d hL.1 sD η0 (p := fun B => ∀ᶠ u in atTop, SlopesLE Sub.deg
    (S (base c + left (.central u) (L + B))) (S (base c + left (.central u) L)) ((a + 2 * ε) * exp u)) ?_ ?_
  · filter_upwards [split] with u split
    rw [add_zero, split sL]
    exact .refl (fin.inf (slopes (b := 0) (sL.mono le_rfl (by linarith)) (.zero (by positivity)) (by simp) u).3)
  intro B F x t ht hB hF below hx lives near ih
  filter_upwards [ih, split, (tendsto_atTop_add_const_right _ x.u tendsto_id).eventually (touch 0)]
    with u ih split ⟨δ, size, touch⟩
  have hLB := sL.add hB
  have slab := slopes (b := fibreSlope Q d L D t x + ε) (hLB.mono le_rfl (by linarith)) (hF.mono le_rfl (by linarith))
    (fun s hs y hy => by linarith [abs_le.1 (near s hs y hy)]) u
  have adm : Admissible d (L + B + F) := ((sL.add sD).admissible R0.le room).mono (by rw [add_assoc]; gcongr)
  have red := touch.red_le hS.toIsPrecurve (hLB.isDivisor.left (.central u)) (hF.isDivisor.left (.central u))
    (fun _ => (hF.normLE.le _).trans ηθ) ((lives.left (.central u)).mono ηθ) (adm.left _)
  rw [add_comm _ (base c), split hLB, ← left_add] at red
  have step := (Morphism.of_red_le touch.nonneg red).slopesLE slab (fin.inf slab.3) inf_le_right
  rw [inf_assoc, inf_of_le_right slab.1, ← split hLB, ← split (hLB.add hF), add_assoc L] at step
  refine (step.mono ?_).trans ih
  have := le t ht x hx
  have freq := mul_le_mul_of_nonneg_right (sD.livesNear.frequency_le_of_livesNear hx.ne') κ0.le
  rw [id, exp_add] at size
  unfold fibreSlope Pt.freq at *
  linear_combination exp u * (this + freq + hκ.le) + size

theorem HasSlopes.exists_curve (h : HasSlopes G V Q) (weak : HasWeakCurve G V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasCurve (V.map φ) Q := by
  choose S hS using fun n : ℕ => weak.exists_degree (d := n + 1) (by positivity)
  choose N null degree zero using fun n : ℕ => exists_low_null n.cast_nonneg
  choose E e T shift using fun n => (hS n).exists_isShift (null n) (by simp [degree])
  have pre : ∀ n, IsPrecurve V 1 (T n) := fun n => by simpa [degree] using (shift n).isPrecurve
  have := fun n => (pre n).isNeutral
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := ⟨fun h => by
    simpa [eventually_curry_iff, -eventually_false_iff_eq_bot] using eventually_false_iff_eq_bot.2 h⟩
  let c : Scales (ℕ × ℕ) := .ofFilter (atTop.curry atTop) (fun i => exp i.2) (fun _ => exp_pos _)
    ⟨_, tendsto_snd.mono_left curry_le_prod⟩
  have le : (c.filter : Filter (ℕ × ℕ)) ≤ atTop.curry atTop := Scales.ofFilter_le _ _ _ _
  have small : ∀ a : ℝ, Tendsto (fun m : ℕ => a / exp m) atTop (𝓝 0) := fun _ =>
    tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Λ', Δ, G', ⟨lim⟩⟩ := c.exists_limit fun _ => G
  have := c.isTame_of_isNeutral (fun i => E i.1) (.of_forall fun i => (pre i.1).dim_eq.le)
  obtain ⟨E', ⟨A⟩⟩ := c.exists_bundleLimit Δ fun i => E i.1
  obtain ⟨emb⟩ := Lowering.nonempty_embedding (fun i : ℕ × ℕ => e i.1) (fun i => (shift i.1).sub_bot)
    (fun i => (pre i.1).dim_eq) ((Tendsto.curry (.of_forall fun n => small (e n).shift)).mono_left le) A lim
  refine ⟨_, G', _, lim.isIteratedLimit_of_one_le_factor fun i => one_le_exp i.2.cast_nonneg, _,
    (isCurve_limit (V := V) (Q := Q) (φ := fun _ => .id Λ) (S := fun i : ℕ × ℕ => T i.1) (fun i => pre i.1) ?_
      one_pos A Δ.lim_hom).map emb⟩
  intro L D a b hL hD _ bound lt
  have pos : 0 < (b - a) / 3 := by linarith
  refine Eventually.filter_mono le (eventually_curry_iff.2 ?_)
  filter_upwards [(tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually
    (h.eventually_slopesLE hL hD)] with n h
  filter_upwards [(h (hS n) (null n) (zero n) (a := a) pos (by rwa [degree, add_sub_cancel_left])).natCast_atTop,
    (small (Weil.wt (N n))).eventually_le_const pos] with m h small
  simp only [rescaled, c, Scales.ofFilter_factor, log_exp]
  rw [div_le_iff₀ (exp_pos _)] at small
  exact ((shift n).slopesLE_iff (hL.isDivisor.left _) ((hL.add hD).isDivisor.left _)).2 (h.mono (by linarith))

end FontaineMazurTheory.Cover
