import Gln.Reciprocity.FontaineMazur.Local.Fibres.BasePoints.DegreeSum

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover Principle

namespace BasePoints

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K} {T : Sites K Λ}
  {𝒞 : T.Curves G g} {z : Marking G g} {M M' ν : ℝ}

theorem enlarge (hM : 𝒞.BoundedBy M) (hz : z.HasSize M) (le : M ≤ M') : 𝒞.BoundedBy M' ∧ z.HasSize M' :=
  have two := hM.two_le
  ⟨⟨two.trans le, fun p h => (hM.bad_le p h).trans le, fun r h h' => (hM.doubling r h h').trans (by gcongr),
    fun h h₁ h₂ x => le_trans (by gcongr) (hM.conductor h h₁ h₂ x)⟩,
    ⟨by linarith, by linarith, fun i x => (hz.le i x).trans le, fun i => (hz.lipschitz i).mono le⟩,
    hz.span_le.trans le, le_trans (by gcongr) hz.le_room, fun i => (hz.htLE i).mono (by gcongr)⟩

theorem mem_of_exp_mem {u : ℝ} (M0 : 0 < M) (ν0 : 0 < ν) (h : exp u ∈ Icc (ν / M) (ν * M)) :
    u ∈ Icc (log (ν / M)) (log (ν / M) + (2 * M - 2)) := by
  have := (le_log_iff_exp_le (by positivity)).2 h.2
  refine ⟨(log_le_iff_le_exp (by positivity)).2 h.1, ?_⟩
  linarith [log_mul ν0.ne' M0.ne', log_div ν0.ne' M0.ne', log_le_sub_one_of_pos M0]

theorem exists_exceptions {C C' : ℕ} {bad} (h : SmoothFibres C C' T bad z M') (M1 : 1 ≤ M) (M0 : 0 < M') (ν0 : 0 < ν)
    (far : M' ^ C' * exp z.high ≤ ν / M) : ∃ B : Set (Pt K), MeasurableSet B ∧ volume B ≤ .ofReal (2 * M * M'⁻¹) ∧
      ∀ x : Pt K, x.freq ∈ Icc (ν / M) (ν * M) → x ∉ B → ∀ c, weightAbove (z.eta T x) c ≤ z.limitAbove T c + M'⁻¹ := by
  have each (j : ℕ) := h.law (u := log (ν / M) + j)
    (far.trans ((log_le_iff_le_exp (by positivity)).1 (by simp)))
  have all := (measure_biUnion_finset_le (Finset.range ⌊2 * M⌋₊) _).trans (Finset.sum_le_sum fun j _ => each j)
  refine ⟨_, measurableSet_toMeasurable .., ((measure_toMeasurable _).trans_le all).trans ?_, fun x hx out c => ?_⟩
  · grw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.floor_le (by positivity)]
  · obtain ⟨lo, hi⟩ := mem_of_exp_mem (by positivity) ν0 hx
    have := Nat.floor_le (sub_nonneg.2 lo)
    exact not_lt.1 fun lt => out <| subset_toMeasurable _ _ <| mem_iUnion₂.2 ⟨⌊x.u - log (ν / M)⌋₊,
      Finset.mem_range.2 (Nat.le_floor (by push_cast; linarith)),
      ⟨by linarith, by linarith [Nat.lt_floor_add_one (x.u - log (ν / M))]⟩, c, lt⟩

theorem deg_wt_le {N : ℝ → ℝ} (hN : Weil.IsTest N) (N0 : 0 ≤ N) (M1 : 1 ≤ M) (ν0 : 0 < ν) (le : ∀ u, N u ≤ M)
    (range : ∀ u, N u ≠ 0 → exp u ∈ Icc (ν / M) (ν * M)) : Weil.deg N ≤ 2 * M ^ 2 ∧ Weil.wt N ≤ ν * M * Weil.deg N := by
  have iN : Integrable N := hN.contDiff.continuous.integrable_of_hasCompactSupport hN.hasCompactSupport
  constructor
  · rw [Weil.deg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun u h =>
      by_contra fun ne => h (mem_of_exp_mem (by positivity) ν0 (range u ne))]
    refine (setIntegral_mono iN.integrableOn (integrableOn_const (C := M) (by simp)) le).trans ?_
    rw [setIntegral_const, volume_real_Icc_of_le (by linarith), smul_eq_mul]
    linarith
  · rw [Weil.deg, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun u => mul_nonneg (exp_nonneg u) (N0 u)) (iN.const_mul _)
      (.of_forall fun u => ?_)
    by_cases h : N u = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (range u h).2 (N0 u)

theorem shortfall_right {δ : Λ} {X X' Y Z : G.Sub} (le : Y ≤ Z) :
    shortfall G δ X X' Y (G.tensor.right Z ⊓ G.tensor.left X) = 0 :=
  relVal_eq_zero_iff.2 <| le_sup_of_le_left <| Bundle.Sub.cut_mono_left
    (le_inf (inf_le_right.trans (OrderHomClass.mono _ le)) inf_le_left) _ _

end BasePoints

open BasePoints

theorem exists_hasSections : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    {g : Gauge K} {T : Sites K Λ} {𝒞 : T.Curves G g} {z : Marking G g} {M γ τ A ω r ρ a ν t : ℝ} {N : ℝ → ℝ}
    {D : Pt K → ℝ} {B : Set (Pt K)} {𝒱 : Set T.Place},
    𝒞.BoundedBy M → z.HasSize M → M ^ C * exp z.high ≤ ν → M⁻¹ ≤ ω →
    z.HasOrder τ A → 𝒞.form.ConductorLE γ → 0 ≤ γ → 0 < r → r ≤ ρ → ρ ≤ 1 / 4 →
    20 * (1 + τ + A) * z.span * ρ + 4 * γ * r / ρ ≤ ω → (∀ x ∈ B, ν / M ≤ x.freq) →
    Weil.IsTest N → (∀ u, N u ≤ M) → (∀ u, N u ≠ 0 → exp u ∈ Icc (ν / M) (ν * M)) → g.IsDivisor D → D ≤ base N →
    0 < a → 4 * a ≤ ω →
    (∀ x : Pt K, N x.u ≠ 0 → Weil.wt N + |𝒞.form D x| + |𝒞.form (base N) x| ≤ a * x.freq) →
    MeasurableSet 𝒱 → volume 𝒱 ≤ .ofReal M → 0 ≤ t → (∀ x, D x ≠ 0 → 2 * t * volume.real 𝒱 ≤ ω * x.freq) →
    HasSections g 𝒞.curve (z.eta T) ω r B D (t • T.depth 𝒱) (Weil.Q N + 4 * a ^ 2 / ω * Weil.wt N + ν / M) := by
  obtain ⟨C₁, sections⟩ := exists_sections_limitAbove
  obtain ⟨_, C₂, fibres⟩ := exists_smoothFibres
  refine ⟨11 * (C₁ + C₂ + 1) + 10, ?_⟩
  intro K _ _ Λ G g T 𝒞 z M γ τ A ω r ρ a ν t N D B 𝒱 hM hz far hω order conductor γ0 r0 rρ ρ1 source hB hN le range hD
    below a0 aω drift m𝒱 v𝒱 t0 gap
  have two := hM.two_le
  have M1 : 1 ≤ M := by linarith
  have ω0 : 0 < ω := by linarith
  have ρ0 := r0.trans_le rρ
  have τ0 := order.nonneg
  have A0 := order.lipschitz_nonneg
  have span : 30 ≤ z.span := by unfold Marking.span; linarith [z.low_le]
  have ν0 : 0 < ν := lt_of_lt_of_le (by positivity) far
  have N0 : 0 ≤ N := fun u => (hD.nonneg.trans below) (.central u)
  have w0 : 0 ≤ Weil.wt N := integral_nonneg fun u => mul_nonneg (exp_nonneg u) (N0 u)
  have MM : M ≤ M ^ 11 := le_self_pow₀ M1 (by simp)
  obtain ⟨hM', hz'⟩ := enlarge hM hz MM
  have tiny (k) (h : k ≤ C₁ + C₂ + 1) : (M ^ 11) ^ k * exp z.high ≤ ν / M ^ 10 := by
    grw [le_div_iff₀ (by positivity), ← far, pow_add, pow_mul, mul_right_comm]
    gcongr; linarith
  have tiny₀ : exp z.high ≤ ν / M ^ 10 := by simpa using tiny 0
  have tiny₁ : M ^ 11 * exp z.high ≤ ν / M ^ 10 := by simpa using tiny 1
  have lower : ν / M ^ 10 < ν / M := by gcongr; exact lt_self_pow₀ (by linarith) (by simp)
  obtain ⟨X, mX, vX, law⟩ := exists_exceptions (fibres hM' hz') M1 (by positivity) ν0 ((tiny _ (by omega)).trans lower.le)
  obtain ⟨degN, wtN⟩ := deg_wt_le hN N0 M1 ν0 le range
  obtain ⟨A', hA', lip⟩ := exists_lip hD
  have cf := TowerGroup.continuous_frequency₂ (K := K)
  have range' : ∀ x : Pt K, x ∈ tsupport (base N) → x.freq ∈ Icc (ν / M) (ν * M) := fun _ h =>
    (isClosed_Icc.preimage cf).closure_subset_iff.2 (fun x => range x.u) h
  refine ⟨A' + 1, ((eventually_gt_atTop (2 * (M ^ 11) ^ 2 + 1)).mono fun d large θ θ0 => ?_).frequently⟩
  have sq : M ^ 2 ≤ (M ^ 11) ^ 2 := by gcongr
  have sq0 := sq_nonneg M
  have hd : 0 < d := by linarith
  have h := 𝒞.isCurve hd
  obtain ⟨θ₀, pos, low⟩ := exists_low hM' hz' hd
  obtain ⟨p, count⟩ := exists_loss_le (𝒞 := 𝒞) (X := ν * M) (μ := 4 * a ^ 2 / ω) hd (M1.trans MM) hz θ0 pos (by positivity)
    (by positivity) hN (by linarith) le hA' lip below m𝒱 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top v𝒱) t0 mX
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top vX)
    (fun x m => ⟨by linarith [(range' x m).1], (range' x m).2⟩)
    (fun _ m => (isClosed_le (((𝒞.form.continuous' hD).abs.const_add (Weil.wt N)).add
      (𝒞.form.continuous' (g.isDivisor_base hN N0)).abs) (cf.const_mul a)).closure_subset_iff.2 drift m)
    fun x m => law x (range' x m)
  refine ⟨p, fun c => ?_⟩
  by_cases outer : ∃ Z, ∀ x, (z.eta T x).step (c + ω) ≤ Z ∧ Z ≤ (z.eta T x).step (c - ω)
  · obtain ⟨Z, hZ⟩ := outer
    refine ⟨G.tensor.right Z, fun x _ _ _ _ _ _ => le_sup_of_le_right (OrderHomClass.mono _ (hZ x).2), ?_⟩
    have := Weil.Q_nonneg N
    simp only [shortfall_right (hZ _).1, Finset.sum_const_zero, mul_zero]
    positivity
  have top : c + ω ≤ 0 := not_lt.1 fun lt => outer ⟨⊥, fun x => ⟨(le_const_iff.1 (z.eta_le_zero T x) _ lt).le, bot_le⟩⟩
  have bottom {τ A} (o : z.HasOrder τ A) : -(τ * z.span) < c - ω := not_le.1 fun le =>
    outer ⟨⊤, fun x => ⟨le_top, (const_le_iff.1 (o.const_le_eta T x) _ le).ge⟩⟩
  obtain ⟨b, ⟨b₁, b₂⟩, m, hm, affine⟩ := exists_level T z c a0 ω0
  have bM : -b ≤ M ^ 2 := by linarith [bottom hz.toHasOrder, mul_le_mul_of_nonneg_left hz.span_le hz.nonneg]
  obtain ⟨L, hL, L0, avoids, degL, wtL, QL, zL, div⟩ := low (d + b) ⟨by linarith, by linarith⟩
  obtain ⟨V, hV, dim⟩ := sections (d := d) hM' hz' (by linarith) hL L0 avoids ⟨by linarith, by linarith⟩ QL zL
  rw [degL, add_sub_cancel_left] at dim
  have hL' := g.isDivisor_base hL L0
  refine ⟨V, fun x hx _ E hE small sub => ?_, ?_⟩
  · have hE := divisor_of_lip hE
    have k₁ : 0 ≤ τ * z.span * ρ := by positivity
    have k₂ : 0 ≤ A * z.span * ρ := by positivity
    have k₃ : 0 ≤ γ * r / ρ := by positivity
    have k₄ := mul_le_mul_of_nonneg_right span ρ0.le
    rw [mul_assoc 4, mul_div_assoc] at source
    have k₅ : (M ^ 11)⁻¹ + (M ^ 11) ^ C₁ * exp z.high / x.freq ≤ ω / 8 := by
      grw [tiny C₁ (by omega), ← hB x hx, ← hω]
      calc _ = M⁻¹ * ((M ^ 10)⁻¹ + (M ^ 8)⁻¹) := by field_simp
        _ ≤ M⁻¹ * 8⁻¹ := by gcongr; grw [← two]; norm_num
    refine (hV.le_step_eta (X := x) h conductor γ0 (by positivity) order
      (fun q hq => by grw [hM'.bad_le q hq]; linarith [hB x hx]) ⟨ρ0, ρ1⟩
      (by linarith [mul_le_mul_of_nonneg_right ρ1 r0.le]) hE small fun y hy => (le_of_lt (sub hy.ne')).trans rρ).trans <|
      sup_le_sup (OrderHomClass.mono _ (h.anti hE (hL'.add hE) (le_add_of_nonneg_left hL'.nonneg)))
        (OrderHomClass.mono _ (antitone_step _ ?_))
    rw [degL]
    linarith [mul_le_mul_of_nonneg_right rρ (by positivity : 0 ≤ z.span),
      mul_le_mul_of_nonneg_right (by linarith [bottom order] : -b ≤ τ * z.span) ρ0.le]
  have key := count (c' := c + ω) (div hV.isSections hV.le) hV.slopesGE.finDeg_right dim hm affine fun x m => by
    have : 2 * t * volume.real 𝒱 ≤ ω * x.freq := (isClosed_le continuous_const (cf.const_mul ω)).closure_subset_iff.2 gap m
    linear_combination this / 2 + x.freq * b₂ + x.freq / 4 * aω
  simp only [loss, zero_add] at key
  have few : d * val V ≤ M ^ 2 := by
    have : val V ≤ val (𝒞.curve d (base L)) := by simpa using val_mono hV.le
    grw [this, h.val_eq hL', Local.integral_base]
    exact max_le (by linarith) sq0
  have height : -(d * V.deg) ≤ 2 * (ν / M ^ 10) * M ^ 2 := by
    have := hV.slopesGE.bound .bot le_rfl bot_le
    have v0 := CompleteMetricLattice.val_nonneg V
    simp only [Bundle.Sub.deg_bot, Bundle.val_bot] at this
    linear_combination d * this + d * val V * (wtL + tiny₀ + tiny C₁ (by omega)) + 2 * (ν / M ^ 10) * few
  have v₁ : volume.real 𝒱 ≤ M := ENNReal.toReal_le_of_le_ofReal (by positivity) v𝒱
  have v₂ : volume.real X ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) vX
  have rest : (M ^ 11)⁻¹ * Weil.wt N + -(d * V.deg) + Weil.deg N * (5 * ((M ^ 11)⁻¹ * (ν * M)) +
      4 * (M ^ 11 * exp z.high) * volume.real 𝒱) + M ^ 3 * (ν * M) * volume.real X ≤ ν / M := by
    grw [wtN, degN, height, tiny₁, v₁, v₂]
    calc _ = ν / M * (14 / M ^ 7 + 8 / M ^ 6 + 2 / M ^ 5) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by grw [← two]; norm_num)
  linear_combination key + rest

end FontaineMazurTheory.Local
