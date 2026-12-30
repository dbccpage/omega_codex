import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Sections

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

theorem IsDivisor.exists_deg_sub_lowered_le (hF : IsDivisor F) (pos : 0 < ε) :
    ∃ κ > 0, deg F - deg (fun x => max (F x - κ) 0) ≤ ε := by
  have : Tendsto (fun κ => deg fun x => max (F x - κ) 0) (𝓝[>] 0) (𝓝 (deg F)) := by
    refine tendsto_integral_filter_of_dominated_convergence F
      (.of_forall fun κ => (hF.2.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const)
      (eventually_nhdsWithin_of_forall fun κ (hκ : 0 < κ) => .of_forall fun x => ?_) hF.2 (.of_forall fun x => ?_)
    · rw [norm_of_nonneg (le_max_right ..)]; exact max_le (by linarith) (hF.1 x)
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simpa using hF.1 x))
  obtain ⟨κ, le, hκ⟩ := ((this.eventually_const_le (sub_lt_self _ pos)).and self_mem_nhdsWithin).exists
  exact ⟨κ, hκ, sub_le_comm.1 le⟩

theorem IsBump.lowered_le (hF : IsBump F) (nonneg : 0 ≤ θ) : (fun x => max (F x - θ) 0) ≤ F :=
  fun x => max_le (sub_le_self _ nonneg) (hF.1 x)

theorem IsBump.lowered (hF : IsBump F) (nonneg : 0 ≤ θ) : IsBump fun x => max (F x - θ) 0 :=
  hF.of_le ((hF.2.sub continuous_const).max continuous_const) (fun _ => le_max_right ..) (hF.lowered_le nonneg)

theorem IsPrecurve.induction_admissible (h : IsPrecurve V d S) {p : E.Sub → Prop} (closed : IsClosed {U | p U})
    (inf : ∀ U U' U'', U ⊓ U' ≤ U'' → p U → p U' → p U'') (hD : IsDivisor D)
    (mem : ∀ F, IsDivisor F → F ≤ D → Admissible d F → p (S F)) : p (S D) := by
  let cut (n : ℕ) (a b : ℝ) : Pt K → ℝ := D ⊓ base ((Icc a b).indicator fun _ => n)
  have int (n : ℕ) (a b : ℝ) : Integrable ((Icc a b).indicator fun _ => (n : ℝ)) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have div (n a b) : IsDivisor (cut n a b) := hD.inf (isDivisor_base (indicator_nonneg fun _ _ => n.cast_nonneg) (int ..))
  have all (n a b) : p (S (cut n a b)) := by
    obtain ⟨r, hr, lt⟩ := exists_pos_mul_lt h.pos (n : ℝ)
    have short (a b) (le : b - a ≤ r) : p (S (cut n a b)) := mem _ (div ..) inf_le_left ⟨_, int .., inf_le_right, by
      rw [Weil.deg, integral_indicator_const _ measurableSet_Icc, volume_real_Icc, smul_eq_mul]
      nlinarith [max_le le hr.le, n.cast_nonneg (α := ℝ)]⟩
    obtain ⟨k, hk⟩ := Archimedean.arch (b - a) hr
    induction k generalizing b with
    | zero => exact short a b (hk.trans (by simpa using hr.le))
    | succ k ih =>
      refine inf _ _ _ ?_ (ih (b - r) (by rw [succ_nsmul] at hk; linarith)) (short (b - r) b (by simp))
      rw [← h.map_sup (div ..) (div ..)]
      refine h.anti (div ..) ((div ..).sup (div ..)) fun x => ?_
      have := n.cast_nonneg (α := ℝ)
      simp only [cut, Pi.inf_apply, Pi.sup_apply, base_apply, indicator_apply, mem_Icc]
      grind
  refine closed.mem_of_tendsto (h.tendsto (l := atTop) (.of_forall fun n : ℕ => div n (-n) n) hD ?_) (.of_forall fun _ => all ..)
  rw [← integral_zero (Pt K) ℝ (μ := volume)]
  refine tendsto_integral_of_dominated_convergence D (fun n => ((div ..).2.sub hD.2).abs.1) hD.2
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  · rw [norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.2 (inf_le_left (a := D) x))]
    linarith [(div n (-n) n).apply_nonneg x]
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (D x),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |x.u|] with n a b
    simp [cut, abs_le.1 b, a]

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (X : Scales ℕ) [X.IsFar] [law.Along X]
include h

theorem red_eq_red_const_inf_le_far (hD : IsDivisor D) (hL : IsDivisor L) (hF : IsDivisor F) (adm : Admissible d (L + F))
    (hf : Integrable f) (lsc : LowerSemicontinuous f)
    (le : ∀ y u, 0 < f y → 0 < F u → F u + f y / u.freq ≤ D (y * u)) :
    (X.old (S D) ⊓ X.farSections S L).red (X.farDepth V f) ≤ (X.farSections S (L + F)).red (X.farDepth V f) := by
  refine X.farDepth_mem V (Bundle.Sub.isClosedIdeal_red_le _ _) hf lsc fun g hg below => ?_
  refine (h.subLim_add_far X hD hL).red_le_red (h.subLim_farSections X (hL.add hF)) (X.lim_farDepth V hg.2 hg.3)
    (.of_forall fun n => ?_)
  rw [add_comm D]
  exact h.red_depthAt_le_left (hL.left _) hD hF hg _ (adm.left _) fun y u a b =>
    le_trans (by gcongr; exact below y a) (le y u (a.trans_le (below y a)) b)

theorem red_eq_red_const_le_far (hD : IsDivisor D) (hF : IsDivisor F) (adm : Admissible d F)
    (hf : Integrable f) (lsc : LowerSemicontinuous f)
    (le : ∀ y u, 0 < f y → 0 < F u → F u + f y / u.freq ≤ D (y * u)) :
    (X.old (S D)).red (X.farDepth V f) ≤ (X.farSections S F).red (X.farDepth V f) := by
  simpa [h.farSections_zero] using h.red_eq_red_const_inf_le_far X hD .zero hF (by simpa) hf lsc le

theorem red_inf_farSections_le_image (hL : IsDivisor L) (hD : IsDivisor D) (hF : IsDivisor F)
    (hf : Integrable f) (lsc : LowerSemicontinuous f)
    (le : ∀ y u, 0 < f y → 0 < D (y * u) → D (y * u) + f y / u.freq ≤ F u) :
    (X.old (S L) ⊓ X.farSections S F).red (X.farDepth V f) ≤ (X.old (S (L + D))).red (X.farDepth V f) := by
  refine X.farDepth_mem V (Bundle.Sub.isClosedIdeal_red_le _ _) hf lsc fun g hg below => ?_
  refine h.induction_admissible (p := fun U => _ ≤ (X.old U).red (X.farDepth V g))
    (isClosed_le continuous_const (continuous_const.subRed (X.farLimit E).continuous_constLimit))
    (fun U U' U'' le a b => ?_) (hL.add hD) fun M hM leM adm => ?_
  · refine (le_inf a b).trans ?_
    rw [← (X.farLimit E).red_eq_red_const_inf U U' (X.farDepth_nonneg V hg.isDivisor), ← InfHomClass.map_inf]
    exact Bundle.Sub.red_mono (OrderHomClass.mono _ le) _
  refine (h.subLim_add_far X hL hF).red_le_red ((X.farLimit E).subLim_constLimit _) (X.lim_farDepth V hg.2 hg.3)
    (.of_forall fun n => ?_)
  have := h.red_left_le_depthAt (hM.inf hL) (hM.sub (hM.inf hL) inf_le_left) hF hg (X.point n) (by simpa) fun y u a b => by
    have lt : (M - M ⊓ L) (y * u) ≤ D (y * u) := sub_le_comm.1 (le_min (sub_le_self _ (hD.1 _)) (sub_le_iff_le_add.2 (leM _)))
    exact le_trans (by gcongr ?_ + ?_ / _; exact below y a) (le y u (a.trans_le (below y a)) (b.trans_le lt))
  rw [add_sub_cancel] at this
  exact (Bundle.Sub.red_mono (h.anti ((hM.inf hL).add (hF.left _)) (hL.add (hF.left _))
    (add_le_add inf_le_right le_rfl)) _).trans this

theorem red_farSections_le_image (hD : IsDivisor D) (hF : IsDivisor F) (hf : Integrable f) (lsc : LowerSemicontinuous f)
    (le : ∀ y u, 0 < f y → 0 < D (y * u) → D (y * u) + f y / u.freq ≤ F u) :
    (X.farSections S F).red (X.farDepth V f) ≤ (X.old (S D)).red (X.farDepth V f) := by
  simpa [h.map_zero] using h.red_inf_farSections_le_image X .zero hD hF hf lsc le

theorem eventually_red_inf_farSections_le_image (hD : IsDivisor D) (hF : IsBump F) (pos : 0 < ε) (le : ∀ x, 0 < D x → D x + ε ≤ F x) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ L, IsDivisor L → ∀ y, ∀ δ ≤ X.ballDepth V y θ,
      (X.old (S L) ⊓ X.farSections S F).red δ ≤ (X.old (S (L + Cover.left y D))).red δ := by
  obtain ⟨R, -, near⟩ := hF.exists_livesNear
  obtain ⟨r, hr, cont⟩ := Metric.uniformContinuous_iff.1 hF.uniformContinuous _ (half_pos pos)
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT (mul_pos (half_pos pos) (exp_pos (0 - R)))] with θ a b L hL y δ hδ
  refine Bundle.Sub.red_le_of_depth_le ?_ (hδ.trans_eq
    ((X.farChart V).indicator_const measurableSet_ball measure_ball_lt_top.ne θ).symm)
  refine h.red_inf_farSections_le_image X hL (hD.left y) hF.isDivisor
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
    (Metric.isOpen_ball.lowerSemicontinuous_indicator a.1.le) fun z u hz hu => ?_
  have mem := mem_of_indicator_ne_zero hz.ne'
  rw [indicator_of_mem mem]
  rw [left_apply] at hu ⊢
  have close := (abs_lt.1 (cont (a := y⁻¹ * (z * u)) (b := u) (by
    rw [← dist_mul_left y, mul_inv_cancel_left, dist_mul_right]; exact lt_trans mem a.2))).2
  have margin := le _ hu
  have : θ / u.freq ≤ ε / 2 := (div_le_iff₀ u.frequency_pos₂).2 (b.2.le.trans (by gcongr; exact near.exp_le_frequency_of_livesNear (by linarith)))
  linarith

theorem eventually_lengthMod_inf_farSections_le (hF : IsBump F) (pos : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ L, IsDivisor L → ∀ y δ, 0 ≤ δ → δ ≤ X.ballDepth V y θ →
      lengthMod δ (X.old (S L) ⊓ X.farSections S F) (X.old (S (L + Cover.left y F))) ≤ ε * size δ := by
  obtain ⟨κ, hκ, small⟩ := hF.isDivisor.exists_deg_sub_lowered_le (mul_pos h.pos pos)
  have hD := (hF.lowered hκ.le).isDivisor
  filter_upwards [h.eventually_red_inf_farSections_le_image X hD hF hκ fun x hx => by grind] with θ red L hL y δ nonneg le
  have near := h.dist_le_of_le (hL.add (hD.left y)) (hL.add (hF.isDivisor.left y))
    (add_le_add le_rfl (left_mono y (hF.lowered_le hκ.le)))
  rw [hL.deg_add (hD.left y), hL.deg_add (hF.isDivisor.left y), deg_left, deg_left, add_sub_add_left_eq_sub] at near
  have near := le_of_mul_le_mul_left (near.trans small) h.pos
  rw [dist_eq_relVal_add_relVal] at near
  refine (relVal_mono (red L hL y δ le) le_rfl).trans ((lengthMod_le nonneg _ _).trans ?_)
  rw [Scales.BundleLimit.relVal_constLimit, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_add_le_of_nonneg_left near (relVal_nonneg ..)) (size_nonneg nonneg)

end IsWeakCurve

end FontaineMazurTheory.Cover
