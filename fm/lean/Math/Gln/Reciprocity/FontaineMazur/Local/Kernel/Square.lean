import Gln.Reciprocity.FontaineMazur.Local.Kernel.NoBasePoints
import Gln.Reciprocity.FontaineMazur.Cover.Square.Dimension
import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {C a b d d' m η : ℝ} {L D F ξ : Pt K → ℝ} {c : ℝ → ℝ}
  {S S' : (Pt K → ℝ) → G.Sub}

open Lowering (fibreSlope exactDegree)

variable (K) in
theorem exists_base_above (C a : ℝ) : ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ ∀ x : Pt K, |x.u| ≤ C → a ≤ c x.u := by
  obtain ⟨χ, hχ, -, one, -⟩ := exists_plateau (Pt.isCompact_preimage_u (K := K) (isCompact_Icc (a := -C) (b := C))) isOpen_univ (subset_univ _)
  obtain ⟨c, hc, c0, le⟩ := (hχ.toIsTest.smul a).exists_abs_le_base
  exact ⟨c, hc, c0, fun x hx => by simpa [one x (abs_le.1 hx)] using (le_abs_self _).trans (le x)⟩

theorem Tame.le_base (h : Tame Q C D) (c0 : 0 ≤ c) (above : ∀ x : Pt K, |x.u| ≤ C → C ≤ c x.u) : D ≤ base c := fun x => by
  by_cases z : D x = 0
  · exact z.trans_le (c0 _)
  · exact (h.le x).trans (above x (by simpa using h.livesNear x z))

theorem eventually_tame_base (Q : Form K) (hc : Weil.IsTest c) (c0 : 0 ≤ c) : ∀ᶠ C in atTop, Tame Q C (base c) := by
  have hD := isTestDivisor_base (K := K) hc c0
  obtain ⟨M, -, hM⟩ := exists_abs_pairing_translate_le hc.isSmooth
  obtain ⟨R, -, near⟩ := hD.exists_livesNear
  obtain ⟨A, -, hA⟩ := hD.isBump.exists_le
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop R, eventually_ge_atTop A] with C h₁ h₂ h₃
  refine ⟨hD, near.mono h₂, fun x => (hA x).trans h₃, fun x => ?_⟩
  grw [← h₁, Q.map_base hc, add_comm]
  simpa [Pt.freq] using hM 0 x.u

theorem exists_null_above (Q : Form K) (C s : ℝ) : ∃ N, Weil.IsNullDivisor N ∧ s < Weil.wt N ∧ ∀ {D}, Tame Q C D → D ≤ base N := by
  obtain ⟨c, hc, c0, above⟩ := exists_base_above K C C
  obtain ⟨M, pos, le⟩ := Zeros.exists_abs_le_bell (isTest_base (K := K) hc)
  refine ⟨(M + |s|) • Weil.bell, Weil.isNullDivisor_bell.smul (by positivity), ?_, fun h x => (h.le_base c0 above x).trans ?_⟩
  · rw [Weil.wt_smul, Weil.wt_bell]; linarith [le_abs_self s]
  · exact ((le_abs_self _).trans (le x)).trans (mul_le_mul_of_nonneg_right (by simp) (Weil.isNullDivisor_bell.nonneg _))

theorem Tame.abs_fibreSlope_sub_le {C' t : ℝ} (hL : Tame Q C L) (hξ : Tame Q C' ξ) (ht : t ∈ Icc (0 : ℝ) 1) (d : ℝ) (y : Pt K) :
    |fibreSlope Q d L ξ t y - d * y.freq| ≤ (C + C') * (1 + y.freq) := by
  rw [fibreSlope, sub_sub_cancel_left, abs_neg]
  grw [abs_add_le, abs_mul, abs_of_nonneg ht.1, ht.2, hL.pairing, hξ.pairing]
  linarith

theorem exists_deg_jets_le (h : IsCurve V Q d S) (C : ℝ) : ∃ M ≥ 0, ∀ {L ξ}, Tame Q C L → Tame Q C ξ → Admissible d (L + ξ) →
    d * ((S L).deg - (S (L + ξ)).deg) ≤ M * deg ξ := by
  refine ⟨|d * exp C + (C + C) * (1 + exp C)|, abs_nonneg _, fun {L ξ} hL hξ adm => ?_⟩
  rw [deg_jets h hL.1 hξ.1 adm]
  refine hξ.isDivisor.integral_mul_le (integrable_fibreSlope Q d _ hL.toIsTest hξ.toIsTest) fun y hy => le_trans ?_ (le_abs_self _)
  have le : y.freq ≤ exp C := by simpa using hξ.livesNear.frequency_le_of_livesNear hy.ne'
  nlinarith [(abs_le.1 (hL.abs_fibreSlope_sub_le hξ (t := 2⁻¹) (by norm_num) d y)).2, h.pos, hL.zero_le]

theorem exists_isHomogeneous (G : Ground Λ) (V : Places P law) (Q : Form K) (C : ℝ) : ∃ b ≥ 0, ∀ᶠ d in atTop,
    ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S → ∀ {F}, Tame Q C F →
    ∃ m, IsHomogeneous (fun x => S (left x F)) (val (S F)) (-(S F).deg) b m := by
  obtain ⟨c, hc, c0, above⟩ := exists_base_above K C C
  obtain ⟨A, tc, CA⟩ := ((eventually_tame_base Q hc c0).and (eventually_ge_atTop C)).exists
  obtain ⟨B, B0, hB⟩ := exists_slopes_base_smul (V := V) (a := -A) (b := A) hc c0 fun u hu =>
    abs_le.1 (by simpa using tc.livesNear (.central u) hu)
  have A0 := tc.zero_le
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (B * 1), eventually_gt_atTop (2 * A * A)] with d h₁ h₂ h₃ S h F tF
  have le := tF.le_base c0 above
  have adm := (tc.admissible h₃).mono le
  have hF := tF.1
  have turn t x y : fibreSlope Q d 0 (left x F) t y = fibreSlope Q d 0 F t (x⁻¹ * y) * x.freq := by
    rw [← Lowering.fibreSlope_left Q d .zero hF.toIsTest, left_zero]
  obtain ⟨m, hm⟩ := (Lowering.exists_abs_fibreSlope_le Q d .zero hF.toIsTest).exists
  refine ⟨m, fun x => mul_left_cancel₀ h.pos.ne' ?_, fun x => mul_left_cancel₀ h.pos.ne' ?_, fun x => ?_, fun x => ?_⟩
  · rw [h.val_eq (hF.isDivisor.left x), h.val_eq hF.isDivisor, deg_left]
  · have e₁ := deg_jets h .zero hF (by simpa using adm)
    have e₂ := deg_jets h .zero (hF.left x) (by simpa using adm.left x)
    simp only [turn, left_apply, mul_right_comm _ x.freq, integral_mul_const] at e₂
    rw [integral_mul_left_eq_self (fun y => fibreSlope Q d 0 F 2⁻¹ y * F y), ← e₁] at e₂
    simp only [zero_add, h.map_zero, Bundle.IsNeutral.deg_top] at e₂
    linarith
  · have e : left x F + left x (base c - F) = left x (base c) := by rw [← left_add, add_sub_cancel]
    have jets := h.slopesGE (a := -(A + B) * x.freq) (hF.left x) ((tc.1.sub hF le).left x) (e ▸ (tc.admissible h₃).left x) fun t ht y _ => by
      rw [← fibreSlope, Lowering.fibreSlope_left Q d hF.toIsTest (tc.1.sub hF le).toIsTest, fibreSlope, form_sub Q tc.toIsTest hF.toIsTest]
      refine mul_le_mul_of_nonneg_right ?_ x.frequency_pos₂.le
      generalize x⁻¹ * y = z
      linarith [mul_le_mul_of_nonneg_left (abs_le.1 (tc.pairing z)).2 ht.1, mul_le_mul_of_nonneg_right h₁ z.frequency_pos₂.le,
        mul_le_mul_of_nonneg_left (abs_le.1 ((tF.mono CA).pairing z)).2 (sub_nonneg.2 ht.2)]
    rw [e, left_base] at jets
    have low := (hB h.toIsPrecurve 1 zero_le_one h₂ x.u).1
    rw [one_smul] at low
    exact (low.mono (by rw [Pt.freq]; nlinarith [exp_pos x.u])).trans jets
  · simpa only [zero_add, h.map_zero] using h.slopesLE (a := m * x.freq) .zero (hF.left x) (by simpa using adm.left x) fun t ht y hy => by
      rw [← fibreSlope, turn]
      exact mul_le_mul_of_nonneg_right (abs_le.1 (hm t ht _ hy)).2 x.frequency_pos₂.le

theorem areSections_square (h : IsCurve V Q d S) (h' : IsCurve V Q' d' S') (hF : IsBump F)
    (y : IsHomogeneous (fun x => S' (left x F)) (val (S' F)) a b m) (large : b ≤ d) :
    AreSections d S (G.tensor.square S S' F) (fun x => S' (left x F)) (val (S' F)) a b m := by
  obtain ⟨X, _, _⟩ := law.exists_along
  have w := h.isWeakCurve
  have w' := h'.isWeakCurve
  have lim := w'.subLim_farSections X hF.isDivisor
  have freq n : (X.point n : Pt K).freq = X.factor n := exp_log (X.factor_pos n)
  have low x : (S' (left x F)).DegGE (-a * x.freq) := ⟨(y.slopesGE x).finDeg_right, (y.deg_eq x).ge⟩
  have ge := (lim.slopesGE_bot (a := -b) (.of_forall fun n => freq n ▸ y.slopesGE _)).mono (neg_le_neg large)
  refine ⟨y, w.degGE_square w' G.tensor X hF ge (H := a) fun u => by simpa using low (.central u), ?_, fun ε pos => ?_⟩
  · rw [w.val_square_of_slopesGE w' G.tensor X hF ge]
    linarith [(lim.degGE (a := -a) (.of_forall fun n => freq n ▸ low _)).le]
  · obtain ⟨θ, hθ, H⟩ := w.exists_relVal_square_le w' G.tensor hF pos
    exact ⟨θ, hθ, fun hξ thin hL => by simpa only [h'.map_zero, TopHomClass.map_top, inf_top_eq, zero_add] using H _ _ hξ thin.le thin.near _ 0 hL .zero⟩

theorem eventually_fits (hF : IsBump F) (near : LivesNear 0 C F) (above : ∀ x : Pt K, |x.u| ≤ C + 1 → 1 ≤ c x.u) (pos : 0 < η) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ {x ξ}, Thin θ x ξ → Fits (F + η • base c) ξ (left x F) := by
  obtain ⟨r, hr, unif⟩ := Metric.uniformContinuous_iff.1 hF.uniformContinuous _ (half_pos pos)
  filter_upwards [Ioo_mem_nhdsGT hr, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (by positivity : 0 < exp (-(C + 1)) * (η / 2))]
    with θ h₁ h₂ h₃ x ξ thin y z hy hz
  have close : dist (y⁻¹ * z) (x⁻¹ * z) ≤ θ := by simpa using thin.near y hy.ne'
  have hu : |(y⁻¹ * z).u| ≤ C + 1 := by
    have := near _ hz.ne'
    rw [sub_zero] at this
    linarith [abs_sub_abs_le_abs_sub (y⁻¹ * z).u (x⁻¹ * z).u, Pt.abs_u_sub_le (y⁻¹ * z) (x⁻¹ * z), h₂.2]
  have ratio : y.freq * exp (-(C + 1)) ≤ z.freq := by
    have := (abs_le.1 hu).1
    simp only [Pt.freq, ← exp_add, exp_le_exp, Pt.mul_u, Pt.inv_u] at this ⊢; linarith
  have value : F (x⁻¹ * z) + η / 2 ≤ (F + η • base c : Pt K → ℝ) (y⁻¹ * z) := by
    simp only [Pi.add_apply, Pi.smul_apply, base_apply, smul_eq_mul]
    nlinarith [(abs_lt.1 (unif (close.trans_lt h₁.2))).1, above _ hu]
  rw [left_apply]
  linarith [mul_le_mul_of_nonneg_left value z.frequency_pos₂.le, mul_le_mul_of_nonneg_left ((thin.le y).trans h₃.2.le) y.frequency_pos₂.le,
    mul_le_mul_of_nonneg_left ratio pos.le]

end FontaineMazurTheory.Local.Kernel
