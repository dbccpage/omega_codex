import Gln.Reciprocity.FontaineMazur.Cover.Divisor.TestFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {D D' : Pt K → ℝ} {d r ε : ℝ}

theorem exists_smooth_near (h : Continuous D) (pos : 0 < ε) : ∃ g, Smooth g ∧ ∀ x, |g x - D x| < ε := by
  obtain ⟨f, e⟩ := ContinuousMap.exists_extension' (Pt.isClosedEmbedding_coord (K := K)) ⟨D, h⟩
  obtain ⟨g, hg, near, -⟩ := f.continuous.exists_contDiff_approx ⊤ continuous_const fun _ => pos
  refine ⟨fun x => g x.coord, ⟨g, hg, fun _ => rfl⟩, fun x => ?_⟩
  rw [← show f x.coord = D x from congrFun e x]
  exact near _

theorem exists_smooth_switch (h : Continuous D) :
    ∃ χ, Smooth χ ∧ 0 ≤ χ ∧ χ ≤ 1 ∧ (∀ x, D x = 1 → χ x = 1) ∧ ∀ x, D x < 1 / 4 → χ x = 0 := by
  obtain ⟨g, hg, near⟩ := exists_smooth_near h (ε := 1 / 4) (by norm_num)
  exact ⟨_, hg.comp (c := fun a => smoothTransition (4 * a - 2)) (smoothTransition.contDiff.comp (by fun_prop)),
    fun _ => smoothTransition.nonneg _, fun _ => smoothTransition.le_one _,
    fun x e => smoothTransition.one_of_one_le (by linarith [(abs_lt.1 (near x)).1]),
    fun x e => smoothTransition.zero_of_nonpos (by linarith [(abs_lt.1 (near x)).2])⟩

theorem LivesNear.deg_le_mul {u R a : ℝ} (h : LivesNear u R D) (hR : 0 ≤ R) (i : Integrable D) (le : ∀ x, D x ≤ a) :
    deg D ≤ 2 * R * a := le_of_forall_gt fun _ lt => (h.admissible hR le lt).deg_lt i

theorem integral_abs_sub_triangle {f g h : Pt K → ℝ} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    ∫ x, |f x - h x| ≤ (∫ x, |f x - g x|) + ∫ x, |g x - h x| :=
  (integral_mono (hf.sub hh).abs ((hf.sub hg).abs.add (hg.sub hh).abs) fun _ => abs_sub_le ..).trans_eq
    (integral_add (hf.sub hg).abs (hg.sub hh).abs)

theorem hasDerivAt_integral_sheets {f : Pt.Ambient K → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    HasDerivAt (fun u => ∫ κ : K, f (Pt.mk u κ).coord) (∫ κ : K, fderiv ℝ f (Pt.mk u κ).coord (1, 0)) u := by
  have c₀ := hf.continuous
  have c₁ : Continuous fun x : Pt K => fderiv ℝ f x.coord (1, 0) :=
    ((hf.continuous_fderiv (by simp)).comp Pt.continuous_coord).clm_apply continuous_const
  obtain ⟨C, le⟩ := (Pt.isCompact_preimage_u (isCompact_closedBall u 1)).exists_bound_of_continuousOn c₁.continuousOn
  have c₂ (v : ℝ) : Continuous fun κ : K => f (Pt.mk v κ).coord := c₀.comp (Pt.continuous_coord.comp (by fun_prop))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun v (κ : K) => fderiv ℝ f (Pt.mk v κ).coord (1, 0))
    (Metric.closedBall_mem_nhds u one_pos) (.of_forall fun v => (c₂ v).aestronglyMeasurable)
    ((c₂ u).integrable_of_hasCompactSupport (.of_compactSpace _))
    (c₁.comp (by fun_prop : Continuous fun κ : K => Pt.mk u κ)).aestronglyMeasurable
    (.of_forall fun κ v hv => le ⟨v, κ⟩ hv) (integrable_const C) (.of_forall fun κ v _ => ?_)).2
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v 
    ((hasDerivAt_id v).prodMk (hasDerivAt_const v (Pt.mk 0 κ).coord.2))

theorem Smooth.contDiff_integral_sheets (h : Smooth D) : ContDiff ℝ ∞ fun u => ∫ κ, D ⟨u, κ⟩ := by
  obtain ⟨f, hf, e⟩ := h
  simp only [e]
  clear e
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u => (hasDerivAt_integral_sheets hf u).continuousAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun u => (hasDerivAt_integral_sheets hf u).differentiableAt, by simp, ?_⟩
    rw [funext fun u => (hasDerivAt_integral_sheets hf u).deriv]
    exact ih (fun a => fderiv ℝ f a (1, 0)) ((contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const)

theorem IsTest.integral_sheets (h : IsTest D) : Weil.IsTest fun u => ∫ κ, D ⟨u, κ⟩ := by
  obtain ⟨R, -, near⟩ := h.exists_livesNear
  refine ⟨h.isSmooth.contDiff_integral_sheets, .intro (isCompact_closedBall 0 R) fun u hu => ?_⟩
  have (κ : K) : D ⟨u, κ⟩ = 0 := by_contra fun ne => hu (near _ ne)
  simp [this]

theorem exists_plateau {C U : Set (Pt K)} (hC : IsCompact C) (hU : IsOpen U) (le : C ⊆ U) :
    ∃ χ, IsTestDivisor χ ∧ χ ≤ 1 ∧ (∀ x ∈ C, χ x = 1) ∧ tsupport χ ⊆ U := by
  obtain ⟨f, one, zero, cpt, -⟩ := exists_continuous_one_zero_of_isCompact hC hU.isClosed_compl (disjoint_compl_right_iff_subset.2 le)
  obtain ⟨χ, hχ, h0, h1, on, off⟩ := exists_smooth_switch f.continuous
  have sub : tsupport χ ⊆ {x | 1 / 4 ≤ f x} :=
    closure_minimal (fun x hx => not_lt.1 (mt (off x) hx)) (isClosed_le continuous_const f.continuous)
  refine ⟨χ, ⟨⟨hχ, cpt.mono fun x hx e => hx (off x (by rw [e]; norm_num))⟩, h0⟩, h1, fun x hx => on x (one hx),
    fun x hx => by_contra fun out => ?_⟩
  have : 1 / 4 ≤ f x := sub hx
  linarith [show f x = 0 from zero out]

theorem exists_plateau_ball (x : Pt K) {r' : ℝ} (lt : r < r') :
    ∃ χ, IsTestDivisor χ ∧ χ ≤ 1 ∧ (∀ y, dist y x ≤ r → χ y = 1) ∧ ∀ y, χ y ≠ 0 → dist y x < r' :=
  let ⟨χ, h, le, one, sub⟩ := exists_plateau (isCompact_closedBall x r) Metric.isOpen_ball (Metric.closedBall_subset_ball lt)
  ⟨χ, h, le, one, fun _ hy => sub (subset_tsupport _ hy)⟩

theorem IsBump.exists_test_below (h : IsBump D) (pos : 0 < ε) : ∃ D', IsTestDivisor D' ∧ D' ≤ D ∧
    (∀ x, D x ≤ D' x + ε) ∧ deg D ≤ deg D' + ε ∧ ∃ θ > 0, ∀ x y, D' x ≠ 0 → dist y x ≤ θ → D' x + θ ≤ D y := by
  obtain ⟨R, hR, lives⟩ := h.exists_livesNear
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (4 + 8 * R)
  have := mul_pos hR hη
  obtain ⟨g, hg, near⟩ := exists_smooth_near (D := fun x => D x - 2 * η) (h.2.sub continuous_const) hη
  obtain ⟨δ, hδ, unif⟩ := Metric.uniformContinuous_iff_le.1 h.uniformContinuous _ (half_pos hη)
  obtain ⟨F, hF, key⟩ : ∃ F : Pt K → ℝ, Smooth F ∧ ∀ x, 0 ≤ F x ∧ D x ≤ F x + 4 * η ∧ (F x ≠ 0 → F x + η ≤ D x) := by
    refine ⟨_, hg.comp (c := fun a => a * smoothTransition (a / η)) (contDiff_id.mul (smoothTransition.contDiff.comp (by fun_prop))),
      fun x => ?_⟩
    obtain ⟨n₁, n₂⟩ := abs_lt.1 (near x)
    rcases le_total (g x) 0 with neg | h0
    · simp [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg neg hη.le)]; linarith
    have l₁ := mul_nonneg h0 (smoothTransition.nonneg (g x / η))
    refine ⟨l₁, ?_, fun _ => by linarith [mul_le_of_le_one_right h0 (smoothTransition.le_one (g x / η))]⟩
    rcases le_total (g x) η with le | ge
    · linarith
    · rw [smoothTransition.one_of_one_le ((one_le_div hη).2 ge)]; linarith
  have h0 : 0 ≤ F := fun x => (key x).1
  have le : F ≤ D := fun x => by
    by_cases e : F x = 0
    · exact e.trans_le (h.1 x)
    · linarith [(key x).2.2 e]
  have test : IsTestDivisor F := ⟨⟨hF, (lives.of_le h0 le).hasCompactSupport⟩, h0⟩
  refine ⟨F, test, le, fun x => by linarith [(key x).2.1], ?_, min δ (η / 2), by positivity, fun x y hx hy => ?_⟩
  · have := (lives.sub (lives.of_le h0 le)).deg_le_mul hR.le (h.integrable.sub test.integrable)
      fun x => sub_le_iff_le_add'.2 (key x).2.1
    linarith [deg_sub h.integrable test.integrable]
  · linarith [(abs_le.1 (unif (hy.trans (min_le_left ..)))).1, (key x).2.2 hx, min_le_right δ (η / 2)]

theorem IsBump.exists_test_above (h : IsBump D) (pos : 0 < ε) : ∃ D', IsTestDivisor D' ∧ D ≤ D' ∧
    (∀ x, D' x ≤ D x + ε) ∧ deg D' ≤ deg D + ε ∧ (∀ x, D' x ≠ 0 → ∃ y, D y ≠ 0 ∧ dist x y < ε) ∧
    ∃ θ > 0, ∀ x y, D x ≠ 0 → dist y x ≤ θ → D x + θ ≤ D' y := by
  obtain ⟨χ, hχ, χ1, one, sub⟩ := exists_plateau (h.3.isCompact.cthickening (r := ε / 2)) Metric.isOpen_thickening
    (Metric.cthickening_subset_thickening' pos (half_lt_self pos) _)
  replace one (x y) (hx : D x ≠ 0) (hy : dist y x ≤ ε / 2) : χ y = 1 :=
    one y (Metric.mem_cthickening_of_dist_le y x _ _ (subset_tsupport _ hx) hy)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (3 + 3 * deg χ)
  have := mul_nonneg (deg_nonneg hχ.2) hη.le
  obtain ⟨g, hg, near⟩ := exists_smooth_near (D := fun x => D x + 2 * η) (h.2.add continuous_const) hη
  simp only [abs_lt] at near
  obtain ⟨δ, hδ, unif⟩ := Metric.uniformContinuous_iff_le.1 h.uniformContinuous _ (half_pos hη)
  have test : IsTestDivisor (g * χ) := hχ.mul_left hg fun x => show 0 ≤ g x by linarith [near x, h.apply_nonneg x]
  have eq (x) : D x * χ x = D x := by
    by_cases e : D x = 0
    · simp [e]
    · rw [one x x e (by simp; positivity), mul_one]
  have up (x) : g x * χ x ≤ D x + 3 * η * χ x := by nlinarith [eq x, near x, hχ.apply_nonneg x]
  refine ⟨g * χ, test, fun x => ?_, fun x => (up x).trans ?_, ?_, fun x hx => ?_, min (min δ (ε / 2)) (η / 2), by positivity,
    fun x y hx hy => ?_⟩
  · exact (eq x).ge.trans (mul_le_mul_of_nonneg_right (by linarith [near x]) (hχ.2 x))
  · nlinarith [show χ x ≤ 1 from χ1 x]
  · have := deg_mono test.integrable (h.integrable.add (hχ.integrable.smul (3 * η))) up
    rw [deg_add h.integrable (hχ.integrable.smul _), deg_smul] at this
    linarith
  · have := sub (subset_tsupport _ (right_ne_zero_of_mul hx))
    rwa [tsupport, Metric.thickening_closure, Metric.mem_thickening_iff] at this
  · simp only [le_min_iff] at hy
    rw [Pi.mul_apply, one x y hx hy.1.2]
    linarith [(abs_le.1 (unif hy.1.1)).1, near y, min_le_right (min δ (ε / 2)) (η / 2)]

theorem IsBump.exists_test_le_near (h : IsBump D') (i : Integrable D) (lt : ∫ x, |D x - D' x| < ε) :
    ∃ F, IsTestDivisor F ∧ F ≤ D' ∧ ∫ x, |D x - F x| ≤ ε := by
  obtain ⟨F, hF, le, -, near, -⟩ := h.exists_test_below (sub_pos.2 lt)
  have := deg_sup_sub_deg_inf h.integrable hF.integrable
  rw [sup_of_le_left le, inf_of_le_right le] at this
  exact ⟨F, hF, le, by linarith [integral_abs_sub_triangle i h.integrable hF.integrable]⟩

theorem IsDivisor.exists_test_near (h : IsDivisor D) (pos : 0 < ε) : ∃ D', IsTestDivisor D' ∧ ∫ x, |D x - D' x| ≤ ε := by
  obtain ⟨g, cpt, near, cont, i⟩ := h.2.exists_hasCompactSupport_integral_sub_le (half_pos pos)
  have b : IsBump |g| := ⟨fun _ => abs_nonneg _, cont.abs, cpt.abs⟩
  refine (b.exists_test_le_near h.2 (lt_of_le_of_lt ?_ (near.trans_lt (half_lt_self pos)))).imp fun _ h => ⟨h.1, h.2.2⟩
  refine integral_mono (h.2.sub b.integrable).abs (h.2.sub i).norm fun x => ?_
  simpa [abs_of_nonneg (h.apply_nonneg x)] using abs_abs_sub_abs_le (D x) (g x)

theorem IsBump.exists_test_base (h : IsBump D) (adm : Admissible d D) :
    ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ D ≤ base c ∧ Weil.deg c < d := by
  obtain ⟨c, i, le, lt⟩ := adm
  obtain ⟨R, -, near⟩ := h.exists_livesNear
  have cont := h.2
  let m (u : ℝ) : ℝ := sSup ((fun κ => D ⟨u, κ⟩) '' univ)
  have hm : Continuous m := isCompact_univ.continuous_sSup (f := fun u κ => D ⟨u, κ⟩)
    (cont.comp (Pt.continuous_mk continuous_fst continuous_snd))
  have ge : D ≤ base m := fun x => le_csSup ⟨c x.u, forall_mem_image.2 fun κ _ => le ⟨x.u, κ⟩⟩ ⟨x.sheet, trivial, rfl⟩
  have mle : m ≤ c := fun u => csSup_le (univ_nonempty.image _) (forall_mem_image.2 fun κ _ => le ⟨u, κ⟩)
  have b : IsBump (base m : Pt K → ℝ) := ⟨h.1.trans ge, continuous_base hm, hasCompactSupport_base <|
    .intro (isCompact_closedBall 0 R) fun u hu => by
      have (κ : K) : D ⟨u, κ⟩ = 0 := by_contra fun ne => hu (near _ ne)
      simp [m, this]⟩
  obtain ⟨F, hF, above, -, small, -⟩ := b.exists_test_above (half_pos (sub_pos.2 lt))
  refine ⟨_, hF.integral_sheets, fun u => integral_nonneg fun _ => hF.apply_nonneg _, ge.trans (base_mono fun u => ?_), ?_⟩
  · simpa using integral_mono (μ := (volume : Measure K)) (integrable_const (m u))
      ((hF.continuous.comp (by fun_prop : Continuous fun κ : K => Pt.mk u κ)).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun κ => above ⟨u, κ⟩
  · rw [Weil.deg, ← Pt.integral_eq hF.integrable, ← deg]
    linarith [deg_mono b.integrable (integrable_base i) (base_mono mle), deg_base (K := K) c]

theorem IsTest.exists_abs_le_base (h : IsTest D) : ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ ∀ x, |D x| ≤ c x.u :=
  let ⟨_, _, adm⟩ := h.isBump_abs.exists_admissible
  (h.isBump_abs.exists_test_base adm).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem IsDivisor.exists_admissible_test_near (h : IsDivisor D) (adm : Admissible d D) (pos : 0 < ε) :
    ∃ D', IsTestDivisor D' ∧ Admissible d D' ∧ ∫ x, |D x - D' x| ≤ ε := by
  obtain ⟨c, hc, le, lt⟩ := adm.exists_divisor h.1
  obtain ⟨η, hη, small⟩ := exists_between (lt_min (half_pos pos) (sub_pos.2 lt))
  rw [lt_min_iff] at small
  obtain ⟨F, hF, near⟩ := h.exists_test_near hη
  obtain ⟨g, cpt, close, cont, i⟩ := hc.2.exists_hasCompactSupport_integral_sub_le hη
  have b : IsBump (F ⊓ base |g|) := hF.isBump.inf (isBump_base (fun _ => abs_nonneg _) cont.abs cpt.abs)
  have ie : Integrable (base fun u => |c u - g u| : Pt K → ℝ) := integrable_base (hc.2.sub i).abs
  have de : deg (base fun u => |c u - g u| : Pt K → ℝ) ≤ η := (deg_base _).trans_le close
  have abs_le (u) : |(c u - |g u|)| ≤ |c u - g u| := by
    simpa [abs_of_nonneg (show 0 ≤ c u from hc.1 u)] using abs_abs_sub_abs_le (c u) (g u)
  obtain ⟨F', hF', le', near'⟩ := b.exists_test_le_near h.2 (ε := ε) <| by
    refine (integral_mono (h.2.sub b.integrable).abs ((h.2.sub hF.integrable).abs.add ie) fun x => ?_).trans_lt
      ((integral_add (h.2.sub hF.integrable).abs ie).trans_lt ((add_le_add near de).trans_lt (by linarith [small.1])))
    have := abs_min_sub_min_le_max (D x) (c x.u) (F x) |g x.u|
    rw [min_eq_left (show D x ≤ c x.u from le x)] at this
    exact this.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (add_le_add le_rfl (abs_le _)))
  refine ⟨F', hF', ⟨c + fun u => |c u - g u|, hc.2.add (hc.2.sub i).abs, le'.trans (inf_le_right.trans (base_mono fun u => ?_)), ?_⟩, near'⟩
  · simp only [Pi.add_apply, Pi.abs_apply]; linarith [neg_le_of_abs_le (abs_le u)]
  · rw [← deg_base (K := K), base_add, deg_add (integrable_base hc.2) ie, deg_base c]; linarith [small.2]

theorem exists_integral_translate_le (h : Integrable D) (pos : 0 < ε) :
    ∃ r > 0, ∀ x k : Pt K, dist x 1 ≤ r → dist k 1 ≤ r → ∫ y, |D (x * y * k) - D y| ≤ ε := by
  obtain ⟨g, cpt, close, cont, i⟩ := h.exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  obtain ⟨R, hR, near⟩ := exists_livesNear cpt
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (2 * (R + 2))
  obtain ⟨δ, hδ, unif⟩ := Metric.uniformContinuous_iff_le.1 (cpt.uniformContinuous_of_continuous cont) _ hη
  refine ⟨min (δ / 2) 1, by positivity, fun x k hx hk => ?_⟩
  rw [le_min_iff] at hx hk
  have move (y : Pt K) : dist (x * y * k) y ≤ dist k 1 + dist x 1 := by
    simpa [show dist (x * y) y = dist x 1 by simpa using dist_mul_right x 1 y] using dist_triangle (x * y * k) (x * y) y
  have iD : Integrable fun y => D (x * y * k) := (h.comp_mul_right k).comp_mul_left x
  have ig : Integrable fun y => g (x * y * k) := (i.comp_mul_right k).comp_mul_left x
  have lives : LivesNear 0 (R + 2) fun y => g (x * y * k) := fun y hy => by
    linarith [near _ hy, abs_sub_le y.u (x * y * k).u 0, y.abs_u_sub_le (x * y * k), dist_comm y (x * y * k), move y]
  have mid : ∫ y, |g (x * y * k) - g y| ≤ 2 * (R + 2) * η :=
    ((lives.sub (near.mono (by linarith))).of_imp (D' := fun y => |g (x * y * k) - g y|) fun _ => abs_eq_zero.2).deg_le_mul
      (by positivity) (ig.sub i).abs fun y => unif (by linarith [move y])
  have e₁ : ∫ y, |D (x * y * k) - g (x * y * k)| = ∫ y, |D y - g y| :=
    (integral_mul_left_eq_self (fun y => |D (y * k) - g (y * k)|) x).trans (integral_mul_right_eq_self (fun y => |D y - g y|) k)
  have e₂ : ∫ y, |g y - D y| = ∫ y, |D y - g y| := by simp only [abs_sub_comm]
  simp only [norm_eq_abs] at close
  linarith [integral_abs_sub_triangle iD ig h, integral_abs_sub_triangle ig i h]

theorem exists_integral_left_le (h : Integrable D) (pos : 0 < ε) :
    ∃ r > 0, ∀ x x' : Pt K, dist x x' ≤ r → ∫ y, |left x D y - left x' D y| ≤ ε := by
  obtain ⟨r, hr, le⟩ := exists_integral_translate_le h pos
  refine ⟨r, hr, fun x x' near => ?_⟩
  rw [← integral_mul_left_eq_self _ x']
  simpa [mul_assoc] using le (x⁻¹ * x') 1 (by rwa [Pt.dist_inv_mul_one, dist_comm]) (by simpa using hr.le)

theorem isTest_of_sheets [Finite K] (h : ∀ κ, Weil.IsTest fun u => D ⟨u, κ⟩) : IsTest D := by
  classical
  have := Fintype.ofFinite K
  have ind (κ : K) : Smooth fun x : Pt K => if x.sheet = κ then 1 else 0 := by
    obtain ⟨χ, hχ, -, -, on, off⟩ := exists_smooth_switch
      ((continuous_of_discreteTopology (f := fun g : K => if g = κ then (1 : ℝ) else 0)).comp Pt.continuous_sheet)
    convert hχ using 2 with x
    split_ifs with e
    exacts [(on x (by simp [e])).symm, (off x (by simp [e])).symm]
  convert IsTest.sum (s := .univ) fun κ _ => (isTest_base (h κ)).mul_left (ind κ)
  ext; simp

end FontaineMazurTheory.Cover
