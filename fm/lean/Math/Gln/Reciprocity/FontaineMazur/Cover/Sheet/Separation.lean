import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.SlopeDefect
import Gln.Reciprocity.FontaineMazur.Cover.Divisor
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.RiemannRoch
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {E W T : Bundle Λ}

variable {d : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub} {D F : Pt OneSheet → ℝ} {U U' : E.Sub}

theorem exists_eq_base (D : Pt OneSheet → ℝ) : ∃ c, D = base c :=
  ⟨fun u => D ⟨u, 1⟩, funext fun _ => congrArg D (Pt.ext rfl (Subsingleton.elim _ _))⟩

theorem exists_eq_base_test (h : IsTestDivisor D) : ∃ c, D = base c ∧ Weil.IsTest c ∧ 0 ≤ c := by
  obtain ⟨c, rfl⟩ := exists_eq_base D
  exact ⟨c, rfl, by simpa using h.toIsTest.integral_sheets, fun u => h.nonneg ⟨u, 1⟩⟩

theorem finDeg_line (hS : IsWeakCurve P.line d S) (h : IsTestDivisor D) : (S D).FinDeg := by
  obtain ⟨c, rfl, test, h0⟩ := exists_eq_base_test h
  exact hS.finDeg_base test.regular h0

theorem eventually_disjoint_left (hD : IsBump D) (hF : IsBump F) :
    ∀ᶠ u in atTop, ∀ x, D x = 0 ∨ left (.central u) F x = 0 := by
  obtain ⟨R, -, h⟩ := hD.exists_livesNear
  obtain ⟨R', -, h'⟩ := hF.exists_livesNear
  filter_upwards [eventually_gt_atTop (R + R')] with u hu x
  by_contra! ne
  have a := abs_le.1 (h x ne.1)
  have b := abs_le.1 (h'.left _ x ne.2)
  rw [Pt.central_u] at b
  linarith [a.2, b.1]

theorem eventually_of_forall_far {p : ℝ → Prop}
    (h : ∀ X : Scales ℕ, X.IsFar → ∀ᶠ n in X.filter, p (log (X.factor n))) : ∀ᶠ u in atTop, p u := by
  by_contra no
  obtain ⟨u, far, bad⟩ := exists_seq_forall_of_frequently (not_eventually.1 no)
  obtain ⟨n, hn⟩ := (h (.ofSeq (fun n => exp (u n)) fun _ => exp_pos _)
    (Scales.isFar_ofSeq _ (tendsto_exp_atTop.comp far))).exists
  exact bad n (by simpa using hn)

theorem eventually_le_mul_exp (C : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ u in atTop, C ≤ ε * exp u :=
  (tendsto_exp_atTop.const_mul_atTop pos).eventually_ge_atTop C

variable (P) in
theorem far_prime_nonneg (p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (u : ℝ) : 0 ≤ (δ * exp u) • P p :=
  smul_nonneg (by positivity) (P.nonneg p)

variable (P S) in
structure IsTight (U : E.Sub) : Prop where
  finDeg : U.FinDeg
  slack_le : ∀ {a}, Weil.IsNullDivisor a → ∀ (p : ℕ) {δ : ℝ}, 0 ≤ δ → ∀ ε > 0, ∀ᶠ u in atTop,
    slack (Weil.wt (translate u a)) ((δ * exp u) • P p) (S (base (translate u a))) U ≤ ε * exp u

theorem slopesLE_far_null (hS : IsWeakCurve P.line d S) {a : ℝ → ℝ} (ha : Weil.IsNullDivisor a) (u : ℝ) :
    SlopesLE Bundle.Sub.deg ⊥ (S (base (translate u a))) (-Weil.wt (translate u a)) :=
  hS.slopesLE_bot_base (ha.translate u).regular (ha.translate u).nonneg

theorem IsTight.inf (hS : IsWeakCurve P.line d S) (h : IsTight P S U) (h' : IsTight P S U') : IsTight P S (U ⊓ U') := by
  refine ⟨h.finDeg.inf h'.finDeg, fun ha p δ hδ ε pos => ?_⟩
  filter_upwards [h.slack_le ha p hδ _ (half_pos pos), h'.slack_le ha p hδ _ (half_pos pos)] with u a b
  linarith [slack_inf_le (slopesLE_far_null hS ha u) (far_prime_nonneg P p hδ u) h.finDeg h'.finDeg]

theorem IsTight.condition [IsSpace W] (hS : IsWeakCurve P.line d S) (t : Tensor E W T) (h : IsTight P S U) {Z : W.Sub}
    (hZ : Z.FinDeg) : IsTight P (fun D => t.left (S D)) (t.left U ⊔ t.right Z) := by
  have := hS.isSpace
  refine ⟨(t.finDeg_left h.finDeg).sup (t.finDeg_right hZ), fun ha p δ hδ ε pos => ?_⟩
  filter_upwards [h.slack_le ha p hδ _ (half_pos pos), eventually_le_mul_exp (-Z.deg) (half_pos pos)] with u a b
  linarith [slack_condition_le t (slopesLE_far_null (hS.tensorLeft t) ha u) (slopesLE_far_null hS ha u).finDeg_right
    (hS.deg_null (ha.translate u)) (far_prime_nonneg P p hδ u) h.finDeg hZ]

theorem exists_test_below_wt {a : ℝ → ℝ} (ha : Weil.IsNullDivisor a) {w : ℝ} (lt : w < Weil.wt a) :
    ∃ c, Weil.IsTest c ∧ 0 ≤ c ∧ c ≤ a ∧ w < Weil.wt c := by
  obtain ⟨n, hn⟩ := (ha.regular.converges_cutoff.tendsto_wt.eventually_const_lt lt).exists
  exact ⟨_, ha.smooth.isTest_cutoff n, Weil.cutoff_nonneg ha.nonneg n, Weil.cutoff_le ha.nonneg n, hn⟩

theorem isTight_sections (hS : IsWeakCurve P.line d S) (hD : IsTestDivisor D) : IsTight P S (S D) := by
  have := hS.isNeutral
  have hd := hS.pos
  refine ⟨finDeg_line hS hD, fun {a} ha p δ hδ ε pos => ?_⟩
  obtain ⟨Q, rfl, test, h0⟩ := exists_eq_base_test hD
  rcases le_or_gt d (Weil.deg Q) with ge | lt
  · filter_upwards [eventually_le_mul_exp 0 pos] with u hu
    simpa [slack, hS.base_eq_bot test.integrable h0 ge, contact_of_le] using hu
  obtain ⟨c, hc, c0, ca, wt⟩ := exists_test_below_wt ha (sub_lt_self _ (half_pos pos))
  have bump := (isTestDivisor_base (K := OneSheet) hc c0).isBump
  obtain ⟨θ, hθ, touch⟩ := exists_touches_atBot P.line hc.continuous hc.integrable c0 wt
  suffices key : ∃ C, ∀ᶠ u in atTop, slack (Weil.wt (translate u a)) ((δ * exp u) • P p) (S (base (translate u a)))
      (S (base Q)) ≤ ε / 2 * exp u * (1 - val (S (base Q))) + C by
    obtain ⟨C, key⟩ := key
    filter_upwards [key, eventually_le_mul_exp C (half_pos pos)] with u h h'
    linarith [mul_nonneg (mul_pos pos (exp_pos u)).le (CompleteMetricLattice.val_nonneg (S (base Q)))]
  refine hD.thin_induction (p := fun L => ∃ C, ∀ᶠ u in atTop, slack (Weil.wt (translate u a)) ((δ * exp u) • P p)
    (S (base (translate u a))) (S L) ≤ ε / 2 * exp u * (1 - val (S L)) + C) one_pos ⟨0, .of_forall fun u => ?_⟩ ?_
  · rw [slack, hS.map_zero, contact_comm (far_prime_nonneg P p hδ u), contact_of_le le_top, top_inf_eq,
      hS.deg_null (ha.translate u)]
    simp [hS.dim_eq]
  filter_upwards [thin_le hθ, thin_livesNear hθ] with ψ low near hψ L x hL le _ _ ⟨C, ih⟩
  have hx := hψ.left x
  have down : Tendsto (fun u => x.u + -u) atTop atBot := tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  refine ⟨C - (S (L + left x ψ)).deg, ?_⟩
  filter_upwards [ih, down.eventually (touch (p + 1)), eventually_disjoint_left hL.isBump bump] with u ih ⟨δ', big, tch⟩ disj
  have red := tch.red_le_translate hS.toIsPrecurve u hL.isDivisor hx.isDivisor (fun _ => low _)
    (by simpa using near.left x) ((admissible_base test.integrable lt).mono le)
  have div := (bump.left (.central u)).isDivisor
  rw [left_base, Pt.central_u] at disj div
  rw [hS.map_add hL.isDivisor div disj] at red
  have sub : S (base (translate u a)) ≤ S (base (translate u c)) :=
    hS.anti div (isDivisor_base (ha.translate u).nonneg (ha.translate u).integrable) fun _ => ca _
  have step := slack_le_of_red_le (w := Weil.wt (translate u a)) (ε := ε / 2 * exp u)
    (slopesLE_far_null hS ha u).finDeg_right (finDeg_line hS hL) (finDeg_line hS (hL.add hx))
    (hS.add_le_left hL.isDivisor hx.isDivisor)
    (Depth.smul_inf_smul_eq_zero (b := δ * exp u) (tch.apart p p.lt_succ_self) (exp_pos u).le (by positivity))
    ((Bundle.Sub.red_mono (inf_le_inf_left _ sub) _).trans red) (by positivity)
    (by rw [size_smul, Weil.wt_translate]; nlinarith [exp_pos u])
  rw [relVal_of_ge (hS.add_le_left hL.isDivisor hx.isDivisor)] at step
  linarith

theorem exists_test_sections_near (hS : IsWeakCurve P.line d S) (hF : IsDivisor F) {η : ℝ} (pos : 0 < η) :
    ∃ D, IsTestDivisor D ∧ |deg F - deg D| ≤ d * η ∧ ∀ x, dist (S (left x F)) (S (left x D)) ≤ η := by
  obtain ⟨D, hD, near⟩ := hF.exists_test_near (mul_pos hS.pos pos)
  refine ⟨D, hD, (abs_deg_sub_le hF.integrable hD.isDivisor.integrable).trans near, fun x =>
    le_of_mul_le_mul_left ((hS.dist_le (hF.left x) (hD.left x).isDivisor).trans ?_) hS.pos⟩
  exact (deg_left x fun y => |F y - D y|).trans_le near

theorem eventually_contact_le_of_near {A : ℝ → E.Sub} {p : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ) (pos : 0 < ε)
    (h : ∀ η > 0, ∃ U', dist U U' ≤ η ∧ ∀ᶠ u in atTop, ∃ A', dist (A u) A' ≤ η ∧
      contact ((δ * exp u) • P p) U' A' ≤ η * exp u) :
    ∀ᶠ u in atTop, contact ((δ * exp u) • P p) U (A u) ≤ ε * exp u := by
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (2 * δ * size (P p) + 1)
  obtain ⟨U', near, h⟩ := h η hη
  filter_upwards [h] with u ⟨A', near', le⟩
  have nonneg := far_prime_nonneg P p hδ u
  have := (abs_le.1 (abs_contact_sub_le nonneg U (A u) U' A')).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add near near') (size_nonneg nonneg))
  rw [size_smul] at this
  linarith [mul_le_mul_of_nonneg_right small.le (exp_pos u).le]

theorem IsTight.eventually_contact_le (hS : IsWeakCurve P.line d S) (h : IsTight P S U) (hF : IsDivisor F) (p : ℕ)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (pos : 0 < ε) :
    ∀ᶠ u in atTop, contact ((δ * exp u) • P p) U (S (left (.central u) F)) ≤ ε * exp u := by
  refine eventually_contact_le_of_near hδ pos fun η hη => ⟨U, by simpa using hη.le, ?_⟩
  obtain ⟨D, hD, -, near⟩ := exists_test_sections_near hS hF (half_pos hη)
  obtain ⟨c, rfl, hc, c0⟩ := exists_eq_base_test hD
  obtain ⟨a, ha, le, small⟩ := Weil.exists_nullDivisor_ge hc.continuous hc.hasCompactSupport c0 (mul_pos hS.pos (half_pos hη))
  filter_upwards [h.slack_le ha p hδ η hη] with u hu
  refine ⟨_, ?_, (contact_le_slack (slopesLE_far_null hS ha u) h.finDeg).trans hu⟩
  have := hS.dist_le_of_le (hD.left (.central u)).isDivisor ((isDivisor_base ha.nonneg ha.integrable).left _)
    (left_mono _ (base_mono le))
  rw [deg_left, deg_left, deg_base, deg_base, left_base _ a, Pt.central_u] at this
  exact (dist_triangle _ _ _).trans ((add_le_add (near _)
    (le_of_mul_le_mul_left (by linarith) hS.pos)).trans (add_halves η).le)

theorem eventually_contact_le {d δ ε : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub} {Q c : ℝ → ℝ}
    (hS : IsWeakCurve P.line d S) (hQ : BaseCurve.IsDivisor Q) (hc : BaseCurve.IsDivisor c)
    (_le : Weil.deg Q + Weil.deg c ≤ d) (p : ℕ) (hδ : 0 ≤ δ) (pos : 0 < ε) : ∀ᶠ u in atTop,
    contact ((δ * exp u) • P p) (S (base Q)) (S (base (translate u c))) ≤ ε * exp u := by
  refine eventually_contact_le_of_near hδ pos fun η hη => ?_
  obtain ⟨D, hD, -, near⟩ := exists_test_sections_near hS hQ.base hη
  refine ⟨S D, by simpa using near 1, ?_⟩
  filter_upwards [(isTight_sections hS hD).eventually_contact_le hS hc.base p hδ hη] with u hu
  exact ⟨_, by simpa [left_base] using hη.le, hu⟩

theorem eventually_relVal_red_sup_le {d δ ε : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub} {Q c : ℝ → ℝ}
    (hS : IsWeakCurve P.line d S) (hQ : BaseCurve.IsDivisor Q) (hc : BaseCurve.IsDivisor c)
    (le : Weil.deg Q + Weil.deg c ≤ d) (p : ℕ) (hδ : 0 ≤ δ) (pos : 0 < ε) : ∀ᶠ u in atTop,
    relVal E.o ((S (base Q)).red ((δ * exp u) • P p) ⊔ (S (base (translate u c))).red ((δ * exp u) • P p)) ≤
      ε * exp u := by
  have span : ∀ᶠ u in atTop, δ * size (P p) * (E.dim - val (S (base Q) ⊔ S (base (translate u c)))) ≤ ε / 2 := by
    refine eventually_of_forall_far fun X _ => ?_
    have lim := (X.farLimit E).tendsto_val ((X.farLimit E).sup ((X.farLimit E).subLim_constLimit (S (base Q)))
      (hS.subLim_farSections X hc.base))
    rw [hS.sup_farSections_eq_top X hQ.base hc.base (by simpa using le)] at lim
    simpa [left_base] using ((lim.const_sub E.dim).const_mul (δ * size (P p))).eventually_le_const (u := ε / 2) (by simpa)
  filter_upwards [span, eventually_contact_le hS hQ hc le p hδ (half_pos pos)] with u span small
  have nonneg := far_prime_nonneg P p hδ u
  rw [contact_eq_sup nonneg, Bundle.Sub.val_red nonneg, size_smul] at small
  rw [relVal_of_ge (sup_le (Bundle.Sub.red_le_o nonneg _) (Bundle.Sub.red_le_o nonneg _)), E.val_o]
  linarith [mul_le_mul_of_nonneg_right span (exp_pos u).le]

end FontaineMazurTheory.Cover.Sheet
