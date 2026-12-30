import Gln.Reciprocity.FontaineMazur.Local.Kernel.Square
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Quotient
import Gln.Reciprocity.FontaineMazur.Local.Towers.Quotient
import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.JetSlopes

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Cover.Places P law} {Q Q' : Form K} {D F : Pt K → ℝ}

theorem eventually_val_square (h' : G.HasCurve V Q') (hF : IsTestDivisor F) (Q : Form K) (t : Tensor G.toBundle G.toBundle G.toBundle) :
    ∀ᶠ d in atTop, ∀ {S S' : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S → IsCurve V Q' d S' →
      d * d * val (t.square S S' F) = d * (d - deg F - wt F) + Q'.prod F F / 2 := by
  obtain ⟨C, tF⟩ := (eventually_tame h' hF).exists
  obtain ⟨b, -, fibres⟩ := exists_isHomogeneous G V Q' C
  obtain ⟨X, _, _⟩ := law.exists_along
  filter_upwards [fibres, eventually_ge_atTop b, eventually_gt_atTop (2 * C * C)] with d fibres large room S S' h h'
  obtain ⟨m, y⟩ := fibres h' tF
  have lim := h'.isWeakCurve.subLim_farSections X hF.isDivisor
  have freq n : (X.point n : Pt K).freq = X.factor n := exp_log (X.factor_pos n)
  have ge := (lim.slopesGE_bot (a := -b) (.of_forall fun n => freq n ▸ y.slopesGE _)).mono (neg_le_neg large)
  have best := lim.best_of_slopes (a := -b) (b := m) (.of_forall fun n => freq n ▸ y.slopesGE _) (.of_forall fun n => freq n ▸ y.slopesLE _)
  have far : (X.farSections S' F).deg = (S' F).deg := tendsto_nhds_unique best.tendsto_deg (tendsto_const_nhds.congr fun n => by
    rw [y.deg_eq, freq, neg_neg, mul_div_cancel_right₀ _ (X.factor_pos n).ne'])
  linear_combination d * h.isWeakCurve.val_square_of_slopesGE h'.isWeakCurve t X hF.isBump ge + d * far +
    d * h'.val_of_admissible hF.isDivisor (tF.admissible room) + h'.deg_eq hF (tF.admissible room)

theorem prod_reflect (h : G.HasCurve V Q) (h' : G.HasCurve V Q') (hF : IsTestDivisor F) :
    Q.prod (reflect F) (reflect F) = Q'.prod F F := by
  obtain ⟨d, pos, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_val_square h' hF Q G.tensor).and
    (eventually_val_square h hF.reflect Q' G.tensor.swap))).exists
  obtain ⟨S, c⟩ := h.exists_curve pos
  obtain ⟨S', c'⟩ := h'.exists_curve pos
  have := b c' c
  rw [Tensor.square_swap, deg_reflect, wt_reflect] at this
  linarith [a c c']

theorem exists_eq_sub (hD : IsTest D) : ∃ A B, IsTestDivisor A ∧ IsTestDivisor B ∧ D = A - B := by
  obtain ⟨c, hc, c0, le⟩ := hD.exists_abs_le_base
  exact ⟨base c, base c - D, isTestDivisor_base hc c0, ⟨(isTest_base hc).sub hD, fun x => sub_nonneg.2 (abs_le.1 (le x)).2⟩, by abel⟩

theorem form_unique (h : G.HasCurve V Q) (h' : G.HasCurve V Q') (hD : IsTest D) (x : Pt K) : Q D x = Q' D x := by
  have self {F} (hF : IsTestDivisor F) := (prod_reflect h h hF).symm.trans (prod_reflect h h' hF)
  have pair {A B : Pt K → ℝ} (hA : IsTestDivisor A) (hB : IsTestDivisor B) : ∫ x, Q A x * B x = ∫ x, Q' A x * B x := by
    linarith [Q.half_prod_add_self hA.1 hB.1, Q'.half_prod_add_self hA.1 hB.1, self hA, self hB, self (hA.add hB)]
  have each {F} (hF : IsTestDivisor F) : Q F x = Q' F x := Zeros.eq_of_integral_test (Q.continuous hF.1) (Q'.continuous hF.1) (fun E hE => by
    obtain ⟨A, B, hA, hB, rfl⟩ := exists_eq_sub hE
    have e (R : Form K) := integral_sub (hA.integrable_mul (R.continuous hF.1)) (hB.integrable_mul (R.continuous hF.1))
    simp only [Pi.sub_apply, mul_sub, e, pair hF hA, pair hF hB]) x
  obtain ⟨A, B, hA, hB, rfl⟩ := exists_eq_sub hD
  rw [form_sub Q hA.1 hB.1, form_sub Q' hA.1 hB.1, each hA, each hB]

theorem Onto.form_up {K' : Type} [Group K'] [SheetGroup K'] {law' : FrobeniusLaw K'} {V' : Cover.Places P law'} {Q' : Form K'}
    (o : Onto K K') (h : G.HasCurve V Q) (h' : G.HasCurve V' Q')
    (agree : ∀ {p}, law.Good p → law'.Good p → ∀ A, MeasurableSet A → V'.above p A = V.above p (o.hom ⁻¹' A))
    {D : Pt K' → ℝ} (hD : IsTest D) (x : Pt K) : Q (o.up D) x = Q' D (o.lower x) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ law.bad.eventually_cofinite_notMem)
  obtain ⟨W, eW⟩ := exists_placesFrom V' n
  obtain ⟨R, eR⟩ := o.exists_form Q
  refine (eR hD x).symm.trans (form_unique (G := G) ⟨_, o.isCurve eR (fun good => ?_) h.choose_spec⟩ (h'.imp fun _ => isCurve_from eW) hD _)
  obtain ⟨good, le⟩ := good_lawFrom.1 good
  exact ⟨⟨good.1, hn _ le⟩, eW _ le ▸ agree ⟨good.1, hn _ le⟩ good⟩

end FontaineMazurTheory.Local.Kernel

namespace FontaineMazurTheory.Local.Sites.IsCover

open Cover

variable {K K₁ K₂ : Type} [Group K] [TowerGroup K] [Group K₁] [SheetGroup K₁] [Group K₂] [SheetGroup K₂] {Λ : DepthSpace}
  {G : Ground Λ} {T : Sites K Λ} {law₁ : FrobeniusLaw K₁} {law₂ : FrobeniusLaw K₂} {π₁ : K →* K₁} {π₂ : K →* K₂}
  {V₁ : Cover.Places T.primes law₁} {V₂ : Cover.Places T.primes law₂} {Q₁ : Form K₁} {Q₂ : Form K₂}
  (c₁ : T.IsCover G π₁ V₁ Q₁) (c₂ : T.IsCover G π₂ V₂ Q₂) (le : ∀ k, π₁ k = 1 → π₂ k = 1) {D : Pt K₂ → ℝ} (hD : IsTest D)

include c₁ in
theorem surjective_project : Function.Surjective (project π₁) := fun x =>
  have ⟨k, h⟩ := c₁.surjective x.sheet
  ⟨⟨x.u, k⟩, Pt.ext rfl h⟩

include c₁ c₂ le hD

theorem exists_pullback : ∃ E, IsTest E ∧ (∀ x, E (project π₁ x) = D (project π₂ x)) ∧
    ∀ x, Q₁ E (project π₁ x) = Q₂ D (project π₂ x) := by
  obtain ⟨q, cont, onto, e⟩ : ∃ q : K₁ →* K₂, Continuous q ∧ Function.Surjective q ∧ ∀ k, q (π₁ k) = π₂ k :=
    LieCover.exists_hom ⟨K₁, law₁, π₁, c₁.continuous, c₁.surjective, V₁, Q₁, c₁.hasCurve⟩
      ⟨K₂, law₂, π₂, c₂.continuous, c₂.surjective, V₂, Q₂, c₂.hasCurve⟩ le
  let o : Kernel.Onto K₁ K₂ := ⟨q, cont, onto⟩
  have low x : o.lower (project π₁ x) = project π₂ x := Pt.ext rfl (e _)
  refine ⟨o.up D, o.isTest hD, fun x => congrArg D (low x), fun x => low x ▸ o.form_up c₁.hasCurve c₂.hasCurve (fun g₁ g₂ A hA => ?_) hD _⟩
  refine (c₂.chart_eq g₂ ((integrable_const 1).indicator hA)).trans
    (Eq.trans ?_ (c₁.chart_eq g₁ ((integrable_const 1).indicator (cont.measurable hA))).symm)
  simp only [← e]; rfl

theorem form_eq {E : Pt K₁ → ℝ} (e : ∀ x, E (project π₁ x) = D (project π₂ x)) (x : Pt K) :
    Q₁ E (project π₁ x) = Q₂ D (project π₂ x) := by
  obtain ⟨E', -, e', form⟩ := c₁.exists_pullback c₂ le hD
  rw [← form, show E = E' from funext (c₁.surjective_project.forall.2 fun x => (e x).trans (e' x).symm)]

end FontaineMazurTheory.Local.Sites.IsCover
