import Gln.ZilberPink.SiegelEffective.PointCount.NewtonPuiseux

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelEffective.C
open Filter Topology Polynomial

section
variable {R K : Type} [CommRing R] [Field K] (φ : R →+* K) {η : K}

theorem exists_min (h : φ.IsIntegralElem η) : ∃ Q : R[X], Q.map φ ≠ 0 ∧ Q.eval₂ φ η = 0 ∧ 0 < Q.natDegree ∧
    ∀ G : R[X], G.natDegree < Q.natDegree → G.eval₂ φ η = 0 → G.map φ = 0 := by
  obtain ⟨P, h1, h2⟩ := h
  obtain ⟨Q, ⟨q1, q2⟩, q3⟩ := (measure natDegree).wf.has_min {G : R[X] | G.map φ ≠ 0 ∧ G.eval₂ φ η = 0}
    ⟨P, (h1.map φ).ne_zero, h2⟩
  refine ⟨Q, q1, q2, Nat.pos_of_ne_zero fun e => q1 ?_, fun G a b => by_contra fun c => q3 G ⟨c, b⟩ a⟩
  rw [eq_C_of_natDegree_eq_zero e] at q2 ⊢
  rw [map_C, (eval₂_C _ _).symm.trans q2, C_0]

theorem alg (h : φ.IsIntegralElem η) {H : R[X]} (hH : H.eval₂ φ η ≠ 0) : ∃ (Q : R[X]) (t : R), 0 < Q.natDegree ∧
    φ (Q.leadingCoeff * t) ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : R →+* L), (∀ a, φ a = 0 → ψ a = 0) →
      ψ (Q.leadingCoeff * t) ≠ 0 → ∀ θ, Q.eval₂ ψ θ = 0 →
        (∀ G : R[X], G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0) ∧ H.eval₂ ψ θ ≠ 0 := by
  obtain ⟨Q, q1, q2, q3, q4⟩ := exists_min φ h
  obtain ⟨T, t1, t2, t3, t4⟩ := exists_min φ (η := H.eval₂ φ η) (by
    let _ := φ.toAlgebra
    exact IsIntegral.of_mem_of_fg _ (IsIntegral.fg_adjoin_singleton h) _ (aeval_mem_adjoin_singleton R η))
  refine ⟨Q, T.coeff 0, q3, ?_, fun L _ ψ h1 h2 θ h3 => ?_⟩
  · rw [map_mul]
    refine mul_ne_zero (fun e => q1 ?_) fun e => t1 ?_
    · rw [← Q.eraseLead_add_C_mul_X_pow] at q2 ⊢
      rw [eval₂_add, eval₂_mul, eval₂_C, e, zero_mul, add_zero] at q2
      rw [Polynomial.map_add, Polynomial.map_mul, map_C, e, C_0, zero_mul, add_zero]
      exact q4 _ ((eraseLead_natDegree_le Q).trans_lt (by omega)) q2
    · rw [← divX_mul_X_add T] at t2 ⊢
      simpa [e] using t4 _ (natDegree_divX_eq_natDegree_tsub_one.trans_lt (by omega)) (by simpa [e, hH] using t2)
  rw [map_mul, mul_ne_zero_iff] at h2
  have key : ∀ n, ∀ G : R[X], G.natDegree = n → G.eval₂ φ η = 0 → G.eval₂ ψ θ = 0 := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro G a b
    rcases lt_or_ge G.natDegree Q.natDegree with l | l
    · rw [← eval_map, show G.map ψ = 0 from Polynomial.ext fun i => by
        simpa using h1 _ (by simpa using congrArg (coeff · i) (q4 G l b)), eval_zero]
    simpa [cancelLeads, h3, h2.1, Nat.sub_eq_zero_of_le l] using ih _ ((
      natDegree_cancelLeads_lt_of_natDegree_le_natDegree l (q3.trans_le l)).trans_eq a) _ rfl (by simp [cancelLeads, q2, b])
  refine ⟨fun G => key _ G rfl, fun e => h2.2 ?_⟩
  have := key _ (T.comp H) rfl (by rwa [eval₂_comp])
  rwa [eval₂_comp, e, eval₂_at_zero] at this

end

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U : Ultrafilter α}

variable (U) in
def gm (x : α → E) : AnalyticAtZero E →+* Germ (U : Filter α) ℂ := (Germ.coeRingHom _).comp (Pi.ringHom fun a => analyticEvalHom (x a))

theorem gm_zero {x : α → E} {f : AnalyticAtZero E} : gm U x f = 0 ↔ ∀ᶠ a in U, analyticEvalHom (x a) f = 0 := Germ.coe_eq

theorem gm_ev {x : α → E} {y : α → ℂ} {W : (AnalyticAtZero E)[X]} :
    W.eval₂ (gm U x) (Germ.coeRingHom _ y) = 0 ↔ ∀ᶠ a in U, W.eval₂ (analyticEvalHom (x a)) (y a) = 0 := by
  rw [gm, ← hom_eval₂]
  exact Germ.coe_eq.trans (eventually_congr (.of_forall fun a => Eq.congr_left
    (hom_eval₂ W _ (Pi.evalRingHom (fun _ => ℂ) a) y)))

variable (U) in
def CurveSelectionAt (x : α → E) (h : AnalyticAtZero E) : Prop := ∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
  (∀ f : AnalyticAtZero E, gm U x f = 0 → ∀ᶠ s in 𝓝 0, analyticEvalHom (γ s) f = 0) ∧ ¬ ∀ᶠ s in 𝓝 0, analyticEvalHom (γ s) h = 0

variable (U E) in
def AnalyticCurveSelection : Prop := ∀ (x : α → E) (h : AnalyticAtZero E), Tendsto x U (𝓝 0) → gm U x h ≠ 0 → CurveSelectionAt U x h

theorem CurveSelectionAt.pull {A : E → F} (h1 : AnalyticAt ℂ A 0) (h0 : A 0 = 0) {x : α → E} {h : AnalyticAtZero F}
    (H : CurveSelectionAt U x (pb h1 h0 h)) : CurveSelectionAt U (A ∘ x) h :=
  let ⟨γ, a, b, c, d⟩ := H
  ⟨A ∘ γ, h1.comp_of_eq a b, (congrArg A b).trans h0, fun f hf => c (pb h1 h0 f) hf, d⟩

variable {Y : Type} [Fintype Y]

theorem reg (wd : WeierstrassDivisionConvergent) (ih : AnalyticCurveSelection (Y → ℂ) U) {x : α → Option Y → ℂ} {h P : AnalyticAtZero (Option Y → ℂ)} (hx : Tendsto x U (𝓝 0))
    (hh : gm U x h ≠ 0) (p1 : gm U x P = 0) (p2 : ¬ ∀ᶠ u in 𝓝 0, P.1 (fun o => o.elim u fun _ => 0) = 0) :
    CurveSelectionAt U x h := by
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.1 (analyticOrderAt_eq_top.not.2 p2)
  choose q W q1 _ q2 using fun f : AnalyticAtZero (Option Y → ℂ) => exists_weierstrass_division₂ wd P.2 hμ.symm f.2
  obtain ⟨q0, W0, w1, w2, w3⟩ := exists_weierstrass_preparation wd P.2 hμ.symm
  have a1 : ∀ f, (W f).eval₂ (gm U fun a y => x a (some y)) (Germ.coeRingHom _ fun a => x a none) = 0 ↔ gm U x f = 0 :=
    fun f => gm_ev.trans ((eventually_congr (((hx.eventually (q2 f)).and (gm_zero.1 p1)).mono fun a e =>
      Eq.congr_left ((e.1.trans (by rw [show P.1 (x a) = 0 from e.2, mul_zero, zero_add])).symm))).trans gm_zero.symm)
  have a2 := gm_ev.2 (((hx.eventually w3).and (gm_zero.1 p1)).mono fun a e => e.1.2.trans (mul_eq_zero_of_right _ e.2))
  obtain ⟨Q, t, a3, a4, a5⟩ := alg _ ⟨W0, w1, a2⟩ ((a1 h).not.2 hh)
  obtain ⟨γ, g1, g2, g3, g4⟩ := ih _ _ (tendsto_pi_nhds.2 fun y => tendsto_pi_nhds.1 hx (some y)) a4
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le (𝓝[≠] (0 : ℂ))
  have hV' := hV.trans nhdsWithin_le_nhds
  have g5 : ∀ e ≠ 0, AnalyticAt ℂ (fun s => γ (s ^ e)) 0 ∧ γ (0 ^ e) = 0 ∧
      ∀ᶠ s in V, analyticEvalHom (γ (s ^ e)) (Q.leadingCoeff * t) ≠ 0 := fun e he =>
    ⟨g1.comp_of_eq (analyticAt_pow_at_zero e) (zero_pow he), by rwa [zero_pow he], (((tendsto_nhdsWithin_iff (s := {0}ᶜ)).2 ⟨(tend (analyticAt_pow_at_zero e)
      (zero_pow he)).mono_left hV', (eventually_mem_nhdsWithin.filter_mono hV).mono fun s => pow_ne_zero e⟩).eventually
        ((analyticAt_evx _ g1 g2).eventually_eq_zero_or_eventually_ne_zero.resolve_left g4))⟩
  have key := fun e he (θ : ℂ → ℂ) hθ => a5 _ (gm V fun s => γ (s ^ e)) (fun f hf => gm_zero.2 (((tend (analyticAt_pow_at_zero e)
    (zero_pow he)).mono_left hV').eventually (g3 f hf))) (gm_zero.not.2 (Ultrafilter.eventually_not.1 (g5 e he).2.2))
      (Germ.coeRingHom _ θ) (gm_ev.2 hθ)
  obtain ⟨e, r, b, e0, b1, ⟨k, k1, k2⟩, -⟩ := scale (fun j => pb g1 g2 (Q.coeff j)) 1 (Finset.range (Q.natDegree + 1))
    (fun _ _ => one_pos) ⟨_, Finset.self_mem_range_succ _, fun c => g4 (c.mono fun s e => mul_eq_zero_of_left e _)⟩
  obtain ⟨Q2, w4⟩ : ∃ G : (AnalyticAtZero ℂ)[X], G = ∑ j ∈ Finset.range (Q.natDegree + 1), C (b j) * X ^ j := ⟨_, rfl⟩
  have b2 : ∀ᶠ s in 𝓝 0, ∀ z, Q.eval₂ (analyticEvalHom (γ (s ^ e))) z = s ^ r * Q2.eval₂ (analyticEvalHom s) z := b1.mono fun s c z => by
    rw [w4, eval₂_finsetSum, eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, ← mul_assoc, ← mul_one r]
    exact congrArg (· * _) (c j hj)
  obtain ⟨θ, hθ⟩ := ((g5 e e0).2.2.mono fun s c => IsAlgClosed.exists_root (Q.map (analyticEvalHom (γ (s ^ e)))) (by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (left_ne_zero_of_mul c)]
    exact (natDegree_pos_iff_degree_pos.1 a3).ne')).choice
  simp only [IsRoot, eval_map] at hθ
  have b3 : ∀ᶠ s in 𝓝 0, ∀ j ∈ Finset.range μ, ‖analyticEvalHom (γ (s ^ e)) (W0.coeff j)‖ ≤ 1 :=
    (eventually_all_finset _).2 fun j hj => (analyticAt_evx _ (g5 e e0).1 (g5 e e0).2.1).continuousAt.norm.eventually_le_const (by
      beta_reduce
      rw [(g5 e e0).2.1, ← coeff_map, w2]; simp [coeff_X_pow, (Finset.mem_range.1 hj).ne])
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 2).ultrafilter_le_nhds (V.map θ) (le_principal_iff.2
    (((gm_ev.1 ((key e e0 θ hθ).1 W0 a2)).and (b3.filter_mono hV')).mono fun s c => by
      have m := w1.map (analyticEvalHom (γ (s ^ e)))
      have := IsRoot.norm_lt_cauchyBound m.ne_zero ((eval_map _ _).trans c.1)
      rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one, w1.natDegree_map, ← w1.natDegree_map (analyticEvalHom 0), w2,
        natDegree_X_pow] at this
      exact mem_closedBall_zero_iff.2 (NNReal.coe_le_coe.2 (this.le.trans ((add_le_add (Finset.sup_le fun j hj =>
        by rw [coeff_map]; exact c.2 j hj) le_rfl).trans_eq one_add_one_eq_two)))))
  have b4 : Q2.eval₂ (analyticEvalHom 0) c = 0 := tendsto_nhds_unique_of_eventuallyEq ((analyticAt_eval_evx Q2 (a := ((0 : ℂ), c)) analyticAt_fst rfl
    analyticAt_snd).continuousAt.tendsto.comp (Tendsto.prodMk_nhds hV' hc)) tendsto_const_nhds (by
      filter_upwards [hθ, b2.filter_mono hV', eventually_mem_nhdsWithin.filter_mono hV] with s c1 c2 c3
      exact (mul_eq_zero.1 ((c2 _).symm.trans c1)).resolve_left (pow_ne_zero _ c3))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos (p := Q2.map (analyticEvalHom 0)) fun c => k2 (by
    simpa [w4, coeff_X_pow, Nat.lt_succ_iff.1 (Finset.mem_range.1 k1)] using congrArg (coeff · k) c)).2
      ((eval_map _ _).trans b4)).ne'
  obtain ⟨e', y, e1, y1, y2⟩ := newton wd n Q2 c hn
  obtain ⟨c1, c2⟩ := key (e' * e) (mul_ne_zero e1 e0) y (((((tend (analyticAt_pow_at_zero _) (zero_pow e1)).eventually b2).and
    y2).filter_mono hV').mono fun s c => by rw [pow_mul, c.1, c.2, mul_zero])
  obtain ⟨c3, c4, -⟩ := g5 _ (mul_ne_zero e1 e0)
  replace c1 := fun G hG => (analyticAt_eval_evx G c3 c4 y1).frequently_zero_iff_eventually_zero.1
    ((gm_ev.1 (c1 G hG)).frequently.filter_mono hV)
  have y5 := (c1 W0 a2).self_of_nhds
  rw [c4, ← eval_map, w2, eval_pow, eval_X] at y5
  have c5 : (fun o : Option Y => o.elim (y 0) (γ (0 ^ (e' * e)))) = 0 := funext fun o => by
    cases o; exacts [eq_zero_of_pow_eq_zero y5, congrFun c4 _]
  have c6 : ∀ f, ∀ᶠ s in 𝓝 0, analyticEvalHom (fun o : Option Y => o.elim (y s) (γ (s ^ (e' * e)))) f =
      (W f).eval₂ (analyticEvalHom (γ (s ^ (e' * e)))) (y s) := fun f => by
    filter_upwards [(tend (analyticAt_option_elim y1 c3) c5).eventually (w3.and (q2 f)), c1 W0 a2] with s d1 d2
    refine d1.2.trans ?_
    rw [(mul_eq_zero.1 (d1.1.2.symm.trans d2)).resolve_left d1.1.1, mul_zero, zero_add]; rfl
  exact ⟨_, analyticAt_option_elim y1 c3, c5, fun f hf => ((c6 f).and (c1 _ ((a1 f).2 hf))).mono fun s d => d.1.trans d.2,
    fun d => c2 (gm_ev.2 ((((c6 h).and d).mono fun s d => d.1.symm.trans d.2).filter_mono hV'))⟩

theorem line {f : (Option Y → ℂ) → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f (u • v) = 0) : ∀ᶠ w in 𝓝 0, f w = 0 := by
  obtain ⟨r, r0, hr⟩ := hf.exists_ball_analyticOnNhd
  have z : (fun _ : Option Y => ((r / 2 : ℝ) : ℂ)) ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  refine mem_of_superset (Metric.ball_mem_nhds _ r0) (hr.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected z ?_)
  filter_upwards [Metric.isOpen_ball.mem_nhds z, (continuous_apply none).continuousAt.eventually_ne
    (show _ ≠ (0 : ℂ) by simpa using r0.ne')] with v v1 v2
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ) (f := fun u : ℂ => f (u • v))
    (fun u hu => (hr _ (mem_ball_zero_iff.2 (((norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (mem_closedBall_zero_iff.1 hu))).trans_lt (mem_ball_zero_iff.1 v1)))).comp_of_eq
        (analyticAt_id.smul analyticAt_const) rfl) (convex_closedBall (0 : ℂ) 1).isPreconnected (by simp) (h v v2)
    (show (1 : ℂ) ∈ _ by simp)
  simpa using this

theorem cs (wd : WeierstrassDivisionConvergent) (κ : Type) [Fintype κ] : AnalyticCurveSelection (κ → ℂ) U := by
  refine Fintype.induction_empty_option (P := fun κ _ => AnalyticCurveSelection (κ → ℂ) U) (fun A B _ e ih x h hx hh => ?_)
    (fun x h hx hh => ?_) (fun Y _ ih x h hx hh => ?_) κ
  · let _ := Fintype.ofEquiv B e.symm
    obtain ⟨x, rfl⟩ : ∃ x' : α → A → ℂ, (fun w b => w (e.symm b)) ∘ x' = x := ⟨fun a i => x a (e i), by ext; simp⟩
    exact CurveSelectionAt.pull (A := fun (w : A → ℂ) b => w (e.symm b))
      (analyticAt_pi_iff.2 fun b => analyticAt_pi_iff.1 analyticAt_id (e.symm b)) rfl (ih _ _
      (tendsto_pi_nhds.2 fun i => by simpa using tendsto_pi_nhds.1 hx (e i)) hh)
  · obtain rfl : x = fun _ => 0 := Subsingleton.elim _ _
    exact ⟨fun _ => 0, analyticAt_const, rfl, fun f hf => by simpa using gm_zero.1 hf, by simpa using gm_zero.not.1 hh⟩
  by_cases H : ∀ f, gm U x f = 0 → ∀ v : Option Y → ℂ, v none ≠ 0 → ∀ᶠ u in 𝓝 (0 : ℂ), f.1 (u • v) = 0
  · obtain ⟨v, hv⟩ := not_forall.1 fun c => hh (gm_zero.2 (hx.eventually (line h.2 c)))
    exact ⟨(· • v), analyticAt_id.smul analyticAt_const, zero_smul _ _, fun f hf => H f hf v (of_not_imp hv),
      not_of_not_imp hv⟩
  simp only [not_forall] at H
  obtain ⟨P, p1, v, v0, p2⟩ := H
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : Option Y → ℂ))) o
  have t := tendsto_pi_nhds.1 hx
  obtain ⟨x, rfl, hx'⟩ : ∃ x' : α → Option Y → ℂ, (fun w (o : Option Y) => o.elim (w none * v none) fun y =>
      w (some y) + w none * v (some y)) ∘ x' = x ∧ Tendsto x' U (𝓝 0) :=
    ⟨fun a o => o.elim (x a none / v none) fun y => x a (some y) - x a none / v none * v (some y), by
      ext a o; cases o <;> simp [v0], tendsto_pi_nhds.2 fun o => by
        cases o
        exacts [by simpa using (t none).div_const _, by simpa using (t _).sub (((t none).div_const _).mul_const _)]⟩
  have a1 := analyticAt_option_elim ((c none).mul (analyticAt_const (v := v none))) (analyticAt_pi_iff.2 fun y =>
    (c (some y)).add ((c none).mul (analyticAt_const (v := v (some y)))))
  refine .pull a1 ?a (reg wd ih (P := pb a1 ?a P) hx' hh p1 fun d => p2 (d.mono fun u e => Eq.trans
    (congrArg P.1 (funext fun o => ?_)) e))
  · ext o; cases o <;> simp
  · cases o <;> simp

theorem curve_selection_of (wd : WeierstrassDivisionConvergent) (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ)
    (h1 : ∀ i, AnalyticAt ℂ (f i) 0) (h2 : AnalyticAt ℂ h 0) (h3 : ∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) :
    ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
      (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0 := by
  have := frequently_iff_neBot.1 h3
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝 0 ⊓ 𝓟 {x | h x ≠ 0 ∧ ∀ i, f i x = 0})
  have h4 : ∀ᶠ x in U, h x ≠ 0 ∧ ∀ i, f i x = 0 := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨γ, a, b, c, d⟩ := cs (U := U) wd κ id ⟨h, h2⟩ (hU.trans inf_le_left)
    (gm_zero.not.2 (Ultrafilter.eventually_not.1 (h4.mono fun _ => And.left)))
  exact ⟨γ, a, b, fun i => c ⟨f i, h1 i⟩ (gm_zero.2 (h4.mono fun _ e => e.2 i)), d⟩

end SiegelEffective.C
