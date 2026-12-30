import Gln.GaussianModel.QuaternionForms.Position.Variety.TwoVariables
import Gln.GaussianModel.QuaternionForms.Position.Gradient.VectorFields
import Gln.GaussianModel.QuaternionForms.Disc.Potential.ZerosConvergenceTheorems

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false

variable {F D B R : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing B]
  [HasConst B] {d : Const F →ᵣ R} {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S} {P : Profile D} {Γ : Ground Δ}
  {m : Γ.ι → Point c} {V : Vars c d Unit} {y : Pt B} [y.IsAnchored] {Y : Cut (chosen Γ m V y) (punctured Δ V y)} {G : Y.Gradient}

theorem integral_laplacian (e : conf y m = Γ.pt) (c : Covers G (position Γ m V y)) (δ : ∀ φ f, Y.Δ φ f = (Δ.variety V).inter y φ (.hess f ::ₘ 0))
    {f : Γ.Cone → ℝ} (a : Sm (chosen Γ m V y) (punctured Δ V y) (position Γ m V y) f) (s : HasCompactSupport f) {u} (i : Δ.Integrable V y u) (mu : Measurable u)
    {M : ℝ≥0} (b : ∀ᵐ x ∂G.μ, G.Δ (fun x => f (position Γ m V y x)) x ≠ 0 → u x ≤ M) :
    ∫ x, (1 + (u x.1).toReal) * G.Δ (fun x => f (position Γ m V y x)) x ∂G.μ =
      -∫ p, {p | V.t p ≠ ⊤}.indicator (fun p => f (Γ.spot (fun i => V.old (m i)) (V.var ()) p)) p ∂Δ.zeros V y u := by
  set g := {p | V.t p ≠ ⊤}.indicator fun p => f (Γ.spot (fun i => V.old (m i)) (V.var ()) p)
  let h (x : (Δ.variety V).space y) := g x
  obtain ⟨K, k, s⟩ := exists_supp s
  have near {x} (n : x ∈ punctured Δ V y) : h =ᶠ[boxes (chosen Γ m V y) x] fun x => f (position Γ m V y x) :=
    mem_of_superset (Y.isRegion x n) fun x n => indicator_of_mem (s := {p | V.t p ≠ ⊤}) n _
  have t : tsupport h ⊆ shell (punctured Δ V y) (position Γ m V y) K := closure_minimal (fun x n =>
    (indicator_apply_ne_zero.1 n).imp_right fun n => by_contra fun z => n (s _ z)) (c.isCompact k).isClosed
  have comp : HasCompactSupport h := (c.isCompact k).of_isClosed_subset isClosed_closure t
  have sm : SmoothOn (chosen Γ m V y) h (tsupport h) := fun x n => (a.2 x (t n).1).congr (near (t n).1)
  obtain ⟨φ, bump, car⟩ := exists_carries comp sm fun x n => Y.isRegion x (t n).1
  obtain ⟨r, pos, low⟩ := Variety.exists_deep comp ()
  simp only [Δ.variety_depth] at low
  obtain ⟨r, pos, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 pos
  let w (n : ℕ) (p) := min ((n + 1) * V.t p) (1 + min (u p) n)
  have proper (n : ℕ) : IsProper (V.space y) V.t (n + 1) (w n) := ⟨by simp, 1, one_pos, _, i.isPot.min (.const n), by simp [w]⟩
  have := Δ.isProbabilityMeasure_gauss V (y := y) one_pos
  have one : Δ.Integrable V y fun _ => (1 : ℝ≥0) := ⟨.const _, by simp⟩
  have big {a b : ℝ≥0∞} (p : a ≠ 0) (q : b ≠ ⊤) : ∀ᶠ n : ℕ in atTop, b ≤ (n + 1) * a :=
    let ⟨k, l⟩ := ENNReal.exists_nat_mul_gt p q; (eventually_ge_atTop k).mono fun n g => l.le.trans (by gcongr; exact le_add_right (by simpa))
  have lim := Δ.tendsto_zeros (V := V) (y := y) (u := fun p => (1 : ℝ≥0) + u p) (w := w) (f := g) (δ := r)
    ⟨one.isPot.add i.isPot, by simpa [lintegral_add_left] using i.lt_top⟩ (fun n => (Vars.hasMass_of_proper (proper n)).isPot)
    (fun _ _ a b l => by simp only [w]; gcongr) (fun p n => le_antisymm (iSup_le fun _ => (min_le_right ..).trans (by simp)) (le_of_forall_lt_imp_le_of_dense fun z l => by
      obtain ⟨k, a, b⟩ := ((big (n.2 ()).ne' l.ne_top).and (big one_ne_zero l.ne_top)).exists
      exact le_iSup_of_le k (le_min a (by rw [add_min]; exact le_min l.le (by simpa [add_comm] using b)))))
    (Δ.variety_space V ▸ continuousOn_iff_continuous_domRestrict.2 (continuous_of_tsupport fun x n => (sm x n).continuousAt)) (by simpa using pos)
    fun p n l => by_contra fun z => (lt.trans_le (low ⟨p, (Δ.variety_space V).ge n⟩ (subset_closure z))).not_ge (by simpa using l)
  rw [(Δ.riesz_add one i).2, (Δ.riesz_const 1).2, zero_add] at lim
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds lim.neg ?_
  obtain ⟨r, pos, low⟩ := Variety.exists_deep car.compact ()
  filter_upwards [big pos.ne' (b := 1 + M) (by simp), tendsto_natCast_atTop_atTop.eventually_ge_atTop M] with n l l'
  have sub := Pulls.of_subset (chosen_subset Γ m V y)
  have bd (p) : w n p ≤ (1 + n : ℝ≥0) := (min_le_right ..).trans (by simp)
  have pr : (Δ.variety V).Proper y default (n + 1) (w n) := by simpa [Variety.Proper] using proper n
  have := Variety.inter_proper (f := h) ⟨car.toIsTest, fun x n => sub.smoothAt (car.smooth x n), fun n => sub.tendsto _ (car.zero n)⟩ pr fun x _ => bd x
  rw [← Multiset.cons_zero, ← δ, G.Δ_eq (φ := fun x => φ x * (w n x).toReal) ⟨car.toIsTest.mul_bounded (f := fun x : (Δ.variety V).space y => (w n x.1).toReal) (r := (1 + n : ℝ≥0)) (by fun_prop)
    fun x _ => ENNReal.abs_toReal.trans_le (ENNReal.toReal_le_coe_of_le_coe (bd x)), tsupport_mul_subset_left.trans bump.tsupport_subset⟩
    fun x _ => sm.smoothAt comp x] at this
  refine .trans (integral_congr_ae ?_) (this.trans (congrArg _ ?_))
  · filter_upwards [G.ae_mem, b, G.congr h fun x => f (position Γ m V y x), G.congr h fun _ => 0, G.const 0] with x v b p q z
    change _ = _ * G.Δ h x
    rw [← (p (near v)).2] at b ⊢
    by_cases o : G.Δ h x = 0; · simp [o]
    have e : φ x = 1 := by_contra fun k => o ((q (car.zero k)).2.trans z.2)
    have : w n x = 1 + u x := by
      simp only [w, min_eq_left ((b o).trans (show (M : ℝ≥0∞) ≤ n from mod_cast l'))]
      exact min_eq_right (le_trans (by gcongr; exact b o) (l.trans (by gcongr; simpa using low x (subset_closure (by simp [e])))))
    simp [this, e, ENNReal.toReal_add ENNReal.one_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (b o))]
  rw [Δ.zeros_of_proper (proper n)]
  refine (integral_subtype_comap (Variety.measurableSet_space y (Δ.variety V)) g).trans ?_
  rw [Measure.restrict_eq_self_of_ae_mem (by simpa [← Δ.zeros_of_proper (proper n)] using Δ.ae_zeros)]

theorem inverts (e : conf y m = Γ.pt) (c : Covers G (position Γ m V y)) (δ : ∀ φ f, Y.Δ φ f = (Δ.variety V).inter y φ (.hess f ::ₘ 0)) :
    Inverts D G (position Γ m V y) := by
  intro P f ρ K b a s cr k t lap o
  have cf := a.1
  suffices h : ∀ i, level (Γ.member i) ∈ clear P K → Real.exp (level (Γ.member i) / 2) * U P ρ (Γ.member i) = -∫ σ, P σ * f (σ • Γ.member i) ∂haar D by
    have n := continuous_level.continuousAt.eventually ((isOpen_clear k).mem_nhds o)
    obtain ⟨A, i, q⟩ := c.U_eq (P := P) k cr t
    have l : ContinuousAt (fun b => Real.exp (level b / 2) * U P ρ b) b := .mul (by fun_prop) ((c.continuousAt_potential_of_integrableOn k i o).congr (n.mono fun b n => (q b n).symm))
    have r := continuous_parametric_integral_of_continuous (μ := haar D) (f := fun b σ => P σ * f (σ • b)) (by fun_prop) P.compact
    simp only [fun b => setIntegral_eq_integral_of_forall_compl_eq_zero (μ := haar D) (s := tsupport P) (f := fun σ => P σ * f (σ • b))
      fun σ n => by simp [image_eq_zero_of_notMem_tsupport n]] at r
    exact tendsto_nhds_unique_of_frequently_eq l (r.neg.tendsto b) (((mem_closure_iff_frequently.1 (Γ.dense b)).and_eventually n).mono fun _ ⟨⟨i, e⟩, o⟩ => by subst e; exact h i o)
  intro i o
  have z := Ground.lands_member e i
  have ck := continuousOn_ker o
  have int {g} (u : ContinuousOn g (level ⁻¹' K)) : Integrable (fun a => g a * ρ a) (vol Γ.Cone) :=
    ((u.mul cr.continuousOn).integrableOn_compact (isCompact_level k)).integrable_of_forall_notMem_eq_zero fun a n => by simp [t a n]
  have val {x} (v : x ∈ punctured Δ V y) (n : level (position Γ m V y x) ∈ K) := (lands_position e v).gr (z.old V (mem_space x).1) (o _ n)
  obtain ⟨M, -, bd⟩ := gr_bound Δ (P := P) (k.prod (isCompact_singleton (x := level (Γ.member i)))) fun z n => n.2 ▸ o _ n.1
  have := Δ.isProbabilityMeasure_gauss V (y := y) one_pos
  have zero := integral_laplacian e c δ a s (u := fun _ => (0 : ℝ≥0)) (M := 0) ⟨.const _, by simp⟩ measurable_const (by simp)
  have main := integral_laplacian e c δ a s (u := Δ.GAt P (V.var ()) (V.old (m i))) (M := M.toNNReal)
    (Δ.integrable_of_hasMass (Δ.hasMass_greenFunctionAt V (Real.exp_pos (lev y (m i))) fun _ n => n ▸ z.good.depth.ge)) (Δ.lowerSemicontinuous_greenAt _ _).measurable (by
      filter_upwards [lap, G.ae_mem] with x l v n
      have n : level (position Γ m V y x) ∈ K := by_contra fun k => n (by simp [l, t _ k])
      have f := lands_position e v
      have g := z.old V (mem_space x).1
      rw [← ofReal_gr g.good (f.level ▸ g.level ▸ o _ n)]
      exact ENNReal.ofReal_le_ofReal (bd f.good g.good ⟨f.level ▸ n, g.level⟩))
  have i₁ := int (g := fun a => Real.exp (-(level a / 2))) (by fun_prop)
  have i₂ := (int ck).const_mul (Real.exp (level (Γ.member i) / 2))
  have half (τ : ℝ) : Real.exp τ = Real.exp (τ / 2) ^ 2 := by simp [sq, ← Real.exp_add]
  have zero : ∫ a, Real.exp (-(level a / 2)) * ρ a ∂vol Γ.Cone = 0 := by
    rw [(Δ.riesz_const 0).2, integral_zero_measure, neg_zero] at zero
    refine ((c.integral i₁.1).symm.trans (integral_congr_ae (lap.mono fun x l => ?_))).trans zero
    simp [l, half (level _), Real.exp_neg]; field_simp
  have sum := c.integral (i₁.fun_add i₂).1
  rw [integral_add i₁ i₂, zero, zero_add, integral_const_mul] at sum
  refine (sum.symm.trans (integral_congr_ae ?_)).trans (main.trans (congrArg _ ?_))
  · filter_upwards [lap, G.ae_mem] with x l v
    by_cases n : level (position Γ m V y x) ∈ K; swap; · simp [l, t _ n]
    rw [← gr, val v n, Ground.green_eq, l]
    simp only [half (level _), Real.exp_neg, add_div, Real.exp_add, smul_eq_mul]; field_simp
  have mv (σ : D) : Γ.Lands (V.point y (S.move σ (m i))) (fun i => V.old (m i)) (V.var ()) (σ • Γ.member i) := by
    refine (Ground.lands_configuration_var_iff (fun o : Option Γ.ι => o.elim (V.var ()) fun i => V.old (m i)) some none).1 ?_
    rw [Vars.point, configuration_comap (fun o : Option Γ.ι => o.elim (S.move σ (m i)) m) (fun a => V.alg_const a ▸ V.lift_alg ..)
      (by rintro (_ | _) a; exacts [V.lift_var .., V.lift_alg ..]), Ground.lands_configuration_var_iff]
    exact z.move σ
  rw [Δ.zeros_greenFunctionAt V z.good.1, integral_map (DiscPotential.continuous_point S V z.good.1).aemeasurable
    (Measurable.indicator (by fun_prop) (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet).aestronglyMeasurable, P.integral_measure]
  congr with σ
  rw [indicator_of_mem (s := {p | V.t p ≠ ⊤}) (mv σ).good.2, (mv σ).spot]; rfl

variable (V) in
theorem exists_calculus (e : conf y m = Γ.pt) : ∃ (Y : Cut (chosen Γ m V y) (punctured Δ V y)) (G : Y.Gradient) (_ : Calculus Γ.Cone),
    Solves D Γ.Cone ∧ Y.Ω = (Δ.variety V).Ω y 0 ∧ Linear D G (position Γ m V y) ∧
      ∀ f : El Γ.Cone, Has G (position Γ m V y) f fun a => ⟨Position.R f a, J 0 f a, J 1 f a, J 2 f a⟩ := by
  obtain ⟨Y, ω, δ, curve⟩ := exists_cut (c := 0) (chosen_subset Γ m V y) isRegion_punctured (by simp [IsCut])
  obtain ⟨G⟩ := Y.nonempty_gradient (countable_chosen ..)
  obtain ⟨H, _, p, q, W, G', c⟩ := exists_couples e G ω δ (curve (by simp [AreHessians])) (V.trans (Vars.tensor d))
  exact ⟨Y, G, c.calculus, c.solves (inverts e c.toCovers δ), ω, c.toLinear, c.has_grad⟩

end QuaternionForms.Position
