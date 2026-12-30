import Gln.GaussianModel.QuaternionForms.Position.Variety.Hessian
import Gln.GaussianModel.QuaternionForms.Position.Gradient.AffinePotential
import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.GenericPoints

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B R κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing B] [HasConst B]
  {d : Const F →ᵣ R} {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S} {P : Profile D} {K : Set ℝ}

variable (Δ) in
def greens (X : Set (Pt R)) (u w : Point d) : Set (X → ℝ≥0∞) := (fun P x => Δ.GAt P u w x.1) '' (Profile.exists_countable (D := D)).choose

theorem countable_greens {X : Set (Pt R)} {u w : Point d} : (greens Δ X u w).Countable := (Profile.exists_countable (D := D)).choose_spec.1.image _

theorem affineOn_gr {X : Set (Pt R)} {u w : Point d} {H} (s : greens Δ X u w ⊆ H) {T : Set X} {K : Set (ℝ × ℝ)} (k : IsCompact K) (o : ∀ z ∈ K, Off P (z.1 - z.2))
    (h : ∀ x ∈ T, Good x.1 u ∧ Good x.1 w ∧ (lev x.1 u, lev x.1 w) ∈ K) : AffineOn H (fun x => gr Δ P x.1 u w) T := by
  refine .of_approx fun ε e => ?_
  obtain ⟨Q, m, n, t⟩ := (Profile.exists_countable (D := D)).choose_spec.2.1.inter_nhds_nonempty ((gr_near Δ k o e).and
    (Profile.eventually_subset ((k.image continuous_sub).isClosed.preimage continuous_pos).isOpen_compl fun σ m ⟨z, n, e⟩ => o z n σ m e.symm))
  have o (z) (m : z ∈ K) : Off Q (z.1 - z.2) := fun σ n e => t n ⟨z, m, e.symm⟩
  exact ⟨_, affineOn_coord (s ⟨Q, m, rfl⟩) (fun x m => ((continuousAt_greenFunctionAt (h x m).1 (h x m).2.1 (o _ (h x m).2.2)).comp continuousAt_subtype_val).continuousWithinAt)
    fun x m => greenFunctionAt_ne_top (h x m).2.1 (o _ (h x m).2.2), fun x m => (abs_sub_comm ..).trans_le (n (h x m).1 (h x m).2.1 (h x m).2.2)⟩

variable (Γ : Ground Δ) (m : Γ.ι → Point c) (V : Vars c d Unit) (y : Pt B) [y.IsAnchored]

variable (Δ) in
def punctured : Set ((Δ.variety V).space y) := {x | V.t x.1 ≠ ⊤}

def chosen : Set ((Δ.variety V).space y → ℝ≥0∞) := insert (fun x => V.t x.1) (⋃ i, greens Δ _ (V.var ()) (V.old (m i)))

def position (x : (Δ.variety V).space y) : Γ.Cone := Γ.spot (fun i => V.old (m i)) (V.var ()) x.1

instance : Boxed (chosen Γ m V y) := Variety.boxed fun _ => .inl (by simp)

theorem countable_chosen : (chosen Γ m V y).Countable := .insert _ (countable_iUnion fun _ => countable_greens)

theorem chosen_subset : chosen Γ m V y ⊆ (Δ.variety V).coords y :=
  insert_subset (by simpa using (Δ.variety V).depth_mem_coords (y := y) ()) (iUnion_subset fun _ => image_subset_iff.2 fun P _ => (Δ.coord_GAt_var_extendedPoint V P _ _).mem)

variable {Γ m V y} {x : (Δ.variety V).space y}

theorem mem_space {V : Vars c d κ} [Fintype κ] (x : (Δ.variety V).space y) : x.1.comap V.alg = y ∧ ∀ i, 0 < (V.var i).depthAt x.1 :=
  (Δ.variety_space V).le x.2

theorem good_of_mem (h : x ∈ punctured Δ V y) : Good x.1 (V.var ()) := ⟨((mem_space x).2 ()).ne', h⟩

theorem tendsto_depth : Tendsto (fun x => V.t x.1) (boxes (chosen Γ m V y) x) (𝓝 (V.t x.1)) :=
  tendsto_coord (H := chosen Γ m V y) (h := fun x => V.t x.1) (.inl rfl) (by fun_prop)

theorem isRegion_punctured : IsRegion (chosen Γ m V y) (punctured Δ V y) := fun _ h => tendsto_depth.eventually_ne h

section
variable (e : conf y m = Γ.pt)
include e

theorem lands_position (h : x ∈ punctured Δ V y) : Γ.Lands x.1 (fun i => V.old (m i)) (V.var ()) (position Γ m V y x) :=
  Ground.lands_new V e (mem_space x).1 (good_of_mem h)

theorem exp_level (h : x ∈ punctured Δ V y) : Real.exp (level (position Γ m V y x)) = (V.t x.1).toReal := by
  rw [← (lands_position e h).level, Vars.t, (good_of_mem h).depth, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem affineAt_level (h : x ∈ punctured Δ V y) : AffineAt (chosen Γ m V y) (fun x => Real.exp (level (position Γ m V y x))) x :=
  (affineAt_coord (H := chosen Γ m V y) (h := fun x => V.t x.1) (.inl rfl) (by fun_prop) h).congr (mem_of_superset (isRegion_punctured x h) fun _ => exp_level e)

theorem continuousOn_position : ContinuousOn (position Γ m V y) (punctured Δ V y) :=
  (Ground.continuousOn_spot _ _).comp continuous_subtype_val.continuousOn fun _ h => ⟨(lands_position e h).1, (lands_position e h).2⟩

theorem isCompact_shell (k : IsCompact K) : IsCompact (shell (punctured Δ V y) (position Γ m V y) K) := by
  rw [Subtype.isCompact_iff]
  convert ((isClosed_eq (Pt.continuous_comap V.alg) (continuous_const (y := y))).inter (isClosed_lev (V.var ()) k)).isCompact
  refine Set.ext fun p => ⟨?_, fun ⟨a, g, l⟩ => ?_⟩
  · rintro ⟨x, ⟨h, l⟩, rfl⟩; exact ⟨(mem_space x).1, good_of_mem h, (lands_position e h).level ▸ l⟩
  have s : p ∈ (Δ.variety V).space y := (Δ.variety_space V).ge ⟨a, fun _ => pos_iff_ne_zero.2 g.1⟩
  exact ⟨⟨p, s⟩, ⟨g.2, (lands_position (x := ⟨p, s⟩) e g.2).level ▸ l⟩, rfl⟩

variable {Y : Cut (chosen Γ m V y) (punctured Δ V y)} (G : Y.Gradient) (ω : Y.Ω = (Δ.variety V).Ω y 0)
include ω

theorem integral_position {φ : Γ.Cone → ℝ} (f : Continuous φ) (s : HasCompactSupport φ) :
    let g (x) := (Real.exp (level (position Γ m V y x)) * ‖eta G (position Γ m V y) x‖ ^ 2) • φ (position Γ m V y x)
    Integrable g G.μ ∧ ∫ x, g x ∂G.μ = ∫ a, φ a ∂vol Γ.Cone := by
  intro g
  let ψ := (punctured Δ V y).indicator fun x => Real.exp (-level (position Γ m V y x)) * φ (position Γ m V y x)
  have k := isCompact_shell (V := V) e (s.isCompact.image continuous_level)
  have t := k.isClosed.closure_subset_iff (s := support ψ) |>.2 fun x n =>
    (indicator_apply_ne_zero.1 n).imp_right fun n => ⟨_, subset_closure (right_ne_zero_of_mul n), rfl⟩
  have o := (isRegion_punctured (Γ := Γ) (m := m) (V := V) (y := y)).isOpen
  have cont : Continuous ψ := continuous_of_tsupport fun x n => (((show Continuous fun a => Real.exp (-level a) * φ a by fun_prop).comp_continuousOn
    (continuousOn_position e)).congr eqOn_indicator).continuousAt (o.mem_nhds (t n).1)
  have comp : HasCompactSupport ψ := k.of_isClosed_subset isClosed_closure t
  let r := (Δ.variety V).realDepth y default
  have near {x} (h : x ∈ punctured Δ V y) : r =ᶠ[boxes (chosen Γ m V y) x] fun x => Real.exp (level (position Γ m V y x)) :=
    mem_of_superset (isRegion_punctured x h) fun x h => by simp [exp_level e h, r, Variety.realDepth]
  have sm : SmoothOn (chosen Γ m V y) r (tsupport ψ) := fun x n => (affineAt_level e (t n).1).smoothAt.congr (near (t n).1)
  have sm' (x n) : SmoothAt ((Δ.variety V).coords y) r x := (Pulls.of_subset (chosen_subset Γ m V y)).smoothAt (sm x n)
  have ae : (fun x => ψ x * ‖G.d r x‖ ^ 2) =ᵐ[G.μ] g := by
    filter_upwards [G.ae_mem, G.congr r fun x => Real.exp (level (position Γ m V y x)), d_comp_log G (fun _ => affineAt_level e) Real.contDiff_exp] with x h u v
    simp [ψ, g, h, u (near h), v, norm_smul, eta, Real.exp_neg]; field_simp
  refine ⟨((IntegrableOn.continuousOn_mul cont.continuousOn ((G.memLp_d comp (fun _ n => (t n).1) sm).integrable_norm_pow two_ne_zero)
    comp).integrable_of_forall_notMem_eq_zero fun x n => by simp [image_eq_zero_of_notMem_tsupport n]).congr ae, ?_⟩
  have := congr($(G.Ω_eq ⟨.of_continuous cont comp, fun _ n => (t n).1⟩ sm sm).re)
  have one (v) : herm v v = ‖v‖ ^ 2 • 1 := by rw [herm_self, ← Quaternion.coe_mul_eq_smul, mul_one]
  simp only [one, smul_smul, integral_smul_const, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one] at this
  rw [← integral_congr_ae ae, ← this, ω, Variety.re_Ω _ (tests_singleton_iff.2 ⟨fun x n => ⟨sm' x n, sm' x n⟩, .of_continuous cont comp⟩)]
  refine (Variety.inter_depth cont comp fun x n => by rw [Δ.variety_depth]; exact (t n).1).trans ?_
  rw [integral_vol f s, ← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul .univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn, setIntegral_univ]
  congr with τ
  have emb := MeasurableEmbedding.subtype_coe (Variety.measurableSet_space (Z := Δ.variety V) (y := y))
  have back : ((Δ.gauss V y (Real.exp τ)).comap Subtype.val).map (Subtype.val : (Δ.variety V).space y → _) = Δ.gauss V y (Real.exp τ) := by
    rw [emb.map_comap, Subtype.range_coe]; exact Measure.restrict_eq_self_of_ae_mem Variety.ae_mem_space
  have ae := Δ.ae_gauss V (y := y) (Real.exp_pos τ)
  rw [← back, emb.ae_map_iff] at ae
  rw [mean, show law τ = _ from (Ground.map_sphere V e τ).symm, integral_map (by fun_prop) f.aestronglyMeasurable, ← back, emb.integral_map, ← integral_smul]
  refine integral_congr_ae (ae.mono fun x n => ?_)
  have h : x ∈ punctured Δ V y := (depth_iff.1 n.2).1.2
  simp [ψ, h, ← (lands_position e h).level, (depth_iff.1 n.2).2, Real.exp_neg]; rfl

theorem linear (curve : Y.IsCurve) : Linear D G (position Γ m V y) where
  curve := curve
  measurable := by unfold position; fun_prop
  continuousOn := continuousOn_position e
  compact := isCompact_shell e
  affine := affineAt_level e
  tendsto {x} h := by
    rw [← (lands_position e h).level]
    exact (((ENNReal.tendsto_toReal h).comp tendsto_depth).log (ENNReal.toReal_pos (good_of_mem h).1 h).ne').congr'
      (mem_of_superset (isRegion_punctured x h) fun _ h => (lands_position e h).level)
  map := by
    have p : Measurable (position Γ m V y) := by unfold position; fun_prop
    have w : Measurable fun x => ENNReal.ofReal (Real.exp (level (position Γ m V y x)) * ‖eta G (position Γ m V y) x‖ ^ 2) := by unfold eta; fun_prop
    have pos (x) := ENNReal.toReal_ofReal (r := Real.exp (level (position Γ m V y x)) * ‖eta G (position Γ m V y) x‖ ^ 2) (by positivity)
    generalize h : Measure.map (position Γ m V y) _ = μ
    have key {φ} (f : Continuous φ) (s : HasCompactSupport φ) : Integrable φ μ ∧ ∫ a, φ a ∂μ = (∫ a, φ a ∂vol Γ.Cone : ℝ) := by
      rw [← h, integrable_map_measure f.aestronglyMeasurable p.aemeasurable, integral_map p.aemeasurable f.aestronglyMeasurable,
        integrable_withDensity_iff_integrable_smul' w (by simp [-ENNReal.ofReal_mul]), integral_withDensity_eq_integral_toReal_smul w (by simp [-ENNReal.ofReal_mul])]
      simp only [pos]; exact integral_position e G ω f s
    have : IsFiniteMeasureOnCompacts μ := ⟨fun K k => by
      obtain ⟨f, one, -, s, -⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (by simp)
      exact (measure_mono fun a m => (one m).ge).trans_lt ((key f.continuous s).1.measure_ge_lt_top one_pos)⟩
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f => (key f.continuous f.hasCompactSupport).2
  affineOn {P a K} k o := by
    suffices h : AffineOn (chosen Γ m V y) (fun x => Γ.green P a (position Γ m V y x)) (shell (punctured Δ V y) (position Γ m V y) K) from
      (h.const_mul (r := Real.exp (-(level a / 2)))).congr fun x _ => by simp only [Ground.green_eq, ← mul_assoc, ← Real.exp_add]; ring_nf
    refine .of_approx fun ε pos => ?_
    obtain ⟨i, off, near⟩ := Γ.dense.mem_nhds <| (k.eventually_forall_of_forall_eventually (x₀ := a) (P := fun a y => Off P (level a - y)) fun y n =>
      ((isOpen_off P).preimage (f := fun z : Γ.Cone × ℝ => level z.1 - z.2) (by fun_prop)).mem_nhds (o y n)).and <|
      (isCompact_level k).eventually_forall_of_forall_eventually (P := fun z b => |Γ.green P a b - Γ.green P z b| < ε) fun b n => by
        have := Ground.continuousAt_green (a := a) (b := b) (o _ n)
        exact ((this.comp (f := fun z : Γ.Cone × Γ.Cone => (a, z.2)) (x := (a, b)) (by fun_prop)).sub this).abs.eventually_lt_const (by simpa)
    refine ⟨_, affineOn_gr (P := P.adj) (H := chosen Γ m V y) (fun _ h => .inr (mem_iUnion.2 ⟨i, h⟩)) (k.prod (isCompact_singleton (x := level (Γ.member i))))
      (fun z n => n.2 ▸ (off _ n.1).adj) fun x n => ?_, fun x n => ?_⟩ <;> have f := lands_position e n.1 <;> have g := Ground.lands_member f.ext i
    · exact ⟨f.good, g.good, f.level ▸ n.2, g.level⟩
    · rw [gr_adj, g.gr f (off _ n.2)]; exact (near _ n.2).le

end
end QuaternionForms.Position
