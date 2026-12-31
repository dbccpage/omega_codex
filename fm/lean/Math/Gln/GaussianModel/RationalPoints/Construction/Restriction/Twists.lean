import Gln.GaussianModel.RationalPoints.Construction.Restriction.MovingSubsheafSections
import Gln.GaussianModel.RationalPoints.Construction.Peeling.RiemannRoch
import Gln.GaussianModel.RationalPoints.Construction.Restriction.DivisorIntegrals

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Rules Lin.Sub Function
open scoped RealInnerProductSpace
variable {L : Lin} [World L] {ι : Type} [Finite ι]

theorem Cut.upperSemicontinuous_h0 : UpperSemicontinuous fun p : L.Sub ι × ℝ => h0 ⊥ p.1 p.2 := fun ⟨A, w⟩ y l => by
  obtain ⟨u, l, (k : w < u)⟩ := ((((continuous_h0' A).tendsto w).mono_left (nhdsWithin_le_nhds (s := .Ioi w))).eventually_lt_const l |>.and self_mem_nhdsWithin).exists
  obtain ⟨b, e⟩ := exists_hp_le A u (half_pos (sub_pos.2 l))
  have : Continuous fun p : L.Sub ι × ℝ => hp b A u + |b| * exc p.1 A := by fun_prop
  filter_upwards [(this.tendsto (A, w)).eventually_lt_const (u := y) (by simp; linarith), (continuous_snd.tendsto (A, w)).eventually_le_const k] with p h k
  exact (((h0_bot_mono le_rfl k).trans (h0_le_hp b ..)).trans (hp_le_hp_add_mul_exc ..)).trans_lt h

theorem Cut.eventually_frequently {α β : Type*} {f : Filter α} [f.IsCountablyGenerated] {l : Filter β} [l.NeBot] [CountableInterFilter l] {R : β → α → Prop}
    (h : ∀ᶠ q in l, ∀ᶠ a in f, R q a) : ∀ᶠ a in f, ∃ᶠ q in l, R q a := by
  by_contra! k
  obtain ⟨a, t, k⟩ := exists_seq_forall_of_frequently k
  obtain ⟨q, h, k⟩ := (h.and (eventually_countable_forall.2 k)).exists
  exact (t.eventually h).exists.elim k

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {V : Vars c} {ψ b g g₀ g₁ : Z → ℝ} {w : ℝ} {A Y : L.Sub ι}
  {D D' : Axis c → Z → ℝ} {x v : Axis c → c.spectrum.N} {σ : Type*} [Fintype σ] {P : Peel.Mixture c σ}

namespace Vars
open Cut

variable (V) in
def HasFiniteSectionDegree (A : L.Sub ι) (w : ℝ) (v : Axis c → c.spectrum.N) (t : c.spectrum.N) : Prop :=
  ∃ (F : Axis c) (n : V.New F w), On F.sitesᶜ A ∧ n.vars.Fin (update v F t) (F.Γ A ⊓ (F.T w).pow ι)

omit [c.spectrum.Growth] in
theorem hasFiniteSectionDegree_of_countable {t} {S : Set Site} (n : S.Countable) (p : 0 < w)
    (fin : ∀ {F} (n : V.New F w), Disjoint S F.sites → n.vars.Fin (update v F t) (F.Γ A ⊓ (F.T w).pow ι)) : V.HasFiniteSectionDegree A w v t := by
  obtain ⟨T, m, o⟩ := Site.exists_large (eventually_on A)
  obtain ⟨F, off, wide, new⟩ := V.exists_new (n.union m) w
  rw [Set.disjoint_union_left] at off
  exact ⟨F, new w p wide, On.mono o off.2.subset_compl_right, fin _ off.1⟩

theorem q_cut {t : c.spectrum.N} {b₀ : ℝ} (h : V.Mov A) (bdl : Bdl A) (le : A ≤ V.amb.pow ι) (fin : V.HasFiniteSectionDegree A w v t) (d : V.Lifts v D)
    (s : c.spectrum.Divisor ψ) (room : mass ψ < w) (ib : Integrable fun z => ψ z * b z) (mean : ∫ z, ψ z * b z = mass ψ * b₀)
    (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z, GaussianFoundations.h0 ⊥ (V.ev D (c.tr z A)) (w * Z.exp z + 2 * t.eval z + b z + V.ν D) ≤ g₀ z)
    (l₁ : ∀ z, GaussianFoundations.h0 ⊥ (V.ev D (c.tr z A)) ((w - mass ψ) * Z.exp z + 2 * (t + c.spectrum.classOf ψ).eval z - comass ψ + b z + V.ν D) ≤ g₁ z) :
    V.q A w v t - V.q A (w - mass ψ) v (t + c.spectrum.classOf ψ) + comass ψ * GaussianFoundations.h0 ⊥ A (w - mass ψ) +
      b₀ * (GaussianFoundations.h0 ⊥ A w - GaussianFoundations.h0 ⊥ A (w - mass ψ)) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 := by
  obtain ⟨F, n, o, fin⟩ := fin
  have n' : V.New F (w - mass ψ) := ⟨n.1, n.2, by linarith, by linarith [n.lt, s.profile.mass_nonneg]⟩
  obtain ⟨f, k⟩ := Moving.cut ⟨h, o, bdl, le⟩ n n' d s (by ring) fin ib mean i₀ i₁ l₀ l₁
  rwa [← n.q_eq h o bdl le fin, ← n'.q_eq h o bdl le f, New.q, New.q, ← mul_sub]

namespace Lifts
variable (d : V.Lifts x D)

theorem graph (k : d.fits.wide.Lifts v D') (z : Z) : V.Lifts (Probe.shift z x + v) ((fun F => Z.shift z (D F)) + D') where
  divisor m := ((d.divisor m).shift z).add (k.divisor m)
  classOf m := by simp [c.spectrum.classOf_add ((d.divisor m).shift z).fin (k.divisor m).fin, c.spectrum.classOf_shift (d.divisor m).fin, d.classOf m, k.classOf m]
  lt := ((d.fits.shift z).add ((d.fits.wide_shift z).symm ▸ k.fits)).lt

theorem ν_graph (k : d.fits.wide.Lifts v D') (z : Z) : V.ν ((fun F => Z.shift z (D F)) + D') = Z.exp z * V.ν D + d.fits.wide.ν D' := by
  rw [ν, ν, ν, Finset.mul_sum, Fits.wide_axes, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun F m => (((d.divisor m).shift z).test.comass_add (k.divisor m).test).trans (by rw [comass_shift])

theorem ev_graph (k : d.fits.wide.Lifts v D') (h : V.SubsheafClass Y) (z : Z) : d.fits.wide.ev D' (c.tr z (V.ev D Y)) = V.ev ((fun F => Z.shift z (D F)) + D') Y := by
  rw [d.fits.shift_ev (moving_of_subsheaf h), c.tr_const (const_of_sh h), ← (d.fits.shift z).ev_ev ((d.fits.wide_shift z).symm ▸ k.fits) (moving_of_subsheaf h), d.fits.wide_shift]

theorem h0_graph (k : d.fits.wide.Lifts v D') (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (z : Z) (a : ℝ) :
    V.h0 (Probe.shift z x + v) ⊥ Y a = GaussianFoundations.h0 ⊥ (d.fits.wide.ev D' (c.tr z (V.ev D Y))) (a + (Z.exp z * V.ν D + d.fits.wide.ν D')) := by
  rw [(d.graph k z).h0_bot_eq h l, d.ev_graph k h, d.ν_graph k]

theorem ev_le_wide (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) : V.ev D Y ≤ d.fits.wide.amb.pow ι := by
  grw [← d.fits.eval_ambient_le_wide, ← (V.ev D).map_pow (moving_of_subsheaf V.subsheaf_ambient)]; exact (V.ev D).mono (moving_of_subsheaf h) (Class.pow _ (moving_of_subsheaf V.subsheaf_ambient)) l

end Lifts

theorem measurable_h0_graph (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (x v) (k : Continuous b) : Measurable fun z : Z => V.h0 (Probe.shift z x + v) ⊥ Y (b z) := by
  have d := V.lifts x
  have m := d.fits.moving_eval (moving_of_subsheaf h)
  simp only [d.h0_graph (lifts _ v) h l]
  exact (upperSemicontinuous_h0.comp (g := fun z => (_, _)) (.prodMk (PartialRankEmbedding.continuous _ (moving_shift m) (c.continuous_tr _)) (by fun_prop))).measurable

theorem h0_graph_le (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (x v) : ∃ A B, ∀ (z : Z) a, V.h0 (Probe.shift z x + v) ⊥ Y a ≤ max (a + (Z.exp z * A + B)) 0 * rk Y := by
  have d := V.lifts x
  refine ⟨V.ν (V.lift x), d.fits.wide.ν (d.fits.wide.lift v), fun z a => ?_⟩
  rw [d.h0_graph (lifts _ v) h l, d.ev_graph (lifts _ v) h]
  exact (h0_bot_mono le_rfl (le_max_left _ 0)).trans ((h0_bot_le' _ (le_max_right ..)).trans_eq (by rw [PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h)]))

omit [c.spectrum.Growth] in
theorem tendsto_h0_sub (h : V.SubsheafClass Y) {g : ℝ} (k : V.Fin x Y → V.deg x Y ≤ g) : Tendsto (fun a => max (V.h0 x ⊥ Y a - rk Y * a - g) 0) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => lt_max_of_lt_right l, fun ε p => ?_⟩
  by_contra! H
  simp only [le_max_iff, p.not_ge, or_false, Vars.h0, PHom.map_bot] at H
  have r := (V.ev (V.lift x)).rk_eq (moving_of_subsheaf h)
  obtain ⟨b, l⟩ := subbundle_of_h0_bound (A := V.ev (V.lift x) Y) (c := V.ν (V.lift x) * rk Y - g - ε) <| .of_forall fun w => by
    obtain ⟨a, k, l⟩ := (H.and_eventually (eventually_ge_atTop (w - V.ν (V.lift x)))).exists
    have := h0_le_add' (V.ev (V.lift x) Y) (sub_le_iff_le_add.1 l)
    rw [r] at this ⊢; linarith
  have := k ⟨h, moving_of_subsheaf h, b⟩
  rw [Vars.deg] at this; linarith

theorem exists_error (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (s : c.spectrum.Divisor ψ) (i : Integrable fun z => ψ z * g z)
    (k : ∀ z : Z, V.Fin (Probe.shift z x + v) Y → V.deg (Probe.shift z x + v) Y ≤ g z) (cb : Continuous b) (ib : Integrable fun z => ψ z * b z) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a in atTop, ∃ G : Z → ℝ, (Integrable fun z => ψ z * G z) ∧ ∫ z, ψ z * G z ≤ (∫ z, ψ z * g z) + rk Y * (a * comass ψ + ∫ z, ψ z * b z) + ε ∧
      ∀ z, V.h0 (Probe.shift z x + v) ⊥ Y (a * Z.exp z + b z) ≤ G z := by
  have nn (z) : 0 ≤ ψ z := s.nonneg z
  let r (a z) := max (V.h0 (Probe.shift z x + v) ⊥ Y (a * Z.exp z + b z) - rk Y * (a * Z.exp z + b z) - g z) 0
  have m (a) : AEStronglyMeasurable (fun z => ψ z * r a z) volume := by
    have := measurable_h0_graph h l x v (b := fun z => a * Z.exp z + b z) (by fun_prop)
    simp only [r, mul_max_of_nonneg _ _ (nn _), mul_zero, mul_sub (ψ _) _ (g _)]
    exact ((s.smooth.continuous.measurable.mul (this.sub (Continuous.measurable (by fun_prop)))).aestronglyMeasurable.sub i.1).sup aestronglyMeasurable_const
  obtain ⟨A, B, top⟩ := h0_graph_le h l x v
  have le (a : ℝ) (p : 0 ≤ a) (z) : ‖ψ z * r a z‖ ≤ rk Y * (|ψ z * b z| + |Z.exp z * ψ z * A + ψ z * B|) + |ψ z * g z| := by
    rw [show Z.exp z * ψ z * A + ψ z * B = ψ z * (Z.exp z * A + B) by ring, Real.norm_of_nonneg (mul_nonneg (nn z) (le_max_right ..)), abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (nn z), ← mul_add, mul_left_comm, ← mul_add]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by have := rk_nonneg Y; positivity)) (nn z)
    have : max (a * Z.exp z + b z + (Z.exp z * A + B)) 0 ≤ a * Z.exp z + b z + |b z| + |Z.exp z * A + B| := by have := mul_nonneg p (Z.exp_pos z).le; grind
    linarith [top z (a * Z.exp z + b z), mul_le_mul_of_nonneg_left this (rk_nonneg Y), neg_le_abs (g z)]
  have dom := ((ib.abs.fun_add ((s.test.integrable_exp.mul_const A).fun_add (s.test.integrable.mul_const B)).abs).const_mul (rk Y)).fun_add i.abs
  have T := tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) _ (.of_forall m) ((eventually_ge_atTop 0).mono fun a p => .of_forall (le a p)) dom
    (.of_forall fun z => mul_zero (ψ z) ▸ ((tendsto_h0_sub h (k z)).comp (tendsto_atTop_add_const_right _ (b z) (tendsto_id.atTop_mul_const (Z.exp_pos z)))).const_mul (ψ z))
  rw [integral_zero] at T
  filter_upwards [T.eventually_le_const p, eventually_ge_atTop 0] with a small q
  have j := dom.mono' (m a) (.of_forall (le a q))
  have e (z) : ψ z * (g z + rk Y * (a * Z.exp z + b z) + r a z) = ψ z * g z + rk Y * (a * (Z.exp z * ψ z) + ψ z * b z) + ψ z * r a z := by ring
  have i₁ := s.test.integrable_exp.const_mul a
  have i₂ := (i₁.fun_add ib).const_mul (rk Y)
  refine ⟨fun z => g z + rk Y * (a * Z.exp z + b z) + r a z, by simpa only [e] using (i.fun_add i₂).fun_add j, ?_, fun z => by linarith [(le_max_left .. : _ ≤ r a z)]⟩
  simp only [e, integral_add (i.fun_add i₂) j, integral_add i i₂, integral_const_mul, integral_add i₁ ib, comass]; linarith

theorem Lifts.eventually_cut (d : V.Lifts x D) (h : V.Fin x Y) (l : Y ≤ V.amb.pow ι) (s : c.spectrum.Divisor ψ) (i : Integrable fun z => ψ z * g z)
    (k : ∀ z : Z, V.Fin (Probe.shift z x + v) Y → V.deg (Probe.shift z x + v) Y ≤ g z) (t : c.spectrum.N) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a in atTop, d.fits.wide.HasFiniteSectionDegree (V.ev D Y) (a + V.ν D) v t → d.fits.q Y a v t - d.fits.q Y (a - mass ψ) v (t + c.spectrum.classOf ψ) ≤
      (∫ z, ψ z * g z) - comass ψ * V.deg x Y + rk Y * (‖t + c.spectrum.classOf ψ‖ ^ 2 - ‖t‖ ^ 2) + ε := by
  obtain ⟨i₀, e₀⟩ := integral_affine s 0 t 0
  obtain ⟨i₁, e₁⟩ := integral_affine s (-mass ψ) (t + c.spectrum.classOf ψ) (-comass ψ)
  have := @Zeros.Spectrum.N.continuous_eval _ c.spectrum
  filter_upwards [exists_error h.1 l s i k (by have := this t; fun_prop) i₀ p, exists_error h.1 l s i k (by have := this (t + c.spectrum.classOf ψ); fun_prop) i₁ p,
    eventually_gt_atTop (mass ψ - V.ν D)] with a ⟨G₀, j₀, m₀, l₀⟩ ⟨G₁, j₁, m₁, l₁⟩ room fin
  simp only [d.h0_graph (lifts _ _) h.1 l] at l₀ l₁
  have bdl := (d.fin_iff h.1 l).1 h
  have := q_cut (b := 0) (b₀ := 0) (w := a + V.ν D) (d.fits.moving_eval (moving_of_subsheaf h.1)) bdl (d.ev_le_wide h.1 l) fin
    (lifts _ _) s (by linarith) (by simp) (by simp) j₀ j₁
    (fun z => (l₀ z).trans_eq' (congrArg _ (by simp; ring))) fun z => (l₁ z).trans_eq' (congrArg _ (by simp; ring))
  have low := mul_le_mul_of_nonneg_left (le_h0_bot bdl le_rfl (a + V.ν D - mass ψ)) s.profile.comass_nonneg
  rw [PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h.1)] at low
  rw [e₀] at m₀; rw [e₁, inner_add_left, real_inner_self_eq_norm_sq] at m₁
  rw [Fits.q, Fits.q, sub_add_eq_add_sub a, d.deg_eq h l, norm_add_sq_real]; linarith

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {p : ShiftEquivariantMap E (Axis c → c.spectrum.N)} {g : Form E} {x' v' : E}

theorem Lifts.tendsto_twist_general {β : Type*} {l : Filter β} [l.NeBot] [CountableInterFilter l] {Y : β → L.Sub ι} {R : ℝ} {Q : ℝ → c.spectrum.N → ℝ}
    (d : V.Lifts (p x') D) (h : ∀ᶠ q in l, rk (Y q) = R ∧ Y q ≤ V.amb.pow ι ∧ ∀ u, V.Fin (p u) (Y q) ∧ V.deg (p u) (Y q) = g u)
    (fibres : ∀ᶠ a in atTop, ∀ t, ∀ᶠ q in l, d.fits.wide.HasFiniteSectionDegree (V.ev D (Y q)) (a + V.ν D) (p v') t ∧ d.fits.q (Y q) a (p v') t = Q a t)
    (inc : ∀ μ, Tendsto (fun a => Q a 0 - Q (a - μ) 0) atTop (𝓝 (μ * g v'))) (t : c.spectrum.N) :
    Tendsto (fun a => Q a t - Q a 0) atTop (𝓝 (-2 * ⟪g.kappa x' v', t⟫ - R * ‖t‖ ^ 2)) := by
  have key (t u : c.spectrum.N) {ε : ℝ} (q : 0 < ε) : ∃ μ, ∀ᶠ a in atTop,
      Q a t - Q (a - μ) (t + u) < Q a 0 - Q (a - μ) 0 + 2 * ⟪g.kappa x' v', u⟫ + R * (‖t + u‖ ^ 2 - ‖t‖ ^ 2) + ε := by
    obtain ⟨ψ, s, rfl, -⟩ := c.spectrum.exists_divisor_high u 0 one_pos
    obtain ⟨i, e⟩ := g.integral x' v' s.fin
    use mass ψ
    filter_upwards [eventually_frequently (h.mono fun _ h => d.eventually_cut (v := p v') (h.2.2 x').1 h.2.1 s i
      (fun z _ => by rw [← (h.2.2 _).2, map_add, p.map_shift]) t (half_pos q)), (inc (mass ψ)).eventually_const_lt (sub_lt_self _ (half_pos q)), fibres,
      (tendsto_atTop_add_const_right _ (-mass ψ) tendsto_id).eventually fibres] with a k k' f f'
    obtain ⟨_, k, h, f, f'⟩ := (k.and_eventually (h.and ((f t).and (f' (t + c.spectrum.classOf ψ))))).exists
    have := k f.1
    rw [id, ← sub_eq_add_neg] at f'
    rw [e, (h.2.2 _).2, h.1, f.2, f'.2] at this; linarith
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => ?_⟩
  · obtain ⟨μ, k⟩ := key 0 t (sub_pos.2 l)
    filter_upwards [(tendsto_atTop_add_const_right _ μ tendsto_id).eventually k] with a k
    simp only [id, add_sub_cancel_right, zero_add, norm_zero] at k; linarith
  · obtain ⟨μ, k⟩ := key t (-t) (sub_pos.2 l)
    filter_upwards [k] with a k
    simp only [add_neg_cancel, inner_neg_right, norm_zero] at k; linarith

theorem Moderate.eventually_hasFiniteSectionDegree {r} (y : V.Moderate x P Y r) (d : V.Lifts x D) (j : σ) : ∀ᶠ a in atTop, ∀ t, d.fits.wide.HasFiniteSectionDegree (V.ev D Y) (a + V.ν D) (P.v j) t :=
  let ⟨_, n, o⟩ := Site.exists_large (eventually_on Y)
  (eventually_gt_atTop (-V.ν D)).mono fun _ l t => Vars.hasFiniteSectionDegree_of_countable n (by linarith) fun n off => y.fin_sections d n (On.mono o off.subset_compl_right) j t

theorem Moderate.tendsto_twist {r} (y : V.Moderate x P Y r) (d : V.Lifts x D) (h : ∀ u, V.Fin (p u) Y ∧ V.deg (p u) Y = g u) {j : σ} (ex : p x' = x) (ev : p v' = P.v j)
    (t : c.spectrum.N) : Tendsto (fun a => d.fits.q Y a (P.v j) t - d.fits.q Y a (P.v j) 0) atTop (𝓝 (-2 * ⟪g.kappa x' v', t⟫ - rk Y * ‖t‖ ^ 2)) := by
  subst ex
  exact d.tendsto_twist_general (l := (⊤ : Filter Unit)) (Q := (d.fits.q Y · (P.v j))) (.of_forall fun _ => ⟨rfl, (mix_C.1 y.price.mem).2.1, h⟩)
    ((y.eventually_hasFiniteSectionDegree d j).mono fun a k t => by simpa [ev] using k t) (by simpa [← (h v').2, ev] using y.tendsto_increment d j) t

theorem Lifts.tendsto_twist (d : V.Lifts x D) (y : (V.mix ι P).Bounded Y) (h : ∀ u, V.Fin (p u) Y ∧ V.deg (p u) Y = g u) {j : σ} (ex : p x' = x) (ev : p v' = P.v j)
    (t : c.spectrum.N) : Tendsto (fun a => d.fits.q Y a (P.v j) t - d.fits.q Y a (P.v j) 0) atTop (𝓝 (-2 * ⟪g.kappa x' v', t⟫ - rk Y * ‖t‖ ^ 2)) :=
  (Moderate.of_bounded y (ex ▸ (h x').1)).exists.elim fun _ y => y.tendsto_twist d h ex ev t

end Vars
end GaussianFoundations.Points.Construction
