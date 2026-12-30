import Gln.GaussianModel.RationalPoints.Construction.Restriction.Twists
import Gln.GaussianModel.RationalPoints.Construction.Peeling.QuotientSections

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Rules Lin.Sub Function
open scoped RealInnerProductSpace
variable {L : Lin} [World L] {ι : Type} [Finite ι]

theorem Cut.tendsto_h0 {β : Type*} {l : Filter β} {A B : β → L.Sub ι} {X Y : L.Sub ι} {w : β → ℝ} {u : ℝ} (s : ∀ i, IsSubbundlePair (A i) (B i)) (h : IsSubbundlePair X Y)
    (a : Tendsto A l (𝓝 X)) (b : Tendsto B l (𝓝 Y)) (ha : Tendsto (fun i => ht (A i)) l (𝓝 (ht X))) (hb : Tendsto (fun i => ht (B i)) l (𝓝 (ht Y)))
    (t : Tendsto w l (𝓝 u)) : Tendsto (fun i => h0 (A i) (B i) (w i)) l (𝓝 (h0 X Y u)) := by
  refine Tendsto.congr_dist (f₁ := fun i => h0 (A i) (B i) u) (Metric.tendsto_nhds.2 fun ε p => ?_)
    (squeeze_zero (fun _ => dist_nonneg) (fun i => abs_h0_sub_le (s i) ..)
      (by simpa using (((continuous_rk.tendsto _).comp b).sub ((continuous_rk.tendsto _).comp a)).mul (t.const_sub u).abs))
  have q : 0 < ε / 4 := by linarith
  have near {A : β → L.Sub ι} {X} (a : Tendsto A l (𝓝 X)) : ∀ᶠ i in l, ∀ S, Bdl S → dist S X ≤ dist (A i) X → ht X - ε / 4 < ht S := by
    obtain ⟨δ, o, k⟩ := Metric.isOpen_iff.1 (Degrees.closed (L := L) (ι := ι) (ht X - ε / 4)).isOpen_compl X fun k => by linarith [k.2]
    exact (Metric.tendsto_nhds.1 a δ o).mono fun _ l S s e => not_le.1 fun n => k (e.trans_lt l) ⟨s, n⟩
  have key {A B S : L.Sub ι} (h : IsSubbundlePair A B) (s : Bdl S) :
      ht (S ⊓ A) + ht (S ⊔ B) - ht B - ht S + u * (rk ((S ⊔ A) ⊓ B) - rk A) ≤ h0 A B u := by
    have := ht_sup_add_inf (Bdl.sup s h.1) h.2
    rw [sup_assoc, sup_eq_right.2 h.3] at this
    linarith [ht_sup_add_inf s h.1, le_h0 h (Bdl.inf (Bdl.sup s h.1) h.2) (le_inf le_sup_right h.3) inf_le_right u]
  have move {A B A' B' S : L.Sub ι} (l : A ≤ S) (l' : S ≤ B) : dist (S ⊓ A') A ≤ dist A' A ∧ dist (S ⊓ A') A' ≤ dist A A' ∧ dist (S ⊔ B') B ≤ dist B' B ∧
      dist (S ⊔ B') B' ≤ dist B B' ∧ u * (rk S - rk A - (rk ((S ⊔ A') ⊓ B') - rk A')) ≤ |u| * (2 * dist A A' + dist B B') := by
    refine ⟨by simpa [l] using dist_inf_inf S A' S A, ?_, by simpa [l'] using dist_sup_sup S B' S B, ?_, (le_abs_self _).trans ?_⟩
    · grw [dist_of_le inf_le_right, inf_comm, ← excess_eq_rank_sub_rank_inf₂, ← l, excess_le_dist₂, dist_comm]
    · grw [dist_comm, dist_of_le le_sup_right, ← exc, l', excess_le_dist₂]
    · have := dist_inf_inf (S ⊔ A) B (S ⊔ A') B'
      grw [dist_sup_sup, sup_eq_left.2 l, inf_eq_left.2 l', ← abs_rk_sub_le, dist_self] at this
      rw [abs_mul]; gcongr; have := abs_rk_sub_le A A'; grind
  filter_upwards [near a, near b, Metric.tendsto_nhds.1 ha _ q, Metric.tendsto_nhds.1 hb _ q,
    ((((tendsto_iff_dist_tendsto_zero.1 a).const_mul 2).add (tendsto_iff_dist_tendsto_zero.1 b)).const_mul |u|).eventually_lt_const (u := ε / 4) (by simpa)] with i na nb ha hb small
  rw [Real.dist_eq, abs_lt] at *
  have h₁ : h0 X Y u ≤ h0 (A i) (B i) u + 3 * ε / 4 + |u| * (2 * dist (A i) X + dist (B i) Y) := h0_le h fun S k l l' => by
    obtain ⟨x, -, y, -, r⟩ := move (A' := A i) (B' := B i) l l'
    rw [dist_comm X, dist_comm Y] at r
    linarith [key (s i) k, na _ (Bdl.inf k (s i).1) x, nb _ (Bdl.sup k (s i).2) y]
  have h₂ : h0 (A i) (B i) u ≤ h0 X Y u + 3 * ε / 4 + |u| * (2 * dist (A i) X + dist (B i) Y) := h0_le (s i) fun S k l l' => by
    obtain ⟨-, x, -, y, r⟩ := move (A' := X) (B' := Y) l l'
    linarith [key h k, na _ (Bdl.inf k h.1) x, nb _ (Bdl.sup k h.2) y]
  constructor <;> linarith

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {V : Vars c} {ψ b g₀ g₁ : Z → ℝ} {Y Y' : L.Sub ι} {D D' : Axis c → Z → ℝ}

def Pole.shift (b : Pole c) (z : Z) : Pole c where
  B := c.tr z b.B
  order := Z.exp z * b.order
  alg := c.alg_tr z b.alg
  bdl := (c.bundle_translate_and_height b.alg b.bdl z).1
  rk_eq := ((c.tr z).rk_eq b.alg).trans b.rk_eq
  h0_eq t := by
    have p := Z.exp_pos z
    rw [← mul_div_cancel₀ t p.ne', c.h0_tr b.alg, b.h0_eq, mul_left_comm, mul_max_of_nonneg _ _ p.le, mul_zero, mul_sub]

theorem Pole.Off.shift {b : Pole c} (o : b.Off V Y Y') (z : Z) : (b.shift z).Off V Y Y' := o.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, c.on_tr z h.2.2.2⟩

variable [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ] {P : Peel.Mixture c σ} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E]
  [FiniteDimensional ℝ E] {p : ShiftEquivariantMap E (Axis c → c.spectrum.N)} {g g' : Form E}

namespace Vars
open Cut

theorem Lifts.ev_pole {x v} (d : V.Lifts x D) (k : d.fits.wide.Lifts v D') {b : Pole c} (o : b.Off V Y Y') (h : V.SubsheafClass Y) (h' : V.SubsheafClass Y') (z : Z) :
    d.fits.wide.ev D' (c.tr z (b.sheaf (V.ev D Y) (V.ev D Y'))) =
      (b.shift z).sheaf (V.ev ((fun F => Z.shift z (D F)) + D') Y) (V.ev ((fun F => Z.shift z (D F)) + D') Y') := by
  have m := d.fits.moving_eval (moving_of_subsheaf h)
  have m' := d.fits.moving_eval (moving_of_subsheaf h')
  have r : d.fits.wide.Rat (c.tr z b.B) := (o.shift z).elim fun _ o => ⟨(b.shift z).alg, On.mono o.2.2.2 (Set.compl_subset_compl.2 o.1)⟩
  have key {P : Class L} (f : PartialRankEmbedding P L) {X X' : L.Sub ι} {B} (x : P X) (x' : P X') (b : P B) : f (X ⊔ X' ⊓ pow ι B) = f X ⊔ f X' ⊓ (f B).pow ι := by
    rw [f.map_sup x (P.inf x' (P.pow b)), f.map_inf x' (P.pow b), f.map_pow b]
  rw [Pole.sheaf, key _ (alg_of_moving m) (alg_of_moving m') b.alg, key _ (moving_shift m z) (moving_shift m' z) (moving_of_rational r), d.ev_graph k h, d.ev_graph k h', ev_rat r]; rfl

theorem continuous_h0_graph (h : ∀ u, V.IsFiniteDegreeSubquotient (p u) Y Y') (e : ∀ u, V.deg (p u) Y = g u) (e' : ∀ u, V.deg (p u) Y' = g' u) (x v : E) (cb : Continuous b) :
    Continuous fun z : Z => V.h0 (p (Probe.shift z x + v)) Y Y' (b z) := by
  have d := V.lifts (p x)
  have k := d.fits.wide.lifts (p v)
  have G (z : Z) : V.Lifts (p (Probe.shift z x + v)) ((fun F => Z.shift z (V.lift (p x) F)) + d.fits.wide.lift (p v)) := by
    rw [map_add, p.map_shift]; exact d.graph k z
  have key {Y : L.Sub ι} {g : Form E} (h : ∀ u, V.Fin (p u) Y) (l : Y ≤ V.amb.pow ι) (e : ∀ u, V.deg (p u) Y = g u) :
      let A (z : Z) := V.ev ((fun F => Z.shift z (V.lift (p x) F)) + d.fits.wide.lift (p v)) Y
      Continuous A ∧ Continuous fun z => ht (A z) := by
    have m := d.fits.moving_eval (moving_of_subsheaf (h 0).1)
    refine ⟨?_, ?_⟩
    · simpa only [d.ev_graph k (h 0).1] using (d.fits.wide.ev (d.fits.wide.lift (p v))).continuous (moving_shift m) (c.continuous_tr _)
    · have := (g.kappa x v).continuous_eval
      refine Continuous.congr (f := fun z => (Z.exp z * V.ν (V.lift (p x)) + d.fits.wide.ν (d.fits.wide.lift (p v))) * rk Y -
        (Z.exp z * g x + 2 * (g.kappa x v).eval z + g v)) (by fun_prop) fun z => ?_
      have := (G z).deg_eq (h _) l
      rw [e, g.apply_add, g.apply_shift, ← g.eval_kappa, d.ν_graph k] at this; linarith
  simp only [(G _).h0_eq (h _), d.ν_graph k]
  obtain ⟨a, ha⟩ := key (fun u => (h u).left) ((h 0).le.trans (h 0).le_ambient_pow) e
  obtain ⟨a', ha'⟩ := key (fun u => (h u).right) (h 0).le_ambient_pow e'
  exact continuous_iff_continuousAt.2 fun z => Cut.tendsto_h0 (fun z => (G z).isFiniteDegreeSubquotient_eval (h _)) ((G z).isFiniteDegreeSubquotient_eval (h _)) (a.tendsto z) (a'.tendsto z) (ha.tendsto z) (ha'.tendsto z)
    (Continuous.tendsto (by fun_prop) z)

theorem Lifts.eventually_quot_cut {large : Filter (Pole c)} (order : Tendsto Pole.order large atTop) (off : ∀ᶠ B in large, B.Off V Y Y')
    {x v : E} {t : c.spectrum.N} {a b₀ ε : ℝ} (d : V.Lifts (p x) D) (h : ∀ u, V.IsFiniteDegreeSubquotient (p u) Y Y') (e : ∀ u, V.deg (p u) Y = g u)
    (roch : Tendsto (fun B : Pole c => d.fits.q Y (a + B.order) (p v) t - d.fits.q Y (a + B.order - mass ψ) (p v) (t + c.spectrum.classOf ψ)) large
      (𝓝 (mass ψ * g v + 2 * ⟪g.kappa x v, c.spectrum.classOf ψ⟫ + rk Y * (‖t + c.spectrum.classOf ψ‖ ^ 2 - ‖t‖ ^ 2))))
    (s : c.spectrum.Divisor ψ) (cb : Continuous b)
    (ib : Integrable fun z => ψ z * b z) (mean : ∫ z, ψ z * b z = mass ψ * b₀) (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z : Z, V.h0 (p (Probe.shift z x + v)) Y Y' (a * Z.exp z + 2 * t.eval z + b z) ≤ g₀ z)
    (l₁ : ∀ z : Z, V.h0 (p (Probe.shift z x + v)) Y Y' ((a - mass ψ) * Z.exp z + 2 * (t + c.spectrum.classOf ψ).eval z - comass ψ + b z) ≤ g₁ z) (pos : 0 < ε) :
    ∀ᶠ B in large, d.fits.wide.HasFiniteSectionDegree (B.sheaf (V.ev D Y) (V.ev D Y')) (a + B.order + V.ν D) (p v) t →
      d.fits.quot B Y Y' a (p v) t - d.fits.quot B Y Y' (a - mass ψ) (p v) (t + c.spectrum.classOf ψ) + comass ψ * V.h0 (p x) Y Y' (a - mass ψ) +
      b₀ * (V.h0 (p x) Y Y' a - V.h0 (p x) Y Y' (a - mass ψ)) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 + ε := by
  have l := (h 0).le.trans (h 0).le_ambient_pow
  have sh := (h 0).left.1
  have k := d.fits.wide.lifts (p v)
  have q : 0 < ε / 4 := by linarith
  have far (a : ℝ) := tendsto_atTop_add_const_left _ a order
  obtain ⟨ig, eg⟩ := g.integral x v s.fin
  have bound (a u : ℝ) (t : c.spectrum.N) {G : Z → ℝ} (i : Integrable fun z => ψ z * G z)
      (le : ∀ z : Z, V.h0 (p (Probe.shift z x + v)) Y Y' (a * Z.exp z + 2 * t.eval z + u + b z) ≤ G z) :
      ∀ᶠ B in large, ∃ H : Z → ℝ, (Integrable fun z => ψ z * H z) ∧ ∫ z, ψ z * H z ≤ (∫ z, ψ z * G z) / 2 + (∫ z : Z, ψ z * g (Probe.shift z x + v)) +
        rk Y * ((B.order + a) * comass ψ + 2 * ⟪t, c.spectrum.classOf ψ⟫ + (u + b₀) * mass ψ) + ε / 4 ∧ ∀ z,
        GaussianFoundations.h0 ⊥ (d.fits.wide.ev (d.fits.wide.lift (p v)) (c.tr z (B.sheaf (V.ev D Y) (V.ev D Y'))))
          ((a + B.order + V.ν D) * Z.exp z + 2 * t.eval z + u + b z + d.fits.wide.ν (d.fits.wide.lift (p v))) ≤ H z := by
    obtain ⟨ia, ea⟩ := integral_affine s a t u
    filter_upwards [order.eventually (exists_error (x := p x) (v := p v) (b := fun z => a * Z.exp z + 2 * t.eval z + u + b z) sh l s ig
      (fun z _ => by rw [← e, map_add, p.map_shift]) (by have := t.continuous_eval; fun_prop) (by simpa only [mul_add (ψ _) _ (b _)] using ia.fun_add ib) q),
      off] with B ⟨H, j, m, top⟩ o
    simp only [mul_add (ψ _) _ (b _), integral_add ia ib, ea, mean] at m
    refine ⟨fun z => H z + G z / 2, ?_⟩
    simp only [mul_add (ψ _), ← mul_div_assoc (ψ _), integral_add j (i.div_const 2), integral_div]
    refine ⟨j.add (i.div_const 2), by linarith, fun z => ?_⟩
    have hz : V.IsFiniteDegreeSubquotient (Probe.shift z (p x) + p v) Y Y' := by simpa using h (Probe.shift z x + v)
    have sq := ((d.graph k z).moving_and_subquotient_poleSheaf hz (o.shift z)).2
    grw [← top, ← le, map_add, p.map_shift, ← (d.graph k z).h0_pole hz (o.shift z), (d.graph k z).h0_bot_eq sh l, d.ev_pole k o sh (h 0).right.1,
      h0_subadd (isSubbundlePair_bot sq.1) sq, d.ν_graph k, mul_div_cancel_left₀ _ two_ne_zero]
    exact (congrArg₂ (· + ·) (congrArg _ (by ring)) (congrArg _ (by simp only [Pole.shift]; ring))).le
  have rank (a : ℝ) : Tendsto (fun B : Pole c => GaussianFoundations.h0 ⊥ (B.sheaf (V.ev D Y) (V.ev D Y')) (a + B.order + V.ν D) - (a + B.order) * rk Y) large
      (𝓝 (V.deg (p x) Y + V.h0 (p x) Y Y' a / 2)) := by
    have T : Tendsto (fun B : Pole c => V.h1 (p x) ⊥ Y (a + B.order)) large (𝓝 0) :=
      (GaussianFoundations.tendsto_h1 ((V.lifts _).isFiniteDegreeSubquotient_eval ⟨Class.bot _, (h x).left, bot_le, l⟩)).comp (tendsto_atTop_add_const_right _ _ (far a))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (off.mono fun B o => ?_) T)
    obtain ⟨_, _⟩ := d.h0_pole_mem (h x) o a
    have := h0_sub_h1 (x := p x) (Class.bot _) sh (a + B.order)
    rw [deg_bot, rk_bot] at this
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have lim := (roch.add ((rank (a - mass ψ)).const_mul (comass ψ - b₀))).add ((rank a).const_mul b₀)
  filter_upwards [bound a 0 t i₀ (by simpa only [add_zero]), bound (a - mass ψ) (-comass ψ) _ i₁ l₁, lim.eventually_const_lt (sub_lt_self _ q), off,
    (far a).eventually_gt_atTop (mass ψ - V.ν D)] with B ⟨G₀, j₀, m₀, t₀⟩ ⟨G₁, j₁, m₁, t₁⟩ low o room fin
  obtain ⟨mov, sq⟩ := d.moving_and_subquotient_poleSheaf (h x) o
  have := q_cut (w := a + B.order + V.ν D) mov sq.2 (sup_le (d.ev_le_wide sh l) (inf_le_of_left_le (d.ev_le_wide (h 0).right.1 (h 0).le_ambient_pow))) fin k s (by linarith) ib mean j₀ j₁
    (by simpa only [add_zero] using t₀) fun z => (t₁ z).trans_eq' (congrArg _ (by ring))
  simp only [Fits.q, e, sub_add_eq_add_sub a, sub_add_eq_add_sub (a + B.order), norm_add_sq_real] at low
  rw [eg] at m₀ m₁; rw [inner_add_left, real_inner_self_eq_norm_sq] at m₁
  simp only [Fits.quot, Fits.q, sub_add_eq_add_sub a, sub_add_eq_add_sub (a + B.order)]; linarith

theorem Lifts.quot_cut {x v : E} {t : c.spectrum.N} {a b₀ ε : ℝ} (d : V.Lifts (p x) D) (h : ∀ u, V.IsFiniteDegreeSubquotient (p u) Y Y') (e : ∀ u, V.deg (p u) Y = g u)
    (roch : Tendsto (fun a => d.fits.q Y a (p v) t - d.fits.q Y (a - mass ψ) (p v) (t + c.spectrum.classOf ψ)) atTop
      (𝓝 (mass ψ * g v + 2 * ⟪g.kappa x v, c.spectrum.classOf ψ⟫ + rk Y * (‖t + c.spectrum.classOf ψ‖ ^ 2 - ‖t‖ ^ 2))))
    (s : c.spectrum.Divisor ψ) (cb : Continuous b)
    (ib : Integrable fun z => ψ z * b z) (mean : ∫ z, ψ z * b z = mass ψ * b₀) (i₀ : Integrable fun z => ψ z * g₀ z) (i₁ : Integrable fun z => ψ z * g₁ z)
    (l₀ : ∀ z : Z, V.h0 (p (Probe.shift z x + v)) Y Y' (a * Z.exp z + 2 * t.eval z + b z) ≤ g₀ z)
    (l₁ : ∀ z : Z, V.h0 (p (Probe.shift z x + v)) Y Y' ((a - mass ψ) * Z.exp z + 2 * (t + c.spectrum.classOf ψ).eval z - comass ψ + b z) ≤ g₁ z) (pos : 0 < ε) :
    ∀ᶠ B : Pole c in comap Pole.order atTop, B.Off V Y Y' →
      (∀ {F w} (n : d.fits.wide.New F w), w = a + B.order + V.ν D → On F.sitesᶜ Y → On F.sitesᶜ Y' → On F.sitesᶜ B.B →
        n.vars.Fin (update (p v) F t) (F.Γ (B.sheaf (V.ev D Y) (V.ev D Y')) ⊓ (F.T w).pow ι)) →
      d.fits.quot B Y Y' a (p v) t - d.fits.quot B Y Y' (a - mass ψ) (p v) (t + c.spectrum.classOf ψ) + comass ψ * V.h0 (p x) Y Y' (a - mass ψ) +
      b₀ * (V.h0 (p x) Y Y' a - V.h0 (p x) Y Y' (a - mass ψ)) ≤ ((∫ z, ψ z * g₀ z) + ∫ z, ψ z * g₁ z) / 2 + ε := by
  filter_upwards [(eventually_inf_principal (s := {B : Pole c | B.Off V Y Y'})).1 <| d.eventually_quot_cut (tendsto_inf_left tendsto_comap)
    (mem_inf_of_right (mem_principal_self _)) h e (roch.comp (tendsto_atTop_add_const_left _ a (tendsto_inf_left tendsto_comap))) s cb ib mean i₀ i₁ l₀ l₁ pos,
    (eventually_gt_atTop (-a - V.ν D)).comap Pole.order] with B k l o fin
  obtain ⟨S, n, o₁, o₂, o₃⟩ := Site.exists_large ((eventually_on Y).and ((eventually_on Y').and (eventually_on B.B)))
  exact k o (hasFiniteSectionDegree_of_countable n (by linarith) fun n off => have off := off.subset_compl_right; fin n rfl (On.mono o₁ off) (On.mono o₂ off) (On.mono o₃ off))

theorem Moderate.tendsto_cut {x v : E} {j : σ} {r} (y : V.Moderate (p x) P Y r) (d : V.Lifts (p x) D) (h : ∀ u, V.Fin (p u) Y ∧ V.deg (p u) Y = g u) (ev : p v = P.v j)
    (μ : ℝ) (t u : c.spectrum.N) : Tendsto (fun a => d.fits.q Y a (p v) t - d.fits.q Y (a - μ) (p v) (t + u)) atTop
      (𝓝 (μ * g v + 2 * ⟪g.kappa x v, u⟫ + rk Y * (‖t + u‖ ^ 2 - ‖t‖ ^ 2))) := by
  have twist := y.tendsto_twist d h rfl ev
  convert ((twist t).sub ((twist (t + u)).comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id))).add (y.tendsto_increment d j μ) using 2 <;>
    simp only [comp_apply, id, ← ev, (h v).2, inner_add_right, ← sub_eq_add_neg] <;> ring

end Vars
end GaussianFoundations.Points.Construction
