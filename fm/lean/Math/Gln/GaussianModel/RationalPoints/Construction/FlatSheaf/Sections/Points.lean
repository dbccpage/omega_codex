import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.IndependentPoints
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology MeasureTheory Finset Function Rules
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {E X Y : L.Sub ι} {A A' : ℕ → L.Sub ι} {Q J : L.Sub Unit} {s : Finset ℕ} {S : Set Site} {e : ℝ}

theorem pow_inf_pow_sup (q : On S Q) (j : On S J) (x : On Sᶜ X) : Q.pow ι ⊓ (J.pow ι ⊔ X) = (J ⊓ Q).pow ι ⊔ X ⊓ Q.pow ι := by
  have i {R : L.Sub Unit} (r : On S R) : Indep X R := (On.indep_compl r x).symm
  refine (eq_of_le_of_rk_le (sup_le (le_inf (pow_mono inf_le_right) (le_sup_of_le_left (pow_mono inf_le_left))) (by order)) ?_).symm
  have a := rk_sup_add_inf (Q.pow ι) (J.pow ι ⊔ X)
  have b := inf_pow_sup (X := (⊤ : L.Sub ι)) (Q := J) (Q' := Q) .top_left .top_left
  simp only [top_inf_eq] at b
  rw [show Q.pow ι ⊔ (J.pow ι ⊔ X) = X ⊔ (J ⊔ Q).pow ι by rw [b]; order, rk_sup_pow (i (Class.sup _ j q)), rk_pow] at a
  rw [rk_layer_pow (i q) (i (Class.inf _ j q)) inf_le_right]
  have c := sup_comm X _ ▸ rk_sup_pow (i j)
  linear_combination a + c - (Nat.card ι - rk X) * rk_sup_add_inf J Q

theorem inf_eq_box {J : ℕ → L.Sub Unit} (q : On S Q) (j : ∀ k, On S (J k)) (a : ∀ k, On Sᶜ (A k)) :
    E ⊓ Q.pow ι ⊓ s.inf (fun k => (J k).pow ι ⊔ A k) = box Q (J · ⊓ Q) E s A := by
  simp only [box, ← pow_inf_pow_sup q (j _) (a _)]
  ext; simp +contextual [-Lin.Sub.mem_pow]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {V V' : Vars c} {F : Axis c} {w : ℝ} {g : Grid c} {n : V.New F w}

def onGrid (n : V.New F w) (g : Grid c) (s : Finset ℕ) (A : ℕ → L.Sub ι) : L.Sub ι := n.vars.amb.pow ι ⊓ s.inf fun k => (g.J k F).pow ι ⊔ A k

theorem newVars_ambient_pow (n : V.New F w) : n.vars.amb.pow ι = V.amb.pow ι ⊓ (F.T w).pow ι := by rw [n.newVars_ambient, inf_comm]; ext; simp [forall_and]

theorem on_compl_sites_ambient_pow (n : V.New F w) : On F.sitesᶜ (V.amb.pow ι) :=
  Class.pow _ (Class.finsetInf _ fun G m => G.on_T ((V.sites_subset m).trans n.disjoint.subset_compl_right))

theorem onGrid_eq_box (o : ∀ k, On F.sitesᶜ (A k)) : onGrid n g s A = box (F.T w) (g.J · F ⊓ F.T w) (V.amb.pow ι) s A := by
  rw [onGrid, newVars_ambient_pow]; exact inf_eq_box (F.on_T subset_rfl) (fun _ => F.on_value subset_rfl) o

theorem onGrid_mono (l : ∀ k ∈ s, A k ≤ A' k) : onGrid n g s A ≤ onGrid n g s A' := inf_le_inf_left _ (inf_mono_fun fun k m => sup_le_sup_left (l k m) _)

theorem on_onGrid (l : V.sites ⊆ S) (l' : F.sites ⊆ S) (o : ∀ k, On S (A k)) : On S (onGrid n g s A) :=
  Class.inf _ (Class.pow _ (Class.finsetInf _ fun G m => G.on_T ((n.vars.sites_subset m).trans (n.vars_sites.trans_subset (Set.union_subset l' l)))))
    (Class.finsetInf _ fun k _ => Class.sup _ (Class.pow _ (F.on_value l')) (o k))

variable [c.Spectral] {x v : Axis c → c.spectrum.N}

structure Splits (V' : Vars c) (x : Axis c → c.spectrum.N) (X Y : L.Sub ι) (V : Vars c) (v : Axis c → c.spectrum.N) (A A' : ℕ → L.Sub ι)
    (s : Finset ℕ) (e : ℝ) : Prop where
  subq : V'.IsFiniteDegreeSubquotient x X Y
  parts (k) : V.IsFiniteDegreeSubquotient v (A k) (A' k)
  nonneg : 0 ≤ e
  h0_eq (a) : V'.h0 x X Y a = e * ∑ k ∈ s, V.h0 v (A k) (A' k) a

variable [c.spectrum.Growth]

private theorem tendsto_asymptote (q : V.IsFiniteDegreeSubquotient v X Y) : Tendsto (fun a => V.h0 v X Y a - (V.deg v Y - V.deg v X + a * (rk Y - rk X))) atTop (𝓝 0) :=
  ((tendsto_h1 ((V.lifts v).isFiniteDegreeSubquotient_eval q)).comp (tendsto_atTop_add_const_right _ (V.ν (V.lift v)) tendsto_id)).congr fun a =>
    (sub_sub_cancel (V.h0 v X Y a) (V.h1 v X Y a)).symm.trans (by rw [Vars.h0_sub_h1 q.1.1 q.2.1])

namespace Splits
variable (h : Splits V' x X Y V v A A' s e)
include h

private theorem rk_and_deg : rk Y - rk X = e * ∑ k ∈ s, (rk (A' k) - rk (A k)) ∧ V'.deg x Y - V'.deg x X = e * ∑ k ∈ s, (V.deg v (A' k) - V.deg v (A k)) := by
  have t := ((tendsto_finsetSum s fun k _ => tendsto_asymptote (h.parts k)).const_mul e).sub (tendsto_asymptote h.subq)
  simp only [sum_const_zero, mul_zero, sub_self, h.h0_eq] at t
  conv at t => enter [1, a]; rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have u := tendsto_const_nhds_iff.1 (((t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub t).congr
    (f₂ := fun _ => rk Y - rk X - e * ∑ k ∈ s, (rk (A' k) - rk (A k))) fun a => by dsimp; ring)
  rw [sub_self, sub_eq_zero] at u
  exact ⟨u, sub_eq_zero.1 (tendsto_const_nhds_iff.1 (t.congr fun a => by rw [u]; ring))⟩

theorem rk_eq : rk Y - rk X = e * ∑ k ∈ s, (rk (A' k) - rk (A k)) := h.rk_and_deg.1
theorem deg_eq : V'.deg x Y - V'.deg x X = e * ∑ k ∈ s, (V.deg v (A' k) - V.deg v (A k)) := h.rk_and_deg.2

theorem h1_eq (a) : V'.h1 x X Y a = e * ∑ k ∈ s, V.h1 v (A k) (A' k) a := by
  have t := sum_congr (s₁ := s) rfl fun k _ => Vars.h0_sub_h1 (x := v) (h.parts k).1.1 (h.parts k).2.1 a
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at t
  linear_combination e * t - Vars.h0_sub_h1 (x := x) h.subq.1.1 h.subq.2.1 a + h.h0_eq a - h.deg_eq - a * h.rk_eq

theorem slopes_eq : V'.slopes x X Y = ENNReal.ofReal e • ∑ k ∈ s, V.slopes v (A k) (A' k) := by
  have q k := (V.lifts v).isFiniteDegreeSubquotient_eval (h.parts k)
  let m k := (slopes (V.ev (V.lift v) (A k)) (V.ev (V.lift v) (A' k))).map (· + (V.ν (V.lift v) - V'.ν (V'.lift x)))
  have i k : Integrable (fun x => x) (m k) := (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_slopes (q k)).add (integrable_const _))
  rw [Vars.slopes, GaussianFoundations.slopes_eq ((V'.lifts x).isFiniteDegreeSubquotient_eval h.subq) (m := e.toNNReal • ∑ k ∈ s, m k)
    (integrable_finsetSum_measure.2 fun k _ => i k).smul_measure_nnreal fun a => ?_]
  · rw [Measure.map_smul, Measure.map_finset_sum (by fun_prop)]
    case hf => fun_prop
    refine congrArg (fun μ : Measure ℝ => ENNReal.ofReal e • μ) (sum_congr rfl fun k _ => ?_)
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp [Vars.slopes, comp_def, add_assoc]
  · have := h.h0_eq (a - V'.ν (V'.lift x))
    rw [Vars.h0, sub_add_cancel] at this
    rw [this, integral_smul_nnreal_measure, integral_finsetSum_measure (f := fun x => max (x + a) 0) fun k _ => ((i k).add (integrable_const a)).pos_part, NNReal.smul_def,
      Real.coe_toNNReal _ h.nonneg]
    refine congrArg (e * ·) (sum_congr rfl fun k _ => ?_)
    rw [integral_map (by fun_prop) (by fun_prop), Vars.h0, h0_eq_integral (q k)]; congr! 3; ring

end Splits

theorem sh_J (n : V.New F w) (good : g.Good) (k) : n.vars.SubsheafClass (g.J k F ⊓ F.T w) := by
  simpa [Grid.J] using Vars.sh_value (V := n.vars) good.general (mem_insert_self ..) (good.smooth_point k).profile

theorem sh_T (n : V.New F w) : n.vars.SubsheafClass (F.T w) := by simpa using Vars.sh_T (V := n.vars) (mem_insert_self ..)

omit [c.Spectral] [c.spectrum.Growth] in
private theorem on_new (n : V.New F w) (o : On F.sitesᶜ X) : On (n.vars.sites \ V.sites)ᶜ X := On.mono o (by rw [n.vars_sites]; grind)

theorem independent (good : g.Good) {χ : Z → ℝ} (t : Smooth χ) (r : s.card * g.ε < w) (ne : s.Nonempty) (l : w + mass χ < F.width) :
    Independent (F.K χ ⊓ F.T (w + mass χ)) (g.J · F ⊓ (F.K χ ⊓ F.T (w + mass χ))) s F.sites (g.ε / F.width) (comass χ) := by
  have one {ψ} (p : Smooth ψ) (m : mass ψ < w) :
      Single (F.value g.y ψ ⊓ (F.K χ ⊓ F.T (w + mass χ))) (F.K χ ⊓ F.T (w + mass χ)) (mass ψ / F.width) (comass χ) :=
    have h := h0_value F good.general p t (add_lt_add_left m _) l
    ⟨h.1, fun a => by rw [div_mul_eq_mul_div, ← h.2, sub_add_cancel, mul_div_cancel_left₀ _ F.width_pos.ne']⟩
  have m : mass (∑ k ∈ s, g.point k) = s.card * g.ε := by
    simp only [mass, Finset.sum_apply]
    rw [integral_finsetSum _ fun k _ => (good.smooth_point k).profile.integrable]
    exact (sum_congr rfl fun k _ => g.mass_point k).trans (by simp)
  have sm : Smooth (∑ k ∈ s, g.point k) := sum_induction_nonempty _ _ (fun _ _ => Smooth.add) ne fun k _ => good.smooth_point k
  have lt : g.ε < w := (le_mul_of_one_le_left good.pos.le (by exact_mod_cast ne.card_pos)).trans_lt r
  refine ⟨by in_class, fun k => by unfold Grid.J; in_class, fun k => by simpa [Grid.J] using one (good.smooth_point k) (by simpa), ?_⟩
  convert one sm (m ▸ r) using 1
  · rw [← good.inf_J]; ext; simp; grind
  · rw [m, mul_div_assoc]

variable (good : g.Good) (o : ∀ k, On F.sitesᶜ (A k))
include good o

theorem sh_onGrid (h : ∀ k, V.SubsheafClass (A k)) : n.vars.SubsheafClass (onGrid n g s A) := by
  rw [onGrid_eq_box o, box, ← newVars_ambient_pow n]
  exact Class.inf _ (Class.pow _ n.vars.subsheaf_ambient) (Class.finsetInf _ fun k _ =>
    Class.sup _ (Class.pow _ (sh_J n good k)) (Class.inf _ (Vars.sh_extend n.le (h k) (on_new n (o k))) (Class.pow _ (sh_T n))))

theorem ev_onGrid {D} (f : n.vars.Fits D) (h : ∀ k, V.SubsheafClass (A k)) : n.vars.ev D (onGrid n g s A) =
    box (F.K (D F) ⊓ F.T (w + mass (D F))) (g.J · F ⊓ (F.K (D F) ⊓ F.T (w + mass (D F)))) (V.ev D (V.amb.pow ι)) s fun k => V.ev D (A k) := by
  have m : F ∈ n.vars.axes := mem_insert_self ..
  have old {X : L.Sub ι} (h : V.SubsheafClass X) (o : On F.sitesᶜ X) : n.vars.Mov X ∧ n.vars.ev D X = V.ev D X :=
    ⟨Vars.moving_extend n.le (Vars.moving_of_subsheaf h) (on_new n o), f.ev_extend n.le (Vars.moving_of_subsheaf h) (on_new n o)⟩
  have a := old (Class.pow _ V.subsheaf_ambient) (on_compl_sites_ambient_pow n)
  have b k := old (h k) (o k)
  have t := Vars.moving_of_subsheaf (sh_T n)
  have j k := Vars.moving_of_subsheaf (sh_J n good k)
  have t' := f.ev_T m
  have j' k := f.ev_value good.general m (good.smooth_point k)
  simp only [Vars.New.vars_w, update_self] at t' j'
  have p k := Class.inf _ (b k).1 (Class.pow _ t)
  rw [onGrid_eq_box o, box, box, PHom.map_inf _ (Class.inf _ a.1 (Class.pow _ t)) (Class.finsetInf _ fun k _ => Class.sup _ (Class.pow _ (j k)) (p k)),
    PHom.map_inf _ a.1 (Class.pow _ t), PHom.map_finsetInf _ fun k _ => Class.sup _ (Class.pow _ (j k)) (p k), PHom.map_pow _ t, a.2, t']
  refine congrArg _ (inf_congr rfl fun k _ => ?_)
  rw [PHom.map_sup _ (Class.pow _ (j k)) (p k), PHom.map_inf _ (b k).1 (Class.pow _ t), PHom.map_pow _ t, PHom.map_pow _ (j k), t', (b k).2, Grid.J, j']

theorem rk_onGrid (r : s.card * g.ε < w) (l : ∀ k, A k ≤ V.amb.pow ι) : rk (onGrid n g s A) = rk (onGrid n g s fun _ => (⊥ : L.Sub ι)) + g.ε / F.width * ∑ k ∈ s, rk (A k) := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simp [onGrid]
  have i := independent (F := F) good Smooth.zero r ne (by simpa [mass] using n.lt)
  simp only [mass, Pi.zero_apply, integral_zero, add_zero, Axis.K_zero, top_inf_eq] at i
  rw [onGrid_eq_box o, onGrid_eq_box fun _ => Class.bot _, i.rk_box (on_compl_sites_ambient_pow n) o l, i.rk_box (on_compl_sites_ambient_pow n) (fun _ => Class.bot _) fun _ => bot_le]; simp

omit good o [c.spectrum.Growth] in
theorem lifts_of_lifts_update {D φ} (d : n.vars.Lifts (update v F φ) D) : V.Lifts v D :=
  ⟨fun m => d.divisor (n.le m).1, fun m => (d.classOf (n.le m).1).trans (update_of_ne (ne_of_mem_of_not_mem m n.notMem) ..), fun m => (n.le m).2 ▸ d.lt (n.le m).1⟩

theorem fin_onGrid (lt : g.ε < w) (h : ∀ k, V.Fin v (A k)) (l : ∀ k, A k ≤ V.amb.pow ι) (φ) : n.vars.Fin (update v F φ) (onGrid n g s A) := by
  have d := n.vars.lifts (update v F φ)
  have e := lifts_of_lifts_update d
  have i := independent (F := F) (s := {0}) good (d.fits.smooth (mem_insert_self ..)) (by simpa) (by simp) (by simpa using d.lt (mem_insert_self ..))
  rw [d.fin_iff (sh_onGrid good o fun k => (h k).1) inf_le_left, ev_onGrid good o d.fits fun k => (h k).1]
  exact Bdl.inf (Bdl.inf ((e.fin_iff (Class.pow _ V.subsheaf_ambient) le_rfl).1 (Class.pow _ Vars.finite_ambient)) (Bdl.pow i.all.subq.2))
    (Bdl.finsetInf fun k _ => Bdl.sup (Bdl.pow (i.one k).subq.1) (Bdl.inf ((e.fin_iff (h k).1 (l k)).1 (h k)) (Bdl.pow i.all.subq.2)))

theorem splits_onGrid (o' : ∀ k, On F.sitesᶜ (A' k)) (lt : g.ε < w) (r : s.card * g.ε < w) (q : ∀ k, V.IsFiniteDegreeSubquotient v (A k) (A' k)) (φ) :
    Splits n.vars (update v F φ) (onGrid n g s A) (onGrid n g s A') V v A A' s (g.ε / F.width) := by
  have p : n.vars.IsFiniteDegreeSubquotient (update v F φ) (onGrid n g s A) (onGrid n g s A') :=
    ⟨fin_onGrid good o lt (fun k => (q k).1) (fun k => (q k).le.trans (q k).le_ambient_pow) φ, fin_onGrid good o' lt (fun k => (q k).2) (fun k => (q k).le_ambient_pow) φ,
      onGrid_mono fun k _ => (q k).le, inf_le_left⟩
  refine ⟨p, q, (div_pos good.pos F.width_pos).le, fun a => ?_⟩
  have d := n.vars.lifts (update v F φ)
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa [Vars.h0, onGrid] using h0_self (d.isFiniteDegreeSubquotient_eval p).1 _
  have e := lifts_of_lifts_update d
  have i := independent (F := F) good (d.fits.smooth (mem_insert_self ..)) r ne (by simpa using d.lt (mem_insert_self ..))
  have off {X : L.Sub ι} (h : V.SubsheafClass X) := e.fits.on_ev (Vars.moving_of_subsheaf h) n.disjoint.subset_compl_right
  have amb := Class.pow (κ := ι) _ V.subsheaf_ambient
  rw [Vars.h0, ev_onGrid good o d.fits fun k => (q k).1.1, ev_onGrid good o' d.fits fun k => (q k).2.1,
    i.h0_box (off amb (on_compl_sites_ambient_pow n)) (fun k => off (q k).1.1 (o k)) ((e.fin_iff amb le_rfl).1 (Class.pow _ Vars.finite_ambient)) (fun k => off (q k).2.1 (o' k))
      (fun k => e.isFiniteDegreeSubquotient_eval (q k)) fun k => PHom.mono _ (Vars.moving_of_subsheaf (q k).2.1) (Vars.moving_of_subsheaf amb) (q k).le_ambient_pow]
  simp only [e.h0_eq (q _)]
  congr! 3
  rw [Vars.ν, n.vars_axes, sum_insert n.notMem, Vars.ν]; ring

omit good o

theorem splits_const (q : V.Coef Q) (b : V.IsFiniteDegreeSubquotient v E X) (h : V.IsFiniteDegreeSubquotient v X Y) (l : V.sites ⊆ S) (oq : On Sᶜ Q) (oe : On S E) (ox : On S X) (oy : On S Y) :
    Splits V v (E ⊔ X ⊓ Q.pow ι) (E ⊔ Y ⊓ Q.pow ι) V v (fun _ => X) (fun _ => Y) {0} (rk Q) := by
  have f {X : L.Sub ι} (x : V.Fin v X) := Class.sup _ b.1 (Class.inf _ x (Class.pow _ (Vars.fin_of_coef q)))
  have p : V.IsFiniteDegreeSubquotient v (E ⊔ X ⊓ Q.pow ι) (E ⊔ Y ⊓ Q.pow ι) :=
    ⟨f h.1, f h.2, sup_le_sup_left (inf_le_inf_right _ h.le) _, sup_le (b.le.trans b.le_ambient_pow) (inf_le_left.trans h.le_ambient_pow)⟩
  refine ⟨p, fun _ => h, rk_nonneg _, fun a => ?_⟩
  have d := V.lifts v
  have r := Vars.rat_of_coef (Class.pow (κ := ι) _ q)
  have ev {X : L.Sub ι} (x : V.SubsheafClass X) : V.ev (V.lift v) (E ⊔ X ⊓ Q.pow ι) = V.ev (V.lift v) E ⊔ V.ev (V.lift v) X ⊓ Q.pow ι := by
    rw [PHom.map_sup _ (Vars.moving_of_subsheaf b.1.1) (Class.inf _ (Vars.moving_of_subsheaf x) (Vars.moving_of_rational r)), PHom.map_inf _ (Vars.moving_of_subsheaf x) (Vars.moving_of_rational r),
      Vars.ev_rat r]
  have i {X Y : L.Sub ι} (h : V.IsFiniteDegreeSubquotient v X Y) (ox : On S X) (oy : On S Y) :=
    On.indep_compl (Class.prod _ (d.fits.on_ev (Vars.moving_of_subsheaf h.1.1) l ox) (d.fits.on_ev (Vars.moving_of_subsheaf h.2.1) l oy)) oq
  have b' : V.IsFiniteDegreeSubquotient v E Y := ⟨b.1, h.2, b.le.trans h.le, h.le_ambient_pow⟩
  have n := c.C.neutral q.1
  have k := alike_inf_pow (d.isFiniteDegreeSubquotient_eval h) n (i h ox oy)
  have x := (adds_pow_quot (d.isFiniteDegreeSubquotient_eval b) n.1 (i b oe ox)).ht_eq
  have y := (adds_pow_quot (d.isFiniteDegreeSubquotient_eval b') n.1 (i b' oe oy)).ht_eq
  have u := d.isFiniteDegreeSubquotient_eval p
  have l₁ := (d.isFiniteDegreeSubquotient_eval b).le
  have l₂ := (d.isFiniteDegreeSubquotient_eval h).le
  rw [sum_singleton, Vars.h0, Vars.h0, ← k.h0_eq]
  rw [ev h.1.1, ev h.2.1] at u ⊢
  refine ((alike_of_sup_inf k.target u (by order) ?_ ?_).h0_eq _).trans (one_mul _)
  · rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ (inf_le_inf_right _ l₂)]; order
  · simp only [n.2, ht_top, rk_top, Nat.card_unique, Nat.cast_one] at x y; linarith [k.ht_eq]

theorem splits_quot (q : V.Coef Q) (h : V.IsFiniteDegreeSubquotient v X Y) (l : V.sites ⊆ S) (oq : On Sᶜ Q) (ox : On S X) (oy : On S Y) :
    Splits V v (X ⊔ Y ⊓ Q.pow ι) Y V v (fun _ => X) (fun _ => Y) {0} (1 - rk Q) := by
  refine ⟨⟨Class.sup _ h.1 (Class.inf _ h.2 (Class.pow _ (Vars.fin_of_coef q))), h.2, sup_le h.le inf_le_left, h.le_ambient_pow⟩, fun _ => h,
    sub_nonneg.2 (rk_le_one Q), fun a => ?_⟩
  have d := V.lifts v
  have r := Vars.rat_of_coef (Class.pow (κ := ι) _ q)
  have x := Vars.moving_of_subsheaf h.1.1
  have y := Vars.moving_of_subsheaf h.2.1
  rw [sum_singleton, Vars.h0, Vars.h0, PHom.map_sup _ x (Class.inf _ y (Vars.moving_of_rational r)), PHom.map_inf _ y (Vars.moving_of_rational r), Vars.ev_rat r]
  simpa using ((adds_pow_quot (d.isFiniteDegreeSubquotient_eval h) (c.C.neutral q.1).1 (On.indep_compl (Class.prod _ (d.fits.on_ev x l ox) (d.fits.on_ev y l oy)) oq)).alike_left
    (c.C.neutral q.1) (Class.top _)).h0_eq _

end GaussianFoundations.Points.Construction.Flat
