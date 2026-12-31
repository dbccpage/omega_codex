import Gln.GaussianModel.Foundations.Limit.Extensions
import Gln.GaussianModel.Foundations.Integers.Defs
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Integers.Minimality.GenericHypothesis
import Gln.GaussianModel.Foundations.Integers.Minimality.RationalDivisors
import Gln.GaussianModel.Foundations.Integers.Minimality.ThinLayers

namespace GaussianFoundations.Integers
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve Metric

namespace Minimal
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} [Finite Z.ker] {c : Curve L Z} [MovingDivisors c] [PurePlaces c]
  {P : Class L} [sub : c.IsSubfield P] {ι : Type} [Finite ι] {B : L.Sub ι}

theorem eventually_real : ∀ᶠ z in 𝓝 (1 : Z), Z.real (Z.pos z) = z := by
  have : Continuous fun z => (⟨Z.phase z, Z.pos_phase z⟩ : Z.ker) := by fun_prop
  filter_upwards [tendsto_pure.1 (nhds_discrete Z.ker ▸ this.tendsto 1)] with z e
  simpa [show Z.phase z = 1 by simpa using congrArg Subtype.val e] using Z.real_mul_phase z

variable (flow : ∀ {ι : Type} [Finite ι] (t) {X : L.Sub ι}, P X → P (c.tr (Z.real t) X)) (b : P B) (n : ¬Neutral B)
include flow b n

theorem exists_bound : ∃ d : ℕ, ∀ {D X S : L.Sub Unit} {δ ε m M : ℝ}, P D → c.Expr X → c.Alg S → On c.σ.sitesᶜ X → On c.σ.sitesᶜ S → 0 < δ →
    0 ≤ ε → 0 ≤ M → (∀ᶠ y : c.Point in c.generic, ∀ v, dist (val v D) (val v (y D)) ≤ δ → exc (val v X) (val v (y S)) ≤ ε) →
    (∀ U, P U → m ≤ exc U S + M * exc X U) → m ≤ d * ε := by
  have a := sub.alg b
  obtain ⟨ρ, p, C, cut⟩ := exists_cut (P := P) a n one_pos
  choose T t cut using fun i : ℕ => cut (Z.real (-i)) 1 (by simpa using flow _ b)
  obtain ⟨I, i, mi, real⟩ := ((eventually_real (Z := Z)).and (ball_mem_nhds 1 p)).exists_measurable_mem
  have pos i : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < T i y v :=
    (cut i).mono fun y h => h.2.mono fun v h m => h.1 (y.Ω_mono (fun s m => (real s m).2) m)
  have lim : ∀ᶠ y in c.generic, Tendsto (fun i => ∫ v, T i y v) atTop (𝓝 0) :=
    (eventually_countable_forall.2 fun i => (t i).regular.and (cut i)).mono fun y h =>
      squeeze_zero (fun i => integral_nonneg_of_ae (h i).1.nonneg) (fun i => (h i).2.1)
        (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  obtain ⟨d, share⟩ := exists_share i (t 0) (pos 0)
  refine ⟨d, fun {D X S δ ε m M} hD x s ox os hδ hε hM control h => le_of_forall_pos_le_add fun e he => ?_⟩
  have ax := c.alg_of_expr x
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt he M
  obtain ⟨η, hη, cont⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr X) κ hκ
  obtain ⟨δ', hδ', back⟩ := no_return a n hη
  obtain ⟨ρ', p', _, cut⟩ := exists_cut (P := P) (sub.alg (P.prod b hD))
    (fun k => n (by convert Neutral.comap (f := .inl) k; ext; simp)) (lt_min hδ hδ')
  let σ := TopologicalSpace.denseSeq ℝ
  choose T' t' cut using fun i => cut 1 (Z.real (σ i)) (by rw [one_mul]; exact flow _ (P.prod b hD))
  have one i : Layers P I (m - M * κ) (fun _ _ => ε) (T' i) := fun J' J j' j => by
    replace cut := cut i
    set u := Z.real (σ i)
    have h' U (k : P U) : m ≤ exc U (c.tr u S) + M * exc (c.tr u X) U := by
      have k' : P (c.tr u⁻¹ U) := Z.real_neg _ ▸ flow _ k
      have := h _ k'
      rwa [← (c.tr u).exc_apply_apply (sub.alg k') s, ← (c.tr u).exc_apply_apply ax (sub.alg k'), c.tr_tr, inv_mul_cancel, c.tr_one] at this
    filter_upwards [Layers.thin t pos lim mi x (c.alg_tr u ax) (c.alg_tr u s) ox (c.on_tr u ox) (c.on_tr u os) (c.rk_tr ..) hM h' (T' i) j' j, cut,
      (c.tendsto_smul u).eventually control, j.regular, j'.regular, c.eventually_dom a, c.eventually_dom (sub.alg hD), c.eventually_dom ax]
      with y key cut control j j' db dd dx l
    have int : Integrable fun v => J y v - J' y v := j.integrable.sub j'.integrable
    have int' := (int.indicator (y.measurableSet_Ω mi)).const_mul (M * κ)
    rw [sub_mul, sub_le_iff_le_add]
    refine (key l).trans ?_
    rw [← integral_indicator (y.measurableSet_Ω mi), ← integral_const_mul, ← integral_add (int.mul_const ε) int']
    refine integral_mono_of_nonneg (l.mono fun v l => mul_nonneg l.1 (add_nonneg (by simp) (mul_nonneg hM (indicator_nonneg (by simp) _))))
      ((int.mul_const ε).add int') ?_
    filter_upwards [l, cut.2, ae_excAt_zero X (y (c.tr u S)), ae_excAt_zero X (y (c.tr u X))] with v l cut e e'
    obtain z | q := l.1.eq_or_lt
    · simp [indicator, ← z]
    have near := cut.2 (q.trans_le l.2)
    rw [c.tr_one, one_mul, PHom.map_prod _ a (sub.alg hD), PHom.map_prod _ (y.dom_tr u db) (y.dom_tr u dd), Lax.map_prod, Lax.map_prod, dist_prod,
      le_min_iff] at near
    have k : exc (val v X) (val v (y (c.tr u S))) ≤ ε := control v ((le_add_of_nonneg_left dist_nonneg).trans near.1)
    by_cases mem : v ∈ y.Ω I
    swap; · simpa [mem, e] using mul_le_mul_of_nonneg_left k l.1
    simp only [indicator_of_mem mem, e, e']
    obtain ⟨s, mem, pure⟩ := mem
    replace near := (le_add_of_nonneg_right dist_nonneg).trans near.2
    rw [pure.dist_eq db (y.dom_tr u db)] at near
    have close : dist s u < η := by
      rw [← (real s mem).1, Z.dist_real, ← Z.pos_real (σ i), abs_sub_lt_iff]; exact ⟨back _ _ (by rwa [dist_comm]), back _ _ near⟩
    have k' := (excess_le_dist₂ ..).trans ((pure.dist_eq dx (y.dom_tr u dx)).trans_le (cont close).le)
    linarith [mul_le_mul_of_nonneg_left k l.1, mul_le_mul_of_nonneg_left k' (mul_nonneg hM l.1)]
  have all := Layers.fill one t' ((eventually_countable_forall.2 cut).mono fun y h => (ae_all_iff.2 fun i => (h i).2).mono fun v h ⟨s, mem, pure⟩ =>
      ((TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt (Z.pos s) p').imp fun i l =>
        (h i).1 ⟨s, by rwa [mem_ball, ← (real s mem).1, Z.dist_real], pure⟩) mi
    (.of_forall fun _ => ⟨aemeasurable_const, ε, fun _ => ⟨hε, le_rfl⟩⟩) (T 0) (.const c.C.regularLaws.zero) (t 0)
  obtain ⟨y, ⟨p, l⟩, all, r⟩ := (share.and_eventually (all.and (t 0).regular)).exists
  replace all := all (r.nonneg.mono (by simp))
  simp only [Pi.zero_apply, sub_zero, integral_mul_const] at all
  have : m - M * κ ≤ d * ε := le_of_mul_le_mul_right (by nlinarith) p
  linarith

theorem exists_between : ∃ d : ℕ, ∀ {D Y X S : L.Sub Unit} {δ ε η : ℝ}, P D → c.Alg Y → c.Alg X → c.Alg S → 0 < δ → 0 ≤ ε → 0 < η →
    Controls D Y X S δ ε → ∃ U, P U ∧ exc U S ≤ d * ε + η ∧ exc X U ≤ η := by
  obtain ⟨d, h⟩ := exists_bound flow b n
  refine ⟨d, fun {D Y X S δ ε η} hD hY x s hδ hε hη control => ?_⟩
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt hη (2 * d + 2)
  have : 0 ≤ d * r := by positivity
  obtain ⟨X', x', near⟩ := Class.closure_iff.1 x r p
  obtain ⟨R, cnt, ox, os⟩ := Site.exists_large ((eventually_on X').and (eventually_on S))
  obtain ⟨g, dis⟩ := Site.exists_disjoint cnt c.σ.countable
  obtain ⟨M, big⟩ := exists_lt_nsmul p (d * ε + η)
  rw [nsmul_eq_mul] at big
  by_contra! bad
  refine (h (ε := ε + r + r) (m := d * ε + η) hD (c.C.expr_perm g x') (c.alg_perm.2 s) (On.compl (On.image ox g) dis) (On.compl (On.image os g) dis)
    hδ (by positivity) M.cast_nonneg ?_ fun U u => ?_).not_gt (by linarith)
  · filter_upwards [control.generic (sub.alg hD) hY x s (lt_add_of_pos_right ε p)] with y k v l
    rw [y.map_perm, val_perm, val_perm, Emb.excess_hom_eq]
    linarith [k v l, excess_triangle₄ (val v X') (val v X) (val v (y S)), (val v).excess_spec_le X' X, excess_le_dist₂ X' X, dist_comm X X']
  · replace bad := bad _ (sub.copious.perm g⁻¹ u)
    rw [← perm_perm_inv g U, Emb.excess_hom_eq, Emb.excess_hom_eq]
    generalize perm g⁻¹ U = V at bad
    have m := M.cast_nonneg (α := ℝ)
    obtain l | l := le_total (exc V S) (d * ε + η)
    · have : r ≤ exc X' V := by linarith [bad l, excess_triangle₄ X X' V, excess_le_dist₂ X X']
      nlinarith [exc_nonneg V S]
    · nlinarith [exc_nonneg X' V]

end Minimal

class CurveDivisors : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) : RegularDivisors L ∧ ∃ _ : MovingDivisors c, PurePlaces c

instance rationalDivisors [CoversAreCurves] [CurveDivisors] : RationalDivisors where
  out {L _ _ Θ Z _} N F lt le flow := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨_, _, _⟩ := CurveDivisors.out R.curve
    obtain ⟨ι, _, B, b, n⟩ : ∃ (ι : Type) (_ : Finite ι) (B : L.Sub ι), F B ∧ ¬Neutral B := by
      by_contra! h; exact lt.not_ge h
    let P := R.ext.above F.toClass ⊓ R.curve.Alg
    have mem {ι : Type} [Finite ι] {X : L.Sub ι} (h : F X) : P (R.ext X) := ⟨R.ext.above_self h, R.alg (le h)⟩
    have : R.curve.IsSubfield P := ⟨⟨(R.ext.closed_above F.closed).inf R.curve.closed_alg, fun g X h =>
      ⟨(Eventually.and h.1 (R.ext.eventually_dom X)).mono fun k m => k.map_perm g m.2 ▸ F.perm_mem g m.1, R.curve.alg_perm.2 h.2⟩⟩,
      fun _ _ _ h => ⟨R.ext.neutral_le_above lt.le (R.curve.C.neutral h), R.curve.alg_of_const h⟩, inf_le_right⟩
    obtain ⟨d, h⟩ := Minimal.exists_between (c := R.curve) (P := P) (fun t X h =>
      ⟨(Eventually.and h.1 (R.eventually_tr h.2 (Z.real t))).mono fun k m => m.2 ▸ flow _ t _ m.1, R.curve.alg_tr _ h.2⟩) (mem b) (mt R.ext.neutral_iff.1 n)
    have key {D Y X S δ ε η} (hD : F D) (y : N.field Y) (x : N.field X) (s : N.field S) (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
        (k : Controls D Y X S δ ε) : ∃ U, F U ∧ rk U ≤ rk S + (d * ε + η) ∧ exc X U ≤ η := by
      obtain ⟨V, v, l, l'⟩ := h (mem hD) (R.alg y) (R.alg x) (R.alg s) hδ hε hη (k.map R.ext.toFieldEmbedding)
      obtain ⟨U, u, r, e, -⟩ := R.ext.exists_near R.keeps R.swaps v.1 X
      exact ⟨U, u, by linarith [rk_le_rk_add_excess V (R.ext S), R.ext.rk_eq S], e ▸ l'⟩
    refine ⟨⟨d, fun X x η p => ?_⟩, fun ε' p => ?_⟩
    · simpa using key F.top x x N.field.bot one_pos (rk_nonneg X) p (by simp [Controls])
    obtain ⟨ε, e, small⟩ := exists_pos_mul_lt p (d + 1)
    have : 0 ≤ d * ε := by positivity
    exact ⟨ε, e, fun D Y X S hD y x s δ hδ k => (key hD y x s hδ e.le e k).imp fun U ⟨u, l, l'⟩ => ⟨u, by linarith, by linarith⟩⟩

end GaussianFoundations.Integers
