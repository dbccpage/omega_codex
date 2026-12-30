import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Curve.PurePlaces
import Gln.GaussianModel.Foundations.Ultralimits.Sites
import Gln.GaussianModel.Foundations.Galois.Conjugate

namespace GaussianFoundations.Integers.Box
open Lin.Sub Places Filter Topology Galois MeasureTheory TopologicalSpace GaussianFoundations.Flow
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')
  {ι : Type} [Finite ι] {B : L.Sub ι}

theorem base_le : R.base.Alg ≤ R.curve.Alg := R.base.alg_le R.curve.closed_alg (fun _ _ _ => R.curve.alg_of_const) (by simp [R.alg_theta])

theorem tr_base {X : L'.Sub ι} (h : R.base.Alg X) (u) : R.base.tr (Z.toLine u) X = R.curve.tr u X :=
  R.base.alg_ext _ ((R.curve.tr u).restrict (base_le R)) (fun _ k => (R.base.tr_const k).trans (R.curve.tr_const k).symm)
    (fun g t => by rw [Curve.tr_perm, Curve.tr_code]; simp [R.tr_theta]) h

theorem base_alg (h : Θ.field B) : R.base.Alg (R.ext B) :=
  (fieldOf_le (F := .preimage R.ext.toFieldEmbedding ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), fun t => R.base.alg_code (line.real t)⟩ h

variable {R} in
structure Restricts (y : R.curve.Point) (y' : R.base.Point) : Prop where
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L'.Sub ι) : y' X = y X

theorem eventually_restricts {p : R.base.Point → Prop} (h : ∀ᶠ y in R.base.generic, p y) : ∀ᶠ y in R.curve.generic, ∃ y', Restricts y y' ∧ p y' := by
  obtain ⟨P, a, n, h⟩ := h
  obtain ⟨D, G, l, d, g, one, m⟩ := R.base.exists_over a n
  obtain ⟨Y, gen, ne⟩ := R.base.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := R.base.exists_point l one gen pure
  have := g.to_subtype
  filter_upwards [R.curve.eventually_iff.2 ⟨D, fun _ _ _ h => R.curve.alg_of_const (l h), d, fun _ => id⟩,
    eventually_countable_forall.2 fun g : G => R.curve.eventually_dom ((R.curve.alg_perm (g := g)).2 (R.alg_theta 0))] with y const code
  have le : y₀.Dom ≤ y.Dom := dom ▸ y.closed.span_le.2
    ⟨const, fun p => by simpa [R.tr_theta] using y.dom_tr (Z.real (line.pos p.2)) (code p.1)⟩
  exact ⟨{ y₀ with emb := y.emb.restrict le, const := y.const, map_const := y.map_const, map_perm := y.map_perm }, ⟨le, fun _ => rfl⟩,
    h _ (m.trans dom.ge)⟩

variable {R} in
theorem Restricts.pure {y : R.curve.Point} {y' v s} (r : Restricts y y') (p : y.Pure v s) : y'.Pure v (Z.toLine s) := fun t => by
  rw [p.val_eq (r.dom (y'.dom_code t)), ← tr_base R (R.base.alg_code t), Curve.tr_code, r.apply]

theorem exists_test (h : N.field B) {ε : ℝ} (e : 0 < ε) : ∃ (κ : Type) (_ : Finite κ) (C : L'.Sub κ), R.base.Alg C ∧
    ∀ᶠ y : R.curve.Point in R.curve.generic, ∀ v, val v C = val v (y C) →
      ∃ g : Z.ker, dist (val v (R.ext B)) (val v (y (R.curve.tr g (R.ext B)))) < ε := by
  classical
  obtain ⟨B, rfl⟩ := N.field.exists_incl h
  obtain ⟨δ, pos, κ, _, C, fixed, roots⟩ := N.galExt.action.continuous_roots B e
  refine ⟨κ, ‹_›, R.ext (N.field.incl C), base_alg R (N.galExt.fixed_action.le fixed), ?_⟩
  by_contra! bad
  choose y k dom using fun s : Finset R.curve.Alg.Members =>
    (bad.and_eventually ((eventually_all_finset s).2 fun X _ => R.curve.eventually_dom X.2.2)).exists
  choose v same far using k
  let 𝒰 : Ultrafilter (Finset R.curve.Alg.Members) := .of atTop
  have d {ι : Type} [Finite ι] {X : L'.Sub ι} (a : R.curve.Alg X) : ∀ᶠ s in 𝒰, (y s).Dom X := Ultrafilter.of_le _ <|
    (eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι), R.curve.Alg.reindex a⟩}).mono fun s m =>
      (Class.reindex_iff _).1 (dom s _ (Finset.singleton_subset_iff.1 m))
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun s => Fib (v s))
  have a {ι : Type} [Finite ι] (X : L'.Sub ι) : Families.supported _ fun s => val (v s) X :=
    (exists_on X).imp fun _ o => ⟨o.1, fun _ => on_val _ o.2⟩
  have b {ι : Type} [Finite ι] (X : L'.Sub ι) : Families.supported _ fun s => val (v s) (y s X) :=
    (exists_on X).imp fun _ o => ⟨o.1, fun s => on_val _ ((y s).on o.2)⟩
  let φ : PartialFieldEmb R.field Ω := {
    toFun X := Λ.lim fun s => val (v s) (y s X)
    map_inf h h' := (Λ.lim_congr (b _) (Families.inf _ (b _) (b _)) (by
      filter_upwards [d h, d h'] with s h h' using by simp [h, h', val_inf])).trans (Λ.lim_inf (b _) (b _))
    map_map f _ h := (Λ.lim_congr (b _) (Families.map _ (b _)) ((d h).mono fun s h => by simp [h, val_map])).trans (Λ.lim_map f (b _))
    map_comap f _ h := (Λ.lim_congr (b _) (Families.comap _ (b _)) ((d h).mono fun s h => by simp [h, val_comap])).trans (Λ.lim_comap f (b _))
    rk_eq h := tendsto_nhds_unique (Λ.tendsto_rk (b _)) (tendsto_nhds_of_eventually_eq ((d h).mono fun s h => by simp [h]))
    map_perm g X _ := by simp [Curve.Point.map_perm, val_perm, b] }
  let i := R.ext.toFieldEmbedding.comp N.field.incl
  obtain ⟨g, near⟩ := roots (φ.comp (R.ext.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => R.alg).toSitedFieldEmbedding.toPoint
    (Point.after ⟨Λ.limSpec (fun s => val (v s)) a, by simp [val_perm, a]⟩ i)
    ((dist_eq_zero.2 (congrArg Λ.lim (funext same))).trans_le pos.le)
  refine near.not_ge (ge_of_tendsto' (Λ.tendsto_dist (a (i B)) (b (i (N.galExt.action g B)))) fun s => ?_)
  simpa [i, R.tr_ext h] using far s g

def Agrees (y : R.curve.Point) (v : L'.Place) : Prop := ∀ t, val v (R.base.A t) = val v (y (R.base.A t))

theorem eventually_conjugate (h : N.field B) :
    ∀ᶠ y in R.curve.generic, ∀ v, Agrees R y v → ∃ g : Z.ker, val v (y (R.curve.tr g (R.ext B))) = val v (R.ext B) := by
  choose κ _ C alg near using fun n : ℕ => exists_test R h (n.one_div_pos_of_nat (α := ℝ))
  filter_upwards [eventually_countable_forall.2 near, R.curve.eventually_dom (R.alg h),
    eventually_restricts R (eventually_countable_forall.2 fun n => R.base.eventually_dom (alg n))] with y near d ⟨y', r, dom⟩ v a
  have p : y'.Pure v 1 := fun t => by rw [a t, r.apply, mul_one]
  have c : Continuous fun g : Z.ker => val v (y (R.curve.tr g (R.ext B))) := (val v).continuous.comp ((y.continuous_tr d).comp continuous_subtype_val)
  exact (isCompact_range c).isClosed.closure_subset (Metric.mem_closure_range_iff_nat.2 fun n =>
    near n v (by rw [p.val_eq (dom n), Curve.tr_one, r.apply]))

theorem eventually_agrees : ∀ᶠ y in R.curve.generic, ∀ v, Agrees R y v → ∃ g, y.Pure v g := by
  obtain ⟨A, m, e⟩ := R.code
  filter_upwards [eventually_countable_forall.2 fun s : Finset ℕ =>
    eventually_conjugate R (N.field.pi fun n : s => N.act.mem (denseSeq Z n) m)] with y h v a
  have c := (val v).continuous.comp y.continuous_code
  obtain ⟨g, k⟩ := CompactSpace.iInter_nonempty (t := fun n => {g : Z.ker | val v (y (R.curve.A (denseSeq Z n * g))) = val v (R.curve.A (denseSeq Z n))})
    (fun n => isClosed_eq (c.comp (by fun_prop)) continuous_const) fun s => (h s v a).imp fun g k => by
      simpa [← e, funext_iff] using k
  exact ⟨g, fun z => (denseRange_denseSeq Z).induction_on z (isClosed_eq (by fun_prop) (c.comp (by fun_prop))) fun n => (Set.mem_iInter.1 k n).symm⟩

theorem eventually_Ω : ∀ᶠ y in R.curve.generic, ∀ y', Restricts y y' → y'.Ω .univ = y.Ω .univ := by
  filter_upwards [R.curve.eventually_smul (eventually_agrees R)] with y h y' r
  refine Set.ext fun v => ⟨fun ⟨s, _, p⟩ => ?_, fun ⟨s, _, p⟩ => ⟨_, trivial, r.pure p⟩⟩
  obtain ⟨u, rfl⟩ := Z.toLine.surjective s
  obtain ⟨g, p⟩ := h u v fun t => by rw [p t, r.apply, Curve.Point.smul_apply, ← tr_base R (R.base.alg_code t), Curve.tr_code]
  exact ⟨_, trivial, Curve.Point.pure_smul.1 p⟩

end GaussianFoundations.Integers.Box
