import Gln.GaussianModel.RankTwo.Square.NormalClosure.ProfilePullback
import Gln.GaussianModel.Foundations.Integers.BoxFunction.Main

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Curve.Point Lin.Sub Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {O : Θ.Over} {ι : Type} [Finite ι] {X : L.Sub ι} {u : O.Z}

variable (O) in
structure Closure where
  big : Curve L O.Z
  alg (t) : big.Alg (Θ.A t)
  off (t) : On big.σ.sitesᶜ (Θ.A t)
  tr_eq {ι : Type} [Finite ι] {X : L.Sub ι} (u) : big.Alg X → big.tr u X = O.N.act u X
  algebraic_base (t) : big.C.algebraic (fun z => Θ.A (posFlow.out z)) (O.old.A t)
  pure_of_base : ∀ᶠ y : big.Point in big.generic, ∀ v, (∀ t, val v (O.old.A t) = val v (y (O.old.A t))) → ∃ g, y.Pure v g

namespace Closure
variable (R : Closure O)

theorem tr_theta (m : u ∈ O.part.S) (t) : R.big.tr u (Θ.A t) = Θ.A (t + O.proj u) := by rw [R.tr_eq u (R.alg t), O.act_proj m]

theorem eventually_code (g) : ∀ᶠ y in R.big.generic, ∀ t, y.Dom (perm g (Θ.A t)) :=
  (R.big.eventually_dom ((R.big.alg_perm (g := g)).2 (R.alg 0))).mono fun y d t => by
    obtain ⟨u, m, rfl⟩ := O.exists_proj t
    simpa [R.tr_theta m] using y.dom_tr u d

theorem eventually_over {D : Class L} {G : Set (Equiv.Perm Site)} (l : D ≤ R.big.C.toClass) (d : D.IsCountable) (n : G.Countable) :
    ∀ᶠ y in R.big.generic, D ≤ y.Dom ∧ ∀ g ∈ G, ∀ t, y.Dom (perm g (Θ.A t)) :=
  (R.big.eventually_iff.2 ⟨D, fun _ _ _ h => R.big.alg_of_const (l h), d, fun _ => id⟩).and ((eventually_countable_ball n).2 fun g _ => R.eventually_code g)

@[simps C A] def curve : Curve L posFlow where
  C := R.big.C
  A z := Θ.A (posFlow.out z)
  bdl _ := (Θ.ht_le.choose_spec _).1
  continuous := Θ.uniformContinuous.continuous
  ht_le := Θ.ht_le.imp fun _ h _ => (h _).2
  injective := Θ.injective
  rk_translate s n g z K k := by
    obtain ⟨u, m, e⟩ := O.exists_proj (posFlow.out s)
    have a k := (R.big.alg_perm (g := g k)).2 (R.alg (posFlow.out (z k)))
    refine .trans ?_ (R.big.rk_tr u _)
    rw [PHom.map_inf _ (R.big.Alg.pi a) (R.big.alg_of_const k), PHom.map_pi _ a]
    simp [R.tr_theta m, k, e]
  σ := R.big.σ.restrict fun _ => R.big.reg_of_alg (R.alg _)
  off _ := R.off _
  exists_generic D G l d n := by
    obtain ⟨y, ⟨const, code⟩, one, normal⟩ := ((R.eventually_over l d n).and ((R.eventually_code 1).and R.big.normal)).exists
    refine ⟨fun z => y (Θ.A (posFlow.out z)), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩, frequently_ae_iff.1 ?_⟩
    · have a k := code _ (m k) (posFlow.out (z k))
      rw [← y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)), PHom.map_inf _ (y.Dom.pi a) (const k), PHom.map_pi _ a]
      simp only [y.map_perm, y.map_const (l k)]
    refine (normal.frequently O.part.isOpen.measurableSet (O.part.isOpen.measure_ne_zero _ ⟨1, one_mem _⟩)).mono fun v ⟨p, m⟩ =>
      ⟨posFlow.of (O.proj (y.offset v)), fun z => ?_⟩
    rw [(pure_of_unit p).val_eq (by simpa using one _), R.tr_theta m]; rfl

theorem alg_le : R.curve.Alg ≤ R.big.Alg := Constants.algebraic_mono fun _ => R.alg _

theorem tr_curve (m : u ∈ O.part.S) (h : R.curve.Alg X) : R.curve.tr (posFlow.of (O.proj u)) X = R.big.tr u X :=
  R.curve.alg_ext _ ((R.big.tr u).restrict R.alg_le) (fun _ k => (R.curve.tr_const k).trans (R.big.tr_const k).symm)
    (fun g t => by rw [Curve.tr_perm, Curve.tr_code]; simp [R.tr_theta m]) h

variable {R} in
structure Restricts (y : R.big.Point) (y' : R.curve.Point) : Prop where
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L.Sub ι) : y' X = y X

theorem eventually_restricts {p : R.curve.Point → Prop} (h : ∀ᶠ y in R.curve.generic, p y) : ∀ᶠ y in R.big.generic, ∃ y', Restricts y y' ∧ p y' := by
  obtain ⟨P, a, n, h⟩ := h
  obtain ⟨D, G, l, d, g, one, m⟩ := R.curve.exists_over a n
  obtain ⟨Y, gen, ne⟩ := R.curve.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := R.curve.exists_point l one gen pure
  filter_upwards [R.eventually_over l d g] with y ⟨const, code⟩
  have le : y₀.Dom ≤ y.Dom := dom ▸ y.closed.span_le.2 ⟨const, fun p => code _ p.1.2 _⟩
  exact ⟨{ y₀ with emb := y.emb.restrict le, const := y.const, map_const := y.map_const, map_perm := y.map_perm }, ⟨le, fun _ => rfl⟩,
    h _ (m.trans dom.ge)⟩

section
variable {R} {y : R.big.Point} {y' : R.curve.Point} {v : L.Place} (r : Restricts y y')
include r

theorem Restricts.pure (p : y.Pure v u) (m : u ∈ O.part.S) : y'.Pure v (posFlow.of (O.proj u)) := fun t => by
  rw [p.val_eq (r.dom (y'.dom_code t)), ← R.tr_curve m (R.curve.alg_code t), Curve.tr_code, r.apply]

theorem Restricts.mem {s} (p : y.Pure v u) (p' : y'.Pure v s) : u ∈ O.part.S := by
  obtain ⟨w, m, e⟩ := O.exists_proj (-posFlow.out s)
  refine (mul_mem_cancel_right m).1 (O.mem_of_fix fun t => ?_)
  have k : R.big.tr u (R.curve.A (posFlow.of t)) = R.curve.A (posFlow.of t * s) := by
    rw [← dist_eq_zero, ← p.dist_eq (r.dom (y'.dom_code _)) (r.dom (y'.dom_code _)), p', r.apply, dist_self]
  rw [← R.tr_eq _ (R.alg t)]; simpa [R.tr_theta m, e] using congrArg (R.big.tr w ·) k
end

theorem eventually_Ω {p : R.curve.Point → Prop} (h : ∀ᶠ y in R.curve.generic, p y) :
    ∀ᶠ y in R.big.generic, ∃ y', Restricts y y' ∧ y'.Ω .univ = y.Ω O.part.S ∧ p y' := by
  have old := R.curve.eventually_dom_separable (TopologicalSpace.isSeparable_range O.old.uniformContinuous.continuous) (Set.forall_mem_range.2 R.algebraic_base)
  filter_upwards [R.big.eventually_smul R.pure_of_base, R.eventually_restricts (h.and old)] with y k ⟨y', r, h, old⟩
  refine ⟨y', r, Set.ext fun v => ⟨fun ⟨s, _, p'⟩ => ?_, fun ⟨s, m, p⟩ => ⟨_, trivial, r.pure p m⟩⟩, h⟩
  obtain ⟨u, m, e⟩ := O.exists_proj (posFlow.out s)
  obtain ⟨g, p⟩ := k u v fun t => by rw [p'.val_eq (old _ ⟨t, rfl⟩), r.apply, y.smul_apply, ← R.tr_curve m (R.algebraic_base t), e]; rfl
  exact ⟨_, r.mem (pure_smul.1 p) p', pure_smul.1 p⟩

end Closure
end RankTwoForms.Square
