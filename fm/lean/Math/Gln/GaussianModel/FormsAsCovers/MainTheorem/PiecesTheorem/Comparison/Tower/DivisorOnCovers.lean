import Gln.GaussianModel.Foundations.Integers.BoxFunction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.CompatibleEquations

noncomputable section
namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Places Filter Topology MeasureTheory Graphs Curve.Point FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open Grand (Arith thetaCode)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z Y : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y}
  {R : Realisation N L'} {S : Realisation M L'} {f : Z →ₜ* Y} {ι : Type} [Finite ι]

structure IsRestrictedPoint (y : R.curve.Point) (y' : S.curve.Point) : Prop where
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L'.Sub ι) : y' X = y X
  theta (t : GaussianFoundations.Flow.line) : y'.Dom (S.base.A t)

variable (r : Maass.Legs.Restricts N M f) (ext : S.ext = R.ext) (const : S.curve.C = R.curve.C)
include r ext const

theorem eventually_compatibleModelChange {p : S.curve.Point → Prop} (h : ∀ᶠ y in S.curve.generic, p y) : ∀ᶠ y in R.curve.generic, ∃ y', IsRestrictedPoint y y' ∧ p y' := by
  obtain ⟨P, a, n, h⟩ := h.and (S.curve.eventually_dom (S.alg_theta 0))
  obtain ⟨D, G, l, d, g, one, m⟩ := S.curve.exists_over a n
  obtain ⟨_, gen, ne⟩ := S.curve.exists_generic D G l d g
  obtain ⟨v, s, pure⟩ := nonempty_of_measure_ne_zero ne
  obtain ⟨y₀, dom, -⟩ := S.curve.exists_point l one gen pure
  have := g.to_subtype
  filter_upwards [R.curve.eventually_iff.2 ⟨D, fun _ _ _ h => R.curve.alg_of_const (const ▸ l h), d, fun _ => id⟩,
    eventually_countable_forall.2 fun g : G => R.curve.eventually_dom ((R.curve.alg_perm (g := g)).2 (alg_le r ext const (S.curve.alg_code 1)))] with y has code
  have le : y₀.Dom ≤ y.Dom := dom ▸ y.closed.span_le.2 ⟨has, fun p => by
    obtain ⟨u, e⟩ := r.surjective p.2
    simpa only [R.curve.tr_perm, ← tr_eq r ext const u (S.curve.alg_code 1), Curve.tr_code, one_mul, e] using y.dom_tr u (code p.1)⟩
  specialize h { y₀ with emb := y.emb.restrict le, const := (const ▸ y.const ·), map_const := (y.map_const <| const ▸ ·), map_perm := y.map_perm } (m.trans dom.ge)
  refine ⟨_, And.symm ⟨h.1, le, fun _ => rfl, fun t => ?_⟩⟩
  simpa [S.tr_theta] using y₀.dom_tr (Y.real (GaussianFoundations.Flow.line.pos t)) h.2

theorem IsRestrictedPoint.pure {y : R.curve.Point} {y' : S.curve.Point} {v s} (h : IsRestrictedPoint y y') (p : y.Pure v s) : y'.Pure v (f s) := fun t => by
  rw [p.val_eq (h.dom (y'.dom_code t)), ← tr_eq r ext const _ (S.curve.alg_code t), Curve.tr_code, h.apply]

theorem eventually_pureTensorSpan : ∀ᶠ y in R.curve.generic, ∀ y' : S.curve.Point, IsRestrictedPoint y y' → y'.Ω .univ = y.Ω .univ := by
  filter_upwards [R.curve.eventually_smul (Box.eventually_agrees R)] with y h y' b
  refine Set.ext fun v => ⟨fun ⟨s, _, p⟩ => ?_, fun ⟨s, _, p⟩ => ⟨_, trivial, b.pure r ext const p⟩⟩
  obtain ⟨u, rfl⟩ := r.surjective s
  obtain ⟨g, p⟩ := h u v fun t => by
    rw [show R.base.A t = S.base.A t from congr($ext.symm _), p.val_eq (b.theta t), b.apply, Curve.Point.smul_apply, tr_eq r ext const _ (y'.alg (b.theta t))]
  exact ⟨_, trivial, Curve.Point.pure_smul.1 p⟩

theorem eventually_ratio : ∀ᶠ y in R.curve.generic, ∀ y' : S.curve.Point, IsRestrictedPoint y y' →
    (∀ v, 0 < y'.unit v → ∀ a, excessAtDepth S.curve.B (y' (S.curve.tr (y'.offset v) S.curve.B)) v (y'.unit v * a) = S.curve.drift S.curve.B S.curve.B a) →
    ∀ v w, 0 < y.unit v → 0 < y'.unit v → 0 < y.unit w → 0 < y'.unit w → y.unit v / y'.unit v ≤ y.unit w / y'.unit w := by
  have alg := S.curve.alg_of_expr S.curve.expr_B
  filter_upwards [R.curve.excessAt_eq_drift (alg_le r ext const alg) (alg_le r ext const alg)] with y e y' b e' v w p p' q q'
  have key {v} (p : 0 < y.unit v) (p' : 0 < y'.unit v) a : S.curve.S.s 1 (y.unit v / y'.unit v * a) = S.curve.S.γ - R.curve.drift S.curve.B S.curve.B a := by
    rw [S.curve.s_eq, inv_one, Curve.tr_one, ← e' v p', b.apply, (b.pure r ext const (pure_of_unit p)).offset_eq, tr_eq r ext const _ alg, ← mul_assoc, mul_div_cancel₀ _ p'.ne']
    simpa using e v p 1 (y.offset v) a
  obtain ⟨t, l, l'⟩ := exists_between S.curve.S.t₁_lt
  have pos := S.curve.S.q_one_pos l l'
  have h := S.curve.S.s_q_le l 1
  rw [← mul_div_cancel₀ (S.curve.S.q t 1) (div_pos p p').ne', key p p', ← key q q'] at h
  exact le_of_mul_le_mul_right ((mul_div_cancel₀ _ (div_pos p p').ne').trans_le (S.curve.S.q_le (by positivity) h)) (by positivity)

theorem eventually_same_graphs {p : S.curve.Point → Prop} (h : ∀ᶠ y in S.curve.generic, p y) :
    ∀ᶠ y in R.curve.generic, ∃ y', IsRestrictedPoint y y' ∧ p y' ∧ ∀ φ, y.graph (φ ∘ f) =ᵐ[volume] y'.graph φ := by
  let π : Motives.Onto Z Y := ⟨f, r.surjective, r.pos_eq⟩
  have alg := S.curve.alg_of_expr S.curve.expr_B
  filter_upwards [eventually_ratio r ext const, eventually_pureTensorSpan r ext const, R.curve.normal, eventually_compatibleModelChange r ext const (h.and (S.curve.normal.and (S.curve.excessAt_eq_drift alg alg)))]
    with y le same n ⟨y', b, h, n', e⟩
  replace le := le y' b fun v p a => by simpa using e v p 1 (y'.offset v) a
  have pos := same y' b ▸ n'.ae_unit_pos
  obtain ⟨w, q, q'⟩ := n.exists_place pos
  replace q' := q' ⟨_, trivial, pure_of_unit q⟩
  have key φ : y.graph (φ ∘ f) =ᵐ[volume] fun v => y.unit w / y'.unit w * y'.graph φ v := by
    filter_upwards [n.ae_unit_pos, pos] with v p p'
    by_cases m : v ∈ y.Ω .univ
    · rw [← (le v w (p m) (p' m) q q').antisymm (le w v q q' (p m) (p' m))]
      simp [Curve.Point.graph, (b.pure r ext const (pure_offset m)).offset_eq, ← mul_assoc, (p' m).ne']
    · simp [Curve.Point.graph, y.unit_eq_zero m, y'.unit_eq_zero (same y' b ▸ m)]
  obtain ⟨t, l, l'⟩ := exists_between S.curve.S.t₁_lt
  have bump := (S.curve.S.isProfile_bump l).integrable
  have one := integral_congr_ae (key (S.curve.S.bump t)).symm
  rw [integral_const_mul, n'.integral_graph bump.1, n.integral_graph (φ := S.curve.S.bump t ∘ f) (π.measurePreserving.integrable_comp_of_integrable bump).1,
    show ∫ z, (S.curve.S.bump t ∘ f) z = _ from Box.integral_comp π.measurePreserving bump, mul_eq_right₀ (S.curve.S.integral_bump_pos l l').ne'] at one
  exact ⟨y', b, h, by simpa [one] using key⟩

theorem exists_raised (e : Formula S.curve ι) : ∃ g : Formula R.curve ι, (∀ a b, g.eval (Ω := L') a b = e.eval a b) ∧
    ∀ᶠ p in R.ext.copies, g.copy p = ClassField.sqMap (F := .of M) (F' := .of N) r.le (e.copy p) := by
  have same {ι : Type} [Finite ι] {X : L'.Sub ι} (h : S.curve.Alg X) : ∀ᶠ p in R.ext.copies, back N p X = SubField.inclusion r.le (back M p X) :=
    ((incl_back R (alg_le r ext const h)).and (ext ▸ incl_back S h)).mono fun p k => (CoverField.of N).incl.isometry.injective
      (k.1.2.trans (k.2.2.symm.trans (SubField.incl_inclusion ..).symm))
  unfold Formula.copy
  induction e with
  | left X a b => exact ⟨.left X (alg_le r ext const a) b, fun _ _ => rfl, (same a).mono fun _ e => (congrArg _ e).trans (ClassField.sqMap_leg₁ ..).symm⟩
  | right X a b => exact ⟨.right X (alg_le r ext const a) b, fun _ _ => rfl, (same a).mono fun _ e => (congrArg _ e).trans (ClassField.sqMap_leg₂ ..).symm⟩
  | inf _ _ a b => obtain ⟨⟨f, a, x⟩, g, b, y⟩ := And.intro a b; exact ⟨.inf f g, by simp [a, b], (x.and y).mono fun _ e => by simp [e]⟩
  | sup _ _ a b => obtain ⟨⟨f, a, x⟩, g, b, y⟩ := And.intro a b; exact ⟨.sup f g, by simp [a, b], (x.and y).mono fun _ e => by simp [e]⟩
  | map m _ a => obtain ⟨f, a, x⟩ := a; exact ⟨.map m f, by simp [a], x.mono fun _ e => by simp [e]⟩
  | comap m _ a => obtain ⟨f, a, x⟩ := a; exact ⟨.comap m f, by simp [a], x.mono fun _ e => by simp [e]⟩
  | perm g _ a => obtain ⟨f, a, x⟩ := a; exact ⟨.perm g f, by simp [a], x.mono fun _ e => by simp [e]⟩
  | relComp _ _ a b => obtain ⟨⟨f, a, x⟩, g, b, y⟩ := And.intro a b; exact ⟨.relComp f g, by simp [a, b], (x.and y).mono fun _ e => by simp [e]⟩

theorem exists_same_formula (e : Formula S.curve (Unit ⊕ Unit)) : ∃ g : Formula R.curve (Unit ⊕ Unit), (∀ ⦃D ε⦄, e.Has D ε → g.Has (D.1 ∘ f, D.2) ε) ∧
    ∀ᶠ p in R.ext.copies, g.copy p = ClassField.sqMap (F := .of M) (F' := .of N) r.le (e.copy p) := (exists_raised r ext const e).imp fun g => .imp_left fun eval D ε h => by
  filter_upwards [eventually_same_graphs r ext const h] with y ⟨y', b, ⟨iso, first, second⟩, graph⟩
  have adj : Z.adj (D.1 ∘ f) = Y.adj D.1 ∘ f := by ext; simp [Flow.adj, Flow.exp, r.pos_eq]
  have move {φ V} {A : L'.Sub (Unit ⊕ Unit)} (h : HasDiv (y'.graph φ + V) A ε) : HasDiv (y.graph (φ ∘ f) + V) A ε :=
    (h.change (h.2.1.congr ((graph φ).symm.add .rfl))).mono (by rw [integral_eq_zero_of_ae ((graph φ).mono fun v e => by simp [e])]; simp)
  simp only [Formula.first, Formula.second, eval, b.apply, Triple.flip, adj] at iso first second ⊢
  exact ⟨iso, move first, move second⟩

end FormsAsCovers.Cover.Link
