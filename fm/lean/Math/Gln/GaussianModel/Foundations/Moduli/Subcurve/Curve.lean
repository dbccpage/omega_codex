import Gln.GaussianModel.Foundations.Moduli.Defs
import Gln.GaussianModel.Foundations.CurveSquare.Main

noncomputable section
namespace GaussianFoundations.Moduli.Subcurve
open Lin.Sub Filter Topology Set Sheaf Places Graphs MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

structure Seed (c : Curve L Z) where
  B : L.Sub Unit
  alg : c.Alg B
  bdl : Bdl B
  off : On c.σ.sitesᶜ B
  injective : Function.Injective fun z => c.tr z B

namespace Seed
variable {c : Curve L Z} (b : Seed c) {X Y : L.Sub ι} {φ ψ : Z → ℝ} {J : L.Place → ℝ}

theorem alg_copy (g z) : c.Alg (perm g (c.tr z b.B)) := c.alg_perm.2 (c.alg_tr z b.alg)

theorem eventually_dom {D : Class L} {G : Set (Equiv.Perm Site)} (l : D ≤ c.C.toClass) (n : D.IsCountable) (n' : G.Countable) :
    ∀ᶠ y in c.generic, y.Dom b.B ∧ D ≤ y.Dom ∧ ∀ g ∈ G, ∀ z, y.Dom (perm g (c.tr z b.B)) :=
  (c.eventually_dom b.alg).and <| .and (c.eventually_iff.2 ⟨D, fun _ _ _ h => c.alg_of_const (l h), n, fun _ => id⟩) <|
    (eventually_countable_ball n').2 fun g _ => (c.eventually_dom (b.alg_copy g 1)).mono fun y h z => by simpa using y.dom_tr z h

def curve : Curve L Z where
  C := c.C
  A z := c.tr z b.B
  bdl z := (c.bundle_translate_and_height b.alg b.bdl z).1
  continuous := c.continuous_tr _
  ht_le := ⟨ht b.B, fun z => by rw [(c.bundle_translate_and_height b.alg b.bdl z).2, mul_comm]⟩
  injective := b.injective
  rk_translate u n g z K k := by
    have a i := b.alg_copy (g i) (z i)
    refine .trans ?_ (c.rk_tr u _)
    rw [(c.tr u).map_inf (c.Alg.pi a) (c.alg_of_const k), (c.tr u).map_pi a]; simp [k]
  σ := c.σ.restrict fun z => c.reg_of_alg (c.alg_tr z b.alg)
  off z := c.on_tr z b.off
  exists_generic D G l n n' := by
    obtain ⟨y, pure, d, const, copy⟩ := (c.frequently_pure.and_eventually (b.eventually_dom l n n')).exists
    refine ⟨fun z => y (c.tr z b.B), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩,
      fun h => pure (measure_mono_null (by rintro v ⟨s, -, p⟩; exact ⟨s, fun z => p.val_tr z d⟩) h)⟩
    have a i := copy _ (m i) (z i)
    refine .trans ?_ (y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)))
    rw [y.emb.map_inf (y.Dom.pi a) (const k), y.emb.map_pi a]; simp [l k]

theorem alg_le : b.curve.Alg ≤ c.Alg := Constants.algebraic_mono fun z => c.alg_tr z b.alg

theorem tr_eq (u) (h : b.curve.Alg X) : b.curve.tr u X = c.tr u X :=
  b.curve.alg_ext (b.curve.tr u) ((c.tr u).restrict b.alg_le) (fun _ h => (b.curve.tr_const h).trans (c.tr_const h).symm)
    (fun g z => by rw [b.curve.tr_perm, b.curve.tr_code]; exact ((c.tr_perm ..).trans (congrArg _ (c.tr_tr ..))).symm) h

theorem regular (h : b.curve.Regular J) : c.Regular J :=
  h.imp fun _ h => ⟨fun n => Constants.sheaves_mono (fun z => c.reg_of_alg (c.alg_tr z b.alg)) (h.1 n), h.2⟩

theorem van_eq (h : b.curve.Regular J) (k) : b.curve.σ.van k J = c.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom b.curve.σ h countable_empty
  have := tendsto_nhds_unique (b.curve.σ.vanLaws.tendsto d t k)
    (c.σ.vanLaws.tendsto (fun n => ⟨Constants.sheaves_mono (fun z => c.reg_of_alg (c.alg_tr z b.alg)) (d n).1, (d n).2⟩) t k)
  ext x; simpa using SetLike.ext_iff.1 this fun p => x p.1

structure Over (y : c.Point) (y' : b.curve.Point) : Prop where
  fine : y.Fine
  fine' : y'.Fine
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L.Sub ι) : y' X = y X
  pure {v s} : y.Pure v s → y'.Pure v s

theorem exists_over {p : c.Point → Prop} {p' : b.curve.Point → Prop} (h : ∀ᶠ y in c.generic, p y) (h' : ∀ᶠ y in b.curve.generic, p' y) :
    ∃ y y', b.Over y y' ∧ p y ∧ p' y' := by
  obtain ⟨P, a, n, h'⟩ := b.curve.eventually_iff.1 (Curve.fine.and h')
  obtain ⟨D, G, l, n, n', one, le⟩ := b.curve.exists_over a n
  obtain ⟨y, fine, h, d, const, copy⟩ := (Curve.fine.and (h.and (b.eventually_dom l n n'))).exists
  have closed : (b.curve.Over D G).Closed := Class.closed_span _ _
  have dom : b.curve.Over D G ≤ y.Dom := y.closed.span_le.2 ⟨const, fun p => copy _ p.1.2 _⟩
  have alg : b.curve.Over D G ≤ b.curve.Alg := b.curve.closed_alg.span_le.2 ⟨fun _ _ _ h => b.curve.alg_of_const (l h), by simp⟩
  have self {g} (m : g ∈ G) z : b.curve.Over D G (perm g (b.curve.A z)) :=
    Class.span_self D (fun p : G × Z => perm p.1.1 (b.curve.A p.2)) (⟨g, m⟩, z)
  let y' : b.curve.Point :=
    { Dom := b.curve.Over D G
      emb := y.emb.restrict dom
      closed := closed
      dom_code z := by simpa using self one z
      dom_tr u X h := (((b.curve.tr u).closed_preimage b.curve.closed_alg closed).span_le.2
        ⟨fun _ _ _ h => ⟨b.curve.alg_of_const (l h), by simpa [l h] using Class.le_span _ _ h⟩,
          fun p => ⟨alg (self p.1.2 _), by simpa using self p.1.2 _⟩⟩ h).2
      dom_le k const code := k.span_le.2 ⟨fun _ _ _ h => const ⟨Class.le_span _ _ h, l h⟩, fun p => code _ _ (self p.1.2 _)⟩
      const := y.const
      map_const := y.map_const
      map_perm := y.map_perm }
  exact ⟨y, y', ⟨fine, (h' y' le).1, dom, fun _ => rfl, fun p z => p.val_tr z d⟩, h, (h' y' le).2⟩

theorem _root_.GaussianFoundations.Moduli.Subcurve.exists_drift_pos (c : Curve L Z) : ∃ a, 0 < c.drift c.B c.B a := by
  by_contra! h
  have l := c.S.t₁_lt
  have m : c.S.t₁ < (c.S.t₁ + c.S.γ) / 2 := by linarith
  refine lt_irrefl _ ((c.S.lt_q_iff (σ := 1) m (c.S.q_nonneg _ 1)).2 ?_)
  rw [Curve.s_eq, inv_one, c.tr_one]; linarith [h (c.S.q ((c.S.t₁ + c.S.γ) / 2) 1)]

theorem _root_.GaussianFoundations.Moduli.Subcurve.le_of_drift (c : Curve L Z) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (e : ∀ a, c.drift c.B c.B (a / r) = c.drift c.B c.B (a / s)) : s ≤ r := by
  by_contra! l
  obtain ⟨a, pos⟩ := exists_drift_pos c
  have alg := c.alg_of_expr c.expr_B
  obtain ⟨δ, p, small⟩ := c.exists_drift_le alg (half_pos pos)
  have all (n : ℕ) : c.drift c.B c.B ((r / s) ^ n * a) = c.drift c.B c.B a := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih]; convert (e ((r / s) ^ n * a * r)).symm using 2; exacts [by ring, by field_simp]
  obtain ⟨n, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hs).2 l)).mul_const a).eventually_le_const
    (by simpa using p)).exists
  have := small 1 (by simpa) _ h
  rw [c.tr_one, all] at this; linarith

theorem exists_ratio : ∃ ρ > 0, ∀ {p : c.Point → Prop} {p' : b.curve.Point → Prop}, (∀ᶠ y in c.generic, p y) → (∀ᶠ y in b.curve.generic, p' y) →
    ∃ y y', b.Over y y' ∧ (∀ᵐ v, 0 < y.unit v → y'.unit v = ρ * y.unit v) ∧ p y ∧ p' y' := by
  let X := b.curve.B
  have a : b.curve.Alg X := b.curve.alg_of_expr b.curve.expr_B
  let R ρ := 0 < ρ ∧ ∀ t, b.curve.drift X X (t / ρ) = c.drift X X t
  have key {p : c.Point → Prop} {p' : b.curve.Point → Prop} (h : ∀ᶠ y in c.generic, p y) (h' : ∀ᶠ y in b.curve.generic, p' y) :
      ∃ y y', b.Over y y' ∧ (∀ᵐ v, 0 < y.unit v → R (y'.unit v / y.unit v)) ∧ p y ∧ p' y' := by
    obtain ⟨y, y', o, ⟨e, h⟩, e', h'⟩ := b.exists_over ((c.eventually_drift (b.alg_le a) (b.alg_le a)).and h) ((b.curve.eventually_drift a a).and h')
    refine ⟨y, y', o, o.fine'.ae_unit_pos.mono fun v pos u => ?_, h, h'⟩
    have pure := o.pure (Curve.Point.pure_of_unit u)
    replace pos := pos ⟨_, trivial, pure⟩
    refine ⟨by positivity, fun t => ?_⟩
    replace e := e v u 1 (y.offset v) t
    replace e' := e' v pos 1 (y.offset v) (t / (y'.unit v / y.unit v))
    simp only [pure.offset_eq, one_mul, mul_inv_cancel, inv_one, Curve.tr_one, Z.exp_one, o.apply] at e e'
    rw [← e, ← e', b.tr_eq _ a]; congr 1; field_simp
  obtain ⟨y, y', o, h, -⟩ := key (eventually_true _) (eventually_true _)
  obtain ⟨v, u, r⟩ := o.fine.exists_place h
  replace r := r u
  refine ⟨_, r.1, fun h h' => ?_⟩
  obtain ⟨x, x', o, e, h⟩ := key h h'
  refine ⟨x, x', o, e.mono fun w s u => (div_eq_iff u.ne').1 ?_, h⟩
  have e t := (r.2 t).trans ((s u).2 t).symm
  exact (le_of_drift _ r.1 (s u).1 e).antisymm (le_of_drift _ (s u).1 r.1 fun t => (e t).symm)

def ratio : ℝ := b.exists_ratio.choose

theorem ratio_pos : 0 < b.ratio := b.exists_ratio.choose_spec.1

structure Pair (y : c.Point) (y' : b.curve.Point) : Prop extends b.Over y y' where
  unit : ∀ᵐ v, y.unit v = 0 ∨ y'.offset v = y.offset v ∧ y'.unit v = b.ratio * y.unit v

theorem exists_pair {p : c.Point → Prop} {p' : b.curve.Point → Prop} (h : ∀ᶠ y in c.generic, p y) (h' : ∀ᶠ y in b.curve.generic, p' y) :
    ∃ y y', b.Pair y y' ∧ p y ∧ p' y' := by
  obtain ⟨y, y', o, e, h⟩ := b.exists_ratio.choose_spec.2 h h'
  exact ⟨y, y', ⟨o, e.mono fun v e => (y.unit_nonneg v).eq_or_lt'.imp_right fun u => ⟨(o.pure (Curve.Point.pure_of_unit u)).offset_eq, e u⟩⟩, h⟩

namespace Pair
variable {b} {y : c.Point} {y' : b.curve.Point} (o : b.Pair y y')
include o

theorem apply_K (p : IsProfile φ) (k) : y (b.curve.K k φ) = c.σ.van k (y'.graph φ) := by
  rw [← o.apply, o.fine'.apply_K p, b.van_eq (o.fine'.regular p)]

theorem graph_inf (p : IsProfile φ) (l : b.ratio • φ ≤ ψ) : y'.graph φ ⊓ y.graph ψ =ᵐ[volume] y.graph (b.ratio • φ) := by
  filter_upwards [o.unit]
  rintro v (z | ⟨e, u⟩)
  · simpa [Curve.Point.graph, z] using y'.graph_nonneg p v
  · have : y'.graph φ v = y.graph (b.ratio • φ) v := by simp only [Curve.Point.graph, e, u, Pi.smul_apply, smul_eq_mul]; ring
    simpa [this] using y.graph_mono l v

theorem vanishes (p : IsProfile φ) (h : b.curve.Alg X) (h' : b.curve.Alg Y) (z : excMod (y.graph (b.ratio • φ)) X Y ≤ 0) :
    excMod (y'.graph φ) X Y ≤ 0 := by
  obtain ⟨G, k, -, e⟩ := o.fine'.exists_local h h'
  replace e v := e v 1
  simp only [Curve.tr_one, Z.exp_one, one_mul] at e
  have m : AEStronglyMeasurable fun σ => G (σ, φ σ) := k.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk p.2.1)
  have new : excMod (y'.graph φ) X Y = ∫ σ, G (σ, φ σ) := .trans (integral_congr_ae (.of_forall fun v => e v _)) (o.fine'.integral_graph m)
  refine nonpos_of_mul_nonpos_right (le_of_eq_of_le ?_ z) b.ratio_pos
  rw [new, ← o.fine.integral_graph m, ← integral_const_mul]
  refine integral_congr_ae (o.unit.mono ?_)
  rintro v (z | ⟨s, u⟩)
  · simp [Curve.Point.graph, z]
  · have := e v (φ (y.offset v))
    simp only [s, u, Curve.Point.graph, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← mul_assoc, ← this]; congr 1; ring

end Pair

theorem K_le (p : IsProfile φ) (k) : b.curve.K k φ ≤ c.K k (b.ratio • φ) := by
  obtain ⟨y, y', o, -⟩ := b.exists_pair (eventually_true _) (eventually_true _)
  have q := p.smul b.ratio_pos.le
  rw [← y.emb.le_iff (o.dom (o.fine'.dom_K p k)) (o.fine.dom_K q k), o.apply_K p, o.fine.apply_K q]
  exact c.σ.van_anti (o.fine.regular q) (b.regular (o.fine'.regular p)) ((o.graph_inf p le_rfl).symm.trans_le (.of_forall fun _ => inf_le_left)) k

theorem K_sup (p : IsProfile φ) (p' : IsProfile ψ) (l : b.ratio • φ ≤ ψ) {k : ℕ} (wide : (∫ σ, φ σ) + ∫ σ, ψ σ ≤ k) :
    b.curve.K k φ ⊔ c.K k ψ = c.K k (b.ratio • φ) := by
  obtain ⟨y, y', o, -⟩ := b.exists_pair (eventually_true _) (eventually_true _)
  have q := p.smul b.ratio_pos.le
  refine eq_of_le_of_rk_le (sup_le (b.K_le p k) (c.K_anti q p' l k)) ?_
  have d := o.dom (o.fine'.dom_K p k)
  have d' := o.fine.dom_K p' k
  have i := o.fine'.integrable_graph p.2
  have i' := o.fine.integrable_graph p'.2
  have deg := integral_add (i.inf i') (i.sup i')
  rw [integral_congr_ae (o.graph_inf p l), o.fine.integral_graph q.2.1] at deg
  conv_lhs at deg => simp only [Pi.inf_apply, Pi.sup_apply, min_add_max]
  rw [integral_add i i', o.fine'.integral_graph p.2.1, o.fine.integral_graph p'.2.1] at deg
  have e := rk_sup_add_inf (b.curve.K k φ) (c.K k ψ)
  have m₁ : 0 ≤ ∫ σ, φ σ := integral_nonneg p.1
  have m₂ : 0 ≤ ∫ σ, (b.ratio • φ) σ := integral_nonneg q.1
  have m₃ := integral_mono q.2 p'.2 l
  rw [← y.emb.rk_eq (y.Dom.inf d d'), y.emb.map_inf d d', o.apply_K p, o.fine.apply_K p',
    ← c.σ.vanLaws.sup (b.regular (o.fine'.regular p)) (o.fine.regular p'),
    c.σ.vanLaws.rk_eq (c.C.regularLaws.sup (b.regular (o.fine'.regular p)) (o.fine.regular p')), b.curve.rk_K p, c.rk_K p',
    max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)] at e
  rw [c.rk_K q]; exact max_le (by linarith) (rk_nonneg _)

end Seed
end GaussianFoundations.Moduli.Subcurve
