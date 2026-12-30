import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.ImposingZeros
import Gln.GaussianModel.Foundations.CurveSquare.Profile
import Gln.GaussianModel.Foundations.Graphs.SubspaceDrift

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} {Z : Flow} {ι : Type} [Finite ι] {A B X Y : L.Sub ι} {α : Z → ℝ} {δ ε : ℝ}

theorem Mixed.normal [Ranked L] {P : Class L} {Φ} (h : Mixed P Φ) : ∃ (κ : Type) (_ : Finite κ) (A B : L.Sub κ) (f : Mat κ Unit), P A ∧ P B ∧
    ∀ (Q : Class L) (e : PartialRankEmbedding Q L), Q B → Φ (e ·) = (A ⊓ e B).map f := by
  have split {Q : Class L} {ι κ : Type} [Finite ι] [Finite κ] {B : L.Sub ι} {B' : L.Sub κ} (h : Q (B.prod B')) : Q B ∧ Q B' :=
    ⟨by simpa using Q.map (f := .fst) h, by simpa using Q.map (f := .snd) h⟩
  induction h with
  | @fixed A a => exact ⟨Unit, inferInstance, A, ⊤, 1, a, by simp⟩
  | @moved B b => exact ⟨Unit, inferInstance, ⊤, B, 1, by simpa⟩
  | inf _ _ h h' =>
    obtain ⟨κ, _, A, B, f, a, b, h⟩ := h; obtain ⟨κ', _, A', B', f', a', b', h'⟩ := h'
    refine ⟨_, inferInstance, A.prod A' ⊓ Lin.Sub.ker (f.comp .fst - f'.comp .snd), B.prod B', f.comp .fst, by in_class, by in_class, fun Q e m => ?_⟩
    dsimp only; rw [h Q e (split m).1, h' Q e (split m).2, e.map_prod (split m).1 (split m).2]
    ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, x', hx', e⟩
      exact ⟨Sum.elim x x', ⟨⟨by simpa using ⟨hx.1, hx'.1⟩, by simp [e]⟩, by simpa using ⟨hx.2, hx'.2⟩⟩, by simp⟩
    · rintro ⟨x, ⟨⟨a, k⟩, b⟩, rfl⟩
      exact ⟨⟨_, ⟨a.1, b.1⟩, by simp⟩, _, ⟨a.2, b.2⟩, .symm (by simpa [sub_eq_zero] using k)⟩
  | sup _ _ h h' =>
    obtain ⟨κ, _, A, B, f, a, b, h⟩ := h; obtain ⟨κ', _, A', B', f', a', b', h'⟩ := h'
    refine ⟨_, inferInstance, A.prod A', B.prod B', f.comp .fst + f'.comp .snd, by in_class, by in_class, fun Q e m => ?_⟩
    dsimp only; rw [h Q e (split m).1, h' Q e (split m).2, e.map_prod (split m).1 (split m).2]
    ext z; rw [Lin.Sub.mem_sup]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
      exact ⟨Sum.elim x x', ⟨by simpa using ⟨hx.1, hx'.1⟩, by simpa using ⟨hx.2, hx'.2⟩⟩, by simp⟩
    · rintro ⟨x, ⟨a, b⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨a.1, b.1⟩, rfl⟩, _, ⟨_, ⟨a.2, b.2⟩, rfl⟩, by simp⟩

theorem exists_spread {p : Z → Prop} (h : ∃ᶠ u in cocompact Z, p u) : ∃ u : ℕ → Z, (∀ n, p (u n)) ∧ Pairwise fun m n => 2 < dist (u m) (u n) := by
  obtain ⟨u, p, d⟩ := exists_seq_of_forall_finset_exists p (fun x y => 2 < dist x y) fun s _ =>
    (h.and_eventually (s.eventually_all.2 fun x _ => (tendsto_dist_left_cocompact_atTop x).eventually_gt_atTop 2)).exists
  exact ⟨u, p, fun m n h => h.lt_or_gt.elim (d m n) fun l => (d n m l).trans_eq (dist_comm ..)⟩

instance : NoncompactSpace Z := Z.isometry_real.isClosedEmbedding.noncompactSpace

variable [World L] [Sheaves L] [Places L] {J : L.Place → ℝ}

theorem lenOver_eq (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (x : Bdl X) (y : Bdl Y) : lenOver J (sheaf X) Y = excMod J X Y := by
  rw [excMod_eq i p x y, lenOver, lenMod_sheaf p y]

theorem lenOver_comm (p : 0 ≤ᵐ[volume] J) (x : Bdl X) (y : Bdl Y) (r : rk X = rk Y) : lenOver J (sheaf X) Y = lenOver J (sheaf Y) X := by
  rw [lenOver, lenOver, lenMod_sheaf p x, lenMod_sheaf p y, r, sup_comm]

variable [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

omit [RegularDivisors L] in
theorem exists_thin (p : 0 < δ) : ∃ α : Z → ℝ, Thin δ 1 α ∧ 0 < mass α := by
  refine ⟨(Metric.closedBall 1 δ).indicator fun _ => δ, ⟨.const measurableSet_closedBall Metric.isBounded_closedBall p.le,
    fun _ => Set.indicator_apply_le' (fun _ => le_rfl) fun _ => p.le, Set.mem_of_indicator_ne_zero⟩, ?_⟩
  rw [mass, integral_indicator_const _ measurableSet_closedBall]
  exact mul_pos (ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ p).ne' measure_closedBall_lt_top.ne) p

omit [RegularDivisors L] in
theorem scattered (y : c.Point) (h : ∀ {σ}, α σ ≠ 0 → dist σ 1 ≤ 1) {u : ℕ → Z} (d : Pairwise fun m n => 2 < dist (u m) (u n)) :
    Scattered fun n => y.graph (Z.shift (u n) α) := fun m n e => .of_forall fun v => by
  by_contra! z
  have k {n} (z : y.graph (Z.shift (u n) α) v ≠ 0) : dist (y.offset v) (u n) ≤ 1 := by
    rw [← dist_mul_right _ _ (u n)⁻¹, mul_inv_cancel]; exact h (right_ne_zero_of_mul z)
  linarith [d e, k z.1, k z.2, dist_triangle_left (u m) (u n) (y.offset v)]

omit [RegularDivisors L] in
theorem hasManyDisjointDivisors_sheaves : HasManyDisjointDivisors c.CurveSheaves := fun t p => by
  obtain ⟨y, f⟩ := (Curve.fine (c := c)).exists
  obtain ⟨α, thin, m⟩ := exists_thin (Z := Z) one_pos
  obtain ⟨u, -, d⟩ := exists_spread (Z := Z) (p := fun _ => True) (.of_forall fun _ => trivial)
  have q n := (thin.1.smul (div_pos p m).le).shift (u n)
  refine ⟨_, scattered c y (α := (t / mass α) • α) (fun z => thin.3 (right_ne_zero_of_mul z)) d, fun n => ⟨?_, f.regular (q n)⟩⟩
  rw [f.integral_graph (q n).2.1, ← mass, mass_shift, mass_smul]; field_simp

theorem still (a : c.Alg A) (hε : 0 < ε) : ∃ δ > 0, ∀ α, Thin δ 1 α → ∀ᶠ y : c.Point in c.generic, ∀ u,
    excMod (y.graph (Z.shift u α)) A (y (c.tr u A)) ≤ ε * mass α := by
  obtain ⟨δ, p, h⟩ := c.exists_drift_le a hε
  refine ⟨δ / 2, half_pos p, fun α thin => ?_⟩
  filter_upwards [Curve.fine, c.eventually_smul (c.excMod_graph_le a a thin.1 fun σ z =>
    h _ (by rw [← dist_inv_inv, inv_inv, inv_one]; linarith [thin.3 z.ne']) _ (by linarith [thin.2 σ]))] with y f k u
  rw [← excMod_congr (f.graph_shift u α)]; exact k u

theorem eventually_abs_exc_tr_sub_le (a : c.Alg A) (k : Bdl A) (b : c.Alg B) (hε : 0 < ε) :
    ∀ᶠ y : c.Point in c.generic, ∀ᶠ u in cocompact Z, |exc A (c.tr u B) - exc A (y B)| ≤ 2 * ε := by
  obtain ⟨δ, p, h⟩ := still c a hε
  obtain ⟨α, thin, m⟩ := exists_thin (Z := Z) (lt_min p one_pos)
  filter_upwards [Curve.fine, h α (thin.mono (min_le_left ..)), c.eventually_dom a, c.eventually_dom b] with y f h da db
  have q := thin.1.shift
  have i u := f.integrable_graph (q u).2; have pos u := y.ae_graph_nonneg (q u)
  have deg u : ∫ v, y.graph (Z.shift u α) v = mass α := (f.integral_graph (q u).2.1).trans (mass_shift u)
  replace h u := (lenOver_eq (i u) (pos u) k (y.isBundle_point_apply _)).trans_le (h u)
  have e u : lenOver (y.graph (Z.shift u⁻¹ α)) (sheaf (y (c.tr u⁻¹ A))) (y B) = mass α * exc A (c.tr u B) := by
    rw [← (c.tr u⁻¹).exc_apply_apply a (c.alg_tr u b), c.tr_tr, mul_inv_cancel, c.tr_one, ← y.emb.exc_apply_apply (y.dom_tr _ da) db, lenOver,
      ← sheaf_sup (y.neutral _) (y.neutral _), lenMod_sheaf (pos _) (y.isBundle_point_apply _), lenMod_sheaf (pos _) (Bdl.sup (y.isBundle_point_apply _) (y.isBundle_point_apply _)), deg, exc]; ring
  have up u : exc A (c.tr u B) - exc A (y B) ≤ ε := by
    have t := lenOver_triangle (i u⁻¹) (sheaf (y (c.tr u⁻¹ A))) A (y B)
    rw [e, lenOver_comm (pos _) (y.isBundle_point_apply _) k (by rw [y.emb.rk_eq (y.dom_tr _ da), c.rk_tr]), lenOver_eq (i _) (pos _) k (y.isBundle_point_apply B)] at t
    exact le_of_mul_le_mul_left (by linarith [h u⁻¹, deg _ ▸ excMod_le_exc_mul_integral (i u⁻¹) (pos _) A (y B)]) m
  suffices ∀ᶠ u in cocompact Z, -(2 * ε) ≤ exc A (c.tr u B) - exc A (y B) from this.mono fun u h => abs_le.2 ⟨h, by linarith [up u]⟩
  by_contra! bad
  obtain ⟨u, bad, d⟩ := exists_spread bad
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos m hε) (ht A + ht (y B))
  have := sum_integral_mul_excess_le_height (scattered c y (thin.mono (min_le_right ..)).3 (u := fun n => (u n)⁻¹) (by simpa using d)) (fun _ => i _) (fun _ => pos _)
    (.range n) (sheaf A) (y.isBundle_point_apply B)
  simp only [deg, sat_sheaf k, height_sheaf k] at this
  refine big.not_ge (le_trans ?_ this)
  nth_rw 1 [← Finset.card_range n]
  exact Finset.card_nsmul_le_sum _ _ _ fun j _ => by
    nlinarith [lenOver_triangle (i (u j)⁻¹) (sheaf A) (y (c.tr (u j)⁻¹ A)) (y B), e (u j), h (u j)⁻¹, bad j]

theorem distant_inf (a : c.Alg A) (b : c.Alg B) :
    ∀ᶠ y : c.Point in c.generic, Tendsto (fun u => rk (A ⊓ c.tr u B)) (cocompact Z) (𝓝 (rk (A ⊓ y B))) := by
  have p (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  choose X x near using fun n => Metric.mem_closure_iff.1 a _ (p n)
  filter_upwards [eventually_countable_forall.2 fun n => eventually_abs_exc_tr_sub_le c (c.alg_of_expr (x n)) (c.isBundle_of_expr (x n)) b (p n)] with y h
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos hε three_pos)
  filter_upwards [h n] with u h
  have := near n
  rw [dist_eq_excess_add_excess] at this; rw [abs_le] at h; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [excess_eq_rank_sub_rank_inf₂ A (y B), excess_eq_rank_sub_rank_inf₂ A (c.tr u B), excess_triangle₄ A (X n) (y B), excess_triangle₄ A (X n) (c.tr u B),
    excess_triangle₄ (X n) A (y B), excess_triangle₄ (X n) A (c.tr u B), h.1, h.2]

theorem distant {Φ} (h : Mixed c.Alg Φ) :
    ∀ᶠ y : c.Point in c.generic, Tendsto (fun u => rk (Φ fun X => c.tr u X)) (cocompact Z) (𝓝 (rk (Φ fun X => y X))) := by
  obtain ⟨κ, _, A, B, f, a, b, e⟩ := h.normal
  filter_upwards [distant_inf c a b, distant_inf c (A := A ⊓ Lin.Sub.ker f) (by in_class) b, c.eventually_dom b] with y t t' d
  have r X : rk ((A ⊓ X).map f) = rk (A ⊓ X) - rk (A ⊓ Lin.Sub.ker f ⊓ X) := by rw [inf_right_comm]; linarith [rk_exact f (A ⊓ X)]
  simpa only [e _ (c.tr _) b, e _ y.emb d, r] using t.sub t'

end GaussianFoundations.Rules
