import Gln.GaussianModel.Foundations.MovingDivisors.Basic
import Gln.GaussianModel.Foundations.MovingDivisors.Sheaf
import Gln.GaussianModel.Foundations.Curve.PurePlaces

namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Curve Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {B : L.Sub ι} {δ η : ℝ}

theorem ht_tr_le (h : c.Expr B) : ∃ C, ∀ z, ht (c.tr z B) ≤ C * Z.exp z := by
  have b {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) z := c.isBundle_of_expr (c.expr_tr z h)
  refine Class.adjoin_induction (p := fun B => ∃ C, ∀ z, ht (c.tr z B) ≤ C * Z.exp z) h (fun X k => ⟨0, by simp [k, c.C.ht_eq k]⟩) (fun p => ?_)
    (fun X Y x y ⟨C, h⟩ ⟨C', h'⟩ => ⟨C + C', fun z => ?_⟩) (fun f X x => .imp fun C h z => ?_) fun f X x => .imp fun C h z => ?_
  · obtain ⟨C, h⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun z => by simpa [ht_perm, mul_assoc] using h (p.2 * z)⟩
  · rw [PHom.map_inf _ (c.alg_of_expr x) (c.alg_of_expr y)]; linarith [ht_inf_le (b x z) (b y z), h z, h' z]
  · rw [PHom.map_map _ _ (c.alg_of_expr x)]; exact (ht_map_le f (b x z)).trans (h z)
  · rw [PHom.map_comap _ _ (c.alg_of_expr x)]; exact (ht_comap_le f (b x z)).trans (h z)

theorem no_return (a : c.Alg B) (n : ¬Neutral B) (h : 0 < η) : ∃ δ > 0, ∀ s u, dist (c.tr s B) (c.tr u B) ≤ δ → Z.pos u - Z.pos s < η := by
  contrapose! n
  refine neutral_iff_le.2 (bdl_and_height_le_of_approximation fun ε e => ?_)
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 a _ (half_pos e)
  obtain ⟨C, b⟩ := ht_tr_le y
  obtain ⟨t, low⟩ := eventually_atBot.1 ((Real.tendsto_exp_atBot.const_mul C).eventually_le_const (u := 0 + ε) (by simpa))
  obtain ⟨k, l⟩ := exists_lt_nsmul h (-t)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (half_pos e) k
  obtain ⟨s, u, near, far⟩ := n δ p
  rw [c.dist_tr] at near
  have pow (k : ℕ) : dist (c.tr ((s * u⁻¹) ^ k) Y) B ≤ ε / 2 + k * δ := by
    induction k with
    | zero => simpa [dist_comm] using d.le
    | succ k ih =>
      grw [dist_triangle _ (c.tr (s * u⁻¹) B), near, pow_succ, ← c.tr_tr, PartialRankEmbedding.dist_eq _ (c.alg_tr _ (c.alg_of_expr y)) a, ih]
      push_cast; linarith
  refine ⟨_, c.isBundle_of_expr (c.expr_tr _ y), (pow k).trans (by linarith), (b _).trans (low _ ?_)⟩
  simp [Z.pos_mul] at l ⊢; nlinarith [k.cast_nonneg (α := ℝ)]

variable [MovingDivisors c] {P : Class L} [sub : c.IsSubfield P]

theorem exists_cut (a : c.Alg B) (n : ¬Neutral B) (h : 0 < δ) : ∃ ρ > 0, ∃ C, ∀ z u, P (c.tr (z * u) B) → ∃ J, c.MovingDivIn P J ∧
    ∀ᶠ y : c.Point in c.generic, ∫ v, J y v ≤ C * Z.exp z ∧ ∀ᵐ v, (v ∈ y.Ω (ball u ρ) → 0 < J y v) ∧
      (0 < J y v → dist (val v (c.tr z B)) (val v (y (c.tr (z * u) B))) ≤ δ) := by
  obtain ⟨γ, g, gap⟩ := Metric.isOpen_iff.1 (closed_neutral ι).isOpen_compl B n
  obtain ⟨r, p, small⟩ := exists_pos_mul_lt (lt_min g h) 8
  rw [lt_min_iff] at small
  obtain ⟨Y, (e : c.Expr Y), d⟩ := Class.closure_iff.1 a r p
  obtain ⟨C, ht⟩ := ht_tr_le e
  obtain ⟨ρ, hρ, cont⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr B) r p
  refine ⟨ρ, hρ, C / r, fun z u m => ?_⟩
  rw [← (c.tr z).dist_eq a (c.alg_of_expr e), dist_eq_excess_add_excess] at d
  have d₁ := exc_nonneg (c.tr z B) (c.tr z Y); have d₂ := exc_nonneg (c.tr z Y) (c.tr z B)
  replace e := c.expr_tr z e
  have b := c.isBundle_of_expr e
  let F (y : c.Point) := sheaf (c.tr z Y) ⊔ sheaf (y (c.tr (z * u) B))
  have mov : c.MovingIn P F := .sup (.const (c.C.sheaves_sheaf (c.C.regular_of_expr e))) (.value m)
  have ck {y : c.Point} (dom : y.Dom B) : r ≤ Nat.card ι - rk B - 2 * r - sheafCorank (F y) := by
    have far : γ ≤ dist B (y (c.tr (z * u) B)) := not_lt.1 fun l => gap (mem_ball'.2 l) (y.neutral _)
    have rank : rk (y (c.tr (z * u) B)) = rk B := by simp [dom]
    have : sheafCorank (F y) = Nat.card ι - rk B - exc (c.tr z Y) (y (c.tr (z * u) B)) := by simp [F, sheafCorank, exc, b, dom]
    rw [← c.dist_tr_const z _ (y.const _), dist_eq_two_mul_excess, rank, c.rk_tr] at far
    linarith [excess_triangle₄ (c.tr z B) (c.tr z Y) (y (c.tr (z * u) B))]
  have lt {y : c.Point} (dom : y.Dom B) := sub_pos.1 (p.trans_le (ck dom))
  refine ⟨_, mov.quantile ((c.eventually_dom a).mono fun _ => lt), (c.eventually_dom a).mono fun y dom => ⟨?_, ?_⟩⟩
  · have : height (F y) - hid (F y) ≤ C * Z.exp z :=
      (sub_le_self _ (hiddenDegree_nonneg _)).trans ((height_sup_le ..).trans (by simpa [b, (y.neutral _).2] using ht z))
    rw [div_mul_eq_mul_div]
    exact (integral_quantile_le (lt dom)).trans (div_le_div₀ ((ht_nonneg b).trans (ht z)) this p (ck dom))
  filter_upwards [ae_lt_quantile_iff (F y), ae_tail_zero (F y)] with v q t
  have rank : rk (val v (y (c.tr (z * u) B))) = rk (val v (c.tr z B)) := by simp [dom]
  have : share (F y) v = Nat.card ι - rk B - exc (val v (c.tr z Y)) (val v (y (c.tr (z * u) B))) := by simp [F, share, exc, b, dom]
  rw [q _ (lt dom) 0 le_rfl, t, this]
  refine ⟨fun ⟨s, i, pure⟩ => ?_, fun l => ?_⟩
  · have := excess_le_dist₂ (val v (c.tr z B)) (val v (y (c.tr (z * u) B)))
    rw [pure.dist_eq (y.dom_tr _ dom) (y.dom_tr _ dom), c.tr_tr] at this
    linarith [cont ((dist_mul_left z s u).trans_lt i), (val v).excess_spec_le (c.tr z Y) (c.tr z B),
      excess_triangle₄ (val v (c.tr z Y)) (val v (c.tr z B)) (val v (y (c.tr (z * u) B)))]
  · rw [dist_eq_two_mul_excess]
    linarith [(val v).excess_spec_le (c.tr z B) (c.tr z Y), excess_triangle₄ (val v (c.tr z B)) (val v (c.tr z Y)) (val v (y (c.tr (z * u) B)))]

theorem exists_share [RegularDivisors L] [PurePlaces c] {I : Set Z} {J} (i : I ∈ 𝓝 1) (j : c.MovingDivIn P J)
    (h : ∀ᶠ y in c.generic, ∀ᵐ v, v ∈ y.Ω I → 0 < J y v) :
    ∃ d : ℕ, ∃ᶠ y in c.generic, 0 < ∫ v in y.Ω I, J y v ∧ ∫ v, J y v ≤ d * ∫ v in y.Ω I, J y v := by
  by_contra! bad
  obtain ⟨D, S, p, -, s, pure⟩ := exists_pure (c := c) i
  obtain ⟨y, bad, h, r, e, pure, z⟩ := ((eventually_countable_forall.2 bad).and <| h.and <| j.regular.and <| D.mass_eq.and <|
    Eventually.and (pure.mono s) Div.coe_zero).exists
  suffices p : 0 < ∫ v in y.Ω I, J y v from
    (exists_lt_nsmul p (∫ v, J y v)).elim fun d l => (bad d p).not_gt (by simpa using l)
  refine (integral_nonneg_of_ae (ae_restrict_of_ae r.nonneg)).lt_of_ne' fun k => p.ne' (e ▸ integral_eq_zero_of_ae ?_)
  filter_upwards [ae_imp_of_ae_restrict ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae r.nonneg) r.integrable.restrict).1 k), h, pure, z]
    with v k h pure z using (pure fun m => (h m).ne' (k m)).trans z

end GaussianFoundations.Integers.Minimal
