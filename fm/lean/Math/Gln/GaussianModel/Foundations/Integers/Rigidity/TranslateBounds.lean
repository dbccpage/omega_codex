import Gln.GaussianModel.Foundations.Curve.PurePlaces
import Gln.GaussianModel.Foundations.Curve.GenericPointExistence

namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ι : Type} [Finite ι] {X : L.Sub ι}

theorem exists_ht_le (h : c.Expr X) : ∃ C, ∀ u, ht (c.tr u X) ≤ C * Z.exp u := by
  have bdl {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) u := c.isBundle_of_expr (c.expr_tr u h)
  refine Class.adjoin_induction (p := fun X => ∃ C, ∀ u, ht (c.tr u X) ≤ C * Z.exp u) h (fun X k => ⟨0, by simp [k, (c.C.neutral k).2]⟩)
    (fun p => ?_) (fun X Y a b ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun u => ?_⟩) (fun f X a => .imp fun C h u => ?_) fun f X a => .imp fun C h u => ?_
  · obtain ⟨C, h⟩ := c.ht_le
    exact ⟨C * Z.exp p.2, fun u => by simpa [ht_perm, mul_assoc] using h (p.2 * u)⟩
  · grw [(c.tr u).map_inf (c.alg_of_expr a) (c.alg_of_expr b), ht_inf_le (bdl a u) (bdl b u), h, k, add_mul]
  · grw [(c.tr u).map_map f (c.alg_of_expr a), ht_map_le f (bdl a u), h]
  · grw [(c.tr u).map_comap f (c.alg_of_expr a), ht_comap_le f (bdl a u), h]

theorem const_of_fixed (h : c.Alg X) (e : ∀ ξ, c.tr (Z.real ξ) X = X) : c.C X := by
  have n : Neutral X := neutral_iff_le.2 <| bdl_and_height_le_of_approximation fun ε p => by
    obtain ⟨B, m : c.Expr B, l⟩ := Metric.mem_closure_iff.1 h ε p
    obtain ⟨C, k⟩ := exists_ht_le m
    obtain ⟨ξ, s⟩ := ((Real.tendsto_exp_atBot.const_mul C).eventually_le_const (u := ε) (by simpa)).exists
    refine ⟨_, c.isBundle_of_expr (c.expr_tr (Z.real ξ) m), ?_, (k _).trans (by simpa)⟩
    rw [← e ξ, (c.tr _).dist_eq (c.alg_of_expr m) h, dist_comm]; exact l.le
  obtain ⟨y, ne, d⟩ := (c.frequently_pure.and_eventually (c.eventually_dom h)).exists
  obtain ⟨v, s, -, p⟩ := nonempty_of_measure_ne_zero ne
  have l := (Places.val v).rk_eq (X ⊔ y (c.tr s X))
  rw [Places.val_sup v n (y.neutral _), p.val_eq d, sup_idem, Spec.rk_eq] at l
  rw [eq_of_le_of_rk_le (excess_eq_zero₂.1 (sub_eq_zero.2 l.symm)) (by simp [d])]; exact y.const _

end GaussianFoundations.Integers.Rigid
