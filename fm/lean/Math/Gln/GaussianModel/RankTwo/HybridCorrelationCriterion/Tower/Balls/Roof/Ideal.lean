import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.Diagonal
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.LocalProportions

namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology NS SubsystemClass Lin.Sub
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}

theorem rescale_ideal {X} (x : IsIdeal 𝓕 X) : ∀ᶠ k in 𝓕.slow, (IsIdeal (𝓕.scale k) fun n => X n ^ k n) ∧
    (divisor (𝓕.scale k) fun n => X n ^ k n) = rescale _ k (divisor 𝓕 X) := by
  filter_upwards [rescale_cls x.whole, rescale_cls x.sub,
    Varieties.Stable.tendsto_diag (c := 1) (fun m => x.tendsto.pow m) (tendsto_const_nhds.congr fun _ => by simp [x.share])] with k a b t
  have i : IsIdeal (𝓕.scale k) fun n => X n ^ k n :=
    ⟨⟨x.isOver.mono fun _ o => o.pow _, by simpa using a.1⟩, limShare_eq (by simpa using t)⟩
  exact ⟨i, by simp only [i.divisor_eq, x.divisor_eq, whole_pow, SubsystemClass.sub_pow, a.2, b.2, map_sub]⟩

theorem exists_ideal {X R} (h : 𝓕.Incl X R) (x : 𝓕.Rational X) (r : 𝓕.Rational R) :
    ∃ Y, IsIdeal 𝓕 Y ∧ (cls 𝓕 fun n => (Y n).whole) = cls 𝓕 R ∧ (cls 𝓕 fun n => (Y n).sub) = cls 𝓕 X := by
  obtain ⟨j, t, h⟩ := (slow_tendsto.and (slow_of_eventually (.of_forall fun m : ℕ => h _ (Nat.one_div_pos_of_nat (n := m))))).exists
  simp only [Sys.Incl, Filter.skolem, eventually_and] at h
  obtain ⟨Q, C, A', N, A, q, z, e, f, l, d, g⟩ := h
  replace t := Varieties.Stable.tendsto_inv t
  have r' := r.of_eventuallyEq (f.mono fun _ => Eq.symm)
  have c : ∀ᶠ n in 𝓕.𝒰, (sys (Q n) ⊥).Over (𝓕.const n) (𝓕.const n) := by
    filter_upwards [q, z] with n q z using Sys.over_sys.2 ⟨q, Class.bot _, by simpa using (rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 z)⟩
  have o : 𝓕.Over fun n => sys (C n) (A' n) := by
    filter_upwards [e, c, x.over] with n e c x using e ▸ x.mul (c.mono le_rfl (𝓕.term n).le)
  have s : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ?_ t)
    filter_upwards [f, l, g, r'.over] with n f l g o
    have p := (Sys.over_sys.1 o).2.2
    rw [← f, Sys.rank_sys, sup_comm, Hulls.exc_sup_eq_sub_of_le l] at g
    rwa [dist_comm, Real.dist_eq, one_sub_div p.ne', abs_of_nonneg (div_nonneg (sub_nonneg.2 (excess_mono₃ l le_rfl)) p.le), div_le_iff₀ p]
  have i : IsIdeal 𝓕 _ := ⟨isPart_subsystemClassMk r' ((Eventually.mono o fun _ o => (Sys.over_sys.1 o).1).and l), limShare_eq (by simpa)⟩
  have y : 𝓕.Rational fun n => sys (C n) (A n) := by simpa using i.sub
  have m : Tendsto (fun n => dist (C n ⊓ A' n) (C n ⊓ A n) / exc (C n) (A n)) 𝓕.𝒰 (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_ (by simpa only [zero_div] using t.div s one_ne_zero)
    filter_upwards [f, d, r'.over] with n f d o
    rw [Pi.div_apply, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by simpa [← f] using d) (exc_nonneg ..)
  have a := Varieties.incl_sys (.of_forall fun _ => le_rfl) y.over m <|
    tendsto_const_nhds.congr' (Eventually.mono y.over fun _ o => (div_self (Sys.over_sys.1 o).2.2.ne').symm)
  have b : 𝓕.Incl (fun n => sys (C n) (A n)) fun n => sys (C n) (A' n) := fun ε p => by
    filter_upwards [m.eventually_le_const (half_pos p), m.eventually_le_const one_half_pos, y.over] with n a b o
    rw [div_le_iff₀ (Sys.over_sys.1 o).2.2] at a b
    have : exc (C n) (A n) - exc (C n) (A' n) ≤ dist (C n ⊓ A' n) (C n ⊓ A n) := by
      simpa only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left] using (le_abs_self _).trans (abs_rk_sub_le (C n ⊓ A' n) (C n ⊓ A n))
    exact Sys.incl_sys le_rfl (by rw [dist_comm]; nlinarith) (by simpa using mul_nonneg p.le (exc_nonneg ..))
  have w := a.rational o y
  have ⟨v, v'⟩ : 𝓕.Covers X (fun n => sys (C n) (A' n)) ∧ 𝓕.Covers (fun n => sys (C n) (A' n)) X := by
    constructor <;> intro ε p <;> filter_upwards [e, c, x.over] with n e c x M m Λ l <;>
      rw [e, mul_right_comm, Sys.hull_mul_const (𝓕.term n).rich (x.top.mul m).source c l] <;> exact le_add_of_nonneg_right (by positivity)
  refine ⟨_, i, congrArg NS.mk (Varieties.cls_congr (by simpa)), congrArg NS.mk ?_⟩
  simpa using ((b.cls_le y.over w).trans (v.cls_le x w)).antisymm ((v'.cls_le w x).trans (a.cls_le o y))

end RankTwoForms.Hybrid.BallRoof
