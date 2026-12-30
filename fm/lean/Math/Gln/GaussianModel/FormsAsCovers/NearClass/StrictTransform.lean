import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions
import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials

namespace FormsAsCovers.Near
open Filter Tests Tests.Sheaves Tests.Space Grand.GradedComplexes
open MvPolynomial (X)
variable {P : Type} {T : Sheaves P} {Y : Space P} {U W u : P → ℝ}

theorem exists_cone_sub_log (T : Sheaves P) (u) : ∃ c, 1 - T.shift (-u) - T.log u - T.log u ^ 2 * c ∈ T.triv := by
  have n : Ideal.Quotient.mk T.triv (1 - T.shift (-u)) ^ (2 * T.C) = 0 := by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact pow_mem_triv _
  obtain ⟨x, hx⟩ : ∃ x, Ideal.Quotient.mk T.triv (1 - T.shift (-u)) = x := ⟨_, rfl⟩
  rw [hx] at n
  have l : nilLog (1 - x) = -Ideal.Quotient.mk T.triv (T.log u) := by
    rw [(exists_logPoly _).choose_spec _ x n, Sheaves.log, todd, map_mul, ← hx]
    exact congr(-(_ * $(Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℝ T.triv) _ _)))
  obtain ⟨a, e⟩ := nilLog_spec (show IsNilpotent (1 - x - 1) by simpa using ⟨_, n⟩)
  obtain ⟨c, hc⟩ := exists_exp_eq a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨-c, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_sub, map_sub, hx, map_mul, map_pow, map_neg]
  rw [l] at e hc
  linear_combination e - hc

theorem cone_eq_op {Q} (q : T.IsThick Q) (e : T.Eff u) (n : X u ^ 2 ∈ q.null) {c χ M} (h : T.IsTest Q c χ) (m : Q M) :
    χ (T.cone u M) = T.op (X u) χ M := by
  obtain ⟨a, k⟩ := exists_cone_sub_log T u
  have := q.kernel.add_mem (q.triv_le k) (q.kernel.mul_mem_right a (show T.log u ^ 2 ∈ q.kernel by simpa [IsThick.null] using n)) h m
  rw [sub_add_cancel, map_sub] at this
  rw [← q.act_cone h.additive e m, op_X]; exact sub_eq_zero.1 this

variable (dU : U ∈ Y.Div) (dW : W ∈ Y.Div) (nU : 0 ≤ U) (nW : 0 ≤ W) (flat : Y.FlatOn {p | 0 < U p} U)
include dU dW nU nW flat

theorem res_strict : ∀ᶠ T in Y.rich, ∀ c t, T.IsTest (T.LiesOn W) c t → ∀ M, T.res (W - U ⊓ W) (T.res (U ⊓ W) t) M = T.res U (T.res W t) M := by
  have d : U ⊓ W ∈ Y.Div := by divisor
  have a : X U ∈ Y.null (U ⊓ W) := cls_eq_zero.1 (cls_flat (flat.mono fun p h => by simp_all))
  have b : X U - X (U ⊓ W) ∈ Y.null (W - U ⊓ W) := Ideal.Quotient.eq.1 (cls_congr (Y := Y) (v := U ⊓ W) fun p h => by simp at h ⊢; linarith)
  filter_upwards [eventually_div dU, eventually_div dW, eventually_div d, eventually_null a d, eventually_null b (sub_mem dW d)]
    with T dU dW d a b c t h M
  have q := T.thick_liesOn W
  have eU : T.Eff U := ⟨dU, nU⟩
  have eD : T.Eff (U ⊓ W) := ⟨d, le_inf nU nW⟩
  have eS : T.Eff (W - U ⊓ W) := ⟨sub_mem dW d, sub_nonneg.2 inf_le_right⟩
  have lD N (l : T.LiesOn (U ⊓ W) N) : T.LiesOn W N := l.mono fun _ _ => min_le_right ..
  have lS N (l : T.LiesOn (W - U ⊓ W) N) : T.LiesOn W N := l.mono fun p _ => sub_le_self _ (eD.2 p)
  have add := T.thick_top.res_add eS eD (t := T.res U t) (M := M) ((q.additive_res eU (h.additive.mono fun _ => And.left)).mono (by simp)) trivial
  rw [sub_add_cancel] at add
  rw [res_comm eU ⟨dW, nW⟩, add, T.thick_top.res_congr eD (t := T.res U t) (s := 0) (fun N _ l => ?_) trivial,
    T.thick_top.res_congr eS (t := T.res U t) (s := T.res (U ⊓ W) t) (fun N _ l => ?_) trivial]
  · simp
  · rw [q.res_eq_op eU h.additive (lS N l), q.res_eq_op eD h.additive (lS N l)]
    simpa [sub_eq_zero] using b (h.mono lS) l
  · exact (q.res_eq_op eU h.additive (lD N l)).trans (a (h.mono lD) l)

theorem res_cone_strict (band : X W ∈ Y.null W) {N : ℝ} (pos : 0 ≤ N) : ∀ᶠ T in Y.rich, ∀ c t, T.IsTest (T.LiesOn W) c t → ∀ M,
    T.res (U ⊓ W) t (T.cone (N • (W - U ⊓ W)) M) = N * T.res U (T.res W t) M := by
  have d : U ⊓ W ∈ Y.Div := by divisor
  have sq : X (N • (W - U ⊓ W)) * X (N • (W - U ⊓ W)) ∈ Y.null (U ⊓ W) := by
    refine X_mul_mem (cls_eq_zero.1 ?_)
    rw [cls_smul N, cls_sub, cls_eq_zero.2 (null_mono band fun p _ => by simp), cls_congr (v := U) fun p h => ?_,
      cls_flat (u := U) (flat.mono fun p h => by simp_all), sub_self, mul_zero]
    exact min_eq_left (not_lt.1 fun l => by simp [l.le] at h)
  filter_upwards [eventually_div dW, eventually_div d, eventually_null sq d, res_strict dU dW nU nW flat] with T dW d sq k c t h M
  have q := T.thick_liesOn (U ⊓ W)
  have eD : T.Eff (U ⊓ W) := ⟨d, le_inf nU nW⟩
  have eS : T.Eff (W - U ⊓ W) := ⟨sub_mem dW d, sub_nonneg.2 inf_le_right⟩
  have eN : T.Eff (N • (W - U ⊓ W)) := ⟨T.Div.smul_mem N eS.1, smul_nonneg pos eS.2⟩
  obtain ⟨a, s⟩ := q.exists_act (h.mono fun _ l => l.mono fun _ _ => min_le_right ..) (T.todd (U ⊓ W))
  have m := liesOn_cone eD M
  rw [← k c t h, res_comm eS eD, res_apply, T.cone_comm eD eN, cone_eq_op q eN (by rwa [pow_two]) s m, q.op_X_smul s m eS.1,
    ← q.res_eq_op eS s.additive m, res_act eS]
  rfl

end FormsAsCovers.Near
