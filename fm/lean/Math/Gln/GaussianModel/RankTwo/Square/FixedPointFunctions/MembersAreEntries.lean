import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.OrdinaryValuesCode
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Interpolation
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Integers Maass Lattices Planes AtPoint Filter Topology Real
variable {τ : Scale} {L : Lin} [World L] [HasCopies L] {W : AllFields τ L} (Y : Coordinate W) {Θ : Integers.Theta L}
  [Sheaves L] [Places L] (O : Θ.Over) (same : ∀ p, Θ.primes.div p = W.primes.div p) (g : Anchor) (m : Member)

omit [HasCopies L] [Sheaves L] [Places L] in
private theorem tendsto_count : Tendsto (Y.count g m) (cocompact Posn) (𝓝 0) :=
  ((AtPoint.tendsto_count Y _).comp (Homeomorph.subRight _).map_cocompact.le).congr fun t => (Y.count_eq g m t).symm

include O same

private theorem congruent {h} (k : 0 < h) (t) : ∀ᶠ p : RayPrime in cofinite, ∀ s : Posn,
    distAt ((h * (exp s.1 * exp t.1) * log p) • Θ.primes.div p) (Θ.tr s (Y.fn g m t)) (Θ.tr s (Y.fn g m (t + p.frob))) ≤
      √(4 * Y.C * (classDeg * h / m.scale 1) + Y.count g m t) := by
  have := m.pos 0; have := m.pos 1; have := classDeg_pos
  refine (eventually_distAt Y (m.anchor g) (h := classDeg * h / m.scale 1) (by positivity) (t - m.legRatioPosition)).mono fun p l s => ?_
  specialize l (posn (m.leg 0).log + s)
  simp only [Y.fn_eq, (mem_prob Y O same ..).2, Y.count_eq, same, smul_div_eq]
  rwa [sub_add_eq_add_sub, show classDeg * h / m.scale 1 * (exp (posn (m.leg 0).log + s).1 * _) = classDeg * (h * (exp s.1 * exp t.1)) by
    simp (disch := positivity) only [Prod.fst_add, Prod.fst_sub, m.legRatioPosition_fst, exp_add, exp_sub, exp_log, posn_apply, m.coe_leg]; field] at l

theorem isEntry_fn : IsEntry Θ (Y.fn g m) where
  mem t := Y.fn_eq g m t ▸ (mem_prob Y O same ..).1
  sites := ⟨_, Y.countable, fun _ => Y.on _⟩
  rk_eq _ := Y.rk_val _
  uniformContinuous := uniformContinuous_val Y fun h k => (near (m.anchor g) k).imp fun δ => .imp_right fun n t t' l => by
    simpa using ((m.problem_exp g t).trans (n _ _ _ ((dist_sub_right ..).trans_lt l))).trans (m.problem_exp g t').symm
  bdl _ := Y.bdl _
  low := ⟨Y.cost g m 0 + Y.cost g m 1, (Posn.eventually_ge_atTop 0).mono fun t p => by nlinarith [Y.ht_fn_le g m t, Y.cost_member_value_pos g m 0, one_le_exp p]⟩
  congruent ε e := by
    have := (Continuous.tendsto' (f := fun h => 4 * Y.C * (classDeg * h / m.scale 1)) (by fun_prop) 0 0 (by simp)).eventually_lt_const (pow_pos e 2)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h l k
    filter_upwards [(tendsto_count Y g m).eventually_le_const (sub_pos.2 l)] with t c
    exact (congruent Y O same g m k t).mono fun p l s => (l s).trans ((sqrt_le_left e.le).2 (by linarith))

omit O in
theorem hasMembers_of_taylor (Q : Square Θ) [Q.Crossings] [Q.OneOrbit] [Q.Taylor] : Q.HasMembers Y := by
  have O := Q.O
  have := classDeg_pos
  have a := isEntry_fn Y O same
  have c := Y.C_pos
  obtain ⟨K, one, mirror⟩ := Anchor.exists_size_mirror
  refine ⟨fun o => (mem_val Y O same o).1, fun t o => (mem_val Y O same o).2 t, fun g m => ⟨(a g m).isFn Q, (a g m).mem⟩, fun g m η e => ?_,
    fun g m => ⟨(a g m).uniformContinuous, ?_⟩, ?_, tendsto_count Y, 18 * Y.C * √(classDeg * K * exp 1), by positivity, fun g m t => ?_⟩
  · have low {t : Posn} {h} (l : Y.cost g m 0 + Y.cost g m 1 * exp t.1 ≤ h) : Low Θ.field η h (Y.fn g m t) :=
      ⟨_, (a g m).mem t, Y.bdl _, by simp [e.le], (Y.ht_fn_le g m t).trans l⟩
    exact ⟨(Posn.tendsto_fst_atBot.eventually ((tendsto_exp_atBot.const_mul (Y.cost g m 1)).eventually_le_const (u := η) (by simpa))).mono fun t l => low (by linarith),
      (Posn.tendsto_fst_atTop.eventually ((tendsto_exp_atTop.const_mul_atTop e).eventually_ge_atTop (Y.cost g m 0))).mono fun t l => low (by linarith)⟩
  · rw [funext (Y.count_eq g m)]; exact (uniformContinuous_count Y _).comp (uniformContinuous_id.sub uniformContinuous_const)
  · obtain ⟨C, o, H⟩ := drift_le_of_distAt Q
    refine ⟨2 * √(4 * Y.C * classDeg * C + 1), by positivity, fun g m h t k => ?_⟩
    rw [mul_assoc, ← sqrt_mul (by positivity)]
    refine H _ h t _ ((a g m).isFn Q) (.const ((a g m).mem t) le_rfl) k ((congruent Y O same g m (mul_pos o k) t).mono fun p l => ?_)
    specialize l 0
    rw [Θ.tr_zero ((a g m).mem _), Θ.tr_zero ((a g m).mem _), Prod.fst_zero, exp_zero, one_mul, mul_assoc C, mul_div_assoc, mul_div_assoc] at l
    exact l.trans (sqrt_le_sqrt (by linarith [div_pos k (m.pos 1), mul_nonneg (show 0 ≤ Y.C * classDeg * C by positivity) (Y.count_nonneg g m t)]))
  · have p := log_pos (one_lt_two.trans_le (two_le_size (m.point g)))
    simp only [Y.count_eq, sub_eq_add_neg _ m.legRatioPosition, integral_boxAt_add (count Y _), mul_assoc (18 * Y.C)]
    refine integral_count Y _ (by positivity) ?_
    grw [mirror, m.flat_anchor, max_eq_right (le_mul_of_one_le_left p.le one)]
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; simp only [mul_assoc]
    rw [mul_left_comm (exp 1), ← exp_add, ← exp_add, ← sub_eq_add_neg, Prod.fst_sub, m.legRatioPosition_fst, Member.skew]
    gcongr _ * (_ * ?_)
    exact le_mul_of_one_le_right p.le (one_le_exp (by linarith [abs_sub_abs_le_abs_sub t.1 (log (m.scale 0 / m.scale 1))]))

end RankTwoForms.Square
