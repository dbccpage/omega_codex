import Gln.GaussianModel.Foundations.Motives.Digit.Variables

noncomputable section
namespace GaussianFoundations.Motives
open Set Function Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n : ℕ} {I α : Type} {R : Readings L ℓ I} (M : Lead R) {K : Control ℓ I} {S : Set I} {k : (I → Fin ℓ) → α}
  {x x' : (I → Fin ℓ) → UnitAddCircle} {ε : ℝ} {γ : Gate I (Fin ℓ)}

theorem VariesOn.shift (h : VariesOn K.u x) (δ : ℝ) : VariesOn K.u (K.shift x δ) :=
  h.add (f := fun ω => ↑(δ * K.u ω)) (.map ⟨_, K.dependsOn_u⟩ fun u : ℕ => ((δ * u : ℝ) : UnitAddCircle)) fun _ _ e => by simp only [e]

theorem Lead.norm_c_le (x) : ‖M.c x‖ ≤ 1 := by
  have h := M.moment_c x .sq
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq _) (.of_forall sq_nonneg), ← norm_sq,
    ← ofReal_integral_eq_lintegral_ofReal (by exact (memLp_id_gaussianReal 2).integrable_sq) (.of_forall sq_nonneg),
    show ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 by simpa using (variance_eq_integral (μ := gaussianReal 0 1) aemeasurable_id).symm] at h
  simpa [abs_of_nonneg] using (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h

namespace Control
variable (K)

@[simp] theorem shift_zero (x) : K.shift x 0 = x := by ext; simp [shift]
@[simp] theorem shift_shift (x a b) : K.shift (K.shift x a) b = K.shift x (a + b) := by ext; simp [shift, add_mul, add_assoc]

theorem dependsOn_shift (d : DependsOn x S) (l : ↑K.digits ⊆ S) (δ) : DependsOn (K.shift x δ) S :=
  fun _ _ e => by rw [shift, shift, d e, K.dependsOn_u.mono l e]

theorem dist_shift (x a b ω) : dist (K.shift x a ω) (K.shift x b ω) ≤ |a - b| * K.U := by
  grw [shift, shift, dist_add_left, dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.norm_mk_le_norm, ← sub_mul, norm_mul, Real.norm_natCast, K.u_lt]
  simp [U]

instance [Fact (1 < ℓ)] : IsProbabilityMeasure (volume[|Icc 0 (K.U ^ 2)⁻¹]) := cond_isProbabilityMeasure_of_finite (by simp [K.U_pos.ne']) (by simp)

end Control

namespace Lead
variable [Fact (1 < ℓ)] (h : VariesOn K.u x)
include h

omit [Fact (1 < ℓ)] in
theorem converges (a) : Converges (fun a => M.c (K.shift x a)) (𝓝 a) (M.c (K.shift x a)) :=
  .of_le (Continuous.tendsto' (f := fun b => M.C * (|b - a| * K.U) ^ (3⁻¹ : ℝ)) (by fun_prop (disch := simp)) _ _ (by simp))
    (.of_forall fun b => M.d2_c_le (h.shift b).isVariable (h.shift a).isVariable (K.dist_shift x b a))

theorem random : Random volume[|Icc 0 (K.U ^ 2)⁻¹] fun a => M.c (K.shift x a) := .of_continuous (M.converges h) (.of_forall fun _ => M.norm_c_le _)

theorem neutral_mark : (M.mark K x).In (Neutral ·) := (M.random h).bary_in (isLat_class _) (closed_neutral _) (.of_forall fun _ => M.neutral_c _)
theorem mean_mark : (M.mark K x).mean = 0 := by simp [mark, (M.random h).mean_bary, M.mean_c]
theorem norm_mark_le : ‖M.mark K x‖ ≤ 1 := by simpa [mark] using (M.random h).d2_bary_le_const (b := 0) (C := 1) (by simp [M.norm_c_le])

theorem from_mark (d : DependsOn x S) (l : ↑K.digits ⊆ S) : R.From S (M.mark K x) :=
  (M.random h).bary_in (R.isLat_isMadeWithAuxDigits _) (R.closed_isMadeWithAuxDigits _) (.of_forall fun _ => M.on_c (K.dependsOn_shift d l _))

theorem mark_comp (e : ∀ ω, K.u (γ.1 ω) = K.u ω) : M.mark K (x ∘ γ.1) = R.gate γ⁻¹ • M.mark K x := by
  refine .trans (bary_congr (.of_forall fun a => ?_)) ((M.random h).bary_map (Aut.isEmb _))
  rw [← Aut.smul_flag, M.gate_c, inv_inv]; congr 1; ext; simp [Control.shift, e]

theorem digit_lemma1 (e : ∀ ω, K.u (γ.1 ω) = K.u ω) : R.gate γ • M.mark K x = M.mark K (x ∘ γ⁻¹.1) := by
  rw [M.mark_comp h fun ω => by simpa using (e (γ⁻¹.1 ω)).symm, inv_inv]

theorem moment_mark {φ} (Y : IsYoung φ) : ∫⁻ t, .ofReal (φ t) ∂(M.mark K x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 1 :=
  ((M.random h).lintegral_bary_le Y).trans ((lintegral_mono fun _ => M.moment_c _ Y).trans (by simp))

theorem d2_mark_le (h' : VariesOn K.u x') (e : ∀ ω, dist (x ω) (x' ω) ≤ ε) : d2 (M.mark K x) (M.mark K x') ≤ M.C * ε ^ (3⁻¹ : ℝ) :=
  (M.random h).d2_bary_le_of_le (M.random h') (.of_forall fun a => M.d2_c_le (h.shift a).isVariable (h'.shift a).isVariable (by simpa [Control.shift]))

theorem half_le_mark (r : Reads k n) (f : x.FactorsThrough k) (u : K.u.FactorsThrough k) : 2⁻¹ ≤ pair (M.mark K x) (R.flag k) :=
  (M.random h).le_pair_bary_of_le (.of_forall fun a => M.half_le_c r (h.shift a).isVariable fun _ _ e => by simp only [Control.shift, f e, u e])

omit h in
theorem pair_mark_nonneg (r : Reads k n) (v : VariesOn (fun ω => (K.u ω, k ω)) x) : 0 ≤ pair (M.mark K x) (R.flag k) := by
  have h : VariesOn K.u x := v.of_factors fun _ _ => congrArg Prod.fst
  refine (M.random h).le_pair_bary_of_le (.of_forall fun a => M.pair_c_nonneg r ⟨(h.shift a).1, v.2.imp fun γ e => ?_⟩)
  simp only [Prod.mk.injEq] at e; simp [Control.shift, e, add_right_comm]

variable [Infinite I]

theorem carry_mark (f : α → UnitAddCircle) (r : Reads k n) (d : DependsOn x S) (l : ↑K.digits ⊆ S) (d' : DependsOn k Sᶜ)
    (u : ∀ ω, K.u (γ.1 ω) = K.u ω) (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) :
    R.gate γ • (M.mark K x + R.flag k) = M.mark K x + R.flag k := by
  obtain ⟨A, a, s⟩ := (h.1.pair K.reads_u.1).exists_subset (dependsOn_pair d (K.dependsOn_u.mono l))
  obtain ⟨B, b, t⟩ := r.1.exists_subset d'
  have E := (R.factors (disjoint_compl_right.mono a b)).bary_add (M.random h) (.const _)
    (fun α => M.on_c (dependsOn_map s fun a => a.1 + ↑(α * a.2))) fun _ => R.from_flag r t
  rw [bary_const] at E; rw [mark, ← E, Aut.smul_flag, ← ((M.random h).add (.const _)).bary_map (Aut.isEmb _)]
  exact bary_congr (.of_forall fun a => M.carry_c f r (h.shift a).isVariable (K.dependsOn_shift d l _) d' (by simp [Control.shift, e, u, add_right_comm]))

theorem mark_add_flag (f : α → UnitAddCircle) (r : Reads k n) (d : DependsOn x S) (l : ↑K.digits ⊆ S) (d' : DependsOn k Sᶜ)
    (u : ∀ ω, K.u (γ.1 ω) = K.u ω) (e : ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + f (k ω)) :
    M.mark K (fun ω => x ω + f (k ω)) + R.flag k = M.mark K x + R.flag k := by
  rw [eq_inv_smul_iff.2 (M.carry_mark h f r d l d' u e), ← map_inv, Aut.smul_add, ← M.mark_comp h u, ← R.flag_comp_eq_gate_inv_smul r]; simp only [comp_def, e]

theorem d2_mark_c : d2 (M.mark K x) (M.c x) ≤ M.C * K.U⁻¹ ^ (3⁻¹ : ℝ) :=
  (M.random h).d2_bary_le_const <| (ae_cond_mem measurableSet_Icc).mono fun a m => M.d2_c_le (h.shift a).isVariable h.isVariable fun ω => by
    have p := K.U_pos
    have := K.dist_shift x a 0 ω
    grw [K.shift_zero, sub_zero, abs_of_nonneg m.1] at this; grw [this, m.2]; simp [field]

theorem d2_mark_shift (δ : ℝ) : d2 (M.mark K (K.shift x δ)) (M.mark K x) ≤ 2 * K.U ^ 2 * |δ| := by
  have p := K.U_pos
  simpa [mark, add_comm δ, mul_right_comm] using d2_bary_interval (M.converges h) (fun _ => M.norm_c_le _) (a := (K.U ^ 2)⁻¹) (by positivity) δ

theorem d2_mark_shifts (a b : ℝ) : d2 (M.mark K (K.shift x a)) (M.mark K (K.shift x b)) ≤ 2 * K.U ^ 2 * |a - b| := by
  simpa using M.d2_mark_shift (h.shift b) (a - b)

end Lead
end GaussianFoundations.Motives
