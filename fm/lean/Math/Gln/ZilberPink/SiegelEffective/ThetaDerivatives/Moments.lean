import Gln.ZilberPink.SiegelEffective.ThetaStatements
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries.LatticeExponentialSum
import Gln.ZilberPink.Siegel.AxSchanuel.ThetaModel.ThetaSeries.SymmetricMatrix

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.P.M
open SiegelZilberPink Matrix Complex Filter Topology SiegelZilberPink.AxSchanuelOnArc.LatticeExpSum SiegelZilberPink.AxSchanuelOnArc.SymMatrix
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords HS thetaFirstMoment thT M0a)
variable {g : ℕ}

abbrev cv (u : Fin g → ℝ) : ComplexVec g := fun i => u i
theorem norm_cv_le (u : Fin g → ℝ) : ‖cv u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by simpa using norm_le_pi_norm u i
theorem isExpGrowthTestFunction_of_norm_le {F : ComplexVec g → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ u, ‖F (cv u)‖ ≤ A * Real.exp (B * ‖u‖)) : IsExpGrowthTestFunction F :=
  ⟨A + B, fun u => (h u).trans (by gcongr <;> linarith)⟩
theorem exists_norm_le_exp_of_isExpGrowthTestFunction {F : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖F (cv u)‖ ≤ C * Real.exp (C * ‖u‖) :=
  let ⟨C, h⟩ := h; ⟨C, by simpa using (norm_nonneg _).trans (h 0), h⟩
theorem dot_le (w : ComplexVec g) (u : Fin g → ℝ) : ‖cv u ⬝ᵥ w‖ ≤ g * ‖w‖ * ‖u‖ :=
  (norm_dotProduct_le _ _).trans (by rw [mul_assoc, mul_comm ‖w‖]; gcongr; exact norm_cv_le u)
theorem t_const (z : ℂ) : IsExpGrowthTestFunction fun _ : ComplexVec g => z := isExpGrowthTestFunction_of_norm_le (norm_nonneg z) le_rfl fun u => by simp
theorem t_dot (w : ComplexVec g) : IsExpGrowthTestFunction fun u => u ⬝ᵥ w := isExpGrowthTestFunction_of_norm_le (B := g * ‖w‖) zero_le_one (by positivity) fun u =>
  (dot_le w u).trans (by linarith [Real.add_one_le_exp (g * ‖w‖ * ‖u‖)])
theorem t_exp {f : ComplexVec g → ℂ} (w : ComplexVec g) (h : ∀ u, ‖f u‖ ≤ ‖u ⬝ᵥ w‖) : IsExpGrowthTestFunction fun u => exp (f u) :=
  isExpGrowthTestFunction_of_norm_le (B := g * ‖w‖) zero_le_one (by positivity) fun u => by
    rw [one_mul]; exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h _).trans (dot_le w u)))
theorem t_add {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : IsExpGrowthTestFunction (F + F') := by
  obtain ⟨C, c, h⟩ := exists_norm_le_exp_of_isExpGrowthTestFunction h
  obtain ⟨C', c', h'⟩ := exists_norm_le_exp_of_isExpGrowthTestFunction h'
  refine isExpGrowthTestFunction_of_norm_le (A := C + C') (B := C + C') (by positivity) (by positivity) fun u => (norm_add_le _ _).trans ?_
  rw [add_mul C]
  exact add_le_add ((h u).trans (by gcongr; linarith)) ((h' u).trans (by gcongr; linarith))
theorem t_mul {F F' : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (h' : IsExpGrowthTestFunction F') : IsExpGrowthTestFunction (F * F') := by
  obtain ⟨C, c, h⟩ := exists_norm_le_exp_of_isExpGrowthTestFunction h
  obtain ⟨C', c', h'⟩ := exists_norm_le_exp_of_isExpGrowthTestFunction h'
  refine isExpGrowthTestFunction_of_norm_le (A := C * C') (B := C + C') (by positivity) (by positivity) fun u => ?_
  rw [Pi.mul_apply, norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h u) (h' u) (norm_nonneg _) (by positivity)
theorem t_pow {F : ComplexVec g → ℂ} (h : IsExpGrowthTestFunction F) (k : ℕ) : IsExpGrowthTestFunction fun u => F u ^ k := by
  induction k with
  | zero => simpa using t_const 1
  | succ k ih => simp only [pow_succ]; exact t_mul ih h

theorem gs {Λ : ℕ} (hΛ : 0 < Λ) (a : Fin g → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : Summable fun n : Fin g → ℤ =>
    Real.exp (C * ‖fun j => a j + Λ * n j‖ - ε * ‖fun j => a j + Λ * n j‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    ((summable_prod_of_summable_int (fun _ => (Real.exp_pos _).le) (summable_exp_neg_mul_abs one_pos) g).mul_left
      (Real.exp ((C + g) ^ 2 / (4 * ε) + g * ‖a‖)))
  rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
  set u : Fin g → ℝ := fun j => a j + Λ * n j
  have k : ∀ j, -(‖u‖ + ‖a‖) ≤ -(1 * |(n j : ℝ)|) := fun j => by
    have e : |(Λ : ℝ) * n j| ≤ |u j| + |a j| := by simpa [u] using abs_sub (u j) (a j)
    have := norm_le_pi_norm u j
    have := norm_le_pi_norm a j
    rw [abs_mul, Nat.abs_cast] at e
    simp only [Real.norm_eq_abs] at *
    nlinarith [abs_nonneg (n j : ℝ)]
  have s := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => k j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  have q : (C + g) * ‖u‖ - ε * ‖u‖ ^ 2 ≤ (C + g) ^ 2 / (4 * ε) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (C + g - 2 * ε * ‖u‖)]
  nlinarith

def ql (u : ComplexVec g) : SymmetricCoordinateSpace g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v => Real.pi * I * (u ⬝ᵥ sym v *ᵥ u)
    map_add' := fun e e' => by simp only [sym_add, add_mulVec, dotProduct_add, mul_add]
    map_smul' := fun c e => by simp only [sym_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem coordinate_linear_map_apply (u : ComplexVec g) (v : SymmetricCoordinateSpace g) : ql u v = Real.pi * I * (u ⬝ᵥ sym v *ᵥ u) := rfl
theorem norm_ql_cv_le (u : Fin g → ℝ) : ‖ql (cv u)‖ ≤ Real.pi * (g ^ 2 * ‖u‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [coordinate_linear_map_apply, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
  gcongr
  calc _ ≤ g * ‖sym e *ᵥ cv u‖ * ‖u‖ := dot_le _ u
    _ ≤ g * (g * (‖e‖ * ‖u‖)) * ‖u‖ := by gcongr; exact (norm_sym_mulVec_le _ _).trans (by gcongr; exact norm_cv_le u)
    _ = _ := by ring

section
variable (Λ : ℕ) (a b : Fin g → ℝ)
abbrev uu (n : Fin g → ℤ) : Fin g → ℝ := fun j => a j + Λ * n j
theorem sm_eq_tsum (F : ComplexVec g → ℂ) (v : SymmetricCoordinateSpace g) : sm Λ a b F v =
    ∑' n, F (cv (uu Λ a n)) * ex (cv (uu Λ a n) ⬝ᵥ cv b) * exp (ql (cv (uu Λ a n)) v) := by
  refine tsum_congr fun n => ?_
  have : (fun j => (a j : ℂ) + Λ * n j) = cv (uu Λ a n) := by funext j; simp [cv, uu]
  simp only [this, ex, coordinate_linear_map_apply, mul_assoc (F _), ← exp_add]
  congr 2; ring
variable {Λ} (hΛ : 0 < Λ)
include hΛ
theorem maj {F : ComplexVec g → ℂ} (hF : IsExpGrowthTestFunction F) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) : ∃ r > 0, Summable fun n =>
    ‖F (cv (uu Λ a n)) * ex (cv (uu Λ a n) ⬝ᵥ cv b)‖ * Real.exp ((ql (cv (uu Λ a n)) v).re + r * ‖ql (cv (uu Λ a n))‖) := by
  obtain ⟨m, hm, hY⟩ := exists_pos_mul_sq_le_of_posDef hv.2
  obtain ⟨C, c, hF⟩ := exists_norm_le_exp_of_isExpGrowthTestFunction hF
  have p := Real.pi_pos
  refine ⟨m / (2 * (g ^ 2 + 1)), by positivity, Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((gs hΛ a C (ε := Real.pi * m / 2) (by positivity)).mul_left C)⟩
  generalize hu : uu Λ a n = u
  rw [show (fun j => a j + Λ * n j) = u from hu]
  have e1 : ‖ex (cv u ⬝ᵥ cv b)‖ = 1 := by rw [ex, norm_exp]; simp [dotProduct]
  have e2 : (ql (cv u) v).re = -(Real.pi * (u ⬝ᵥ (sym v).map im *ᵥ u)) := by
    rw [coordinate_linear_map_apply]; simp [dotProduct, mulVec]
  have e3 : m / (2 * (g ^ 2 + 1)) * ‖ql (cv u)‖ ≤ Real.pi * m / 2 * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_ql_cv_le u) hm.le, mul_nonneg (mul_pos p hm).le (sq_nonneg ‖u‖)]
  rw [norm_mul, e1, mul_one, e2, sub_eq_add_neg, Real.exp_add (C * _), ← mul_assoc]
  refine mul_le_mul (hF u) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hY u) p.le]
theorem summable_norm_thetaTerm₃ {F : ComplexVec g → ℂ} (hF : IsExpGrowthTestFunction F) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) : Summable fun n =>
    ‖F (cv (uu Λ a n)) * ex (cv (uu Λ a n) ⬝ᵥ cv b) * exp (ql (cv (uu Λ a n)) v)‖ := by
  obtain ⟨r, hr, h⟩ := maj a b hΛ hF hv
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
  rw [norm_mul, norm_exp]; gcongr; exact le_add_of_nonneg_right (by positivity)
theorem isHeatFunctional_thetaSum (h0 : M0a) : IsHeatFunctional (sm Λ a b) where
  add F F' h h' v hv := by
    simp only [sm_eq_tsum, Pi.add_apply, add_mul]
    exact (summable_norm_thetaTerm₃ a b hΛ h hv).of_norm.tsum_add (summable_norm_thetaTerm₃ a b hΛ h' hv).of_norm
  smul z F v := by simp only [sm_eq_tsum, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  an F h v hv := by
    obtain ⟨r, hr, s⟩ := maj a b hΛ h hv
    rw [funext (sm_eq_tsum Λ a b F)]; exact (h0 _ _ _ _ v r hr s).1
  heatEquation F h v hv Δ := by
    obtain ⟨r, hr, s⟩ := maj a b hΛ h hv
    rw [funext (sm_eq_tsum Λ a b F), ← ((h0 _ _ _ _ v r hr s).2 Δ).tsum_eq, sm_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [coordinate_linear_map_apply _ Δ]; ring
  gen w k v hv x := by
    let c := fun n => (cv (uu Λ a n) ⬝ᵥ w) ^ k * ex (cv (uu Λ a n) ⬝ᵥ cv b) * exp (ql (cv (uu Λ a n)) v)
    let ℓ := fun n => ContinuousLinearMap.mul ℂ ℂ (cv (uu Λ a n) ⬝ᵥ w)
    obtain ⟨k1, k2⟩ := h0 ℂ _ c ℓ x 1 one_pos ((summable_norm_thetaTerm₃ a b hΛ (t_mul (t_mul (t_pow (t_dot w) k) (t_exp (x • w) fun _ => le_rfl))
      (t_exp (f := fun u => (‖u ⬝ᵥ w‖ : ℝ)) w fun _ => by simp)) hv).congr fun n => by
        simp only [c, ℓ, Pi.mul_apply, norm_mul, norm_exp, Real.exp_add, ContinuousLinearMap.opNorm_mul_apply, one_mul,
          ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, ofReal_re, mul_comm x]
        ring)
    have e : (fun x : ℂ => sm Λ a b (fun u => (u ⬝ᵥ w) ^ k * exp (u ⬝ᵥ x • w)) v) = fun y => ∑' n, c n * exp (ℓ n y) := by
      funext y; rw [sm_eq_tsum]
      exact tsum_congr fun n => by
        simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm y]; ring
    rw [e]
    refine k1.differentiableAt.hasDerivAt.congr_deriv ?_
    rw [sm_eq_tsum, deriv, ← (k2 1).tsum_eq]
    exact tsum_congr fun n => by
      simp only [c, ℓ, ContinuousLinearMap.mul_apply', dotProduct_smul, smul_eq_mul, mul_comm x]; ring
end

theorem fnl_const_mul {μ : (ComplexVec g → ℂ) → SymmetricCoordinateSpace g → ℂ} (f : IsHeatFunctional μ) (z : ℂ) : IsHeatFunctional fun F v => z * μ F v where
  add F F' h h' v hv := by rw [f.add F F' h h' v hv, mul_add]
  smul y F v := by rw [f.smul]; ring
  an F h v hv := analyticAt_const.fun_mul (f.an F h v hv)
  heatEquation F h v hv Δ := by
    rw [fderiv_const_mul (f.an F h v hv).differentiableAt, ContinuousLinearMap.smul_apply, f.heatEquation F h v hv, smul_eq_mul]; ring
  gen w k v hv x := (f.gen w k v hv x).const_mul z

theorem weightedThetaChar_eq_tsum (M : ℕ) (c : LevelCharacteristic g M) (F : ComplexVec g → ℂ) (v : SymmetricCoordinateSpace g) : WeightedThetaChar M c F v = ∑' n : Fin g → ℤ,
    F (fun j => n j - ((c (.inr j) : ℕ) : ℂ) / M) * thT (sym v) (fun i => ((c i : ℕ) : ℂ) / M) n := by
  rw [WeightedThetaChar, sm, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = fun j => (n j : ℂ) - ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; push_cast; ring
  simp only [this, thT, ex]
  rw [mul_left_comm, ← exp_add]
  congr 2
  have : (fun j => ((c (.inr j) : ℕ) : ℂ) / M) ⬝ᵥ (fun j => ((c (.inl j) : ℕ) : ℂ) / M) =
      (∑ j, ((c (.inr j) : ℕ) : ℂ) * (c (.inl j) : ℕ)) / M ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; push_cast; ring

theorem continuous_yy (i j : Fin g) : Continuous fun v : SymmetricCoordinateSpace g => yy v i j := by
  simp only [yy, sym, of_apply]; split_ifs <;> fun_prop
theorem yy_linear_combination (i j : Fin g) (a b : ℝ) (x y : SymmetricCoordinateSpace g) : yy (a • x + b • y) i j = a * yy x i j + b * yy y i j := by
  simp only [yy, sym, of_apply]; split_ifs <;> simp
theorem dotProduct_im_sym_mulVec_eq_sum (v : SymmetricCoordinateSpace g) (m : Fin g → ℝ) : m ⬝ᵥ (sym v).map im *ᵥ m = ∑ i, ∑ j, m i * m j * yy v i j := by
  simp only [dotProduct, mulVec, map_apply, yy, Finset.mul_sum, mul_assoc, mul_comm (m _) (im _)]

theorem gaussianMomentCalculus_of (h0 : M0a) : GaussianMomentCalculus := by
  intro g
  have n0 : (0 : ℝ) < nn g := by unfold nn; positivity
  refine ⟨t_const, fun w => ⟨t_dot w, t_exp w fun _ => le_rfl⟩, fun F F' h h' => ⟨t_add h h', t_mul h h'⟩, ?_, ?_, ?_,
    fun Λ a b h => isHeatFunctional_thetaSum a b h h0, fun M c v => ⟨fnl_const_mul (isHeatFunctional_thetaSum _ _ one_pos h0) _, ?_, fun j => weightedThetaChar_eq_tsum M c _ v⟩⟩
  · rintro v ⟨h1, -, h3, -⟩
    refine ⟨sym_isSymm v, PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
    · exact isHermitian_iff_isSymm.2 ((sym_isSymm v).map _)
    · refine (mul_pos_iff_of_pos_left n0).1 ?_
      exact lt_of_le_of_lt (Finset.sum_nonneg fun i _ =>
        mul_nonneg ((mul_pos_iff_of_pos_left n0).1 (zero_lt_one.trans (h1 i))).le (sq_nonneg _)) (h3 m hm)
  · have c := continuous_yy (g := g)
    refine isOpen_iff_mem_nhds.2 fun v ⟨h1, h2, h3, h4⟩ => ?_
    have k : ∀ᶠ u in 𝓝 v, ∀ m ∈ Metric.sphere (0 : Fin g → ℝ) 1,
        ∑ i, yy u i i * m i ^ 2 < nn g * ∑ i, ∑ j, m i * m j * yy u i j :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun m hm =>
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
          rw [← dotProduct_im_sym_mulVec_eq_sum]; exact h3 m (ne_zero_of_mem_unit_sphere ⟨m, hm⟩))
    filter_upwards [k, eventually_all.2 fun i => ContinuousAt.eventually_lt (f := fun _ => (1 : ℝ))
        (g := fun u => nn g * yy u i i) (by fun_prop) (by fun_prop) (h1 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ContinuousAt.eventually_lt (f := fun u => |yy u i j|)
        (g := fun u => nn g * yy u i i) (by fun_prop) (by fun_prop) (h2 i j),
      eventually_all.2 fun p => ContinuousAt.eventually_lt (f := fun u : SymmetricCoordinateSpace g => |(u p).re|) (g := fun _ => (2 : ℝ))
        (Continuous.continuousAt (by fun_prop)) (by fun_prop) (h4 p)] with u k k1 k2 k4
    refine ⟨k1, k2, fun m hm => ?_, k4⟩
    have p := norm_pos_iff.2 hm
    have := k (‖m‖⁻¹ • m) (by simp [norm_smul, p.ne'])
    rw [← dotProduct_im_sym_mulVec_eq_sum, mulVec_smul, smul_dotProduct, dotProduct_smul] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, mul_left_comm (yy u _ _), ← Finset.mul_sum] at this
    exact lt_of_mul_lt_mul_left (a := ‖m‖⁻¹ ^ 2) (this.trans_eq (by ring)) (by positivity)
  · rintro x ⟨x1, x2, x3, x4⟩ y ⟨y1, y2, y3, y4⟩ a b ha hb hab
    have k : ∀ {p q p' q' : ℝ}, p < q → p' < q' → a * p + b * p' < a * q + b * q' := fun h h' => by
      rcases ha.eq_or_lt with rfl | h1
      · simp only [zero_add] at hab; subst hab; linarith
      · nlinarith
    have t : ∀ p p' : ℝ, |a * p + b * p'| ≤ a * |p| + b * |p'| := fun p p' => (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine ⟨fun i => ?_, fun i j => ?_, fun m hm => ?_, fun p => ?_⟩
    · have := k (x1 i) (y1 i); rw [yy_linear_combination]; linarith
    · have := k (x2 i j) (y2 i j); rw [yy_linear_combination, yy_linear_combination]; linarith [t (yy x i j) (yy y i j)]
    · have := k (x3 m hm) (y3 m hm)
      simp only [dotProduct_im_sym_mulVec_eq_sum, yy_linear_combination, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm _ a, mul_left_comm _ b,
        ← Finset.mul_sum] at this ⊢
      exact this
    · have := k (x4 p) (y4 p)
      simp only [Pi.add_apply, Pi.smul_apply, add_re, smul_re, smul_eq_mul]
      linarith [t (x p).re (y p).re]
  · rw [weightedThetaChar_eq_tsum, thetaNull₂, th]
    refine tsum_congr fun n => ?_
    simp only [thT, Pi.one_apply, one_mul, sub_eq_add_neg]
    congr 1
    push_cast
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

end SiegelEffective.P.M
