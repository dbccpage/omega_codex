import Gln.GaussianModel.Ramanujan.BaseChange.Defs

noncomputable section
namespace RamanujanBound.Change.Spectral
open Filter Topology MeasureTheory
open scoped ENNReal NNReal

theorem slow_mono {s t : ℕ → ℝ≥0∞} (h : Slow t) (c : ℝ≥0) (l : ∀ k, s k ≤ c * t k) : Slow s := fun r p =>
  have ⟨C, b⟩ := h r p
  ⟨c * C, fun k => by grw [l, b, ENNReal.coe_mul, mul_assoc]⟩

theorem slow_add {s t : ℕ → ℝ≥0∞} (h : Slow s) (h' : Slow t) : Slow (s + t) := fun r p =>
  have ⟨C, b⟩ := h r p
  have ⟨D, b'⟩ := h' r p
  ⟨C + D, fun k => by grw [Pi.add_apply, b, b', ENNReal.coe_add, add_mul]⟩

theorem bracket_le {y : ℝ} (p : 0 ≤ y) (m : ℕ) : m * |max (y - 1) 0 - (y - 1) * (1 - Real.exp (-y ^ m))| ≤ 1 := by
  have a := Real.add_one_le_exp (-y ^ m)
  have b : Real.exp (-y ^ m) ≤ 1 := Real.exp_le_one_iff.2 (by simp [p])
  obtain l | l := le_total y 1
  · have (m : ℕ) : (m * (1 - y) + 1) * y ^ m ≤ 1 := by
      induction m with
      | zero => simp
      | succ m ih => push_cast; rw [pow_succ]; nlinarith [show 0 ≤ (m + 1) * (1 - y) ^ 2 * y ^ m by positivity]
    rw [max_eq_right (by linarith), abs_of_nonneg (by nlinarith)]
    nlinarith [this m, pow_nonneg p m, mul_nonneg m.cast_nonneg (sub_nonneg.2 l)]
  · rw [max_eq_left (by linarith), ← mul_one_sub, sub_sub_cancel, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _)), Real.exp_neg,
      ← mul_assoc, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (y ^ m), one_add_mul_sub_le_pow (by linarith : -1 ≤ y) m]

section
variable {A : Type} [CStarAlgebra A] {P : A}

def excess (P : A) : A := cfc (fun x : ℝ => max (x - 1) 0) P

theorem isSelfAdjoint_excess : IsSelfAdjoint (excess P) := cfc_predicate ..

variable [PartialOrder A] [StarOrderedRing A]

theorem excess_nonneg : 0 ≤ excess P := cfc_nonneg (by simp)

theorem slow_excess (p : 0 ≤ P) (ℓ : A →L[ℂ] ℂ) (s : Slow fun k => ‖ℓ (P ^ k)‖ₑ) : ℓ (excess P) = 0 := by
  have lip : LipschitzWith 1 fun c => cfc (fun x : ℝ => max (x - c) 0) P := .of_dist_le_mul fun c d => by
    rw [dist_eq_norm, ← cfc_sub _ _ P]
    exact norm_cfc_le (by positivity) fun x _ => (abs_max_sub_max_le_abs ..).trans (by simp [Real.dist_eq, abs_sub_comm])
  refine closure_minimal (s := Set.Ioi 1) (fun c (l : 1 < c) => ?_) (isClosed_eq (ℓ.continuous.comp lip.continuous) continuous_const) (a := 1) (by simp)
  obtain ⟨r, one, lt⟩ := exists_between l
  have pos : 0 < c := by linarith
  lift r to ℝ≥0 using by linarith
  obtain ⟨C, b⟩ := s r one
  obtain ⟨Y, e⟩ : ∃ Y, Y = c⁻¹ • P := ⟨_, rfl⟩
  have q : 0 ≤ Y := e ▸ smul_nonneg (by positivity) p
  replace b (k) : ‖ℓ (Y ^ k)‖ ≤ C * (r / c) ^ k := by
    have : ‖ℓ (P ^ k)‖₊ ≤ C * r ^ k := ENNReal.coe_le_coe.1 (b k)
    grw [e, smul_pow, ℓ.map_smul_of_tower, norm_smul, ← coe_nnnorm (ℓ _), this]
    exact le_of_eq (by simp [abs_of_pos pos, div_pow]; ring)
  have scale : cfc (fun x : ℝ => max (x - c) 0) P = c • excess Y := by
    rw [excess, e, ← cfc_comp_smul _ _ P, ← cfc_smul _ _ P]
    simp [mul_max_of_nonneg _ _ pos.le, mul_sub, pos.ne']
  rw [← div_lt_one pos] at lt
  have nn : 0 ≤ r / c := by positivity
  generalize r / c = t at *
  suffices ‖ℓ (excess Y)‖ ≤ ‖ℓ‖ * 0 + 2 * C * (Real.exp 0 - 1) by simp_all
  refine ge_of_tendsto ((tendsto_one_div_atTop_nhds_zero_nat.const_mul _).add
    (((tendsto_pow_atTop_nhds_zero_of_lt_one nn lt).rexp.sub_const 1).const_mul _)) ((eventually_gt_atTop 0).mono fun m o => ?_)
  refine (norm_le_norm_sub_add _ (ℓ ((Y - 1) * (1 - NormedSpace.exp (-Y ^ m))))).trans (add_le_add ?_ ?_)
  · have : (Y - 1) * (1 - NormedSpace.exp (-Y ^ m)) = cfc (fun y : ℝ => (y - 1) * (1 - Real.exp (-y ^ m))) Y := by
      rw [cfc_mul _ _ Y, cfc_sub _ _ Y, cfc_sub _ _ Y, cfc_comp' Real.exp _ Y, cfc_neg, cfc_pow_id Y m, cfc_id' ℝ Y, cfc_const_one ℝ Y,
        CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.of_nonneg q).pow m).neg]
    rw [← map_sub, this, excess, ← cfc_sub _ _ Y]
    exact ℓ.le_opNorm_of_le (norm_cfc_le (by positivity) fun y h => (le_div_iff₀' (by positivity)).2 (bracket_le (spectrum_nonneg_of_nonneg q h) m))
  · have u := (((hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-Y ^ m))).neg.mul_left (Y - 1)).mapL ℓ
    have v := ((hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t ^ m))).mul_left (2 * C : ℝ)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, neg_sub, ← Real.exp_eq_exp_ℝ] at u v
    refine u.norm_le_of_bounded v fun k => ?_
    rw [← neg_one_smul ℝ (Y ^ m), smul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_neg, map_neg, norm_neg, mul_smul_comm, ℓ.map_smul_of_tower, norm_smul, norm_pow, norm_one, one_pow, one_mul, sub_mul, ← pow_succ',
      map_sub, norm_inv, Real.norm_natCast]
    grw [norm_sub_le, b, b, pow_le_pow_of_le_one nn lt.le (Nat.le_succ _)]
    exact le_of_eq (by rw [smul_eq_mul]; ring)

end

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A P : H →L[ℂ] H} {w : H}

theorem slow_mean {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (p : 0 ≤ P) {w y : X → H}
    (c : Continuous w) (d : Continuous y) (x : X) (s : ∀ V ∈ 𝓝 x, ∃ ν : Measure X, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ V) ∧
      Slow fun k => ‖∫ x, inner ℂ (y x) ((P ^ k) (w x)) ∂ν‖ₑ) : inner ℂ (y x) (excess P (w x)) = 0 := by
  obtain ⟨ℓ, c, e⟩ : ∃ ℓ : X → (H →L[ℂ] H) →L[ℂ] ℂ, Continuous ℓ ∧ ∀ x (A : H →L[ℂ] H), inner ℂ (y x) (A (w x)) = ℓ x A :=
    ⟨fun x => innerSL ℂ (y x) ∘L .apply ℂ H (w x), ((innerSL ℂ).continuous.comp d).clm_comp ((ContinuousLinearMap.apply ℂ H).continuous.comp c), fun _ _ => rfl⟩
  simp only [e] at s ⊢
  refine (isClosed_eq (continuous_eval_const (excess P)) (continuous_const (y := (0 : ℂ)))).closure_subset
    ((mem_closure_iff_nhds_basis (Metric.nhds_basis_closedBall (x := ℓ x))).2 fun ε pos => ?_)
  obtain ⟨ν, _, a, s⟩ := s _ (c.tendsto x (Metric.closedBall_mem_nhds _ pos))
  have i : Integrable ℓ ν := .of_bound c.aestronglyMeasurable _ (a.mono fun _ => norm_le_of_mem_closedBall)
  exact ⟨∫ x, ℓ x ∂ν, slow_excess p _ (by simpa only [ContinuousLinearMap.integral_apply i]), (convex_closedBall ..).integral_mem Metric.isClosed_closedBall a i⟩

theorem inner_star_mul : inner ℂ w ((star A * A) w) = (‖A w‖ ^ 2 : ℝ) := by simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem apply_eq_zero (p : 0 ≤ P) (l : (inner ℂ w (P w)).re ≤ 0) : P w = 0 := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p
  rw [inner_star_mul, Complex.ofReal_re, sq_nonpos_iff, norm_eq_zero] at l
  simp [l]

theorem norm_le_of_excess (z : excess (star A * A) w = 0) : ‖A w‖ ≤ ‖w‖ := by
  have : cfc (fun x : ℝ => x - 1) (star A * A) ≤ excess (star A * A) := cfc_mono fun _ _ => le_max_left ..
  rw [cfc_sub _ _ (star A * A), cfc_id' ℝ _ (.star_mul_self A), cfc_const_one ℝ _ (.star_mul_self A)] at this
  replace := ((ContinuousLinearMap.le_def ..).1 this).re_inner_nonneg_right w
  simp only [sub_apply, z, inner_sub_right, inner_star_mul] at this
  exact le_of_sq_le_sq (by simpa [← Complex.ofReal_pow] using this) (norm_nonneg _)

theorem excess_eigen (s : IsSelfAdjoint P) {c : ℝ} (e : P w = c • w) : excess P w = max (c - 1) 0 • w := by
  have : cfc (fun x : ℝ => (max (x - 1) 0 - max (c - 1) 0) ^ 2) P ≤ cfc (fun x : ℝ => (x - c) ^ 2) P :=
    cfc_mono fun x _ => sq_le_sq.2 ((abs_max_sub_max_le_abs ..).trans (by simp))
  have o (f : ℝ → ℝ) : cfc f P ^ 2 = star (cfc f P) * cfc f P := by rw [sq, (cfc_predicate f P).star_eq]
  rw [cfc_pow _ 2 P, cfc_pow _ 2 P, o, o, cfc_sub _ _ P, cfc_sub _ _ P, cfc_const _ P, cfc_const _ P, cfc_id' ℝ P] at this
  replace := ((ContinuousLinearMap.le_def ..).1 this).re_inner_nonneg_right w
  rw [sub_apply, inner_sub_right, inner_star_mul, inner_star_mul] at this
  simpa [-Complex.ofReal_pow, e, sub_eq_zero, excess] using this

theorem excess_normal (n : Commute (star A) A) {c : ℂ} (e : A w = c • w) : excess (star A * A) w = max (‖c‖ ^ 2 - 1) 0 • w := by
  have z := inner_star_mul (A := star (A - c • 1)) (w := w)
  have : Commute (star (A - c • 1)) (A - c • 1) := by
    simpa using (n.sub_left ((Commute.one_left A).smul_left _)).sub_right ((Commute.one_right _).smul_right c)
  rw [star_star, ← this.eq, inner_star_mul, eq_comm] at z
  replace z : star A w = star c • w := by simpa [e, sub_eq_zero] using z
  exact excess_eigen (.star_mul_self A) (by simp [e, z, smul_smul, Complex.mul_conj', ← Complex.coe_smul])

end RamanujanBound.Change.Spectral
