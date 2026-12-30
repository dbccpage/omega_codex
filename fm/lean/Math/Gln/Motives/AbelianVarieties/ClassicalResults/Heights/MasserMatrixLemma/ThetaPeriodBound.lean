import Gln.Motives.Shtukas.AbelianVarieties.Statement.Curves

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Masser
open Real ShtukaTheory.Abelian Function.Periodic

theorem annulus {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {0}ᶜ) {r M : ℝ} (hr : 1 < r)
    (h : ∀ q : ℂ, ‖q‖ = (r ^ 2)⁻¹ ∨ ‖q‖ = r ^ 2 → ‖F q - F 1‖ ≤ M) : r * ‖F r - F 1‖ ^ 2 ≤ M ^ 2 := by
  have hR : 1 < r ^ 2 := by nlinarith
  have hR' : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hG : DifferentiableOn ℂ (dslope F 1) {0}ᶜ :=
    (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds (by simp))).2 hF
  have key (q : ℂ) : ‖q - 1‖ * ‖dslope F 1 q‖ = ‖F q - F 1‖ := by rw [← norm_smul, sub_smul_dslope]
  have closed : IsClosed ((norm : ℂ → ℝ) ⁻¹' Set.Icc (r ^ 2)⁻¹ (r ^ 2)) := isClosed_Icc.preimage continuous_norm
  have nr : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg (by linarith)
  have main : ‖(r : ℂ) * dslope F 1 r ^ 2‖ ≤ r ^ 2 * M ^ 2 / (r ^ 2 - 1) ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun q => q * dslope F 1 q ^ 2)
      (U := (norm : ℂ → ℝ) ⁻¹' Set.Icc (r ^ 2)⁻¹ (r ^ 2)) ?_ ?_ (fun q hq => ?_) (subset_closure ?_)
    · exact isBounded_iff_forall_norm_le.2 ⟨_, fun q hq => hq.2⟩
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closed.closure_eq]
      refine (differentiableOn_id.mul (hG.pow 2)).mono fun q hq e => ?_
      have : (r ^ 2)⁻¹ ≤ ‖q‖ := hq.1
      rw [show q = 0 from e, norm_zero] at this
      exact this.not_gt (by positivity)
    · have hq' := continuous_norm.frontier_preimage_subset _ hq
      rw [frontier_Icc (by linarith)] at hq'
      have hq'' : ‖q‖ = (r ^ 2)⁻¹ ∨ ‖q‖ = r ^ 2 := hq'
      have b := h q hq''
      rw [← key] at b
      have g0 := norm_nonneg (dslope F 1 q)
      rw [norm_mul, norm_pow, le_div_iff₀ (pow_pos (by linarith) 2), mul_assoc, ← mul_pow]
      generalize r ^ 2 = R at *
      rcases hq'' with e | e
      · have l : 1 - R⁻¹ ≤ ‖q - 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) q
          rwa [norm_one, e, norm_sub_rev] at this
        have l' : ‖dslope F 1 q‖ * (R - 1) ≤ R * M := by
          calc _ = R * ((1 - R⁻¹) * ‖dslope F 1 q‖) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right l g0).trans b) (by linarith)
        calc _ ≤ ‖q‖ * (R * M) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg g0 (by linarith)) l' 2) (norm_nonneg _)
          _ = _ := by rw [e]; field_simp
      · have l : R - 1 ≤ ‖q - 1‖ := by
          have := norm_sub_norm_le q (1 : ℂ)
          rwa [norm_one, e] at this
        rw [e]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg g0 (by linarith)) ?_ 2) (by linarith)
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right l g0).trans b
    · refine ⟨?_, ?_⟩ <;> rw [nr] <;> nlinarith
  have n1 : ‖(r : ℂ) - 1‖ = r - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.norm_of_nonneg (by linarith)
  rw [norm_mul, norm_pow, nr, le_div_iff₀ (pow_pos (by linarith) 2)] at main
  rw [← key, n1]
  refine le_of_mul_le_mul_left (le_trans ?_ main) (by linarith : 0 < r ^ 2)
  calc _ ≤ (r + 1) ^ 2 * (r * ((r - 1) * ‖dslope F 1 r‖) ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

theorem periodic_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) (per : Function.Periodic f (1 : ℝ)) {A b y : ℝ} (hA : 0 < A)
    (hy : 8 * A * y = π) (h : ∀ s, ‖f s‖ ≤ exp (2 * A * s.im ^ 2 + b)) : ‖f (-y * Complex.I)‖ ≤ 3 * exp b := by
  have y0 : 0 < y := (mul_pos_iff_of_pos_left (by positivity : 0 < 8 * A)).1 (hy ▸ pi_pos)
  have q0 : qParam 1 0 = 1 := by simp [qParam]
  have q1 : qParam 1 (-y * Complex.I) = (exp (2 * π * y) : ℝ) := by
    rw [qParam, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-2 * π * y : ℂ) * Complex.I_mul_I
  have F0 : cuspFunction 1 f 1 = f 0 := by rw [← eq_cuspFunction one_ne_zero per 0, q0]
  have f0 : ‖f 0‖ ≤ exp b := by simpa using h 0
  have := annulus (F := cuspFunction 1 f) (r := exp (2 * π * y)) (M := 2 * exp (π * y + b)) ?_
    (one_lt_exp_iff.2 (by positivity)) ?_
  · rw [← q1, eq_cuspFunction one_ne_zero per, F0] at this
    have e : (2 * exp (π * y + b)) ^ 2 = exp (2 * π * y) * (2 * exp b) ^ 2 := by
      rw [show 2 * π * y = π * y + π * y by ring, exp_add, exp_add]; ring
    rw [e] at this
    have l := (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left this (exp_pos _)) (by positivity)).2
    linarith [norm_sub_norm_le (f (-y * Complex.I)) (f 0)]
  · intro q hq
    rw [← qParam_right_inv one_ne_zero (show q ≠ 0 from hq)]
    exact (differentiableAt_cuspFunction one_ne_zero per (hf _)).differentiableWithinAt
  · intro q hq
    have ne : q ≠ 0 := by
      refine norm_pos_iff.1 ?_
      rcases hq with e | e <;> rw [e] <;> positivity
    have im : (invQParam 1 q).im ^ 2 = 4 * y ^ 2 := by
      rw [im_invQParam]
      rcases hq with e | e <;> simp only [e, log_inv, log_pow, log_exp] <;> push_cast <;> field_simp <;> ring
    have b1 := h (invQParam 1 q)
    rw [im, show 2 * A * (4 * y ^ 2) = π * y by rw [← hy]; ring] at b1
    have b2 : exp b ≤ exp (π * y + b) := exp_le_exp.2 (le_add_of_nonneg_left (by positivity))
    rw [F0, cuspFunction_eq_of_nonzero _ _ ne]
    linarith [norm_sub_le (f (invQParam 1 q)) (f 0)]

theorem inv_period_le {g : ℕ} {ι : Type} {period : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)}
    {θ : ι → EuclideanSpace ℂ (Fin g) → ℂ} {b : ℝ} (hθ : ∀ i, IsTheta period 1 1 (θ i))
    (h : ∀ z, (∀ i, ‖θ i z‖ ≤ exp (3 * π * ‖z‖ ^ 2 + b)) ∧ ∃ i, exp (3 * π * ‖z‖ ^ 2 - b) ≤ ‖θ i z‖)
    {a : HomologyBasisIndex g → ℤ} (ha : a ≠ 0) : (‖period fun i => a i‖ ^ 2)⁻¹ ≤ 64 * (b + 1) := by
  have shift (i z) := (hθ i).shift a z
  simp only [Nat.cast_one, one_mul] at shift
  have ne : (period fun i => a i) ≠ 0 := fun e => ha <| funext fun i => by
    simpa using congrFun (period.map_eq_zero_iff.1 e) i
  generalize (period fun i => a i) = w at *
  have n0 : 0 < ‖w‖ := norm_pos_iff.2 ne
  have hA : 0 < 3 * π * ‖w‖ ^ 2 := by positivity
  let f (i) (s : ℂ) := θ i (s • w) * Complex.exp (-(3 * π * ‖w‖ ^ 2 : ℝ) * s ^ 2)
  have nf (i) (s : ℂ) : ‖f i s‖ = ‖θ i (s • w)‖ * exp (2 * (3 * π * ‖w‖ ^ 2) * s.im ^ 2 - 3 * π * ‖s • w‖ ^ 2) := by
    rw [norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, norm_smul, mul_pow, Complex.sq_norm,
      Complex.normSq_apply, sq s, Complex.mul_re]
    congr 2
    ring
  let y := (24 * ‖w‖ ^ 2)⁻¹
  obtain ⟨i, hi⟩ := (h ((-y * Complex.I : ℂ) • w)).2
  have up := periodic_le (f := f i) (A := 3 * π * ‖w‖ ^ 2) (b := b) (y := y) ?_ ?_ hA ?_ fun s => ?_
  · rw [nf] at up
    have low := (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans up
    have three : 3 * exp b ≤ exp (2 + b) := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2]) (exp_pos _).le
    rw [← exp_add] at low
    have l := exp_le_exp.1 (low.trans three)
    have e : 2 * (3 * π * ‖w‖ ^ 2) * (-y * Complex.I : ℂ).im ^ 2 = π / 96 * (‖w‖ ^ 2)⁻¹ := by
      rw [show (-y * Complex.I : ℂ).im = -y by simp]
      simp only [y]
      field_simp
      ring
    have p : 0 < (‖w‖ ^ 2)⁻¹ := by positivity
    rw [e] at l
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le p.le]
  · exact ((hθ i).differentiable.comp (differentiable_id.smul_const w)).mul (by fun_prop)
  · intro s
    simp only [f]
    rw [Complex.ofReal_one, add_smul, one_smul, shift, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm _ (θ i _),
      mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Complex.coe_algebraMap]
    push_cast
    ring
  · simp only [y]
    field_simp
    ring
  · rw [nf]
    refine (mul_le_mul_of_nonneg_right ((h _).1 i) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring

end AbelianMotives.ClassicalResults₂.Masser
