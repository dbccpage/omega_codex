import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements

set_option autoImplicit false

open Complex Matrix
open UpperHalfPlane hiding I
open scoped ContDiff

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic.Laplace

def point (x : Fin 2 → Fin 2 → ℝ) : ℂ :=
  ofRealCLM ((x 0 0 * x 1 0 + x 0 1 * x 1 1) / (x 1 0 ^ 2 + x 1 1 ^ 2)) + ofRealCLM (|x 0 0 * x 1 1 - x 0 1 * x 1 0| / (x 1 0 ^ 2 + x 1 1 ^ 2)) * I

theorem point_eq (g : GL (Fin 2) ℝ) : point g.val = ((g • UpperHalfPlane.I : ℍ) : ℂ) := by
  apply Complex.ext
  · rw [coe_re, re_smul]
    simp only [point, ofRealCLM_apply, add_re, mul_re, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
    simp [num, denom, div_re, normSq_apply]
    ring
  · rw [coe_im, im_smul_eq_div_normSq]
    simp only [point, ofRealCLM_apply, add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
    simp [denom, normSq_apply, det_fin_two]
    ring

theorem point_smooth {x : Fin 2 → Fin 2 → ℝ} (h : (Matrix.of x).det ≠ 0) : ContDiffAt ℝ ∞ point x := by
  have h1 : x 0 0 * x 1 1 - x 0 1 * x 1 0 ≠ 0 := by simpa [det_fin_two] using h
  have h2 : x 1 0 ^ 2 + x 1 1 ^ 2 ≠ 0 := by
    intro h2
    have a : x 1 0 = 0 := by nlinarith [sq_nonneg (x 1 0), sq_nonneg (x 1 1)]
    have b : x 1 1 = 0 := by nlinarith [sq_nonneg (x 1 0), sq_nonneg (x 1 1)]
    simp [a, b] at h1
  refine ContDiffAt.add (ofRealCLM.contDiff.contDiffAt.comp x (ContDiffAt.div ?_ ?_ h2))
    (ContDiffAt.mul (ofRealCLM.contDiff.contDiffAt.comp x (ContDiffAt.div (ContDiffAt.abs ?_ h1) ?_ h2)) contDiffAt_const) <;> fun_prop

theorem lift_eq (f : ℍ → ℂ) (g : GL (Fin 2) ℝ) : lift f g = (f ∘ ofComplex) ((g • UpperHalfPlane.I : ℍ) : ℂ) := by
  simp [lift, ofComplex_apply]

theorem coe_of_val {g : GL (Fin 2) ℝ} {a b c d : ℝ} (h : g.val = !![a, b; c, d]) (hd : 0 < a * d - b * c) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (a * z + b) / (c * z + d) := by
  rw [coe_smul_of_det_pos (by simpa [h, det_fin_two] using hd)]
  simp [num, denom, h]

theorem isOpen_half : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

theorem smooth_iff (f : ℍ → ℂ) : RamanujanSelberg.SmoothAt (MonoidHom.id _) (lift f) ↔ ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ, e⟩ := h 1
    have s : ContDiff ℝ ∞ (fun z : ℂ => (![![z.im, z.re], ![0, 1]] : Fin 2 → Fin 2 → ℝ)) := by
      refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      · exact imCLM.contDiff
      · exact reCLM.contDiff
      · exact contDiff_const
      · exact contDiff_const
    refine (hΦ.comp s.contDiffOn fun z hz => ?_).congr fun z hz => ?_
    · have hz : 0 < z.im := hz
      simpa [det_fin_two] using hz.ne'
    · have hz : 0 < z.im := hz
      have := e (GeneralLinearGroup.mkOfDetNeZero !![z.im, z.re; 0, 1] (by simpa [det_fin_two] using hz.ne'))
      rw [one_mul, MonoidHom.id_apply, lift_eq, coe_of_val (a := z.im) (b := z.re) (c := 0) (d := 1) rfl (by simpa using hz)] at this
      refine Eq.trans ?_ this
      congr 1
      apply Complex.ext <;> simp
  · intro h g
    refine ⟨fun x => (f ∘ ofComplex) (point (g.val * Matrix.of x)), fun x hx => ?_, fun k => ?_⟩
    · have hx : (Matrix.of x).det ≠ 0 := hx
      have s : ContDiff ℝ ∞ (fun x : Fin 2 → Fin 2 → ℝ => (fun i j => (g.val * Matrix.of x) i j : Fin 2 → Fin 2 → ℝ)) := by
        refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
        fun_prop
      have hd : (g.val * Matrix.of x).det ≠ 0 := by
        rw [det_mul]; exact mul_ne_zero g.det_ne_zero hx
      have hp : 0 < (point (g.val * Matrix.of x)).im := by
        have := point_eq (g * GeneralLinearGroup.mkOfDetNeZero _ hx)
        exact lt_of_lt_of_eq (UpperHalfPlane.im_pos _) (congrArg Complex.im this).symm
      exact ((h.contDiffAt (isOpen_half.mem_nhds hp)).comp x ((point_smooth (x := fun i j => (g.val * Matrix.of x) i j) hd).comp x s.contDiffAt)).contDiffWithinAt
    · rw [lift_eq, ← point_eq]; rfl

def ex (a b : Fin 2) (t : ℝ) : GL (Fin 2) ℝ := (Matrix.isUnit_exp (t • (single a b 1 : Matrix (Fin 2) (Fin 2) ℝ))).unit

theorem elementaryDerivative_eq_deriv (a b : Fin 2) (φ : GL (Fin 2) ℝ → ℂ) : RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) a b φ = fun g => deriv (fun t : ℝ => φ (g * ex a b t)) 0 := by
  funext g
  have : RamanujanSelberg.lie (MonoidHom.id _) (single a b (RCLike.I : ℝ)) φ g = 0 := by
    simp [RamanujanSelberg.lie]
  rw [RamanujanSelberg.elementaryLieDerivative, this, mul_zero, sub_zero, Module.finrank_self, Nat.cast_one, div_one]
  rfl

theorem exp_sq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A ^ 2 = 0) : NormedSpace.exp A = 1 + A := by
  rw [NormedSpace.exp_eq_tsum_rat]
  beta_reduce
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    rw [pow_eq_zero_of_le (not_lt.1 fun c => hn (Finset.mem_range.2 c)) h, smul_zero]

theorem exp_diag (x y : ℝ) : NormedSpace.exp (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp x, 0; 0, Real.exp y] := by
  have : (!![x, 0; 0, y] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![x, y] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem exp_single_zero_zero_smul (t : ℝ) (z : ℍ) : ((ex 0 0 t • z : ℍ) : ℂ) = cexp t * z := by
  have : t • (single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) = !![t, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [coe_of_val (g := ex 0 0 t) ((congrArg _ this).trans (exp_diag _ _)) (by simpa using Real.exp_pos t)]
  simp

theorem exp_single_one_one_smul (t : ℝ) (z : ℍ) : ((ex 1 1 t • z : ℍ) : ℂ) = cexp (-t) * z := by
  have : t • (single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 0; 0, t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [coe_of_val (g := ex 1 1 t) ((congrArg _ this).trans (exp_diag _ _)) (by simpa using Real.exp_pos t)]
  simp [Complex.exp_neg, div_eq_inv_mul]

theorem exp_single_zero_one_smul (t : ℝ) (z : ℍ) : ((ex 0 1 t • z : ℍ) : ℂ) = z + t := by
  have : (ex 0 1 t).val = !![1, t; 0, 1] := by
    refine (exp_sq_zero (by simp [sq])).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [coe_of_val this (by simp)]
  simp

theorem exp_single_one_zero_smul (t : ℝ) (z : ℍ) : ((ex 1 0 t • z : ℍ) : ℂ) = z / (t * z + 1) := by
  have : (ex 1 0 t).val = !![1, 0; t, 1] := by
    refine (exp_sq_zero (by simp [sq])).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [coe_of_val this (by simp)]
  simp

theorem mixed {F : ℂ → ℂ} (h : ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}) (γ : ℂ → ℂ → ℂ) (v : ℂ → ℂ) (a b c : ℂ) (h0 : γ 0 0 = I) (hc : v 0 = c)
    (hp : ∀ t : ℝ, 0 < (γ t 0).im) (hv : ∀ t : ℝ, HasDerivAt (γ t) (v t) 0) (ha : HasDerivAt (γ · 0) a 0) (hb : HasDerivAt v b 0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => F (γ t s)) 0) 0 = fderiv ℝ (fderiv ℝ F) I a c + fderiv ℝ F I b := by
  have e : (fun t : ℝ => deriv (fun s : ℝ => F (γ t s)) 0) = fun t : ℝ => fderiv ℝ F (γ t 0) (v t) := by
    funext t
    have d : HasFDerivAt F (fderiv ℝ F (γ t 0)) (γ t 0) := ((h.contDiffAt (isOpen_half.mem_nhds (hp t))).differentiableAt (by simp)).hasFDerivAt
    have u : HasDerivAt (fun s : ℝ => γ t s) (v t) 0 := HasDerivAt.comp_ofReal (z := 0) (by simpa using hv t)
    have w := d.comp_hasDerivAt_of_eq (0 : ℝ) u (by simp)
    exact w.deriv
  have d : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) I) I :=
    (((h.contDiffAt (isOpen_half.mem_nhds (by simp))).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have u : HasDerivAt (fun t : ℝ => γ t 0) a 0 := HasDerivAt.comp_ofReal (e := fun t => γ t 0) (z := 0) (by simpa using ha)
  have u' : HasDerivAt (fun t : ℝ => v t) b 0 := HasDerivAt.comp_ofReal (z := 0) (by simpa using hb)
  have w := (d.comp_hasDerivAt_of_eq (0 : ℝ) u (by simp [h0])).clm_apply u'
  simp only [Function.comp_apply, ofReal_zero, h0, hc] at w
  rw [e]
  exact w.deriv

theorem den (t : ℝ) : (t : ℂ) * I + 1 ≠ 0 := fun h => by simpa using congrArg Complex.re h

theorem glLaplacian_eq (f : ℍ → ℂ) (h : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}) :
    GeneralLinearForms.ClassicalForms.glLaplacian (MonoidHom.id _) (lift f) 1 = -Laplacian.laplacian (f ∘ ofComplex) I := by
  have q : HasDerivAt (fun s : ℂ => I / (s * I + 1)) 1 0 := by
    refine ((hasDerivAt_const (0 : ℂ) I).div (((hasDerivAt_id (0 : ℂ)).mul_const I).add_const 1) (by simp)).congr_deriv ?_
    simp
  have n : HasDerivAt (fun s : ℂ => cexp (-s)) (-1) 0 := by
    simpa using (hasDerivAt_neg (0 : ℂ)).cexp
  have p : HasDerivAt cexp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  have h00 := mixed h (fun t s => cexp t * (cexp s * I)) (fun t => cexp t * (1 * I)) I I I (by simp) (by simp)
    (fun t => by simpa [Complex.exp_re] using Real.exp_pos t) (fun t => (p.mul_const I).const_mul _) (by simpa using p.mul_const I) (by simpa using p.mul_const I)
  have h11 := mixed h (fun t s => cexp (-t) * (cexp (-s) * I)) (fun t => cexp (-t) * (-1 * I)) (-I) I (-I) (by simp) (by simp)
    (fun t => by simpa [Complex.exp_re] using Real.exp_pos (-t)) (fun t => (n.mul_const I).const_mul _) (by simpa using n.mul_const I)
    (by convert n.mul_const (-1 * I) using 1; ring)
  have h01 := mixed h (fun t s => I / (s * I + 1) + t) (fun _ => 1) 1 0 1 (by simp) rfl
    (fun t => by simp) (fun t => q.add_const _) ((hasDerivAt_id (0 : ℂ)).const_add _) (hasDerivAt_const _ _)
  have h10 := mixed h (fun t s => (I + s) / (t * (I + s) + 1)) (fun t => 1 / (t * I + 1) ^ 2) 1 ((-2 : ℝ) • I) 1 (by simp) (by simp)
    (fun t => by
      have := (ex 1 0 t • UpperHalfPlane.I).im_pos
      rw [← coe_im, exp_single_one_zero_smul] at this
      simpa only [add_zero, coe_I] using this)
    (fun t => by
      refine (((hasDerivAt_id (0 : ℂ)).const_add I).div ((((hasDerivAt_id (0 : ℂ)).const_add I).const_mul (t : ℂ)).add_const 1) (by simpa using den t)).congr_deriv ?_
      simp only [id, add_zero]
      congr 1
      ring)
    (by simpa only [add_zero] using q)
    (by
      refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).div ((((hasDerivAt_id (0 : ℂ)).mul_const I).add_const 1).pow 2) (by simp)).congr_deriv ?_
      simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [GeneralLinearForms.ClassicalForms.glLaplacian, Fin.sum_univ_two, elementaryDerivative_eq_deriv, lift_eq, one_mul, mul_smul, exp_single_zero_zero_smul, exp_single_zero_one_smul, exp_single_one_zero_smul, exp_single_one_one_smul, coe_I, iteratedFDeriv_two_apply]
  rw [h00, h01, h10, h11, map_smul]
  simp
  ring

end Laplace

theorem s_laplacian : St_laplacian := fun f => ⟨Laplace.smooth_iff f, Laplace.glLaplacian_eq f⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
