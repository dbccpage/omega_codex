import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Adjoint

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Chevalley
open Matrix Finset Complex
open scoped Matrix.Norms.Operator
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S]

def bound (x p q : ℝ) : ℝ := x ^ 2 + x * (p * Real.exp (-x) ^ 2 - 1) + (1 + |x|) * (p * Real.exp (-x) ^ 2 + q * Real.exp x ^ 2 - 2)

theorem le_bound (x y : ℝ) : y ^ 2 ≤ bound x (Real.exp y * Real.exp y) (Real.exp (-y) * Real.exp (-y)) := by
  obtain ⟨t, rfl⟩ : ∃ t, y = x + t := ⟨y - x, by ring⟩
  have a : Real.exp (x + t) * Real.exp (x + t) * Real.exp (-x) ^ 2 = Real.exp (2 * t) := by simp only [sq, ← Real.exp_add]; ring_nf
  have b : Real.exp (-(x + t)) * Real.exp (-(x + t)) * Real.exp x ^ 2 = Real.exp (-2 * t) := by simp only [sq, ← Real.exp_add]; ring_nf
  have c := Real.add_one_le_exp (2 * t)
  have d := Real.add_one_le_exp (-2 * t)
  have : t ^ 2 ≤ Real.exp (2 * t) + Real.exp (-2 * t) - 2 := by
    obtain l | l := le_total 0 t
    · nlinarith [Real.quadratic_le_exp_of_nonneg (x := 2 * t) (by linarith)]
    · nlinarith [Real.quadratic_le_exp_of_nonneg (x := -2 * t) (by linarith)]
  rw [bound, a, b]
  nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 (neg_le_abs x)) (sub_nonneg.2 c)]

theorem SingularValueDecomposition.energy_le {a b : Matrix ι ι ℂ} (d : SingularValueDecomposition a) (h : b * a = 1) (x : ι → ℝ) :
    d.energy ≤ ∑ i, bound (x i) ((aᴴ * a) i i).re ((b * bᴴ) i i).re := by
  have p : aᴴ * a = d.Vᴴᴴ * rdiag (fun j => Real.exp (d.x j) * Real.exp (d.x j)) * d.Vᴴ :=
    (congrArg (fun a => aᴴ * a) d.eq).trans (by simp [mul_assoc, rdiag_mul'])
  have q : b * bᴴ = d.Vᴴᴴ * rdiag (fun j => Real.exp (-d.x j) * Real.exp (-d.x j)) * d.Vᴴ := by
    simp [left_inv_eq_right_inv h d.mul_inv, mul_assoc, rdiag_mul']
  have c (i) : ∑ j, normSq (d.Vᴴ j i) = 1 := by rw [← re_gram]; simp
  have r (j) : ∑ i, normSq (d.Vᴴ j i) = 1 := by simp [← re_gram]
  calc _ = ∑ i, ∑ j, d.x j ^ 2 * normSq (d.Vᴴ j i) := by rw [sum_comm]; simp only [← Finset.mul_sum, r, mul_one, energy]
    _ ≤ _ := sum_le_sum fun i _ => ?_
  obtain ⟨α, β, γ, e⟩ : ∃ α β γ : ℝ, ∀ p q, bound (x i) p q = α + β * p + γ * q :=
    ⟨bound (x i) 0 0, bound (x i) 1 0 - bound (x i) 0 0, bound (x i) 0 1 - bound (x i) 0 0, fun p q => by unfold bound; ring⟩
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_bound (x i) _) (normSq_nonneg _)).trans_eq ?_
  rw [p, q, re_compress, re_compress]
  simp only [e, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum, c, mul_one]

def HasUpper (a : ℝ → Matrix ι ι ℂ) (e e' : ℝ) : Prop := ∃ ψ : ℝ → ℝ, ψ 0 = e ∧ HasDerivAt ψ e' 0 ∧ ∀ t (d : SingularValueDecomposition (a t)), d.energy ≤ ψ t

theorem upper_dilate {a b : ℝ → Matrix ι ι ℂ} {a' b'} {x : ι → ℝ} (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (h : ∀ t, b t * a t = 1)
    (a0 : a 0 = dilate x) : HasUpper a (∑ i, x i ^ 2) (2 * (rdiag x * dilate (-x) * a').trace.re) := by
  have b0 : b 0 = dilate (-x) := left_inv_eq_right_inv (h 0) (by simp [a0, rdiag_mul, ← Real.exp_add])
  have entry {c : ℝ → Matrix ι ι ℂ} {c'} (h : HasDerivAt c c' 0) (i) : HasDerivAt (fun t => (c t i i).re) (c' i i).re 0 :=
    (reLm ∘ₗ entryLinearMap ℝ ℂ i i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  refine ⟨_, ?_, ?_, fun t d => d.energy_le (h t) x⟩
  · refine sum_congr rfl fun i _ => ?_
    simp only [a0, b0, rdiag_adjoint, rdiag_mul]
    simp only [rdiag, diagonal_apply_eq, ofReal_re, bound, Pi.neg_apply, Real.exp_neg]
    field_simp; ring
  rw [trace, re_sum, Finset.mul_sum]
  refine .fun_sum fun i _ => ?_
  have adj {c : ℝ → Matrix ι ι ℂ} {c'} (h : HasDerivAt c c' 0) : HasDerivAt (fun t => (c t)ᴴ) c'ᴴ 0 :=
    (starL' ℝ (A := Matrix ι ι ℂ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have p := (entry ((adj ha).fun_mul ha) i).mul_const (Real.exp (-x i) ^ 2)
  have q := (entry (hb.fun_mul (adj hb)) i).mul_const (Real.exp (x i) ^ 2)
  have z := (entry (hb.fun_mul ha) i).unique (f₁' := 0) (by simp [h, hasDerivAt_const])
  refine ((((p.sub_const 1).const_mul (x i)).const_add _).fun_add (((p.fun_add q).sub_const 2).const_mul _)).congr_deriv ?_
  simp [a0, b0, rdiag, -ofReal_exp] at z ⊢
  simp only [Real.exp_neg] at z ⊢
  field_simp at z ⊢
  linear_combination 2 * (1 + |x i|) * z

theorem SingularValueDecomposition.upper {g H : Matrix ι ι ℂ} (d : SingularValueDecomposition g) {h k : ℝ → Matrix ι ι ℂ} (dh : HasDerivAt h H 0) (dk : HasDerivAt k (-H) 0)
    (h0 : h 0 = 1) (i : ∀ t, k t * h t = 1) : HasUpper (fun t => h t * g * k t) d.energy (2 * (d.moment * H).trace.re) := by
  have k0 : k 0 = 1 := by simpa [h0] using i 0
  obtain ⟨b, j⟩ : ∃ b, b * g = 1 := ⟨_, mul_eq_one_comm.1 d.mul_inv⟩
  have c {a b : Matrix ι ι ℂ} (h : a * b = 1) (c : Matrix ι ι ℂ) : a * (b * c) = c := by rw [← mul_assoc, h, one_mul]
  have gV : g * d.V = d.U * dilate d.x := by simpa [mul_assoc] using congrArg (· * d.V) d.eq
  have Ug (A : Matrix ι ι ℂ) : d.Uᴴ * (g * A) = dilate d.x * (d.Vᴴ * A) := by simpa [mul_assoc] using congrArg (d.Uᴴ * · * A) d.eq
  obtain ⟨ψ, p, q, r⟩ := upper_dilate (x := d.x) ((((dh.mul_const g).fun_mul dk).const_mul d.Uᴴ).mul_const d.V)
    ((((dh.mul_const b).fun_mul dk).const_mul d.Vᴴ).mul_const d.U)
    (fun t => by simp [mul_assoc, c (i t), c j, c (mul_eq_one_comm.1 (i t))]) (by simp [h0, k0, mul_assoc, gV])
  refine ⟨ψ, p, q.congr_deriv ?_, fun t e => r t ⟨d.Uᴴ * e.U, d.Vᴴ * e.V, e.x, by simp [mul_assoc], by simp [mul_assoc],
    by simpa [mul_assoc] using congrArg (d.Uᴴ * · * d.V) e.eq⟩⟩
  congr 2
  simp only [h0, k0, mul_one, one_mul, mul_neg, ← sub_eq_add_neg, moment, mul_sub, sub_mul, trace_sub, mul_assoc, gV, Ug]
  rw [trace_mul_comm d.U, trace_mul_comm d.V]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (dilate _)]
  simp [← mul_assoc, rdiag_mul, Real.exp_neg, mul_right_comm _ (d.x _)]

theorem balanced_of_minimum {g : S → Matrix ι ι ℂ} (d : ∀ s, SingularValueDecomposition (g s))
    (m : ∀ h k, k * h = 1 → ∀ e : ∀ s, SingularValueDecomposition (h * g s * k), ∑ s, (d s).energy ≤ ∑ s, (e s).energy) : Balanced g := by
  let H := (∑ s, (d s).moment)ᴴ
  have D (H : Matrix ι ι ℂ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • H)) H 0 :=
    (hasDerivAt_exp_smul_const H (0 : ℝ)).congr_deriv (by simp)
  have i (t : ℝ) : NormedSpace.exp (t • -H) * NormedSpace.exp (t • H) = 1 := by rw [← Matrix.exp_add_of_commute] <;> simp
  choose ψ p q r using fun s => (d s).upper (D H) (D (-H)) (by simp) i
  have : IsLocalMin (fun t => ∑ s, ψ s t) 0 := .of_forall fun t => by
    have e (s) := (nonempty_singularValueDecomposition (((IsUnit.of_mul_eq_one_right _ (i t)).mul (.of_mul_eq_one _ (d s).mul_inv)).mul (.of_mul_eq_one _ (i t)))).some
    simpa only [p] using (m _ _ (i t) e).trans (sum_le_sum fun s _ => r s t (e s))
  have := this.hasDerivAt_eq_zero (.fun_sum fun s _ => q s)
  rw [← Finset.mul_sum, ← re_sum, ← trace_sum, ← Finset.sum_mul, trace_mul_comm, mul_eq_zero, or_iff_right two_ne_zero, trace, re_sum] at this
  simp only [H, diag_apply, re_gram, ← Fintype.sum_prod_type'] at this
  exact ⟨d, Matrix.ext fun i j => normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 this (j, i) (mem_univ _))⟩

theorem exists_balanced {g : S → Matrix ι ι ℂ} (u : ∀ s, IsUnit (g s)) (irr : ∀ W, Stable g W → W = ⊥ ∨ W = ⊤) :
    ∃ x y : Matrix ι ι ℂ, y * x = 1 ∧ Balanced fun s => x * g s * y := by
  have d (s) := (nonempty_singularValueDecomposition (u s)).some
  cases isEmpty_or_nonempty ι
  · exact ⟨1, 1, by simp, by simpa using ⟨d, Subsingleton.elim _ _⟩⟩
  have : CompactSpace (unitaryGroup ι ℂ) := isCompact_iff_compactSpace.1 <|
    (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ m i j => by simpa using entry_norm_bound_of_unitary m i j
  have : CompactSpace (Metric.sphere (0 : Matrix ι ι ℂ) 1) :=
    isCompact_iff_compactSpace.1 (have := FiniteDimensional.proper ℂ (Matrix ι ι ℂ); isCompact_sphere (0 : Matrix ι ι ℂ) 1)
  let K : Set ((Metric.sphere (0 : Matrix ι ι ℂ) 1 × (S → unitaryGroup ι ℂ) × (S → unitaryGroup ι ℂ)) × EuclideanSpace ℝ (S × ι)) :=
    {p | ∀ s, p.1.1.1 * g s = (p.1.2.1 s).1 * dilate (fun i => p.2 (s, i)) * (p.1.2.2 s).1ᴴ * p.1.1.1}
  have c : IsClosed K := by
    simp only [K, Set.ofPred_forall, dilate, rdiag]
    exact isClosed_iInter fun s => isClosed_eq (by fun_prop) (by fun_prop)
  have mem {x : Matrix ι ι ℂ} (n : x ≠ 0) {k : S → Matrix ι ι ℂ} (e : ∀ s, SingularValueDecomposition (k s)) (h : ∀ s, x * g s = k s * x) :
      .toLp 2 (fun i => (e i.1).x i.2) ∈ Prod.snd '' K :=
    ⟨((⟨‖x‖⁻¹ • x, by simp [norm_smul, n]⟩, fun s => ⟨_, (e s).hU, (e s).hU'⟩, fun s => ⟨_, (e s).hV, (e s).hV'⟩), _),
      fun s => by simp [h, ← (e s).eq], rfl⟩
  obtain ⟨_, ⟨⟨⟨⟨x, n⟩, U, V⟩, z⟩, h, rfl⟩, m⟩ := (isClosedMap_snd_of_compactSpace K c).exists_infDist_eq_dist ⟨_, mem one_ne_zero d (by simp)⟩ 0
  replace h : ∀ s, x * g s = (U s).1 * dilate (fun i => z (s, i)) * (V s).1ᴴ * x := h
  obtain ⟨x, rfl⟩ : IsUnit x := by
    obtain k | k := irr (LinearMap.ker x.mulVecLin) fun s v (m : x *ᵥ v = 0) => show x *ᵥ _ = 0 by
      rw [mulVec_mulVec, h, ← mulVec_mulVec, m, mulVec_zero]
    · exact mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 k)
    · obtain rfl : x = 0 := ext_iff_mulVec.2 fun v => by simpa using k.ge (Submodule.mem_top (x := v))
      simp at n
  refine ⟨x, _, x.inv_mul, balanced_of_minimum
    (fun s => ⟨U s, V s, fun i => z (s, i), (U s).2.1, (V s).2.1, x.mul_inv_eq_iff_eq_mul.2 (h s)⟩) fun a b i e => ?_⟩
  have := m.ge.trans (Metric.infDist_le_dist_of_mem (mem ((IsUnit.of_mul_eq_one_right _ i).mul x.isUnit).ne_zero e fun s => by
    simp only [mul_assoc]; rw [← mul_assoc b, i, one_mul, x.inv_mul, mul_one]))
  simpa [SingularValueDecomposition.energy, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] using pow_le_pow_left₀ dist_nonneg this 2

end GaussianFoundations.SlidingFunctions.Chevalley
