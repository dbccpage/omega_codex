import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.Char
import Gln.GaussianModel.QuaternionForms.Position.UnitQuaternions.EulerAngles

noncomputable section
namespace QuaternionForms
open MeasureTheory Quaternion Set Filter Topology Function Polynomial
open GaussianFoundations.Lie.S3 (sum_sq)
namespace Spin
variable {Y Z Y' Z' : S3 → ℝ} {s : Fin 3} {j k : ℝ}

structure Turns (s : Fin 3) (Y Y' : S3 → ℝ) : Prop where
  cont : Continuous Y
  cont' : Continuous Y'
  deriv (q) : HasDerivAt (fun θ => Y (turn s θ * q)) (Y' q) 0

theorem Turns.mul (a : Turns s Y Y') (b : Turns s Z Z') : Turns s (Y * Z) (Y' * Z + Y * Z') :=
  ⟨a.1.mul b.1, (a.2.mul b.1).add (a.1.mul b.2), fun q => ((a.3 q).mul (b.3 q)).congr_deriv (by simp)⟩

theorem Turns.sub (a : Turns s Y Y') (b : Turns s Z Z') : Turns s (Y - Z) (Y' - Z') := ⟨a.1.sub b.1, a.2.sub b.2, fun q => (a.3 q).sub (b.3 q)⟩

theorem Turns.integral (h : Turns s Y Y') : ∫ q, Y' q ∂haarOn ⊤ = 0 := by
  obtain ⟨c, c', d⟩ := h
  obtain ⟨M, b⟩ := (isCompact_range c'.norm).bddAbove
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarOn ⊤) (x₀ := 0) (bound := fun _ => M)
    (F := fun θ q => Y (turn s θ * q)) (F' := fun θ q => Y' (turn s θ * q)) univ_mem
    (.of_forall fun _ => (c.comp (continuous_const_mul _)).aestronglyMeasurable) (integrable_haarOn (c.comp (continuous_const_mul _)))
    (c'.comp (continuous_const_mul _)).aestronglyMeasurable (.of_forall fun _ _ _ => b ⟨_, rfl⟩) integrable_haarOn (.of_forall fun q θ _ => by
      exact (HasDerivAt.comp_sub_const θ θ (f := fun φ => Y (turn s φ * (turn s θ * q))) (by rw [sub_self]; exact d _)).congr_of_eventuallyEq
        (.of_forall fun φ => congrArg Y (by rw [← mul_assoc, ← turn_add, sub_add_cancel])))).2
  simp only [integral_mul_left_eq_self] at this
  exact this.unique (hasDerivAt_const ..)

def HasSpin (Y : S3 → ℝ) (j : ℝ) : Prop :=
  ∃ Y' Y'' : Fin 3 → S3 → ℝ, (∀ s, Turns s Y (Y' s)) ∧ (∀ s, Turns s (Y' s) (Y'' s)) ∧ ∀ q, ∑ s, Y'' s q = -(j * (j + 1)) * Y q

theorem HasSpin.continuous : HasSpin Y j → Continuous Y := fun ⟨_, _, h, _⟩ => (h 0).1

theorem HasSpin.orthogonal (y : HasSpin Y j) (z : HasSpin Z k) (hj : 0 ≤ j) (hk : 0 ≤ k) (ne : j ≠ k) : ∫ q, Y q * Z q ∂haarOn ⊤ = 0 := by
  obtain ⟨⟨Y', Y'', a, b, c⟩, Z', Z'', d, e, f⟩ := And.intro y z
  have t s := ((a s).mul (e s)).sub ((b s).mul (d s))
  have := integral_finsetSum (μ := haarOn ⊤) .univ fun s _ => integrable_haarOn (t s).2
  simp only [fun s => (t s).integral, Finset.sum_const_zero] at this
  rw [← mul_eq_zero_iff_left (mul_ne_zero (sub_ne_zero.2 ne) (by positivity : j + k + 1 ≠ 0)), ← integral_const_mul, ← this]
  congr 1; ext q
  simp [Fin.sum_univ_three, -Subtype.forall] at c f ⊢
  linear_combination Z q * c q - Y q * f q

theorem turns_re (s : Fin 3) (a b : ℍ) : Turns s (fun q => (a * (q.1 * b)).re) fun q => (((2⁻¹ : ℝ) • (a * e s)) * (q.1 * b)).re := by
  refine ⟨by fun_prop, by fun_prop, fun q => ?_⟩
  let r : ℍ →L[ℝ] ℝ := ⟨⟨⟨(·.re), fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_re⟩
  exact (r.hasFDerivAt.comp_hasDerivAt 0 ((((hasDerivAt_turn s 0).mul_const q.1).mul_const b).const_mul a)).congr_deriv
    (show r _ = r (((2⁻¹ : ℝ) • (a * e s)) * (q.1 * b)) by simp [mul_assoc])

theorem Turns.eval (a : Turns s Y Y') (P : ℝ[X]) : Turns s (fun q => P.eval (Y q)) ((fun q => P.derivative.eval (Y q)) * Y') :=
  ⟨P.continuous.comp a.1, (P.derivative.continuous.comp a.1).mul a.2, fun q => ((P.hasDerivAt _).comp 0 (a.3 q)).congr_deriv (by simp)⟩

theorem hasSpin_spinChar (n : ℕ) (p : S3) : HasSpin (fun q => spinChar n (p * q)) (n / 2) := by
  suffices HasSpin (fun q => (Chebyshev.U ℝ n).eval (1 * (q.1 * p.1)).re) (n / 2) by
    simp only [spinChar_mul_comm n p, one_mul] at this ⊢; exact this
  refine ⟨_, _, fun s => (turns_re s 1 p.1).eval _, fun s => ((turns_re s 1 p.1).eval _).mul (turns_re s _ _), fun q => ?_⟩
  have k := congr(eval (q.1 * p.1).re $(Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ) n))
  have u := sum_sq (q * p)
  simp only [Pi.add_apply, Pi.mul_apply, Metric.unitSphere.coe_mul] at u ⊢
  generalize q.1 * p.1 = x at *
  simp [Fin.sum_univ_three, e_parts] at k ⊢
  linear_combination k / 4 + (Chebyshev.U ℝ n).derivative.derivative.eval x.re / 4 * u

theorem eq_zero_of_orthogonal (c : Continuous Y) (h : ∀ n, ∫ q, spinChar n q * Y q ∂haarOn ⊤ = 0) : Y 1 = 0 := by
  have z (k : ℕ) n : ∫ q, spinChar n q * ((1 + q.1.re) ^ k * Y q) ∂haarOn ⊤ = 0 := by
    induction k generalizing n with
    | zero => simpa using h n
    | succ k z =>
      have (a b c' : ℕ) (t : ℝ) : ∫ q, (spinChar a q + 2⁻¹ * spinChar b q + t * spinChar c' q) * ((1 + q.1.re) ^ k * Y q) ∂haarOn ⊤ = 0 := by
        simp only [add_mul, mul_assoc]
        rw [integral_add integrable_haarOn integrable_haarOn, integral_add integrable_haarOn integrable_haarOn]; simp [integral_const_mul, z]
      obtain _ | n := n
      · refine .trans ?_ (this 0 1 0 0); congr! 2; simp; ring
      · refine .trans ?_ (this (n + 1) (n + 2) n 2⁻¹); congr! 2; rw [spinChar_add_two]; ring
  have := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn (μ := haarOn ⊤) (c := fun q : S3 => 1 + q.1.re) (x₀ := 1) isCompact_univ
    (by fun_prop) (fun q _ n => by simpa using (GaussianFoundations.Lie.S3.re_le q).lt_of_ne (mt GaussianFoundations.Lie.S3.re_eq_one.1 n))
    (fun q _ => by linarith [abs_le.1 (abs_re_le q)]) (by simp) (by simp) c.continuousOn
  have k := (z · 0)
  simp only [spinChar_zero, one_mul] at k
  simpa [k, eq_comm] using this

theorem spinChar_sq (n : ℕ) (q : S3) : spinChar (n + 1) q * spinChar (n + 1) q = spinChar n q * spinChar (n + 2) q + 1 := by
  induction n with
  | zero => simp [spinChar_add_two]
  | succ n h => linear_combination h + spinChar (n + 2) q * spinChar_add_two n q - spinChar (n + 1) q * spinChar_add_two (n + 1) q

theorem HasSpin.integral_eq_zero (y : HasSpin Y j) (hj : 0 ≤ j) {n : ℕ} (ne : n / 2 ≠ j) (p : S3) : ∫ q, spinChar n (p * q) * Y q ∂haarOn ⊤ = 0 :=
  (hasSpin_spinChar n p).orthogonal y (by positivity) hj ne

end Spin
open Spin

theorem integral_spinChar_mul (m n : ℕ) : ∫ q, spinChar m q * spinChar n q ∂haarOn ⊤ = if m = n then 1 else 0 := by
  have z {m n} (h : m ≠ n) : ∫ q, spinChar m q * spinChar n q ∂haarOn ⊤ = 0 := by
    simpa using (hasSpin_spinChar n 1).integral_eq_zero (by positivity) (n := m) (by simpa) 1
  split_ifs with h; swap; · exact z h
  subst h
  obtain _ | n := m; · simp
  simp only [spinChar_sq]; rw [integral_add integrable_haarOn integrable_haarOn, z (by simp)]; simp

theorem integral_spinChar (n : ℕ) : ∫ q, spinChar n q ∂haarOn ⊤ = if n = 0 then 1 else 0 := by simpa using integral_spinChar_mul n 0

theorem Spin.HasSpin.value {Y : S3 → ℝ} {j : ℝ} (y : HasSpin Y j) (hj : 0 ≤ j) {N : ℕ} (h : ∀ n ≠ N, (n : ℝ) / 2 ≠ j) (b : S3) :
    Y b = (∫ q, spinChar N (b⁻¹ * q) * Y q ∂haarOn ⊤) * (N + 1) := by
  have c := y.continuous
  rw [← sub_eq_zero, ← spinChar_at_one]
  generalize e : ∫ q, spinChar N (b⁻¹ * q) * Y q ∂haarOn ⊤ = a
  refine .trans (by simp) (eq_zero_of_orthogonal (Y := fun q => Y (b * q) - a * spinChar N q) (by fun_prop) fun n => ?_)
  simp only [mul_sub, mul_left_comm _ a]
  rw [integral_sub integrable_haarOn integrable_haarOn, integral_const_mul, integral_spinChar_mul, ← integral_mul_left_eq_self _ b⁻¹]
  by_cases k : n = N
  · simp [k, e]
  · simp [k, y.integral_eq_zero hj (h n k)]

theorem integral_spinChar_conv (m n : ℕ) (p : S3) :
    ∫ q, spinChar m (p * q) * spinChar n q ∂haarOn ⊤ = if m = n then spinChar n p / (n + 1) else 0 := by
  split_ifs with h
  · rw [eq_div_iff (by positivity), h]; simpa using ((hasSpin_spinChar n 1).value (by positivity) (N := n) (by simp) p⁻¹).symm
  · simpa using (hasSpin_spinChar n 1).integral_eq_zero (by positivity) (n := m) (by simpa) p

theorem Spin.integral_harmonic {Y : S3 → ℝ} {Y' Y'' : Fin 3 → S3 → ℝ} {j r : ℝ} (c : Continuous Y) (c' : ∀ s, Continuous (Y' s))
    (c'' : ∀ s, Continuous (Y'' s)) (d : ∀ s q, HasDerivAt (fun θ => Y (turn s θ * q)) (Y' s q) 0)
    (d' : ∀ s q, HasDerivAt (fun θ => Y' s (turn s θ * q)) (Y'' s q) 0) (spin : ∀ q, ∑ s, Y'' s q = -(j * (j + 1)) * Y q)
    (hj : 0 ≤ j) (z : 0 ≤ r) (l : r < 1) (b : S3) :
    ∫ q, Y q / ‖1 - r • (b⁻¹ * q).1‖ ^ 2 ∂haarOn ⊤ = r ^ (2 * j) * Y b / (2 * j + 1) := by
  have y : HasSpin Y j := ⟨Y', Y'', fun s => ⟨c, c' s, d s⟩, fun s => ⟨c' s, c'' s, d' s⟩, spin⟩
  obtain ⟨N, h⟩ : ∃ N : ℕ, ∀ n ≠ N, (n : ℝ) / 2 ≠ j := ⟨⌊j * 2⌋₊, by rintro n h rfl; simp at h⟩
  simp only [div_eq_inv_mul (Y _)]
  rw [(hasSum_integral c (by rwa [abs_of_nonneg z]) b⁻¹).unique (hasSum_single N fun n k => by simp [y.integral_eq_zero hj (h n k)]), y.value hj h b]
  obtain rfl | k := eq_or_ne (N / 2 : ℝ) j
  · rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]; field_simp
  · simp [y.integral_eq_zero hj k]

end QuaternionForms
