import Gln.GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Automorphic.Series
open Statement MeasureTheory Finset
open UpperHalfPlane hiding I
open scoped Real

def ex (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by simp [ex, mul_add, Complex.exp_add]
@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]
@[simp] theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := by simp [ex, Complex.norm_exp]
@[fun_prop] theorem continuous_ex : Continuous ex := by unfold ex; fun_prop

theorem ex_eq_one {x : ℝ} : ex x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ex, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero]; norm_cast

theorem ex_congr {x y : ℝ} (n : ℤ) (h : x = y + n) : ex x = ex y := by rw [h, ex_add, ex_eq_one.2 ⟨n, rfl⟩, mul_one]

theorem ex_div_eq_one {n : ℤ} {d : ℕ} (h : d ≠ 0) : ex (n / d) = 1 ↔ (d : ℤ) ∣ n := by
  rw [ex_eq_one]
  refine exists_congr fun k => ?_
  rw [div_eq_iff (by simpa), mul_comm]; norm_cast

def pt (x y : ℝ) : ℍ := x +ᵥ ofComplex (y * Complex.I)

variable {f g : ℍ → ℂ} {x y : ℝ}

theorem coe_pt (h : 0 < y) : (pt x y : ℂ) = x + y * Complex.I := by
  rw [pt, coe_vadd, ofComplex_apply_of_im_pos (by simpa)]

theorem im_pt (h : 0 < y) : (pt x y).im = y := by rw [← coe_im, coe_pt h]; simp
theorem re_pt (h : 0 < y) : (pt x y).re = x := by rw [← coe_re, coe_pt h]; simp
@[simp] theorem pt_re_im (z : ℍ) : pt z.re z.im = z := UpperHalfPlane.ext (by rw [coe_pt z.im_pos, re_add_im])
theorem vadd_pt (t x y : ℝ) : t +ᵥ pt x y = pt (t + x) y := vadd_vadd ..
theorem ofComplex_eq_pt {z : ℂ} (h : 0 < y) (e : z = x + y * Complex.I) : ofComplex z = pt x y := by
  rw [e, ← coe_pt h, ofComplex_apply]

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {u : X → ℝ} {v : X → ℍ} (a : Continuous u) (b : Continuous v) :
    Continuous fun x => u x +ᵥ v x :=
  isEmbedding_coe.continuous_iff.2 (by simp only [Function.comp_def, coe_vadd]; fun_prop)

@[fun_prop] theorem continuous_pt {X : Type*} [TopologicalSpace X] {u : X → ℝ} (a : Continuous u) (y : ℝ) : Continuous fun x => pt (u x) y :=
  continuous_shift a continuous_const

structure IsPeriodic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  shift (z : ℍ) : f ((1 : ℝ) +ᵥ z) = f z

theorem IsPeriodic.periodic (h : IsPeriodic f) (y : ℝ) : Function.Periodic (fun x => f (pt x y)) 1 := fun x => by
  simpa [vadd_pt, add_comm] using h.shift (pt x y)

def co (φ : ℝ → ℂ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, ex (-(n * x)) * φ x

def coeff (f : ℍ → ℂ) (n : ℤ) (y : ℝ) : ℂ := co (fun x => f (pt x y)) n

section line
variable {φ ψ : ℝ → ℂ} {d : ℕ}

theorem co_mul (c : ℂ) (φ : ℝ → ℂ) (n : ℤ) : co (fun x => c * φ x) n = c * co φ n := by
  simp only [co, mul_left_comm _ c, intervalIntegral.integral_const_mul]

theorem co_add (a : Continuous φ) (b : Continuous ψ) (n : ℤ) : co (fun x => φ x + ψ x) n = co φ n + co ψ n := by
  simp only [co, mul_add]
  apply intervalIntegral.integral_add <;> exact Continuous.intervalIntegrable (by fun_prop) ..

theorem co_sub (a : Continuous φ) (b : Continuous ψ) (n : ℤ) : co (fun x => φ x - ψ x) n = co φ n - co ψ n := by
  simp only [co, mul_sub]
  apply intervalIntegral.integral_sub <;> exact Continuous.intervalIntegrable (by fun_prop) ..

theorem co_sum {ι : Type*} {s : Finset ι} {φ : ι → ℝ → ℂ} (a : ∀ i ∈ s, Continuous (φ i)) (n : ℤ) :
    co (fun x => ∑ i ∈ s, φ i x) n = ∑ i ∈ s, co (φ i) n := by
  simp only [co, mul_sum]
  exact intervalIntegral.integral_finsetSum fun i h => have := a i h; Continuous.intervalIntegrable (by fun_prop) ..

theorem co_shift (p : Function.Periodic φ 1) (t : ℝ) (n : ℤ) : co (fun x => φ (t + x)) n = ex (n * t) * co φ n := by
  have q : Function.Periodic (fun x : ℝ => ex (-(n * x)) * φ x) 1 := fun x =>
    congr($(ex_congr (-n) (by push_cast; ring)) * $(p x))
  have e := q.intervalIntegral_add_eq 0 t
  have k := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun x : ℝ => ex (-(n * x)) * φ x) t
  rw [zero_add] at e
  rw [add_zero] at k
  rw [co, co, e, ← k, ← intervalIntegral.integral_const_mul]
  congr 1; ext x
  rw [← mul_assoc, ← ex_add]; congr 2; ring

theorem co_fold (c : Continuous φ) (h : d ≠ 0) (n : ℤ) : co (fun x => ∑ b ∈ range d, φ ((x + b) / d)) n = d * co φ (n * d) := by
  have z : (d : ℝ) ≠ 0 := by simpa
  have e := intervalIntegral.sum_integral_adjacent_intervals (f := fun x : ℝ => ex (-(n * d * x)) * φ x) (μ := volume)
    (a := fun b : ℕ => b / d) (n := d) fun _ _ => Continuous.intervalIntegrable (by fun_prop) ..
  simp only [Nat.cast_zero, zero_div, div_self z] at e
  rw [co_sum fun _ _ => by fun_prop, co, Int.cast_mul, Int.cast_natCast, ← e, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have k := intervalIntegral.integral_comp_div_add (a := 0) (b := 1) (fun x : ℝ => ex (-(n * d * x)) * φ x) z (b / d)
  simp only [← add_div, zero_add, Complex.real_smul, Complex.ofReal_natCast] at k
  rw [Nat.cast_succ, add_comm _ (1 : ℝ), ← k, co]
  congr 1; ext x; congr 1
  exact ex_congr (n * b) (by push_cast; field_simp; ring)

theorem co_dilate (c : Continuous φ) (p : Function.Periodic φ 1) (h : d ≠ 0) (n : ℤ) :
    co (fun x => φ (d * x)) n = if (d : ℤ) ∣ n then co φ (n / d) else 0 := by
  have z : (d : ℝ) ≠ 0 := by simpa
  have q (x : ℝ) (b : ℕ) : φ (x + b) = φ x := by simpa using p.nat_mul b x
  split_ifs with k
  · have e := co_fold (φ := fun x => φ (d * x)) (by fun_prop) h (n / d)
    simpa [mul_div_cancel₀ _ z, q, co_mul, Int.ediv_mul_cancel k, h] using e.symm
  · have e := co_shift (φ := fun x => φ (d * x)) (fun x => by simp [mul_add, q]) (d : ℝ)⁻¹ n
    simp only [mul_add, mul_inv_cancel₀ z, add_comm (1 : ℝ), p _] at e
    by_contra w
    exact k ((ex_div_eq_one h).1 ((mul_eq_right₀ w).1 e.symm))

theorem periodic_fold (p : Function.Periodic φ 1) (h : d ≠ 0) : Function.Periodic (fun x : ℝ => ∑ b ∈ range d, φ ((x + b) / d)) 1 := fun x => by
  have e := (sum_range_succ' (fun b : ℕ => φ ((x + b) / d)) d).symm.trans (sum_range_succ ..)
  rw [add_div x d, div_self (by simpa), p] at e
  simpa [add_assoc, add_comm (1 : ℝ)] using e

theorem fourierCoeff_lift (p : Function.Periodic φ 1) : fourierCoeff (T := 1) p.lift = co φ := by
  ext n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [fourier_coe_apply]
  simp [co, ex, mul_assoc]

end line

theorem coeff_smul (c : ℂ) (f : ℍ → ℂ) (n : ℤ) (y : ℝ) : coeff (c • f) n y = c * coeff f n y := co_mul ..

theorem coeff_add (a : Continuous f) (b : Continuous g) (n : ℤ) (y : ℝ) : coeff (f + g) n y = coeff f n y + coeff g n y :=
  co_add (by fun_prop) (by fun_prop) n

theorem coeff_sub (a : Continuous f) (b : Continuous g) (n : ℤ) (y : ℝ) : coeff (f - g) n y = coeff f n y - coeff g n y :=
  co_sub (by fun_prop) (by fun_prop) n

theorem norm_coeff_le {C : ℝ} (h : ∀ x, ‖f (pt x y)‖ ≤ C) (n : ℤ) : ‖coeff f n y‖ ≤ C :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x _ => by simpa using h x).trans (by simp)

theorem continuousOn_coeff (c : Continuous f) (n : ℤ) : ContinuousOn (coeff f n) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun p : Set.Ioi (0 : ℝ) × ℝ => pt p.2 p.1 :=
    isEmbedding_coe.continuous_iff.2 (Continuous.congr (by fun_prop) fun p => (coe_pt p.1.2).symm)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (y : Set.Ioi (0 : ℝ)) x => ex (-(n * x)) * f (pt x y))
    (.mul (by fun_prop) (c.comp this)) 0 1

namespace IsPeriodic

theorem coeff_shift (h : IsPeriodic f) (t : ℝ) (n : ℤ) (y : ℝ) : coeff (fun z => f (t +ᵥ z)) n y = ex (n * t) * coeff f n y := by
  simpa only [coeff, vadd_pt] using co_shift (h.periodic y) t n

theorem coeff_dilate (h : IsPeriodic f) {d : ℕ} (z : d ≠ 0) (n : ℤ) (p : 0 < y) :
    coeff (fun z => f (ofComplex (d * z))) n y = if (d : ℤ) ∣ n then coeff f (n / d) (d * y) else 0 := by
  have := h.continuous
  refine Eq.trans ?_ (co_dilate (by fun_prop) (h.periodic (d * y)) z n)
  rw [coeff]; congr 1; ext x; congr 1
  exact ofComplex_eq_pt (by positivity) (by rw [coe_pt p]; push_cast; ring)

theorem hasSum (h : IsPeriodic f) (s : Summable (coeff f · y)) (x : ℝ) : HasSum (fun n : ℤ => coeff f n y * ex (n * x)) (f (pt x y)) := by
  have := h.continuous
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨(h.periodic y).lift, continuous_coinduced_dom.2 (show Continuous fun x => f (pt x y) by fun_prop)⟩
  have e : fourierCoeff F = (coeff f · y) := fourierCoeff_lift (h.periodic y)
  have k := has_pointwise_sum_fourier_series_of_summable (e ▸ s) (x : AddCircle (1 : ℝ))
  refine k.congr_fun fun n => ?_
  rw [e, fourier_coe_apply]; simp [ex, mul_assoc]

theorem eq_zero (h : IsPeriodic f) (k : ∀ n, ∀ y > 0, coeff f n y = 0) : f = 0 := by
  ext z
  have e := h.hasSum (y := z.im) (by simp [k _ _ z.im_pos]) z.re
  simpa [k _ _ z.im_pos] using e.tsum_eq.symm

theorem coeff_hecke (h : IsPeriodic f) (N n : ℕ) (m : ℤ) (p : 0 < y) : coeff (hecke N n f) m y =
    (∑ d ∈ n.divisors with (n / d).Coprime N,
      if ((n / d : ℕ) : ℤ) ∣ m then d * coeff f (m / (n / d : ℕ) * d) ((n / d : ℕ) * y / d) else 0) / √n := by
  have c := h.continuous
  have k (d : ℕ) (i : d ∈ n.divisors.filter fun d => (n / d).Coprime N) : d ≠ 0 ∧ n / d ≠ 0 ∧ d ∣ n :=
    have i := (mem_filter.1 i).1
    ⟨(Nat.pos_of_mem_divisors i).ne', (Nat.div_pos (Nat.divisor_le i) (Nat.pos_of_mem_divisors i)).ne', Nat.dvd_of_mem_divisors i⟩
  have e (x : ℝ) : hecke N n f (pt x y) = (√n : ℂ)⁻¹ * ∑ d ∈ n.divisors with (n / d).Coprime N, ∑ b ∈ range d,
      f (pt (((n / d : ℕ) * x + b) / d) ((n / d : ℕ) * y / d)) := by
    rw [hecke, div_eq_inv_mul]; congr 1
    refine sum_congr rfl fun d i => sum_congr rfl fun b _ => ?_
    obtain ⟨u, v, w⟩ := k d i
    rw [← Nat.cast_div_charZero w]
    generalize n / d = a at v
    exact congrArg f (ofComplex_eq_pt (by positivity) (by rw [coe_pt p]; push_cast; ring))
  rw [coeff, funext e, co_mul, co_sum fun _ _ => by fun_prop, div_eq_inv_mul]; congr 1
  refine sum_congr rfl fun d i => ?_
  obtain ⟨u, v, -⟩ := k d i
  rw [co_dilate (by fun_prop) (periodic_fold (h.periodic _) u) v, co_fold (φ := fun x => f (pt x _)) (by fun_prop) u]; rfl

theorem coeff_hecke_prime (h : IsPeriodic f) (N : ℕ) {p : ℕ} (q : p.Prime) (m : ℤ) (k : 0 < y) : coeff (hecke N p f) m y =
    (p * coeff f (m * p) (y / p) + if ¬p ∣ N ∧ (p : ℤ) ∣ m then coeff f (m / p) (p * y) else 0) / √p := by
  rw [h.coeff_hecke N p m k, q.divisors, sum_filter, sum_pair q.ne_one.symm, add_comm, Nat.div_self q.pos, Nat.div_one]
  simp only [q.coprime_iff_not_dvd, ite_and]; simp

theorem coeff_hecke_coprime (h : IsPeriodic f) (N : ℕ) {n : ℕ} {m : ℤ} (z : n ≠ 0) (c : n.Coprime m.natAbs) (k : 0 < y) :
    coeff (hecke N n f) m y = √n * coeff f (m * n) (y / n) := by
  have s := Nat.div_self (Nat.pos_of_ne_zero z)
  rw [h.coeff_hecke N n m k, sum_eq_single_of_mem n (by simp [s, z]), s]
  · conv_rhs => rw [← Real.div_sqrt]
    simp [-Real.div_sqrt]; ring
  · refine fun d i w => ite_eq_right fun u => w ?_
    have v := Nat.dvd_of_mem_divisors (mem_filter.1 i).1
    exact Nat.eq_of_dvd_of_div_eq_one v (Nat.eq_one_of_dvd_coprimes c (Nat.div_dvd_of_dvd v) (Int.natCast_dvd.1 u))

end IsPeriodic

theorem parseval (c : Continuous f) (y : ℝ) : HasSum (fun n => ‖coeff f n y‖ ^ 2) (∫ x in (0 : ℝ)..1, ‖f (pt x y)‖ ^ 2) := by
  have e := hasSum_sq_fourierCoeffOn (f := fun x => f (pt x y)) zero_lt_one
    ((memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))).2 (Continuous.integrableOn_Ioc (by fun_prop)))
  simp only [fourierCoeffOn_eq_integral, fourier_coe_apply] at e
  simpa [coeff, co, ex, mul_assoc] using e

end Maass.Automorphic.Series
