import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter ArithmeticFunction Finset

def Hasse (p : ℕ) (P : ℤ[X]) : Prop := ∃ a b : ℂ, ‖a‖ ≤ √p ∧ ‖b‖ ≤ √p ∧ P.map (Int.castRingHom ℂ) = (1 - C a * X) * (1 - C b * X)

theorem Hasse.coeff_zero {p P} (h : Hasse p P) : P.coeff 0 = 1 := by
  obtain ⟨a, b, -, -, e⟩ := h
  simpa using congrArg (coeff · 0) e

theorem geom (a : ℂ) : (PowerSeries.mk fun n => a ^ n) * (1 - PowerSeries.C a * .X) = 1 := by
  simpa [PowerSeries.rescale_mk, PowerSeries.rescale_X] using congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)

theorem Hasse.series {p P} (h : Hasse p P) : (∀ k, ‖((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ)‖ ≤ (k + 1) * √p ^ k) ∧
    ∀ x : ℂ, √p * ‖x‖ < 1 → aeval x P ≠ 0 ∧ ∑' k, ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) * x ^ k = (aeval x P)⁻¹ := by
  have z := h.coeff_zero
  obtain ⟨a, b, ha, hb, e⟩ := h
  have i := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (PowerSeries.mul_invOfUnit (P : PowerSeries ℤ) 1 (by simpa using z))
  have m : PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ) = (1 - .C a * .X) * (1 - .C b * .X) := by
    trans ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ)
    · ext; simp
    · rw [e]; simp
  rw [map_mul, map_one, m] at i
  have j : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) = (.mk fun n => a ^ n) * .mk fun n => b ^ n :=
    (left_inv_eq_right_inv (by rw [mul_mul_mul_comm, geom, geom, one_mul]) i).symm
  have c (k) : ((PowerSeries.coeff k (PowerSeries.invOfUnit (P : PowerSeries ℤ) 1) : ℤ) : ℂ) = ∑ q ∈ antidiagonal k, a ^ q.1 * b ^ q.2 := by
    simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff k) j
  simp only [c]
  refine ⟨fun k => (norm_sum_le_of_le _ (n := fun _ => √p ^ k) fun q hq => ?_).trans (by simp), fun x hx => ?_⟩
  · rw [← mem_antidiagonal.1 hq, pow_add, norm_mul, norm_pow, norm_pow]; gcongr
  have la : ‖a * x‖ < 1 := by rw [norm_mul]; grw [ha]; exact hx
  have lb : ‖b * x‖ < 1 := by rw [norm_mul]; grw [hb]; exact hx
  have v : aeval x P = (1 - a * x) * (1 - b * x) := by
    rw [← eval_map_algebraMap, algebraMap_int_eq, e]; simp
  refine ⟨v ▸ mul_ne_zero (isUnit_one_sub_of_norm_lt_one la).ne_zero (isUnit_one_sub_of_norm_lt_one lb).ne_zero, ?_⟩
  rw [v, mul_inv, ← tsum_geometric_of_norm_lt_one la, ← tsum_geometric_of_norm_lt_one lb,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_geometric_of_norm_lt_one la) (summable_norm_geometric_of_norm_lt_one lb)]
  refine tsum_congr fun k => (sum_mul ..).trans (sum_congr rfl fun q hq => ?_)
  rw [← mem_antidiagonal.1 hq]; ring

theorem small (p : Nat.Primes) {s : ℂ} (h : 1 / 2 < s.re) : √(p : ℕ) * ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have one : (1 : ℝ) < p.1 := mod_cast p.2.one_lt
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
  exact Real.rpow_lt_one_of_one_lt_of_neg one (by rw [Complex.neg_re]; linarith)

theorem mul_apply_pow {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction ℤ) (h : ∀ j, g (p ^ j) = (1 : ArithmeticFunction ℤ) (p ^ j)) (k) :
    (f * g) (p ^ k) = f (p ^ k) := by
  conv_rhs => rw [← mul_one f]
  rw [mul_apply, mul_apply]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ (Nat.mem_divisorsAntidiagonal.1 hq).1)
  rw [e, h]

variable {ι : Type} (e : ι ≃ Nat.Primes)

theorem euler_apply (f : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1) (i : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (e i).1 (f i)) ((e i).1 ^ k) = (f i).coeff k := by
  classical
  have : Northcott fun i => (e i).1 := ⟨fun n => (Set.finite_Iic n).preimage (f := fun i => (e i).1) (Nat.Primes.coe_nat_injective.comp e.injective).injOn⟩
  obtain ⟨s, h, m⟩ := ((tendsTo_eulerProduct_ofPowerSeries (fun i => (e i).1) f hf ((e i).1 ^ k)).and (eventually_ge_atTop {i})).exists
  rw [← h, ← mul_prod_erase s _ (m (mem_singleton_self i)), mul_apply_pow (e i).2, ofPowerSeries_apply_pow (e i).2.one_lt]
  refine prod_induction _ (fun g : ArithmeticFunction ℤ => ∀ j, g ((e i).1 ^ j) = (1 : ArithmeticFunction ℤ) ((e i).1 ^ j))
    (fun a b ha hb j => by rw [mul_apply_pow (e i).2 a b hb, ha]) (fun _ => rfl) fun l hl j => ?_
  rcases eq_or_ne j 0 with rfl | n
  · simp [hf]
  rw [ofPowerSeries_apply (e l).2.one_lt, Function.extend_apply', one_apply_ne (Nat.one_lt_pow n (e i).2.one_lt).ne']; · rfl
  rintro ⟨a, ha⟩
  exact ne_of_mem_erase hl (e.injective (Subtype.ext (Nat.prime_eq_prime_of_dvd_pow (e i).2 (e l).2 (m := a) (ha ▸ dvd_pow_self _ n)).symm))

theorem euler_hasProd (P : ι → ℤ[X]) (h : ∀ i, Hasse (e i) (P i)) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes => (aeval ((p : ℂ) ^ (-s)) (P (e.symm p)))⁻¹)
      (LSeries ((↑) ∘ eulerProduct fun i => ofPowerSeries (e i).1 (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) s) := by
  have one (i) : (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1).constantCoeff = 1 := by simp
  have ap (p : Nat.Primes) := euler_apply e _ one (e.symm p)
  have H (p) := (h (e.symm p)).series
  have mul := isMultiplicative_eulerProduct _ fun i => isMultiplicative_ofPowerSeries_of_isPrimePow (e i).1 (e i).2.isPrimePow _ (one i)
  simp only [Equiv.apply_symm_apply] at ap H
  generalize (eulerProduct fun i => ofPowerSeries (e i).1 (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) = A at *
  have bound (n : ℕ) : ‖(A n : ℂ)‖ ≤ n.divisors.card * √n := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp
    | one => simp [mul.1]
    | prime_pow p k hp _ =>
      refine (ap ⟨p, hp⟩ k ▸ (H ⟨p, hp⟩).1 k).trans_eq ?_
      rw [Nat.divisors_prime_pow hp, card_map, card_range]; push_cast
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_pow_comm (by positivity)]
    | coprime a b _ _ c ha hb =>
      rw [mul.2 c, Nat.Coprime.card_divisors_mul c]; push_cast
      rw [norm_mul, Real.sqrt_mul (by positivity), mul_mul_mul_comm]; gcongr
  have sum : Summable fun n => ‖LSeries.term ((↑) ∘ A) s n‖ := by
    have z := LSeriesSummable_one_iff.2 (show 1 < (s - (1 / 2 : ℝ)).re by rw [Complex.sub_re, Complex.ofReal_re]; linarith)
    refine (z.convolution z).norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; split_ifs with n0; · rfl
    have d : LSeries.convolution (1 : ℕ → ℂ) 1 n = n.divisors.card := by
      simp [LSeries.convolution_def, ← Nat.map_div_right_divisors]
    rw [d, Complex.sub_re, Complex.ofReal_re, Real.rpow_sub (by positivity), div_div_eq_mul_div, ← Real.sqrt_eq_rpow, Complex.norm_natCast]
    gcongr; exact bound n
  have t (n) : LSeries.term ((↑) ∘ A) s n = A n * (n : ℂ) ^ (-s) := LSeries.term_def₀ (by simp) ..
  refine (EulerProduct.eulerProduct_hasProd (by simp [mul.1]) (fun {a b} c => ?_) sum (by simp)).congr_fun fun p => ?_
  · rw [t, t, t, mul.2 c, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; push_cast; ring
  rw [← ((H p).2 _ (small p (by linarith))).2]
  refine tsum_congr fun k => ?_
  rw [t, ap, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

end GaussianFoundations.Motives.Series
