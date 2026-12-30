import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.EulerProducts
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Complex.TaylorSeries

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset Automorphic
open Complex (I)

section Local

variable {q r : ℕ → ℂ}

def expo (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∑ j ∈ range (k + 1), q (j + 1) * expo q (k - j)) / (k + 1)

@[simp] theorem expCoeff_zero₂ : expo q 0 = 1 := by rw [expo]
@[simp] theorem expCoeff_one₂ : expo q 1 = q 1 := by simp [expo]

theorem expCoeff_succ (q) (k : ℕ) : expo q (k + 1) * (k + 1) = ∑ j ∈ range (k + 1), q (j + 1) * expo q (k - j) := by
  rw [expo, div_mul_cancel₀ _ k.cast_add_one_ne_zero]

theorem expCoeff_congr (k : ℕ) (h : ∀ j < k, q (j + 1) = r (j + 1)) : expo q k = expo r k := by
  induction k using Nat.strong_induction_on with | _ k e
  rcases k with _ | k; simp
  rw [expo, expo]; congr 1
  exact sum_congr rfl fun j m => by rw [h j (mem_range.1 m), e _ (by omega) fun i l => h i (by omega)]

theorem expCoeff_eq_of_recurrence {e : ℕ → ℂ} (z : e 0 = 1) (h : ∀ k : ℕ, e (k + 1) * (k + 1) = ∑ j ∈ range (k + 1), q (j + 1) * e (k - j)) : expo q = e := by
  ext k
  induction k using Nat.strong_induction_on with | _ k i
  rcases k with _ | k; simp [z]
  rw [expo, div_eq_iff k.cast_add_one_ne_zero, h]
  exact sum_congr rfl fun j _ => by rw [i _ (by omega)]

theorem expCoeff_mul_pow (q : ℕ → ℂ) (z : ℂ) : expo (fun k => q k * z ^ k) = fun k => expo q k * z ^ k := by
  refine expCoeff_eq_of_recurrence (by simp) fun k => ?_
  rw [mul_right_comm, expCoeff_succ, sum_mul]
  refine sum_congr rfl fun j m => ?_
  rw [show k + 1 = j + 1 + (k - j) by grind, pow_add]; ring

theorem expCoeff_pow (z : ℂ) : expo (z ^ ·) = (z ^ ·) := by
  simpa [show expo 1 = 1 from expCoeff_eq_of_recurrence rfl (by simp)] using expCoeff_mul_pow 1 z

open PowerSeries in
theorem expCoeff_add (q r : ℕ → ℂ) : expo (fun k => q k + r k) = fun k => ∑ j ∈ range (k + 1), expo q j * expo r (k - j) := by
  have c (a b : PowerSeries ℂ) (k) := (coeff_mul k a b).trans (Nat.sum_antidiagonal_eq_sum_range_succ_mk _ k)
  have d (q) : d⁄dX (mk (expo q)) = mk (fun j => q (j + 1)) * mk (expo q) := by ext k; simp [coeff_derivative, c, expCoeff_succ]
  have : d⁄dX (PowerSeries.mk (expo q) * PowerSeries.mk (expo r)) = (mk (fun j => q (j + 1)) + mk fun j => r (j + 1)) * (mk (expo q) * mk (expo r)) := by
    simp only [Derivation.leibniz, d, smul_eq_mul]; ring
  exact expCoeff_eq_of_recurrence (by simp) fun k => by simpa only [coeff_derivative, c, map_add, coeff_mk] using congrArg (PowerSeries.coeff k) this

theorem sym3_eq_expCoeff_powerSum (α : Fin 3 → ℂ) : sym₃ α = expo fun k => ∑ i, α i ^ k := by
  simp only [Fin.sum_univ_three, expCoeff_add, expCoeff_pow]; rfl

theorem hasSum_expCoeff_exp {s : Finset ℕ} (z : ∀ k ∉ s, q k = 0) : HasSum (expo q) (Complex.exp (∑ k ∈ s, q k / k)) := by
  let P (z : ℂ) := ∑ k ∈ s, q k / k * z ^ k
  let E (z) := Complex.exp (P z)
  have p : Differentiable ℂ P := by fun_prop
  have d : deriv E = deriv P * E := funext fun z => (deriv_cexp (p z)).trans (mul_comm ..)
  have c (j : ℕ) : iteratedDeriv j (deriv P) 0 = q (j + 1) * j.factorial := by
    rw [← iteratedDeriv_succ', iteratedDeriv_fun_sum (by fun_prop)]
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rw [sum_eq_single (j + 1) (fun b _ n => by simp [n.symm]) (by grind)]; simp [Nat.factorial_succ]; field_simp
  rw [expCoeff_eq_of_recurrence (e := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k E 0)]
  · simpa [E, P] using Complex.hasSum_taylorSeries_of_entire p.cexp 0 1
  · simp [E, show P 0 = 0 from sum_eq_zero fun k _ => by cases k <;> simp]
  intro k
  rw [iteratedDeriv_succ', d, iteratedDeriv_mul p.deriv.contDiff.contDiffAt p.cexp.contDiff.contDiffAt, mul_sum, sum_mul]
  refine sum_congr rfl fun j m => ?_
  rw [c, Nat.cast_choose _ (mem_range_succ_iff.1 m), Nat.factorial_succ]; push_cast; field_simp [Nat.factorial_ne_zero]; rfl

theorem norm_expCoeff_le {n : ℕ} (h : ∀ k, ‖q (k + 1)‖ ≤ n) (k) : ‖expo q k‖ ≤ (k + 1) ^ n := by
  refine (single_le_sum (f := (‖expo q ·‖)) (by simp) (self_mem_range_succ k)).trans ?_
  induction k with
  | zero => simp
  | succ k i =>
    have : ‖expo q (k + 1)‖ ≤ n * (k + 1) ^ n / (k + 1) := by
      rw [← sum_range_reflect] at i
      grw [expo, norm_div, norm_sum_le, ← i, mul_sum]; norm_cast; gcongr with j; grw [norm_mul, h]; rfl
    have b := one_add_mul_le_pow (a := (k + 1 : ℝ)⁻¹) (le_trans (b := 0) (by simp) (by positivity)) n
    grw [sum_range_succ, i, this]
    calc _ = (k + 1 : ℝ) ^ n * (1 + n * (k + 1 : ℝ)⁻¹) := by ring
      _ ≤ _ := by grw [b, ← mul_pow]; gcongr; push_cast; field_simp; rfl

end Local

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {Z : ℝ} {q r : Place F → ℕ → ℂ} {𝔫 : Ideal (𝓞 F)}

def term (ψ : Hecke F) (t : ℝ) : Ideal (𝓞 F) →*₀ ℂ where
  toFun 𝔫 := ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)
  map_zero' := by rw [map_zero, zero_div]
  map_one' := by rw [map_one, map_one]; simp
  map_mul' a b := by simp only [map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring

theorem poly_eq (Z c) (ψ : Hecke F) (t) : poly Z c ψ t = ∑ 𝔫 ∈ ideals F Z, c 𝔫 * term ψ t 𝔫 := sum_congr rfl fun _ _ => mul_div_assoc ..

variable (F) in
def powers (Z : ℝ) : Finset (Place F × ℕ) := {x ∈ primes F Z ×ˢ Icc 1 ⌊Z⌋₊ | (pnorm x.1 : ℝ) ^ x.2 ≤ Z}

theorem mem_powers {x} : x ∈ powers F Z ↔ x.2 ≠ 0 ∧ (pnorm x.1 : ℝ) ^ x.2 ≤ Z := by
  simp only [powers, mem_filter, mem_product, mem_primes, mem_Icc]
  have := two_le_pnorm x.1
  refine ⟨by grind, fun ⟨a, b⟩ => ⟨⟨(le_self_pow₀ (by linarith) a).trans b, by omega, Nat.le_floor ?_⟩, b⟩⟩
  grw [← b, ← this]; exact_mod_cast Nat.lt_two_pow_self.le

def logSum (Z : ℝ) (q : Place F → ℕ → ℂ) (ψ : Hecke F) (t : ℝ) : ℂ := ∑ x ∈ powers F Z, q x.1 x.2 / x.2 * term ψ t x.1.asIdeal ^ x.2

def sums (A : Series S) (v : Place F) (k : ℕ) : ℂ := ∑ i, A.α v i ^ k

theorem log_eq (A : Series S) (Z) : A.log Z = logSum Z (sums A) := by
  ext ψ t; simp only [Series.log, logSum, powers, sum_filter, sum_product]; rfl

def coeffs (q : Place F → ℕ → ℂ) : Ideal (𝓞 F) → ℂ := euler fun v => expo (q v)

theorem coeff_eq_coeffs (A : Series S) : A.coeff = coeffs (sums A) := by simp only [Series.coeff, sym3_eq_expCoeff_powerSum]; rfl
@[simp] theorem coeffs_top : coeffs q ⊤ = 1 := euler_top (by simp)
@[simp] theorem coeffs_prime (v : Place F) : coeffs q v.asIdeal = q v 1 := (euler_prime (by simp) v).trans expCoeff_one₂

theorem coeffs_pow_mul {v : Place F} (h : ¬v.asIdeal ∣ 𝔫) (k : ℕ) : coeffs q (v.asIdeal ^ k * 𝔫) = expo (q v) k * coeffs q 𝔫 :=
  euler_pow_mul (by simp) h k

theorem exists_series (Z) (q : Place F → ℕ → ℂ) : ∃ c : Ideal (𝓞 F) → ℂ, (∀ 𝔫 ∈ ideals F Z, c 𝔫 = coeffs q 𝔫) ∧
    ∀ ψ t, HasSum (fun 𝔫 => c 𝔫 * term ψ t 𝔫) (Complex.exp (logSum Z q ψ t)) := by
  classical
  let r (v k) := if (v, k) ∈ powers F Z then q v k else 0
  refine ⟨coeffs r, fun 𝔫 m => finprod_congr fun v => expCoeff_congr _ fun j l => ite_eq_left (mem_powers.2 ⟨by simp, ?_⟩), fun ψ t => ?_⟩
  · rw [mem_ideals] at m
    simpa using (absNorm_le_of_dvd m.1 (pow_dvd_of_le_multiplicity l)).trans m.2
  have s (v : Place F) := hasSum_expCoeff_exp (q := fun k => r v k * term ψ t v.asIdeal ^ k) (s := Icc 1 ⌊Z⌋₊) fun k n => by
    simp only [r, powers, mem_filter, mem_product, n]; simp
  have h := hasSum_smooth (g := fun 𝔫 => coeffs r 𝔫 * term ψ t 𝔫) (by simpa using (term ψ t).map_one)
    (fun v k 𝔫 n => by simp only [coeffs_pow_mul n, expCoeff_mul_pow, map_mul, map_pow]; ring) (fun v => (s v).summable) (primes F Z)
  rw [hasSum_subtype_iff_of_support_subset] at h
  · convert h using 1
    simp only [(s _).tsum_eq, ← Complex.exp_sum, logSum, powers, sum_filter, sum_product]
    congr! 3 with v m k n
    simp only [r, powers, mem_filter, mem_product, m, n, true_and]; split <;> ring
  intro 𝔫 n
  have z : 𝔫 ≠ ⊥ := by rintro rfl; exact n (mul_eq_zero_of_right _ (term ψ t).map_zero)
  refine ⟨z, fun v d => by_contra fun m => n ?_⟩
  obtain ⟨_ | k, 𝔪, c, rfl⟩ := exists_pow_mul v z
  · simp_all
  · simp [coeffs_pow_mul c, expo, r, powers, m]

open Classical in
def pairs (𝔫 : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F) × Ideal (𝓞 F)) := {x ∈ divisors 𝔫 ×ˢ divisors 𝔫 | x.1 * x.2 = 𝔫}

theorem mem_pairs (h : 𝔫 ≠ ⊥) {x} : x ∈ pairs 𝔫 ↔ x.1 * x.2 = 𝔫 := by
  simp only [pairs, mem_filter, mem_product, mem_divisors h, and_iff_right_iff_imp]
  rintro rfl; simp

theorem coeffs_add (q r : Place F → ℕ → ℂ) (h : 𝔫 ≠ ⊥) : coeffs (q + r) 𝔫 = ∑ x ∈ pairs 𝔫, coeffs q x.1 * coeffs r x.2 := by
  refine ideal_induction h ?_ fun v k 𝔫 n e => ?_
  · rw [show pairs (⊤ : Ideal (𝓞 F)) = {(⊤, ⊤)} by ext ⟨a, b⟩; rw [mem_pairs top_ne_bot]; simpa using mul_eq_one (a := a) (b := b)]
    simp
  have z := ne_bot_of_not_dvd n
  have z' : v.asIdeal ^ k * 𝔫 ≠ ⊥ := mul_ne_zero (pow_ne_zero _ v.ne_bot) z
  have c {x} (m : x ∈ pairs 𝔫) : ¬v.asIdeal ∣ x.1 ∧ ¬v.asIdeal ∣ x.2 := by rwa [← not_or, ← v.prime.dvd_mul, (mem_pairs z).1 m]
  have u {i j : ℕ} {a b} (m : ¬v.asIdeal ∣ a) (n : ¬v.asIdeal ∣ b) (e : v.asIdeal ^ i * a = v.asIdeal ^ j * b) : i = j ∧ a = b := by
    obtain rfl : i = j := by rw [← mult_pow_mul m i, e, mult_pow_mul n]
    exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) e⟩
  rw [coeffs_pow_mul n, e, show expo ((q + r) v) = _ from expCoeff_add (q v) (r v), sum_mul_sum, ← sum_product']
  refine sum_bij (fun x _ => (v.asIdeal ^ x.1 * x.2.1, v.asIdeal ^ (k - x.1) * x.2.2)) (fun x m => ?_) (fun x m y m' e => ?_) (fun ⟨a, b⟩ m => ?_) fun x m => ?_
  · rw [mem_product, mem_range_succ_iff, mem_pairs z] at m
    rw [mem_pairs z', mul_mul_mul_comm, pow_mul_pow_sub _ m.1, m.2]
  · have a := c (mem_product.1 m).2; have b := c (mem_product.1 m').2
    have i := u a.1 b.1 (congrArg Prod.fst e)
    exact Prod.ext i.1 (Prod.ext i.2 (u a.2 b.2 (congrArg Prod.snd e)).2)
  · rw [mem_pairs z'] at m; rw [← m] at z'
    obtain ⟨i, a, s, rfl⟩ := exists_pow_mul v (𝔫 := a) (left_ne_zero_of_mul z')
    obtain ⟨j, b, t, rfl⟩ := exists_pow_mul v (𝔫 := b) (right_ne_zero_of_mul z')
    rw [mul_mul_mul_comm, ← pow_add] at m
    obtain ⟨rfl, e⟩ := u (v.prime.not_dvd_mul s t) n m
    exact ⟨(i, a, b), by simp [mem_pairs z, e], by simp⟩
  · have a := c (mem_product.1 m).2
    rw [coeffs_pow_mul a.1, coeffs_pow_mul a.2]; ring

end SteinbergRankThree.Analysis.Blocks
