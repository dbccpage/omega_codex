import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.CongruentPairSums
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.QuadraticCharacters

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset ComplexConjugate MeasureTheory
open Complex (I)
open Real (exp log)
open scoped Classical Real
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {𝔞 : Ideal (𝓞 F)} {g : ℝ → ℂ}

namespace Sums

def energy (a : Ideal (𝓞 F) → ℂ) (Z : ℝ) (ψ : Hecke F) : ℝ :=
  ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 / (1 + t ^ 2)

theorem energy_nonneg (Z ψ) : 0 ≤ energy a Z ψ := by unfold energy; positivity

variable (a) in
theorem sum_energy (s : Sieve F) : ∃ C ≥ (0 : ℝ), ∃ N : ℕ, ∀ Q ≥ (1 : ℝ), ∀ ψ : Ideal (𝓞 F) → (𝓞 F → ℂ) → Hecke F,
    (∀ 𝔠, ∀ χ ∈ chars 𝔠, (ψ 𝔠 χ).Primitive ∧ (ψ 𝔠 χ).𝔪 = 𝔠 ∧ (ψ 𝔠 χ).fin = χ ∧ drift (ψ 𝔠 χ) = 0) → ∀ Z ≤ Q ^ 2, ∀ x, Z ≤ exp x →
      ∑ 𝔠 ∈ ideals F Q, 𝔠.absNorm / totient 𝔠 * ∑ χ ∈ chars 𝔠, (1 + energy a Z (ψ 𝔠 χ)) / archSize (ψ 𝔠 χ) 0 ^ N ≤ C * Q ^ 2 * (1 + mass a x) := by
  obtain ⟨C, N, s⟩ := s
  obtain ⟨D, p, card⟩ := card_ideals_le F
  refine ⟨max D (|C| * π), by positivity, N, fun Q one ψ h Z z x l => ?_⟩
  simp only [add_div, sum_add_distrib, mul_add]
  refine add_le_add ?_ ?_
  · grw [sum_le_card_nsmul _ _ Q fun 𝔠 m => ?_, nsmul_eq_mul, card Q (by positivity), ← le_max_left]
    · exact le_of_eq (by ring)
    grw [sum_le_card_nsmul _ _ 1 fun χ _ => div_le_self zero_le_one (one_le_pow₀ (one_le_archSize ..)), nsmul_one,
      card_chars_le (mem_ideals.1 m).1, div_mul_comm, div_self_le_one, one_mul, (mem_ideals.1 m).2]
  have norm (n : ℕ) (t : ℝ) : ‖(n : ℂ) ^ (1 / 2 + t * I)‖ = √n := by
    rw [Complex.norm_natCast_cpow_of_re_ne_zero] <;> simp [Real.sqrt_eq_rpow]
  have int (ψ : Hecke F) : Integrable fun t : ℝ => ‖∑ 𝔫 ∈ ideals F Z, a 𝔫 * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 / (1 + t ^ 2) / archSize ψ 0 ^ N :=
    (integrable_inv_one_add_sq.bdd_mul (c := (∑ 𝔫 ∈ ideals F Z, ‖a 𝔫 * ψ.χ 𝔫‖ / √𝔫.absNorm) ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t => by grw [norm_pow, norm_norm, norm_sum_le]; simp only [norm_div, norm, le_rfl])).div_const _
  simp only [energy, ← integral_div, ← integral_finsetSum _ fun χ _ => int (ψ _ χ), ← integral_const_mul]
  rw [← integral_finsetSum _ fun 𝔠 _ => (integrable_finsetSum _ fun χ _ => int (ψ 𝔠 χ)).const_mul _]
  refine (integral_mono (integrable_finsetSum _ fun 𝔠 _ => (integrable_finsetSum _ fun χ _ => int (ψ 𝔠 χ)).const_mul _)
    (integrable_inv_one_add_sq.const_mul (|C| * Q ^ 2 * mass a x)) fun t => ?_).trans ?_
  · have := s Q one ψ h Z z fun 𝔫 => a 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)
    simp only [norm_div, norm, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div (a _)] at this
    simp only [div_right_comm _ (1 + t ^ 2), ← sum_div, ← mul_div_assoc]
    grw [this, ← div_eq_mul_inv, mass]
    gcongr
    exacts [le_abs_self C, ideals_mono l]
  · have : 0 ≤ mass a x := by unfold mass; positivity
    grw [integral_const_mul, integral_univ_inv_one_add_sq, ← le_max_right]
    exact le_of_eq (by ring)

theorem sum_linear (w : Weight a g) (r : ∀ A, Nonempty (Resolution a 𝔞 A)) (M : ℕ) : ∃ C ≥ (0 : ℝ), ∃ (A : _) (r : Resolution a 𝔞 A),
    ∀ x : _ × _, x.1 ≠ ⊥ → x.2 ≠ ⊥ → ∀ (K : Finset ℕ) Q 𝔠, ∀ χ ∈ chars 𝔠, ∃ ψ : Hecke F, (ψ.Primitive ∧ ψ.𝔪 = 𝔠 ∧ ψ.fin = χ ∧ drift ψ = 0) ∧
      (𝔠 ∈ ideals F Q → ∑ k ∈ K, exp k * ‖linear r g x 𝔠 χ 0 k‖ ^ 2 ≤
        C / Ideal.absNorm x.1 * ((1 + energy a (Q ^ (1.505 : ℝ)) ψ) / archSize ψ 0 ^ M)) := by
  obtain ⟨C, N, sec⟩ := w.second 0.005 (by norm_num)
  obtain ⟨r⟩ := r (M + N)
  refine ⟨|C|, abs_nonneg _, _, r, fun x d n K Q 𝔠 χ m => ?_⟩
  obtain ⟨ψ, h, ℓ, l, le⟩ := linear_le r w.compact d n m 0 K (fun k => exp k * conj (linear r g x 𝔠 χ 0 k)) (↑)
  rw [show pitch (0 : Point F) = 0 by simp [pitch]] at h
  refine ⟨ψ, h, fun m => ?_⟩
  have one := one_le_archSize ψ 0
  have := energy_nonneg (a := a) (Q ^ (1.505 : ℝ)) ψ
  have := absNorm_pos d
  generalize linear r g x 𝔠 χ 0 = f at *
  have e : ∑ k ∈ K, exp k * conj (f k) * f k = (∑ k ∈ K, exp k * ‖f k‖ ^ 2 : ℝ) := by simp [mul_assoc, Complex.conj_mul']
  rw [e, Complex.norm_of_nonneg (by positivity), show size (0 : Point F) = 1 by simp [size], div_one] at le
  have cs : 2 * ‖∑ k ∈ K, exp k * conj (f k) * model a g ψ ℓ k‖ ≤ ∑ k ∈ K, exp k * ‖f k‖ ^ 2 + ∑ k ∈ K, exp k * ‖model a g ψ ℓ k‖ ^ 2 := by
    grw [norm_sum_le, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (by positivity)]
    linarith [mul_nonneg (Real.exp_nonneg k) (sq_nonneg (‖f k‖ - ‖model a g ψ ℓ k‖))]
  have key : (∑ k ∈ K, exp k * ‖f k‖ ^ 2) * archSize ψ 0 ^ (M + N) ≤ (∑ k ∈ K, ‖hsum a ψ fun x => g (x + ℓ - k)‖ ^ 2 * exp (ℓ - k)) / exp ℓ := by
    trans ∑ k ∈ K, exp k * ‖model a g ψ ℓ k‖ ^ 2
    · grw [← le_add_of_nonneg_left (a := archSize ψ 0) zero_le_one] at le
      linarith [le_mul_of_one_le_right (a := ∑ k ∈ K, exp k * ‖f k‖ ^ 2) (by positivity) (one_le_pow₀ (n := M + N) one)]
    rw [sum_div]
    refine sum_le_sum fun k _ => le_of_eq ?_
    rw [model, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg (by positivity), Real.exp_sub, Real.exp_neg]
    field_simp
  have Z : (ψ.𝔪.absNorm : ℝ) ^ (3 / 2 + 0.005 : ℝ) ≤ Q ^ (1.505 : ℝ) := by grw [h.2.1, (mem_ideals.1 m).2]; norm_num
  grw [sec ψ h.1 h.2.2.2 _ Z K ℓ] at key
  rw [← energy] at key
  grw [le_abs_self C, ← Real.le_exp_of_log_le l] at key
  exact ((le_div_iff₀ (by positivity)).2 key).trans_eq (by rw [pow_add]; field_simp)

end Sums
open Sums

theorem long (w : Weight a g) (r : ∀ A, Nonempty (Resolution a 𝔞 A)) (s : Sieve F) : Long a 𝔞 g := by
  obtain ⟨C, p, N, s⟩ := sum_energy a s
  obtain ⟨D, q, A, r, h⟩ := sum_linear w r N
  refine ⟨(∑' x, r.w x) * (D * C), fun m _ K => ?_⟩
  have : 0 ≤ mass a (1.505 * m) := by unfold mass; positivity
  trans ∑ 𝔮 ∈ ideals F (exp m), ∑ x ∈ triples 𝔮, (x.1.1 * x.1.2 * x.2).absNorm * Sums.weight r x *
    ∑ χ ∈ chars x.2, ∑ k ∈ K, exp k * ‖linear r g x.1 x.2 χ 0 k‖ ^ 2
  · simp only [mul_sum, sum_comm (t := K)]
    refine sum_le_sum fun k _ => sum_le_sum fun 𝔮 m => ?_
    simp only [pair_eq r w.compact (mem_ideals.1 m).1, Complex.mul_conj', mul_sum]
    grw [norm_sum_le, mul_sum, mul_sum]
    refine sum_le_sum fun x t => ?_
    grw [norm_sum_le, mul_sum, mul_sum, (mem_triples (mem_ideals.1 m).1).1 t]
    exact sum_le_sum fun χ _ => le_of_eq (by simp [abs_of_nonneg (weight_nonneg r x)]; ring)
  rw [sum_triples, mul_assoc, mul_assoc]
  refine sum_le_total r (by positivity) fun x mem => ?_
  simp only [mem_product, mem_ideals] at mem
  have d := one_le_absNorm mem.1.1; have k := one_le_absNorm mem.2.1; have := r.nonneg x
  set Q := exp m / (x.1.absNorm * x.2.absNorm) with e
  obtain lt | one := lt_or_ge Q 1
  · rw [ideals_eq_empty lt, sum_empty]; positivity
  choose! ψ good le using h x mem.1.1 mem.2.1 K Q
  specialize s Q one ψ good (Q ^ (1.505 : ℝ)) (by rw [← Real.rpow_two]; gcongr; norm_num) (1.505 * m)
    (by rw [mul_comm, Real.exp_mul]; gcongr; exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le d k))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left s (a := r.w x * D * (x.1.absNorm * x.2.absNorm) ^ 2) (by positivity)).trans_eq
    (by rw [e, two_mul, Real.exp_add]; field_simp))
  rw [mul_sum]
  refine sum_le_sum fun 𝔠 c => ?_
  grw [sum_le_sum fun χ m => le 𝔠 χ m c, ← mul_sum]
  · exact le_of_eq (by simp only [Sums.weight, map_mul, Nat.cast_mul]; field_simp)
  · exact mul_nonneg (by positivity) (weight_nonneg ..)

end Automorphic.Fourth
