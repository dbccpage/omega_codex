import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.PositiveDirichletSeries
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.Logarithm

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Automorphic IsDedekindDomain.HeightOneSpectrum
open Complex (I)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} {A : Series S} {φ : ℝ → ℝ} {a : Place F → ℂ} {L y : ℝ}

def atPrimes (a : Place F → ℂ) : Ideal (𝓞 F) → ℂ := Function.extend asIdeal a 0

@[simp] theorem atPrimes_apply (v : Place F) : atPrimes a v.asIdeal = a v := asIdeal_injective.extend_apply ..

theorem exists_of_atPrimes {𝔫} (h : atPrimes a 𝔫 ≠ 0) : ∃ v : Place F, v.asIdeal = 𝔫 := not_not.1 fun n => h (Function.extend_apply' _ _ _ n)

theorem sum_atPrimes {M : Type} [AddCommMonoid M] (a) {f : Ideal (𝓞 F) → M} (h : ∀ 𝔫, atPrimes a 𝔫 = 0 → f 𝔫 = 0) (Z) :
    ∑ 𝔫 ∈ ideals F Z, f 𝔫 = ∑ v ∈ primes F Z, f v.asIdeal :=
  (sum_preimage _ _ _ _ fun _ _ n => h _ (not_not.1 (mt exists_of_atPrimes n))).symm

theorem exists_square (a : Place F → ℂ) (Z : ℝ) : ∃ c, mass (Z ^ 2) c ≤ 2 * mass Z (atPrimes a) ^ 2 ∧
    ∀ ψ t, poly (Z ^ 2) c ψ t = poly Z (atPrimes a) ψ t ^ 2 := by
  let P := primes F Z ×ˢ primes F Z
  have m (x) (m : x ∈ P) : x.1.asIdeal * x.2.asIdeal ∈ ideals F (Z ^ 2) := by
    simp only [P, mem_product, mem_primes] at m
    rw [mem_ideals, map_mul, Nat.cast_mul, sq]
    exact ⟨mul_ne_zero x.1.ne_bot x.2.ne_bot, mul_le_mul m.1 m.2 (by simp) (m.1.trans' (by simp))⟩
  refine ⟨fun 𝔫 => ∑ x ∈ P with x.1.asIdeal * x.2.asIdeal = 𝔫, a x.1 * a x.2, ?_, fun ψ t => ?_⟩
  · rw [mass, mass, sum_atPrimes a (by simp +contextual) Z, sq (Finset.sum ..), sum_mul_sum, ← sum_product', mul_sum, ← sum_fiberwise_of_maps_to m]
    refine sum_le_sum fun 𝔫 _ => ?_
    grw [norm_sum_le, sq_sum_le_card_mul_sum_sq, mul_sum, sum_div]
    refine sum_le_sum fun x m => ?_
    obtain ⟨-, rfl⟩ := mem_filter.1 m
    have : {y ∈ P | y.1.asIdeal * y.2.asIdeal = x.1.asIdeal * x.2.asIdeal} ⊆ {x, x.swap} := fun y m => by
      have e := (mem_filter.1 m).2
      obtain d | d := y.1.prime.dvd_mul.1 (Dvd.intro _ e) <;> rw [place_dvd_iff] at d <;> rw [d] at e
      · simp [Prod.ext_iff, d, asIdeal_injective (mul_left_cancel₀ x.1.ne_bot e)]
      · simp [Prod.ext_iff, d, asIdeal_injective (mul_left_cancel₀ x.2.ne_bot (e.trans (mul_comm ..)))]
    grw [(card_le_card this).trans card_le_two]
    simp only [atPrimes_apply, norm_mul, map_mul]; push_cast; ring_nf; rfl
  rw [poly, poly, sum_atPrimes a (by simp +contextual) Z, sq (Finset.sum ..), sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to m]
  simp only [sum_mul, sum_div]
  refine sum_congr rfl fun 𝔫 _ => sum_congr rfl fun x m => ?_
  simp only [← (mem_filter.1 m).2, atPrimes_apply, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring

variable (A φ) in
def window (L y : ℝ) (v : Place F) : ℂ := (log (pnorm v) / L * exp (-(log (pnorm v) / L)) * φ (log (pnorm v) / L - y) : ℝ) * A.trace v

theorem Kernel.support (k : Kernel φ) (p : 0 < L) {v} (h : window A φ L y v ≠ 0) : exp ((y - 2) * L) < pnorm v ∧ pnorm v < exp ((y + 2) * L) := by
  have := abs_lt.1 (not_le.1 (mt (k.zero (log (pnorm v) / L - y)) fun z => h (by simp only [window, z]; simp)))
  rw [← lt_log_iff_exp_lt (pnorm_pos v), ← log_lt_iff_lt_exp (pnorm_pos v), ← lt_div_iff₀ p, ← div_lt_iff₀ p]
  constructor <;> linarith

theorem one_le_cond (ψ : Hecke F) : 1 ≤ cond ψ :=
  one_le_mul_of_one_le_of_one_le (one_le_absNorm ψ.ne_bot) <| one_le_prod₀ fun v _ => one_le_pow₀ <| by
    rw [add_assoc]; exact le_add_of_le_of_nonneg one_le_two (by positivity)

theorem Kernel.poly_le (k : Kernel φ) (h : A.IsCover) : ∃ C ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ ψ : Hecke F, ψ.Primitive → ∀ t, ∀ y ≥ 2, ∀ Z ≥ exp ((y + 2) * L),
    ‖poly Z (atPrimes (window A φ L y)) ψ t‖ ≤ C * (1 + log (cond ψ * (2 + |t|)) / L) + 2 * ‖poly (exp (2 * L)) (atPrimes (window A φ L 0)) ψ t‖ := by
  obtain ⟨C, _, H⟩ := k.dominate (Place F)
  obtain ⟨K₀, P⟩ := h.positive
  obtain ⟨K, _, u⟩ := exists_ge_ge 0 K₀
  refine ⟨C * (K + 24), by positivity, ?_⟩
  filter_upwards [exists_continuation h, eventually_ge_atTop 1] with L E o ψ p t y l Z z
  obtain ⟨D, d, b, σ, _, S⟩ := E ψ p
  have L0 : 0 < L := by positivity
  let s (w : ℂ) := 1 / 2 + t * I + (1 + w) / L
  have re w : (s w).re = 1 / 2 + (1 + w.re) / L := by simp [s]
  have m (w : ℂ) (m : -(1 / 2) < w.re) : (1 + L⁻¹) / 2 < (s w).re := by rw [re]; linear_combination m / L
  have e (y Z) (z : exp ((y + 2) * L) ≤ Z) : ∑' v : Place F, log (pnorm v) * (A.trace v * (ψ.χ v.asIdeal * Complex.exp (-s 0 * log (pnorm v)))) / L *
      φ (log (pnorm v) / L - y) = poly Z (atPrimes (window A φ L y)) ψ t := by
    rw [poly, sum_atPrimes (window A φ L y) (by simp +contextual)]
    refine (tsum_congr fun v => ?_).trans (tsum_eq_sum fun v n => ?_)
    · rw [Twists.div_cpow v.ne_bot, atPrimes_apply, window]
      simp only [s, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [neg_add, add_mul, Complex.exp_add]; ring_nf
    · simp [not_not.1 fun w : window A φ L y v ≠ 0 => n (mem_primes.2 ((k.support L0 w).2.le.trans z))]
  have c := one_le_cond ψ
  have n (t : ℝ) : 0 ≤ log (cond ψ * (2 + |t|)) := log_nonneg (by nlinarith [abs_nonneg t])
  have := n t
  rw [← e y Z z, ← e 0 _ (by simp), mul_assoc]
  refine H (fun w => D (s w) / L) _ (σ * L) _ _ ((d.comp (by fun_prop) m).div_const _) (by positivity) (by nlinarith) (fun w r => ?_)
    (fun _ => by positivity) (fun w r => ?_) y l
  · have a := P ψ p (s w) (by linarith [m w r, inv_pos.2 L0])
    have i : 2 + |(s w).im| ≤ (2 + |t|) * exp |w.im| := by
      grw [show (s w).im = t + w.im / L by simp [s], abs_add_le, abs_div, abs_of_pos L0, ← o, ← add_one_le_exp]
      nlinarith [abs_nonneg t, abs_nonneg w.im]
    have := n (s w).im
    grw [Complex.div_ofReal_re, b _ (m w r), ← a, neg_mul, u, i, ← mul_assoc (cond ψ), log_mul (by positivity) (exp_ne_zero _), log_exp]
    generalize log (cond ψ * (2 + |t|)) = x at *
    field_simp
    linarith [mul_le_mul_of_nonneg_left o (show 0 ≤ K * |w.im| by positivity), show 0 ≤ K * L + 24 * x + (24 * L + (K + 24) * x) * |w.im| by positivity]
  refine ((S (s w) (by rw [re, r]; field_simp; linarith)).div_const _).congr_fun fun v => ?_
  rw [show -s w * log (pnorm v) = -s 0 * log (pnorm v) + -w * (log (pnorm v) / L : ℝ) by simp only [s, Complex.ofReal_div]; ring, Complex.exp_add]
  ring

end SteinbergRankThree.Analysis.Detect
