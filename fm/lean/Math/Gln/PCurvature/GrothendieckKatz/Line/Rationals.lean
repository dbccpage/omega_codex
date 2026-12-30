import Gln.PCurvature.GrothendieckKatz.Line.Defs
import Gln.PCurvature.Statement

noncomputable section

open Polynomial NumberField
open scoped PowerSeries
open scoped Matrix

namespace GrothendieckKatz

namespace Rationals

def toSeries : (𝓞 ℚ)[X] →+* ℚ⟦X⟧ :=
  coeToPowerSeries.ringHom.comp (mapRingHom (algebraMap (𝓞 ℚ) ℚ))

theorem toSeries_apply (f : (𝓞 ℚ)[X]) : toSeries f = (f.map (algebraMap (𝓞 ℚ) ℚ) : ℚ[X]) := rfl

theorem coeff_toSeries (f : (𝓞 ℚ)[X]) (m : ℕ) :
    PowerSeries.coeff m (toSeries f) = algebraMap (𝓞 ℚ) ℚ (f.coeff m) := by
  rw [toSeries_apply, coeff_coe, coeff_map]

theorem toSeries_derivative (f : (𝓞 ℚ)[X]) :
    toSeries (derivative f) = PowerSeries.derivative (R := ℚ) (toSeries f) := by
  rw [toSeries_apply, toSeries_apply, PowerSeries.derivative_coe, derivative_map]

theorem exists_toSeries_eq_mul (f : ℚ[X]) :
    ∃ c g : (𝓞 ℚ)[X], toSeries c ≠ 0 ∧ toSeries g = toSeries c * f := by
  obtain ⟨c, hc, hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors (𝓞 ℚ)) f
  refine ⟨C c, IsLocalization.integerNormalization (nonZeroDivisors (𝓞 ℚ)) f, ?_, ?_⟩
  · rw [toSeries_apply, Ne, coe_eq_zero_iff, map_C, C_eq_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  · rw [toSeries_apply, toSeries_apply, hf, ← Polynomial.coe_mul, map_C, ← smul_eq_C_mul]
    rfl

theorem exists_denominator {f : ℚ⟦X⟧} (hf : IsRationalSeries f) :
    ∃ q P : (𝓞 ℚ)[X], q ≠ 0 ∧ toSeries P = toSeries q * f := by
  obtain ⟨q, P, hunit, hf⟩ := hf
  obtain ⟨c, q', hc, hq'⟩ := exists_toSeries_eq_mul q
  obtain ⟨d, P', hd, hP'⟩ := exists_toSeries_eq_mul P
  have hq : (q : ℚ⟦X⟧) ≠ 0 := fun h => by simp [coe_eq_zero_iff.1 h] at hunit
  refine ⟨d * q', c * P', ne_zero_of_map (f := toSeries) ?_, ?_⟩
  · rw [map_mul, hq']
    exact mul_ne_zero hd (mul_ne_zero hc hq)
  · rw [map_mul, map_mul, hq', hP', ← hf]
    ring

theorem exists_common_denominator {ι : Type} [Fintype ι] {f : ι → ℚ⟦X⟧}
    (hf : ∀ i, IsRationalSeries (f i)) :
    ∃ (q : (𝓞 ℚ)[X]) (P : ι → (𝓞 ℚ)[X]), q ≠ 0 ∧ ∀ i, toSeries (P i) = toSeries q * f i := by
  choose q P hq hP using fun i => exists_denominator (hf i)
  choose c hc using fun i => Finset.dvd_prod_of_mem q (Finset.mem_univ i)
  refine ⟨∏ i, q i, fun i => P i * c i, Finset.prod_ne_zero_iff.2 fun i _ => hq i, fun i => ?_⟩
  rw [hc i, map_mul, map_mul, hP, mul_right_comm]

theorem exists_coprime_den {B : Subalgebra ℤ ℚ} (hB : B.FG) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ b ∈ B, p.Coprime b.den := by
  obtain ⟨s, rfl⟩ := hB
  refine ⟨s.sup Rat.den + 1, fun p hp hprime b hb => ?_⟩
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    exact Nat.coprime_of_lt_prime x.den_nz ((Finset.le_sup (f := Rat.den) hx).trans_lt hp) hprime
  | algebraMap n => simp
  | add x y _ _ hx hy => exact (hx.mul_right hy).coprime_dvd_right (Rat.add_den_dvd x y)
  | mul x y _ _ hx hy => exact (hx.mul_right hy).coprime_dvd_right (Rat.mul_den_dvd x y)

theorem dvd_of_eq_mul {x : 𝓞 ℚ} {p : ℕ} {b : ℚ} (hb : p.Coprime b.den)
    (hx : algebraMap (𝓞 ℚ) ℚ x = p * b) : (p : 𝓞 ℚ) ∣ x := by
  refine (hb.cast (R := 𝓞 ℚ)).dvd_of_dvd_mul_right ⟨b.num, IsFractionRing.injective (𝓞 ℚ) ℚ ?_⟩
  simp only [map_mul, hx, map_natCast, map_intCast, mul_assoc, Rat.mul_den_eq_num]

theorem exists_coeff_toSeries_mul_eq {B : Subalgebra ℤ ℚ} {p : ℕ} {f : ℚ⟦X⟧}
    (hf : ∀ m, ∃ b ∈ B, PowerSeries.coeff m f = p * b) (g : (𝓞 ℚ)[X]) (m : ℕ) :
    ∃ b ∈ B, PowerSeries.coeff m (toSeries g * f) = p * b := by
  choose b hb hf using hf
  simp only [PowerSeries.coeff_mul, hf, mul_left_comm _ (p : ℚ), ← Finset.mul_sum]
  refine ⟨_, ?_, rfl⟩
  refine sum_mem fun n _ => mul_mem ?_ (hb _)
  rw [coeff_toSeries, ← Rat.ringOfIntegersEquiv_apply_coe]
  exact intCast_mem B _

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
  {a : Matrix ι ι ℚ⟦X⟧} {q : (𝓞 ℚ)[X]} {A : Matrix κ κ (𝓞 ℚ)[X]}

theorem toSeries_higher (hA : ∀ i j, toSeries (A i j) = toSeries q * a (e j) (e i)) (m : ℕ)
    (i j : κ) : toSeries (PCurvatureTheory.higher q A m i j) =
      toSeries q ^ m * iterMatrix (PowerSeries.derivative (R := ℚ)) a m (e j) (e i) := by
  induction m generalizing j with
  | zero => simp [PCurvatureTheory.higher, iterMatrix, Matrix.one_apply, eq_comm (a := i)]
  | succ m ih =>
    have hmul : toSeries ((PCurvatureTheory.higher q A m * A) i j) = toSeries q ^ (m + 1) *
        (a * iterMatrix (PowerSeries.derivative (R := ℚ)) a m) (e j) (e i) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.mul_sum]
      exact Fintype.sum_equiv e _ _ fun l => by rw [map_mul, ih, hA]; ring
    have hpow : toSeries q * PowerSeries.derivative (R := ℚ) (toSeries q ^ m) =
        m * toSeries q ^ m * PowerSeries.derivative (R := ℚ) (toSeries q) := by
      cases m with
      | zero => simp
      | succ m => rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]; ring
    simp only [PCurvatureTheory.higher, iterMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_add, map_sub, map_mul, map_natCast, toSeries_derivative,
      ih, hmul, Derivation.leibniz]
    linear_combination iterMatrix (PowerSeries.derivative (R := ℚ)) a m (e j) (e i) * hpow

theorem zeroCurvature (hA : ∀ i j, toSeries (A i j) = toSeries q * a (e j) (e i))
    (ha : IsZeroCurvatureSystem a) : ∃ p₀, ∀ p ≥ p₀, p.Prime → PCurvatureTheory.ZeroCurvature q A p := by
  obtain ⟨B, p₀, hB, hzero⟩ := ha.zero
  obtain ⟨p₁, hden⟩ := exists_coprime_den hB
  refine ⟨max p₀ p₁, fun p hp hprime i j m => ?_⟩
  obtain ⟨b, hb, hcoeff⟩ :=
    exists_coeff_toSeries_mul_eq (hzero p (le_of_max_le_left hp) hprime (e j) (e i)) (q ^ p) m
  refine dvd_of_eq_mul (hden p (le_of_max_le_right hp) hprime b hb) ?_
  rw [← hcoeff, ← coeff_toSeries, toSeries_higher e hA, map_pow]

end Rationals

open Rationals in
theorem seriesForm_rat (h : PCurvatureTheory.Grothendieck) : SeriesForm ℚ := by
  intro ι _ _ a ha z hz
  let e := (Fintype.equivFin ι).symm
  obtain ⟨q, P, hq, hP⟩ := exists_common_denominator fun n : ι × ι => ha.rational n.1 n.2
  let A := Matrix.of fun i j => P (e j, e i)
  have hA (i j) : toSeries (A i j) = toSeries q * a (e j) (e i) := hP _
  have hsol (i) : toSeries q * PowerSeries.derivative (R := ℚ) (z (e i)) =
      ∑ j, toSeries (A i j) * z (e j) := by
    have hi : PowerSeries.derivative (R := ℚ) (z (e i)) = ∑ j, z j * a j (e i) := congrFun hz (e i)
    rw [hi, Finset.mul_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [hA]; ring
  refine e.surjective.forall.2 (h ℚ _ q A hq (zeroCurvature e hA ha) ℚ 0 (z ∘ e) fun i => ?_)
  simp only [taylor_zero]
  exact hsol i

end GrothendieckKatz
