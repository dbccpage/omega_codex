import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Gln.GaussianModel.Foundations.Theta.MarkedLine.Main
import Gln.GaussianModel.Foundations.Theta.Bubble.BlockMatrixSize

noncomputable section
namespace GaussianFoundations.Motives.Fields
open Polynomial Finset NumberField Filter
open Ideles (Place)
open GaussianFoundations.Theta.Jet (part coeff_part)
variable {K : Type} [Field K] {p : ℕ} {f g : K[X]}

def cartier (r : Fin p) : K[X] →ₗ[K] K[X] := lsum fun i => if i % p = r then monomial (i / p) else 0

theorem cartier_monomial (r : Fin p) (i) (c : K) : cartier r (monomial i c) = if i % p = r then monomial (i / p) c else 0 := by
  rw [cartier, lsum_apply, sum_monomial_index _ _ (by simp)]; split <;> rfl

@[simp] theorem coeff_cartier (r : Fin p) (f : K[X]) (i) : (cartier r f).coeff i = f.coeff (p * i + r) := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simp [a, b]
  | monomial j c =>
    have := Nat.div_mod_unique (a := j) (d := i) (c := r) r.pos
    rw [cartier_monomial]; split <;> simp only [coeff_monomial, coeff_zero] <;> grind

theorem cartier_mul (r : Fin p) (g f : K[X]) : cartier r (expand K p g * f) = g * cartier r f := by
  induction g using Polynomial.induction_on' with
  | add f g a b => simp [add_mul, a, b]
  | monomial j c =>
    induction f using Polynomial.induction_on' with
    | add f g a b => simp only [mul_add, map_add, a, b]
    | monomial i d => simp [monomial_mul_monomial, cartier_monomial, Nat.add_mul_div_right _ _ r.pos, add_comm]

theorem sum_cartier (h : 0 < p) (f : K[X]) : ∑ r : Fin p, X ^ r.1 * expand K p (cartier r f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simp only [map_add, mul_add, sum_add_distrib, a, b]
  | monomial i c =>
    rw [Fintype.sum_eq_single ⟨i % p, Nat.mod_lt _ h⟩ fun r n => by simp [cartier_monomial, (Fin.val_ne_of_ne n).symm]]
    simp [cartier_monomial, Nat.div_add_mod']

variable [NumberField K] {𝔭 : Place K} {k l : ℕ} {b c : K}

def Divisible (𝔭 : Place K) (k : ℕ) (f : K[X]) : Prop := ∀ i, 𝔭.valuation K (f.coeff i) ≤ .exp (-k)

namespace Divisible

theorem zero : Divisible 𝔭 k 0 := fun _ => by simp
theorem mono (h : Divisible 𝔭 k f) (e : l ≤ k) : Divisible 𝔭 l f := fun i => (h i).trans (by simpa)
theorem add (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 k g) : Divisible 𝔭 k (f + g) := fun i => by rw [coeff_add]; exact Valuation.map_add_le _ (h i) (h' i)
theorem sub (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 k g) : Divisible 𝔭 k (f - g) := fun i => by rw [coeff_sub]; exact Valuation.map_sub_le _ (h i) (h' i)
theorem sum {ι} {s : Finset ι} {f : ι → K[X]} (h : ∀ i ∈ s, Divisible 𝔭 k (f i)) : Divisible 𝔭 k (∑ i ∈ s, f i) := sum_induction _ _ (fun _ _ => add) zero h

theorem mul (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 l g) : Divisible 𝔭 (k + l) (f * g) := fun i => by
  rw [coeff_mul, Nat.cast_add, neg_add, WithZero.exp_add]
  exact Valuation.map_sum_le _ fun x _ => (map_mul ..).trans_le (mul_le_mul' (h _) (h' _))

theorem monomial (h : 𝔭.valuation K c ≤ .exp (-k)) (j) : Divisible 𝔭 k (monomial j c) := fun i => by rw [coeff_monomial]; split; exacts [h, by simp]
theorem C (h : 𝔭.valuation K c ≤ 1) : Divisible 𝔭 0 (C c) := monomial h 0
theorem natCast (n : ℕ) : Divisible 𝔭 0 n := C (Theta.Bubble.valuation_natCast 𝔭 n)
theorem X : Divisible 𝔭 0 X := monomial (by simp) 1

theorem pow (h : Divisible 𝔭 k f) : ∀ n, Divisible 𝔭 (k * n) (f ^ n)
  | 0 => by simpa using natCast 1
  | n + 1 => pow_succ f n ▸ (h.pow n).mul h

theorem pow₀ (h : Divisible 𝔭 0 f) (n : ℕ) : Divisible 𝔭 0 (f ^ n) := by simpa using h.pow n

theorem comp (h : Divisible 𝔭 k f) (h' : Divisible 𝔭 0 g) : Divisible 𝔭 k (f.comp g) := by
  rw [comp_eq_sum_left]; exact sum fun i _ => (monomial (h i) 0).mul (h'.pow₀ i)

theorem part (h : Divisible 𝔭 k f) (t) : Divisible 𝔭 k (part t f) := fun i => by rw [coeff_part]; split; exacts [h i, by simp]
theorem cartier (h : Divisible 𝔭 k f) (r : Fin p) : Divisible 𝔭 k (cartier r f) := fun i => coeff_cartier r f i ▸ h _

theorem add_pow (h : Divisible 𝔭 0 f) (h' : Divisible 𝔭 1 g) (m k : ℕ) : ∃ e, Divisible 𝔭 k e ∧ f ^ m ∣ (g + f) ^ (m + k) - e := by
  rw [_root_.add_pow]
  refine sum_induction _ (fun x => ∃ e, Divisible 𝔭 k e ∧ f ^ m ∣ x - e) (fun x y ⟨e, a, b⟩ ⟨e', a', b'⟩ =>
    ⟨_, a.add a', by rw [add_sub_add_comm]; exact b.add b'⟩) ⟨0, zero, by simp⟩ fun j _ => ?_
  obtain l | l := le_total k j
  · exact ⟨_, (((h'.pow j).mul (h.pow₀ (m + k - j))).mul (natCast ((m + k).choose j))).mono (by simpa), by simp⟩
  · exact ⟨0, zero, by rw [sub_zero]; exact ((pow_dvd_pow f (by omega)).mul_left _).mul_right _⟩

end Divisible

structure Fermat (p : ℕ) (𝔭 : Place K) (b c : K) : Prop where
  prime : p.Prime
  char : 𝔭.valuation K p ≤ .exp (-1)
  left : 𝔭.valuation K b ≤ 1
  sub : 𝔭.valuation K (b ^ p - c) ≤ .exp (-1)

namespace Fermat
variable (h : Fermat p 𝔭 b c)
include h

theorem right : 𝔭.valuation K c ≤ 1 := by
  simpa using Valuation.map_sub_le _ ((map_pow ..).trans_le (pow_le_one' h.left p)) (h.sub.trans (WithZero.exp_le_exp (b := (0 : ℤ)) |>.2 (by simp)))

theorem divisible : Divisible 𝔭 1 ((X - C b) ^ p - expand K p (X - C c)) := by
  have e := add_pow_prime_eq' h.prime (X - C b) (C b)
  have s : Divisible 𝔭 0 (∑ k ∈ Ioo 0 p, (X - C b) ^ k * C b ^ (p - k) * ((p.choose k / p : ℕ) : K[X])) :=
    .sum fun k _ => (((Divisible.X.sub (.C h.left)).pow₀ _).mul ((Divisible.C h.left).pow₀ _)).mul (.natCast _)
  convert (Divisible.zero.sub (.monomial (k := 1) h.sub 0)).sub ((Divisible.monomial (k := 1) h.char 0).mul s) using 1
  simp only [monomial_zero_left, map_sub, expand_X, expand_C, map_pow, map_natCast]
  rw [sub_add_cancel] at e; linear_combination -e

theorem valuation_le {m i : ℕ} (r : Fin p) (hg : Divisible 𝔭 0 g) (l : i < m) :
    𝔭.valuation K (((cartier r ((X - C b) ^ (p * (m + k)) * g)).comp (X + C c)).coeff i) ≤ .exp (-k) := by
  obtain ⟨e, d, q, eq⟩ := Divisible.add_pow (f := expand K p (X - C c)) (by simpa using (Divisible.X.pow₀ p).sub (.C h.right)) h.divisible m k
  rw [sub_add_cancel, ← pow_mul, sub_eq_iff_eq_add, ← map_pow] at eq
  rw [eq, add_mul, mul_assoc, map_add, cartier_mul]
  simpa [coeff_X_pow_mul', l.not_ge] using ((d.mul hg).cartier r).comp (Divisible.X.add (.C h.right)) i

end Fermat

theorem valuation_le_of_mem {x : 𝓞 K} (h : x ∈ 𝔭.asIdeal) : 𝔭.valuation K (algebraMap _ K x) ≤ .exp (-1) := by
  rw [𝔭.valuation_of_algebraMap]; exact (𝔭.intValuation_le_pow_iff_mem x 1).2 (by simpa)

theorem eventually_fermat (b : K) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔭 F, IsFrob p 𝔭 F → Fermat p 𝔭 b (F b) := by
  obtain ⟨d, x, d0, e⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ b)).exists_nsmul_eq (𝓞 K)
  filter_upwards [eventually_gt_atTop d] with p l prime 𝔭 F h
  have char : 𝔭.valuation K p ≤ .exp (-1) := by simpa only [map_natCast] using valuation_le_of_mem h.mem
  have one : 𝔭.valuation K d = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K), 𝔭.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    obtain ⟨u, v, e⟩ := (Nat.coprime_of_lt_prime d0 l prime).cast (R := 𝓞 K)
    exact fun m => 𝔭.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ h.mem) (Ideal.mul_mem_left _ _ m))
  have frob (x : 𝓞 K) : 𝔭.valuation K (F (algebraMap _ K x) - algebraMap _ K x ^ p) ≤ .exp (-1) := valuation_le_of_mem (h.sub_mem x)
  have left : 𝔭.valuation K b ≤ 1 := by simpa [← e, one] using 𝔭.valuation_le_one (K := K) x
  have := Valuation.map_sub_le _ ((map_mul ..).trans_le (mul_le_of_le_of_le_one (frob d) ((map_pow ..).trans_le (pow_le_one' left p)))) (frob x)
  refine ⟨prime, char, left, le_trans (le_of_eq ?_) this⟩
  rw [← one_mul (𝔭.valuation K _), ← one, ← map_mul, ← e]; congr 1; simp; ring

end GaussianFoundations.Motives.Fields
