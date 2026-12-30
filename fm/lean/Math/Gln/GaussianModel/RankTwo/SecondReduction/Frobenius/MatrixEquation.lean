import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.LagrangeIntegerValuedPolynomials

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Polynomial Finset

def pseudo (c v : ℕ) : Matrix (Fin c) (Fin c) ℤ[X] :=
  .of fun l' l => ∑ d ∈ range (2 * c), monomial (v + d - l') (lag c l' (v + d) * lag (2 * c) d (l - v))

variable {c c' v w d q θ I : ℕ}

theorem lagrangeBasis_eq_zero_of_lt {n : ℕ} (h : n < d) : lag c d n = 0 := by
  obtain l | l := le_or_gt c d
  exacts [lagrangeBasis_eq_zero_of_le l _, by simp [lagrangeBasis_natCast (h.trans l), h.ne']]

@[simp] theorem pseudo_zero : pseudo c 0 = 1 := Matrix.ext fun l' l => by
  have : l < 2 * c := by omega
  obtain rfl | n := eq_or_ne l' l <;> simp [pseudo, lagrangeBasis_natCast, apply_ite (monomial _), *, Fin.val_inj]

theorem mul_pseudo (h : w ≤ v + c) (l' l) :
    X ^ (l'.1 + w) * pseudo c (v - w) l' l = ∑ d ∈ range (2 * c), monomial (v + d) (lag c l' (v - w + d) * lag (2 * c) d (l - (v - w))) := by
  obtain k | k := le_total w v
  · rw [← Nat.cast_sub k, pseudo, Matrix.of_apply, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    obtain a | a := lt_or_ge (v - w + d) l'
    · rw [← Nat.cast_add, lagrangeBasis_eq_zero_of_lt a]; simp
    · rw [X_pow_mul_monomial]; congr 2; omega
  · have a : l + w - v < 2 * c := by omega
    rw [Nat.sub_eq_zero_of_le k, show (l - (v - w) : ℤ) = (l + w - v : ℕ) by omega, sum_eq_single_of_mem _ (mem_range.2 a) fun d _ n => by simp [lagrangeBasis_natCast a, n],
      lagrangeBasis_natCast a, show (v - w + (l + w - v : ℕ) : ℤ) = l by omega, lagrangeBasis_natCast l.2, show v + (l + w - v) = l + w by omega]
    obtain rfl | n := eq_or_ne l' l <;> simp [*, X_pow_eq_monomial, Fin.val_inj]

theorem coeff_pseudo {l' l} (h : v + 2 * c < d ∨ d + c < v) : (pseudo c v l' l).coeff d = 0 := by
  rw [pseudo, Matrix.of_apply, finsetSum_coeff]
  exact sum_eq_zero fun _ m => coeff_monomial_of_ne _ (by have := mem_range.1 m; omega)

structure Band where
  (e L γ : ℕ)

namespace Band
variable (B : Band)

def n := B.L + B.γ + B.e

theorem n_eq : B.n = B.L + B.γ + B.e := rfl

abbrev Coef (q : ℕ) (A : Type) := Matrix (Fin (q * B.e)) (Fin (q * B.e)) A

def tail (q I : ℕ) : Matrix (Fin B.e) (Fin B.e) (B.Coef q ℤ[X]) := .of fun j' j => ∑ k ∈ range B.L,
  if I = k + (B.e - j') then (lag B.e j' (k - (B.L + B.γ : ℕ)) * lag B.L k (B.L + B.γ + j : ℕ)) • pseudo _ (q * (B.L + B.γ - k)) else 0

theorem tail_eq_zero (h : B.L + B.e ≤ I) : B.tail q I = 0 := Matrix.ext fun _ _ => by
  rw [tail, Matrix.of_apply, Matrix.zero_apply]; exact sum_eq_zero fun k m => ite_eq_right (by have := mem_range.1 m; omega)

theorem coeff_tail {j' j l' l} (h : q * B.n + 2 * (q * B.e) < d + q * I ∨ d + q * I + 2 * (q * B.e) < q * B.n) : (B.tail q I j' j l' l).coeff d = 0 := by
  rw [tail, Matrix.of_apply, Matrix.sum_apply, finsetSum_coeff]
  refine sum_eq_zero fun k m => ?_
  split_ifs with e; swap; · rfl
  have a : q * (B.L + B.γ - k) + q * I + q * j' = q * B.n := by rw [← mul_add, ← mul_add, n_eq]; congr 1; have := mem_range.1 m; omega
  have := Nat.mul_le_mul_left q j'.2.le
  rw [Matrix.smul_apply, coeff_smul, coeff_pseudo (by omega), smul_zero]

theorem dvd_tail {ψ φ} (p : q.Prime) (h : IsDeg c ψ) (h' : IsDeg (q * c') φ) (le : θ + c + c' + 4 * B.e ≤ B.L) (j' j l' l) :
    C ((q : ℤ) ^ θ) ∣ monomial (q * B.n) (ψ B.n * φ (q * B.n)) * (1 : Matrix (Fin B.e) (Fin B.e) (B.Coef q ℤ[X])) j' j l' l -
      ∑ I ∈ range B.n, monomial (q * I) (ψ I * φ (q * I)) * B.tail q I j' j l' l := by
  obtain ⟨ν, eν⟩ : ∃ ν, B.L + B.γ = ν := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, B.e - j' = s := ⟨_, rfl⟩
  let Ψ (k : ℤ) := ψ (k + s) * lag B.e j' (k - ν)
  let Φ (d : ℕ) (x : ℤ) := φ (x + q * s) * (lag (q * B.e) l' (q * ν - x + d) * lag (2 * (q * B.e)) d (l - (q * ν - x)))
  let T (k : ℕ) := monomial (q * (k + s)) (Ψ k * φ (q * (k + s))) * pseudo _ (q * (ν - k)) l' l
  have key {k} (a : k ≤ ν + B.e) : X ^ l'.1 * T k = ∑ d ∈ range (2 * (q * B.e)), X ^ (q * s + (q * ν + d)) * C (Ψ k * Φ d (q * k)) := by
    have := congrArg (X ^ (q * s) * C (Ψ k * φ (q * (k + s))) * ·) (mul_pseudo ((Nat.mul_le_mul_left q a).trans_eq (mul_add ..)) l' l)
    simp only [mul_sum] at this
    refine .trans ?_ (this.trans (sum_congr rfl fun d _ => ?_)) <;> simp only [T, Φ, ← C_mul_X_pow_eq_monomial, Nat.mul_sub, C_mul, Nat.cast_mul, mul_add] <;> ring
  have : C ((q : ℤ) ^ θ) ∣ X ^ l'.1 * (T (ν + j) - ∑ k ∈ range B.L, T k * C (lag B.L k (ν + j : ℕ))) := by
    rw [mul_sub, key (by omega), mul_sum, sum_congr rfl fun k (m : k ∈ range B.L) => by rw [← mul_assoc, key (by have := mem_range.1 m; omega), sum_mul],
      sum_comm, ← sum_sub_distrib]
    refine dvd_sum fun d _ => ?_
    simp only [mul_assoc, ← mul_sum, ← mul_sub, ← C_mul, ← map_sum, ← C_sub]
    simp only [← mul_assoc]
    have a : IsDeg (c + B.e) Ψ := (h.comp (· + s)).mul ((isDeg_lagrangeBasis ..).comp (· - ν))
    have b : IsDeg (q * c' + (q * B.e + 2 * (q * B.e))) (Φ d) :=
      (h'.comp (· + q * s)).mul (((isDeg_lagrangeBasis ..).comp (q * ν - · + d)).mul ((isDeg_lagrangeBasis ..).comp fun x => l - (q * ν - x)))
    exact (_root_.map_dvd C (pow_dvd_sub_sum_lagrangeBasis (c' := c' + 3 * B.e) p a (b.mono (le_of_eq (by ring))) (by omega) _)).mul_left _
  replace := (C_dvd_iff_dvd_coeff ..).2 fun d => coeff_X_pow_mul (R := ℤ) _ _ d ▸ (C_dvd_iff_dvd_coeff ..).1 this (d + l')
  convert this using 2
  · obtain rfl | n := eq_or_ne j' j
    · simp [T, Ψ, lagrangeBasis_natCast, show B.n = ν + j' + s by rw [n_eq]; omega]
    · simp [T, Ψ, lagrangeBasis_natCast, n, Fin.val_inj]
  · simp only [tail, Matrix.of_apply, Matrix.sum_apply, mul_sum, eν, es]
    refine sum_comm.trans (sum_congr rfl fun k m => ?_)
    rw [sum_eq_single_of_mem (k + s) (by rw [mem_range] at m ⊢; rw [n_eq]; omega) fun _ _ n => by simp [n], ite_eq_left rfl, Matrix.smul_apply]
    simp [T, Ψ, ← C_mul_X_pow_eq_monomial]; ring

end Band
end RankTwoForms.Integers.Frobenius
