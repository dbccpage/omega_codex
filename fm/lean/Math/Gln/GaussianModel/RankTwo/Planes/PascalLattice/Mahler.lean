import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Ideal.Basic

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset Polynomial fwdDiff fwdDiff_aux
variable {M : Type*} [AddCommGroup M] {p : ℕ}

theorem newton {n : ℕ} {f : ℤ → M} (h : Δ_[1]^[n] f = 0) (t : ℤ) : f t = ∑ l ∈ range n, Ring.choose t l • Δ_[1]^[l] f 0 := by
  induction n generalizing f t with
  | zero => simpa using congrFun h t
  | succ n ih =>
    have P : Function.Periodic (fun t : ℤ => f t - ∑ l ∈ range (n + 1), Ring.choose t l • Δ_[1]^[l] f 0) 1 := fun t => by
      simp only [sum_range_succ', Ring.choose_succ_succ, add_smul, sum_add_distrib, Function.iterate_succ_apply, ← ih (f := Δ_[1] f) h t,
        Ring.choose_zero_right]
      rw [fwdDiff]; abel
    simpa [sum_range_succ', sub_eq_zero] using P.int_mul_eq t

theorem diff_choose (j l : ℕ) : Δ_[1]^[l] (fun t : ℤ => Ring.choose t (j + l)) = fun t => Ring.choose t j := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← ih, Function.iterate_succ_apply]; congr 1; ext t; simp [fwdDiff, ← add_assoc, Ring.choose_succ_succ]

theorem diff_cast {R : Type*} [Ring R] (f : ℤ → ℤ) (q : ℤ) (n : ℕ) (t) : Δ_[q]^[n] (fun t => (f t : R)) t = (Δ_[q]^[n] f t : ℤ) := by
  simp [fwdDiff_iter_eq_sum_shift]

theorem diff_choose_eq_zero (R : Type*) [Ring R] (i : ℕ) : Δ_[1]^[i + 1] (fun t : ℤ => ((Ring.choose t i : ℤ) : R)) = 0 := by
  ext t; have := diff_choose 0 i
  rw [zero_add] at this
  simp [-Function.iterate_succ, diff_cast, Function.iterate_succ_apply' _ _ fun t : ℤ => Ring.choose t i, this]

namespace Mahler
variable {O : Type*} [CommRing O]

def ann (f : O → M) : Ideal ℤ[X] where
  carrier := {A | aeval (fwdDiffₗ O M 1) A f = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_ann {f : O → M} {q n : ℕ} : ((X + 1) ^ q - 1) ^ n ∈ ann f ↔ Δ_[(q : O)]^[n] f = 0 := by
  have : shiftₗ O M 1 ^ q - 1 = fwdDiffₗ O M q := by ext f t; simp [shiftₗ_pow_apply, fwdDiff]
  rw [← coe_fwdDiffₗ_pow, ← this]; simp [ann, shiftₗ]

theorem step {k n l : ℕ} {f : O → ZMod (p ^ k)} {A B : ℤ[X]} (d : (p : ℤ[X]) ∣ B - A) (h : A ^ n ∈ ann f) (L : n + k ≤ l + 1) :
    B ^ l ∈ ann f := by
  have : (p : ℤ[X]) ^ k ∈ ann f := by
    change aeval (fwdDiffₗ O (ZMod (p ^ k)) 1) _ f = 0
    rw [← Nat.cast_pow, map_natCast]; ext t; rw [Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self]; simp
  simpa using Ideal.add_pow_mem_of_pow_mem_of_le _ h (Ideal.mem_of_dvd _ (pow_dvd_pow_of_dvd d k) this) L

theorem frobenius (h : p.Prime) (e : ℕ) : (p : ℤ[X]) ∣ (X + 1) ^ p ^ e - 1 - X ^ p ^ e := by
  obtain ⟨r, H⟩ := exists_add_pow_prime_pow_eq h (X : ℤ[X]) 1 e
  exact ⟨X * r, by rw [H]; ring⟩

theorem lift {f : ℤ → ℤ} {d n : ℕ} (h : Δ_[1]^[n] (fun t => (f t : ZMod d)) = 0) :
    ∃ c : ℕ → ℤ, ∀ t, (d : ℤ) ∣ f t - ∑ l ∈ range n, c l * Ring.choose t l :=
  ⟨fun l => (Δ_[1]^[l] (fun t => (f t : ZMod d)) 0).cast, fun t => by
    simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, newton h t, mul_comm]⟩

theorem restrict (h : p.Prime) {e k i l : ℕ} (b : ℤ) (L : i / p ^ e + k ≤ l) :
    Δ_[1]^[l] (fun t : ℤ => ((Ring.choose (b + p ^ e * t) i : ℤ) : ZMod (p ^ k))) = 0 := by
  have A := (mem_ann (q := 1)).2 (diff_choose_eq_zero (ZMod (p ^ k)) i)
  replace A := Ideal.pow_mem_of_pow_mem _ A (Nat.lt_mul_div_succ i (pow_pos h.pos e))
  rw [pow_one, add_sub_cancel_right, pow_mul] at A
  ext t
  have := congrFun (mem_ann.1 (step (l := l) (frobenius h e) A (by omega))) (b + p ^ e * t)
  simpa [fwdDiff_iter_eq_sum_shift, mul_add, add_assoc, mul_comm] using this

end Mahler

theorem dvd_diff_choose (h : p.Prime) {e k i l : ℕ} (b t : ℤ) (L : i / p ^ e + k ≤ l) :
    (p : ℤ) ^ k ∣ Δ_[1]^[l] (fun t : ℤ => Ring.choose (b + p ^ e * t) i) t := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← diff_cast, Mahler.restrict h b L]; rfl

theorem choose_restrict (h : p.Prime) (e k i : ℕ) (b : ℤ) :
    ∃ c : ℕ → ℤ, ∀ t : ℤ, (p : ℤ) ^ k ∣ Ring.choose (b + p ^ e * t) i - ∑ l ∈ range (i / p ^ e + k), c l * Ring.choose t l := by
  simpa using Mahler.lift (Mahler.restrict h b (le_refl (i / p ^ e + k)))

theorem choose_glue (h : p.Prime) (e k i : ℕ) (b : ℤ) : ∃ c : ℕ → ℤ, ∀ t : ℤ,
    (p : ℤ) ^ k ∣ (if t % p ^ e = b then Ring.choose (t / p ^ e) i else 0) - ∑ l ∈ range (p ^ e * (i + k)), c l * Ring.choose t l := by
  rw [← Nat.cast_pow p k]
  refine Mahler.lift ((Mahler.mem_ann (q := 1)).1 ?_)
  rw [pow_one, add_sub_cancel_right, pow_mul]
  refine Mahler.step (n := i + 1) (dvd_sub_comm.1 (Mahler.frobenius h e)) (Mahler.mem_ann.2 (funext fun t => ?_)) (by omega)
  have Z := congrFun (diff_choose_eq_zero (ZMod (p ^ k)) i) (t / p ^ e)
  have q : (p : ℤ) ^ e ≠ 0 := mod_cast (pow_pos h.pos e).ne'
  rw [fwdDiff_iter_eq_sum_shift] at Z ⊢
  by_cases c : t % p ^ e = b
  · simpa [c, Int.add_mul_ediv_right _ _ q] using Z
  · simp [c]

end RankTwoForms.Planes.Pascal
