import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

namespace Classicality
namespace NewtonIdentitiesIntegral
open MvPolynomial

def elemSym {K σ : Type} [CommRing K] [Fintype σ] (α : σ → K) (k : ℕ) : K :=
  ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, α i

theorem newton_ev {K σ : Type} [CommRing K] [Fintype σ] [DecidableEq σ] (α : σ → K) (k : ℕ) :
    (k : K) * elemSym α k = (-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k, (-1) ^ a.1 * elemSym α a.1 * ∑ s, α s ^ a.2 := by
  have := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum σ K k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val, MvPolynomial.psum, MvPolynomial.aeval_X] at this
  simpa only [elemSym] using this

noncomputable def step (Q : ℕ → MvPolynomial ℕ ℤ) (k : ℕ) : MvPolynomial ℕ ℤ :=
  (-1) ^ (k + 2) * ∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
    (-1) ^ a.1 * C ((k.factorial / a.1.factorial : ℕ) : ℤ) * Q a.1 * X a.2

theorem newton_poly (k : ℕ) : ∃ Q : ℕ → MvPolynomial ℕ ℤ, ∀ i ≤ k, ∀ (K σ : Type) [CommRing K] [Fintype σ]
    [DecidableEq σ] (α : σ → K), aeval (fun j => ∑ s, α s ^ j) (Q i) = (i.factorial : K) * elemSym α i := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun i hi K σ _ _ _ α => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp [elemSym]
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨fun i => if i = k + 1 then step Q k else Q i, fun i hi K σ _ _ _ α => ?_⟩
    by_cases h : i = k + 1
    · subst h
      simp only [if_true, step, map_mul, map_pow, map_neg, map_one, map_sum, aeval_X, map_natCast]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : K), mul_assoc, newton_ev,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 : a.1 ≤ k := Nat.lt_succ_iff.1 (Finset.mem_filter.1 ha).2
      rw [hQ a.1 h1]
      have h2 : ((k.factorial / a.1.factorial : ℕ) : K) * (a.1.factorial : K) = k.factorial := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial h1)]
      rw [← h2]
      ring
    · simp only [if_neg h]
      exact hQ i (Nat.lt_succ_iff.1 (lt_of_le_of_ne hi h)) K σ α

end NewtonIdentitiesIntegral
end Classicality
