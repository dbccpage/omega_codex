import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

open MvPolynomial Finset

noncomputable section
namespace FramedDeformation.NewtonIdentitiesWithLoss
variable {R' R : Type} [CommRing R'] [CommRing R] [Algebra R' R]

def es {σ : Type} [Fintype σ] (f : σ → R) (k : ℕ) : R := eval f (esymm σ R k)
def ps {σ : Type} [Fintype σ] (f : σ → R) (k : ℕ) : R := ∑ i, f i ^ k

theorem newton_identity_esymm_psum {σ : Type} [Fintype σ] [DecidableEq σ] (f : σ → R) (k : ℕ) : (k : R) * es f k =
    (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * es f a.1 * ps f a.2 := by
  have := congrArg (eval f) (mul_esymm_eq_sum σ R k)
  simpa [es, ps, psum, map_sum, map_mul, map_pow] using this

theorem esymm_family_zero₂ {σ : Type} [Fintype σ] (f : σ → R) : es f 0 = 1 := by simp [es]

theorem sgn_mem (S : Submodule R' R) (n : ℕ) {x : R} (h : x ∈ S) : (-1) ^ n * x ∈ S := by
  rcases neg_one_pow_eq_or R n with e | e <;> simp [e, h, S.neg_mem]

theorem alg_mem (S : Submodule R' R) (r : R') {x : R} (h : x ∈ S) : algebraMap R' R r * x ∈ S := by
  rw [← Algebra.smul_def]; exact S.smul_mem r h


theorem step {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (μ : σ → R) (t : τ → R) (k : ℕ) :
    (((k + 1).factorial : ℕ) : R) * (es μ (k + 1) - es t (k + 1)) = (-1) ^ (k + 2) *
      ∑ a ∈ antidiagonal (k + 1) with a.1 < k + 1,
        (-1) ^ a.1 * ((k.factorial : R) * (es μ a.1 * ps μ a.2 - es t a.1 * ps t a.2)) := by
  have h1 := newton_identity_esymm_psum μ (k + 1)
  have h2 := newton_identity_esymm_psum t (k + 1)
  have e : (((k + 1).factorial : ℕ) : R) * (es μ (k + 1) - es t (k + 1)) =
      (k.factorial : R) * (((k + 1 : ℕ) : R) * es μ (k + 1) - ((k + 1 : ℕ) : R) * es t (k + 1)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [e, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem key {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (S : Submodule R' R)
    (μ : σ → R) (t : τ → R) (m : ℕ) (hp : ∀ i, 1 ≤ i → i ≤ m → ps μ i - ps t i ∈ S)
    (hpμ : ∀ i, ∃ r : R', algebraMap R' R r = ps μ i) (het : ∀ i, ∃ r : R', algebraMap R' R r = es t i) :
    ∀ k ≤ m, ((k.factorial : ℕ) : R) * (es μ k - es t k) ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  cases k with
  | zero => simp [esymm_family_zero₂]
  | succ k =>
    rw [step]
    refine sgn_mem S _ (S.sum_mem fun a ha => sgn_mem S _ ?_)
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.1 ha
    rw [Finset.mem_antidiagonal] at ha
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (Nat.lt_succ_iff.1 hlt)
    obtain ⟨r, hr⟩ := hpμ a.2
    obtain ⟨r', hr'⟩ := het a.1
    have e : (k.factorial : R) * (es μ a.1 * ps μ a.2 - es t a.1 * ps t a.2) =
        algebraMap R' R ((c : R') * r) * ((a.1.factorial : ℕ) * (es μ a.1 - es t a.1)) +
        algebraMap R' R (r' * (k.factorial : R')) * (ps μ a.2 - ps t a.2) := by
      rw [map_mul, map_mul, map_natCast, map_natCast, hr, hr', hc, Nat.cast_mul]; ring
    rw [e]
    exact S.add_mem (alg_mem S _ (ih a.1 (by omega) (by omega))) (alg_mem S _ (hp a.2 (by omega) (by omega)))

end FramedDeformation.NewtonIdentitiesWithLoss
