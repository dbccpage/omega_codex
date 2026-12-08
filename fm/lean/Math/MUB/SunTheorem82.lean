import Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MUB.SunTheorem82 (`Q6-TRIPLES`)

Complete Lean 4 mechanization of Hao-Yu Sun (arXiv:2610.12180v1), Sections 6–8:
- Section 0: Shared clock (`clockDiagT`, `HasOrderThreeClockSymmetry`,
  `OrderThreeTripleSymmetry`) and Sun `K_ξ` / `SunTheorem82Terms` definitions.
- Section 1: Exact `3`-point Fourier identities, equilateral zero-sum rigidity,
  Theorem 6.1, Lemma 7.1 (`exists_raw_seed_of_flat`, `seed_unbiased_iff`, `seed_nonzero`),
  and Corollary 7.4 first-column obstruction.
- Section 2: Theorem 7.3 (`three_amplitude_profiles_absurd`).
- Section 3: Lemma 8.1 (`aligned_product_no_unbiased_vector`).
- Section 4: Theorem 8.2 (`sun_thm82_proved : SunTheorem82Terms`).
-/

namespace MUB

open scoped BigOperators ComplexConjugate
open MUBN6Full

noncomputable section

-- ============================================================================
-- Section 0: Shared Clock & Sun K_xi Definitions (`Q6-TRIPLES`)
-- ============================================================================

/-- Order-3 clock unitary `diag_j (ω^j I_2)` on `(j, a) ∈ Fin 3 × Fin 2`. -/
def clockDiagT : CMatrix :=
  Matrix.diagonal (fun k : Coord => omega ^ (k.val / 2))

/-- A triple `B : Fin 3 → CMatrix` admits a common order-3 unitary `T` with
eigenvalue multiplicities `(2, 2, 2)` fixing one basis raywise and permuting
the original rays of each other basis in two 3-cycles. -/
def HasOrderThreeClockSymmetry (B : Fin 3 → CMatrix) : Prop :=
  ∃ (T : CMatrix) (π : Equiv.Perm (Fin 3))
    (σ₀ : Fin 3 × Fin 2 ≃ Coord)
    (σ₁ σ₂ : Fin 2 × Fin 3 ≃ Coord),
    T.conjTranspose * T = 1 ∧ T ^ 3 = 1 ∧
    (∀ j : Fin 3, ∀ a : Fin 2,
      T.mulVec (fun r => B (π 0) r (σ₀ (j, a))) =
        (omega ^ j.val) • (fun r => B (π 0) r (σ₀ (j, a)))) ∧
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      T.mulVec (fun r => B (π 1) r (σ₁ (b, ℓ))) =
        θ • (fun r => B (π 1) r (σ₁ (b, ℓ + 1)))) ∧
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      T.mulVec (fun r => B (π 2) r (σ₂ (b, ℓ))) =
        θ • (fun r => B (π 2) r (σ₂ (b, ℓ + 1))))

/-- Open math-only frontier (`Q6-SYMMETRY`): every exact MUB(6) triple admits
`HasOrderThreeClockSymmetry`. -/
def OrderThreeTripleSymmetry : Prop :=
  ∀ B : Fin 3 → CMatrix, MatrixMUBFamily B → HasOrderThreeClockSymmetry B

/-- Sun (arXiv:2610.12180v1) eq. (6.1) basis `K_ξ`, indexed by row `(j, a) : Fin 3 × Fin 2`
and column `(b, ℓ) : Fin 2 × Fin 3`. -/
def sunK (ξ : Fin 3 → ℂ) : CMatrix :=
  fun r c =>
    let ja := (finProdFinEquiv (m := 3) (n := 2)).symm r
    let bℓ := (finProdFinEquiv (m := 2) (n := 3)).symm c
    ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ *
      omega ^ (ja.1.val * bℓ.2.val) *
      ((-1 : ℂ) ^ (ja.2.val * bℓ.1.val)) *
      (star (ξ ja.1)) ^ bℓ.1.val

/-- Sun (arXiv:2610.12180v1) Theorem 8.2 single-vector obstruction on `(I, K_ξ, V)`
with the original rays of `V` permuted by `clockDiagT` in two 3-cycles. -/
def SunTheorem82Terms : Prop :=
  ∀ (ξ : Fin 3 → ℂ) (V : CMatrix) (σV : Fin 2 × Fin 3 ≃ Coord),
    (∀ j : Fin 3, Complex.normSq (ξ j) = 1) →
    MatrixMUBFamily ![1, sunK ξ, V] →
    (∀ b : Fin 2, ∀ ℓ : Fin 3, ∃ θ : ℂ, Complex.normSq θ = 1 ∧
      clockDiagT.mulVec (fun r => V r (σV (b, ℓ))) =
        θ • (fun r => V r (σV (b, ℓ + 1)))) →
    ¬ ∃ v : Coord → ℂ,
      (∑ r : Coord, Complex.normSq (v r) = 1) ∧
      (∀ r : Coord, Complex.normSq (v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (V r c) * v r) = (1 : ℝ) / 6)

-- ============================================================================
-- Section 1: Three-Point Fourier Identities, Theorem 6.1, Lemma 7.1 & Cor 7.4
-- ============================================================================

private def e32 : Fin 3 × Fin 2 ≃ Coord := finProdFinEquiv
private def e23 : Fin 2 × Fin 3 ≃ Coord := finProdFinEquiv

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨n, hn⟩
  interval_cases n <;> [left; right] <;> rfl

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  rcases j with ⟨n, hn⟩
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma star_ofReal_c (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  apply Complex.ext <;> simp

private lemma star_I_c : star Complex.I = -Complex.I := by
  apply Complex.ext <;> simp

private lemma normSq_ofReal_sq (r : ℝ) : Complex.normSq (r : ℂ) = r ^ 2 := by
  rw [Complex.normSq_ofReal, sq]

private lemma mul_star_self_eq_one {u : ℂ} (hu : Complex.normSq u = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hu]
  norm_num

private lemma star_mul_self_eq_one {u : ℂ} (hu : Complex.normSq u = 1) : star u * u = 1 := by
  rw [mul_comm]
  exact mul_star_self_eq_one hu

private lemma omega_re_eq : omega.re = -(1 : ℝ) / 2 := by
  have h1 : (1 + omega + omega ^ 2).re = 0 := by rw [omega_sum]; simp
  have hconj : (star omega).re = omega.re := by simp
  have hsq : (omega ^ 2).re = omega.re := by rw [← omega_conj]; exact hconj
  simp only [Complex.add_re, Complex.one_re, hsq] at h1
  linarith

private lemma omega_im_sq_eq : omega.im ^ 2 = (3 : ℝ) / 4 := by
  have hn : Complex.normSq omega = 1 := omega_normSq
  rw [Complex.normSq_apply, omega_re_eq] at hn
  linarith

private lemma omega_im_ne_zero : omega.im ≠ 0 := by
  intro h
  have hs := omega_im_sq_eq
  rw [h] at hs
  norm_num at hs

private lemma omega_fourier_sumSq (z : Fin 3 → ℂ) (m : Fin 3) :
    Complex.normSq (∑ j : Fin 3, omega ^ (j.val * m.val) * z j) =
      (∑ j : Fin 3, Complex.normSq (z j)) +
        2 * Complex.re (star (omega ^ m.val) * (∑ j : Fin 3, z j * star (z (j + 1)))) := by
  apply Complex.ofReal_injective
  push_cast
  have hmul : ∀ u : ℂ, (Complex.normSq u : ℂ) = star u * u := fun u => by
    apply Complex.ext <;> simp [Complex.normSq_apply]; ring
  have hre : ∀ u : ℂ, (2 : ℂ) * ((Complex.re u : ℝ) : ℂ) = u + star u := fun u => by
    apply Complex.ext <;> simp; ring
  rw [hmul, hre]
  simp_rw [hmul]
  have hs1 : star omega = omega ^ 2 := omega_conj
  have hs2 : star (omega ^ 2) = omega := by
    rw [star_pow, hs1, ← pow_mul]
    exact omega_four
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have hcube' : omega ^ 3 = 1 := omega_cube
  have hfour' : omega ^ 4 = omega := omega_four
  rcases fin3_cases m with rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul,
      pow_zero, pow_one, star_add, star_mul', star_one, star_star, h01, h12, h20]
  · simp only [star_one, one_mul]; ring
  · have h2 : (2 : ℕ) * 1 = 2 := rfl
    rw [h2, hs1, hs2]
    linear_combination
      (z 1 * star (z 1) + z 2 * star (z 2)) * hcube' + (star (z 1) * z 2) * hfour'
  · have h22 : omega ^ (2 * 2) = omega := hfour'
    rw [h22, hs1, hs2]
    linear_combination
      (z 1 * star (z 1) + z 2 * star (z 2)) * hcube' + (z 1 * star (z 2)) * hfour'

private lemma fourier3_normSq_eq_three_halves_iff (z : Fin 3 → ℂ) :
    (∀ m : Fin 3, Complex.normSq (∑ j : Fin 3, omega ^ (j.val * m.val) * z j) = (3 : ℝ) / 2) ↔
      (∑ j : Fin 3, Complex.normSq (z j) = (3 : ℝ) / 2) ∧
        (∑ j : Fin 3, z j * star (z (j + 1)) = 0) := by
  let N := ∑ j : Fin 3, Complex.normSq (z j)
  let C := ∑ j : Fin 3, z j * star (z (j + 1))
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [omega_fourier_sumSq] at h0 h1 h2
    have hre_sum : Complex.re C + Complex.re (star omega * C) + Complex.re (star (omega ^ 2) * C) = 0 := by
      have hc : C + star omega * C + star (omega ^ 2) * C =
          (1 + star omega + star (omega ^ 2)) * C := by ring
      have h1sum : (1 : ℂ) + star omega + star (omega ^ 2) = 0 := by
        have := congrArg star omega_sum
        simpa [star_add, star_one, star_pow] using this
      rw [h1sum, zero_mul] at hc
      have hcre : (C + star omega * C + star (omega ^ 2) * C).re = 0 := by rw [hc]; simp
      simpa [Complex.add_re] using hcre
    have h0' : N + 2 * Complex.re C = 3 / 2 := by simpa [N, C] using h0
    have h1' : N + 2 * Complex.re (star omega * C) = 3 / 2 := by simpa [N, C] using h1
    have h2' : N + 2 * Complex.re (star (omega ^ 2) * C) = 3 / 2 := by simpa [N, C] using h2
    have hN : N = 3 / 2 := by linarith
    have hCre0 : C.re = 0 := by linarith
    have hC1re0 : (star omega * C).re = 0 := by linarith
    have hmulre : (star omega * C).re = (star omega).re * C.re - (star omega).im * C.im :=
      Complex.mul_re _ _
    rw [hCre0, mul_zero, zero_sub, hC1re0] at hmulre
    have him : (star omega).im = -omega.im := by simp
    rw [him] at hmulre
    have hprod0 : omega.im * C.im = 0 := by linarith
    have hCim0 : C.im = 0 := (mul_eq_zero.mp hprod0).resolve_left omega_im_ne_zero
    exact ⟨hN, Complex.ext hCre0 hCim0⟩
  · rintro ⟨hN, hC⟩ m
    rw [omega_fourier_sumSq]
    change N + 2 * Complex.re (star (omega ^ m.val) * C) = 3 / 2
    rw [show N = 3 / 2 from hN, show C = 0 from hC, mul_zero, Complex.zero_re, mul_zero, add_zero]

private lemma fourier3_neg_normSq_eq_three_halves_iff (z : Fin 3 → ℂ) :
    (∀ m : Fin 3,
        Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * m.val)) * z j) = (3 : ℝ) / 2) ↔
      (∑ j : Fin 3, Complex.normSq (z j) = (3 : ℝ) / 2) ∧
        (∑ j : Fin 3, z j * star (z (j + 1)) = 0) := by
  have hs1 : star omega = omega ^ 2 := omega_conj
  have hs2 : star (omega ^ 2) = omega := by
    rw [star_pow, hs1, ← pow_mul]
    exact omega_four
  have hst : ∀ j : Fin 3, star (omega ^ (j.val * 1)) = omega ^ (j.val * 2) := fun j => by
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [hs1, hs2, omega_four]
  have hst2 : ∀ j : Fin 3, star (omega ^ (j.val * 2)) = omega ^ (j.val * 1) := fun j => by
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [hs1, hs2, omega_four]
  have h1 : (∀ m : Fin 3,
      Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * m.val)) * z j) = (3 : ℝ) / 2) ↔
      (∀ m : Fin 3, Complex.normSq (∑ j : Fin 3, omega ^ (j.val * m.val) * z j) = (3 : ℝ) / 2) := by
    constructor <;> intro h m <;> rcases fin3_cases m with rfl | rfl | rfl
    · simpa using h 0
    · convert h 2 using 2; exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_one, Fin.val_two, hst2 j]
    · convert h 1 using 2; exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_one, Fin.val_two, hst j]
    · simpa using h 0
    · convert h 2 using 2; exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_one, Fin.val_two, hst j]
    · convert h 1 using 2; exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_one, Fin.val_two, hst2 j]
  rw [h1, fourier3_normSq_eq_three_halves_iff]

private lemma nonvanishing_of_flat_corr (z : Fin 3 → ℂ)
    (hle : ∀ j : Fin 3, Complex.normSq (z j) ≤ 1)
    (hN : ∑ j : Fin 3, Complex.normSq (z j) = (3 : ℝ) / 2)
    (hC : ∑ j : Fin 3, z j * star (z (j + 1)) = 0) :
    ∀ j : Fin 3, z j ≠ 0 := by
  intro j₀ hz0
  have hzprod : ∀ k : Fin 3, z k * star (z (k + 1)) = 0 → z k = 0 ∨ z (k + 1) = 0 := by
    intro k hk
    rcases mul_eq_zero.mp hk with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (star_eq_zero.mp h2)
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have hall : z 0 * star (z 1) + z 1 * star (z 2) + z 2 * star (z 0) = 0 := by
    simpa [Fin.sum_univ_three, h01, h12, h20] using hC
  rcases fin3_cases j₀ with rfl | rfl | rfl
  · rw [hz0, zero_mul, star_zero, mul_zero, zero_add, add_zero] at hall
    rcases hzprod 1 (by simpa [h12] using hall) with h1 | h2
    · have := hle 2; simp only [Fin.sum_univ_three] at hN; rw [hz0, h1] at hN; simp at hN; linarith
    · rw [h12] at h2
      have := hle 1; simp only [Fin.sum_univ_three] at hN; rw [hz0, h2] at hN; simp at hN; linarith
  · rw [hz0, zero_mul, star_zero, mul_zero, add_zero, zero_add] at hall
    rcases hzprod 2 (by simpa [h20] using hall) with h2 | h0
    · have := hle 0; simp only [Fin.sum_univ_three] at hN; rw [hz0, h2] at hN; simp at hN; linarith
    · rw [h20] at h0
      have := hle 2; simp only [Fin.sum_univ_three] at hN; rw [hz0, h0] at hN; simp at hN; linarith
  · rw [hz0, zero_mul, star_zero, mul_zero, add_zero, add_zero] at hall
    rcases hzprod 0 (by simpa [h01] using hall) with h0 | h1
    · have := hle 1; simp only [Fin.sum_univ_three] at hN; rw [hz0, h0] at hN; simp at hN; linarith
    · rw [h01] at h1
      have := hle 0; simp only [Fin.sum_univ_three] at hN; rw [hz0, h1] at hN; simp at hN; linarith

private lemma zero_sum_three_unit_equilateral (u : Fin 3 → ℂ)
    (hunit : ∀ j : Fin 3, Complex.normSq (u j) = 1)
    (hsum : u 0 + u 1 + u 2 = 0) :
    (u 1 = omega * u 0 ∧ u 2 = omega ^ 2 * u 0) ∨
      (u 1 = omega ^ 2 * u 0 ∧ u 2 = omega * u 0) := by
  let w₁ : ℂ := u 1 * star (u 0)
  let w₂ : ℂ := u 2 * star (u 0)
  have hu0 : u 0 * star (u 0) = 1 := mul_star_self_eq_one (hunit 0)
  have hu0' : star (u 0) * u 0 = 1 := star_mul_self_eq_one (hunit 0)
  have hw_sum : 1 + w₁ + w₂ = 0 := by
    calc
      1 + w₁ + w₂ = u 0 * star (u 0) + u 1 * star (u 0) + u 2 * star (u 0) := by
        rw [hu0]
      _ = (u 0 + u 1 + u 2) * star (u 0) := by ring
      _ = 0 := by rw [hsum, zero_mul]
  have hw1_n : Complex.normSq w₁ = 1 := by simp [w₁, Complex.normSq_mul, hunit]
  have hw2_n : Complex.normSq w₂ = 1 := by simp [w₂, Complex.normSq_mul, hunit]
  have hw2_eq : w₂ = -(1 + w₁) := by linear_combination hw_sum
  rw [hw2_eq, Complex.normSq_neg] at hw2_n
  have hw_re : Complex.normSq (1 + w₁) = 1 + 2 * w₁.re + Complex.normSq w₁ := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
    ring
  rw [hw_re, hw1_n] at hw2_n
  have hw1_re : w₁.re = -(1 : ℝ) / 2 := by linarith
  have hw1_im_sq : w₁.im ^ 2 = (3 : ℝ) / 4 := by
    have hns := hw1_n
    rw [Complex.normSq_apply, hw1_re] at hns
    linarith
  have hw1_im : w₁.im = omega.im ∨ w₁.im = -omega.im := by
    have hsq : w₁.im ^ 2 = omega.im ^ 2 := by rw [hw1_im_sq, omega_im_sq_eq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hw1_im with him | him
  · have hw1 : w₁ = omega := Complex.ext (hw1_re.trans omega_re_eq.symm) him
    have hw2 : w₂ = omega ^ 2 := by linear_combination hw_sum - omega_sum - hw1
    left
    refine ⟨?_, ?_⟩
    · calc u 1 = u 1 * (star (u 0) * u 0) := by rw [hu0', mul_one]
           _ = w₁ * u 0 := by dsimp [w₁]; ring
           _ = omega * u 0 := by rw [hw1]
    · calc u 2 = u 2 * (star (u 0) * u 0) := by rw [hu0', mul_one]
           _ = w₂ * u 0 := by dsimp [w₂]; ring
           _ = omega ^ 2 * u 0 := by rw [hw2]
  · have hω2_re : (omega ^ 2).re = -(1 : ℝ) / 2 := by
      rw [← omega_conj]; simp [omega_re_eq]
    have hω2_im : (omega ^ 2).im = -omega.im := by
      rw [← omega_conj]; simp
    have hw1 : w₁ = omega ^ 2 := Complex.ext (hw1_re.trans hω2_re.symm) (him.trans hω2_im.symm)
    have hw2 : w₂ = omega := by linear_combination hw_sum - omega_sum - hw1
    right
    refine ⟨?_, ?_⟩
    · calc u 1 = u 1 * (star (u 0) * u 0) := by rw [hu0', mul_one]
           _ = w₁ * u 0 := by dsimp [w₁]; ring
           _ = omega ^ 2 * u 0 := by rw [hw1]
    · calc u 2 = u 2 * (star (u 0) * u 0) := by rw [hu0', mul_one]
           _ = w₂ * u 0 := by dsimp [w₂]; ring
           _ = omega * u 0 := by rw [hw2]

private lemma weak_tri_of_sum_zero {z₀ z₁ z₂ : ℂ} (h : z₀ + z₁ + z₂ = 0) :
    ‖z₀‖ ≤ ‖z₁‖ + ‖z₂‖ := by
  have hz : z₀ = -(z₁ + z₂) := by linear_combination h
  rw [hz, norm_neg]
  exact norm_add_le z₁ z₂

private def seedVec (p : Fin 3 → ℂ) (θ : Fin 3 → ℝ) : Coord → ℂ :=
  fun r =>
    let ja := e32.symm r
    ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * p ja.1 *
      ((Real.cos (θ ja.1) : ℂ) + (if ja.2 = 0 then 1 else -1) * (Real.sin (θ ja.1) : ℂ) * Complex.I)

private lemma seedVec_apply0 (p : Fin 3 → ℂ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    seedVec p θ (e32 (j, 0)) =
      ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * p j * ((Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I) := by
  simp [seedVec]

private lemma seedVec_apply1 (p : Fin 3 → ℂ) (θ : Fin 3 → ℝ) (j : Fin 3) :
    seedVec p θ (e32 (j, 1)) =
      ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * p j * ((Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * Complex.I) := by
  simp [seedVec, sub_eq_add_neg, neg_mul]

private lemma seedVec_normSq (p : Fin 3 → ℂ) (hp : ∀ j : Fin 3, Complex.normSq (p j) = 1)
    (θ : Fin 3 → ℝ) (r : Coord) :
    Complex.normSq (seedVec p θ r) = (1 : ℝ) / 6 := by
  obtain ⟨⟨j, a⟩, rfl⟩ := e32.surjective r
  have hsq6 : Complex.normSq (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (1 : ℝ) / 6 := by
    rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rcases fin2_cases a with rfl | rfl
  · rw [seedVec_apply0, Complex.normSq_mul, Complex.normSq_mul, hsq6, hp j]
    have hcs : Complex.normSq ((Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I) = 1 := by
      rw [Complex.normSq_add_mul_I]
      exact Real.cos_sq_add_sin_sq (θ j)
    rw [hcs]; ring
  · rw [seedVec_apply1, Complex.normSq_mul, Complex.normSq_mul, hsq6, hp j]
    have hcs : Complex.normSq ((Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * Complex.I) = 1 := by
      have : (Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * Complex.I =
          (Real.cos (θ j) : ℂ) + ((-Real.sin (θ j) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.normSq_add_mul_I, neg_sq]
      exact Real.cos_sq_add_sin_sq (θ j)
    rw [hcs]; ring

private lemma exists_raw_seed_of_flat (v : Coord → ℂ)
    (hv : ∀ r : Coord, Complex.normSq (v r) = (1 : ℝ) / 6) :
    ∃ (σ : ℂ) (p : Fin 3 → ℂ) (θ : Fin 3 → ℝ),
      Complex.normSq σ = 1 ∧ (∀ j : Fin 3, Complex.normSq (p j) = 1) ∧ p 0 = 1 ∧
      ∀ r : Coord, v r = σ * seedVec p θ r := by
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)
  have hs6_normSq : Complex.normSq s6 = 6 := by
    simp [s6, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  have hs6_ne : s6 ≠ 0 := by intro h; simp [h] at hs6_normSq
  have hu : ∀ j : Fin 3, ∃ φ : ℝ,
      s6 * v (e32 (j, 0)) = Complex.exp (2 * Real.pi * φ * Complex.I) := fun j => by
    obtain ⟨φ, _, hφ⟩ := exists_phase_Icc_of_normSq_eq_one (s6 * v (e32 (j, 0)))
      (by rw [Complex.normSq_mul, hs6_normSq, hv]; norm_num)
    exact ⟨φ, hφ⟩
  have hw : ∀ j : Fin 3, ∃ ψ : ℝ,
      s6 * v (e32 (j, 1)) = Complex.exp (2 * Real.pi * ψ * Complex.I) := fun j => by
    obtain ⟨ψ, _, hψ⟩ := exists_phase_Icc_of_normSq_eq_one (s6 * v (e32 (j, 1)))
      (by rw [Complex.normSq_mul, hs6_normSq, hv]; norm_num)
    exact ⟨ψ, hψ⟩
  choose φ hφ using hu
  choose ψ hψ using hw
  let θ : Fin 3 → ℝ := fun j => Real.pi * (φ j - ψ j)
  let q : Fin 3 → ℂ := fun j => Complex.exp (((Real.pi * (φ j + ψ j) : ℝ) : ℂ) * Complex.I)
  have hq_norm : ∀ j : Fin 3, Complex.normSq (q j) = 1 := fun j => by
    dsimp [q]
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  let σ : ℂ := q 0
  have hσ_norm : Complex.normSq σ = 1 := hq_norm 0
  let p : Fin 3 → ℂ := fun j => q j * star (q 0)
  have hp_norm : ∀ j : Fin 3, Complex.normSq (p j) = 1 := fun j => by
    simp [p, Complex.normSq_mul, hq_norm]
  have hp0 : p 0 = 1 := mul_star_self_eq_one (hq_norm 0)
  refine ⟨σ, p, θ, hσ_norm, hp_norm, hp0, fun r => ?_⟩
  have hσ_p : ∀ j : Fin 3, σ * p j = q j := fun j => by
    dsimp [σ, p]
    have hq0_sq : q 0 * star (q 0) = 1 := mul_star_self_eq_one (hq_norm 0)
    calc
      q 0 * (q j * star (q 0)) = (q 0 * star (q 0)) * q j := by ring
      _ = q j := by rw [hq0_sq, one_mul]
  obtain ⟨⟨j, a⟩, rfl⟩ := e32.surjective r
  have hpi1 : Real.pi * (φ j + ψ j) + θ j = 2 * Real.pi * φ j := by dsimp [θ]; ring
  have hpi2 : Real.pi * (φ j + ψ j) - θ j = 2 * Real.pi * ψ j := by dsimp [θ]; ring
  rcases fin2_cases a with rfl | rfl
  · have hmul0 : v (e32 (j, 0)) = s6⁻¹ * (s6 * v (e32 (j, 0))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hs6_ne, one_mul]
    rw [hmul0, hφ j, seedVec_apply0]
    have hre : 2 * (Real.pi : ℂ) * (φ j : ℂ) * Complex.I =
        ((Real.pi * (φ j + ψ j) : ℝ) : ℂ) * Complex.I + ((θ j : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * (φ j : ℂ) * Complex.I) =
        q j * ((Real.cos (θ j) : ℂ) + (Real.sin (θ j) : ℂ) * Complex.I) := by
      rw [hre, Complex.exp_add]
      congr 1
      rw [Complex.exp_ofReal_mul_I]
    rw [hexp, ← hσ_p j]
    dsimp [s6]; ring
  · have hmul1 : v (e32 (j, 1)) = s6⁻¹ * (s6 * v (e32 (j, 1))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hs6_ne, one_mul]
    rw [hmul1, hψ j, seedVec_apply1]
    have hre : 2 * (Real.pi : ℂ) * (ψ j : ℂ) * Complex.I =
        ((Real.pi * (φ j + ψ j) : ℝ) : ℂ) * Complex.I + ((-(θ j) : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * (ψ j : ℂ) * Complex.I) =
        q j * ((Real.cos (θ j) : ℂ) - (Real.sin (θ j) : ℂ) * Complex.I) := by
      rw [hre, Complex.exp_add]
      congr 1
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hexp, ← hσ_p j]
    dsimp [s6]; ring

private lemma sunK_inner_seedVec_b0 (ξ p : Fin 3 → ℂ) (θ : Fin 3 → ℝ) (m : Fin 3) :
    ∑ r : Coord, star (sunK ξ r (e23 (0, m))) * seedVec p θ r =
      ((1 : ℝ) / 3 : ℂ) * ∑ j : Fin 3,
        star (omega ^ (j.val * m.val)) * (p j * (Real.cos (θ j) : ℂ)) := by
  have hsumCoord : ∑ r : Coord, star (sunK ξ r (e23 (0, m))) * seedVec p θ r =
      ∑ ja : Fin 3 × Fin 2, star (sunK ξ (e32 ja) (e23 (0, m))) * seedVec p θ (e32 ja) :=
    Fintype.sum_equiv e32.symm _ _ fun r => by simp [e32]
  rw [hsumCoord, Fintype.sum_prod_type]
  have hs6_sq : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((1 : ℝ) / 6 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqinv : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    apply Complex.ext <;> simp
  have hrow : ∀ j : Fin 3,
      (∑ a : Fin 2, star (sunK ξ (e32 (j, a)) (e23 (0, m))) * seedVec p θ (e32 (j, a))) =
        ((1 : ℝ) / 3 : ℂ) * (star (omega ^ (j.val * m.val)) * (p j * (Real.cos (θ j) : ℂ))) := by
    intro j
    rw [Fin.sum_univ_two, seedVec_apply0, seedVec_apply1]
    have hK0 : sunK ξ (e32 (j, 0)) (e23 (0, m)) =
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * omega ^ (j.val * m.val) := by simp [sunK, e32, e23]
    have hK1 : sunK ξ (e32 (j, 1)) (e23 (0, m)) =
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * omega ^ (j.val * m.val) := by simp [sunK, e32, e23]
    rw [hK0, hK1, star_mul', hsqinv]
    linear_combination 2 * (star (omega ^ (j.val * m.val)) * (p j * (Real.cos (θ j) : ℂ))) * hs6_sq
  simp_rw [hrow, ← Finset.mul_sum]

private lemma sunK_inner_seedVec_b1 (ξ p : Fin 3 → ℂ) (θ : Fin 3 → ℝ) (m : Fin 3) :
    ∑ r : Coord, star (sunK ξ r (e23 (1, m))) * seedVec p θ r =
      (Complex.I * ((1 : ℝ) / 3 : ℂ)) * ∑ j : Fin 3,
        star (omega ^ (j.val * m.val)) * (ξ j * p j * (Real.sin (θ j) : ℂ)) := by
  have hsumCoord : ∑ r : Coord, star (sunK ξ r (e23 (1, m))) * seedVec p θ r =
      ∑ ja : Fin 3 × Fin 2, star (sunK ξ (e32 ja) (e23 (1, m))) * seedVec p θ (e32 ja) :=
    Fintype.sum_equiv e32.symm _ _ fun r => by simp [e32]
  rw [hsumCoord, Fintype.sum_prod_type]
  have hs6_sq : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((1 : ℝ) / 6 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqinv : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    apply Complex.ext <;> simp
  have hrow : ∀ j : Fin 3,
      (∑ a : Fin 2, star (sunK ξ (e32 (j, a)) (e23 (1, m))) * seedVec p θ (e32 (j, a))) =
        (Complex.I * ((1 : ℝ) / 3 : ℂ)) * (star (omega ^ (j.val * m.val)) * (ξ j * p j * (Real.sin (θ j) : ℂ))) := by
    intro j
    rw [Fin.sum_univ_two, seedVec_apply0, seedVec_apply1]
    have hK0 : sunK ξ (e32 (j, 0)) (e23 (1, m)) =
        ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * omega ^ (j.val * m.val) * star (ξ j) := by simp [sunK, e32, e23]
    have hK1 : sunK ξ (e32 (j, 1)) (e23 (1, m)) =
        -(((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * omega ^ (j.val * m.val) * star (ξ j)) := by
      simp [sunK, e32, e23]
    rw [hK0, hK1, star_neg, star_mul', star_mul', star_star, hsqinv]
    linear_combination
      2 * Complex.I * (star (omega ^ (j.val * m.val)) * (ξ j * p j * (Real.sin (θ j) : ℂ))) * hs6_sq
  simp_rw [hrow, ← Finset.mul_sum]

private lemma seed_unbiased_iff (ξ p : Fin 3 → ℂ)
    (hξ : ∀ j : Fin 3, Complex.normSq (ξ j) = 1)
    (hp : ∀ j : Fin 3, Complex.normSq (p j) = 1)
    (θ : Fin 3 → ℝ) :
    (∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * seedVec p θ r) = (1 : ℝ) / 6) ↔
      (∑ j : Fin 3, (Real.cos (θ j)) ^ 2 = (3 : ℝ) / 2) ∧
      (∑ j : Fin 3, (Real.cos (θ j) : ℂ) * Real.cos (θ (j + 1)) * (p j * star (p (j + 1))) = 0) ∧
      (∑ j : Fin 3, (Real.sin (θ j) : ℂ) * Real.sin (θ (j + 1)) *
        (ξ j * star (ξ (j + 1)) * (p j * star (p (j + 1)))) = 0) := by
  have hall : (∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * seedVec p θ r) = (1 : ℝ) / 6) ↔
      (∀ m : Fin 3, Complex.normSq (∑ r : Coord, star (sunK ξ r (e23 (0, m))) * seedVec p θ r) = (1 : ℝ) / 6) ∧
      (∀ m : Fin 3, Complex.normSq (∑ r : Coord, star (sunK ξ r (e23 (1, m))) * seedVec p θ r) = (1 : ℝ) / 6) := by
    constructor
    · intro h; exact ⟨fun m => h _, fun m => h _⟩
    · rintro ⟨h0, h1⟩ c
      obtain ⟨⟨b, m⟩, rfl⟩ := e23.surjective c
      rcases fin2_cases b with rfl | rfl
      · exact h0 m
      · exact h1 m
  have hcos_eq : ∀ m : Fin 3,
      Complex.normSq (∑ r : Coord, star (sunK ξ r (e23 (0, m))) * seedVec p θ r) = (1 : ℝ) / 6 ↔
      Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * m.val)) * (p j * (Real.cos (θ j) : ℂ))) = (3 : ℝ) / 2 := by
    intro m
    rw [sunK_inner_seedVec_b0, Complex.normSq_mul]
    have hthird : Complex.normSq (((1 : ℝ) / 3 : ℂ)) = (1 : ℝ) / 9 := by
      rw [show ((1 : ℝ) / 3 : ℂ) = (((1 : ℝ) / 3 : ℝ) : ℂ) by norm_num, normSq_ofReal_sq]
      norm_num
    rw [hthird]
    constructor <;> intro h <;> linarith
  have hsin_eq : ∀ m : Fin 3,
      Complex.normSq (∑ r : Coord, star (sunK ξ r (e23 (1, m))) * seedVec p θ r) = (1 : ℝ) / 6 ↔
      Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * m.val)) * (ξ j * p j * (Real.sin (θ j) : ℂ))) = (3 : ℝ) / 2 := by
    intro m
    rw [sunK_inner_seedVec_b1, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, one_mul]
    have hthird : Complex.normSq (((1 : ℝ) / 3 : ℂ)) = (1 : ℝ) / 9 := by
      rw [show ((1 : ℝ) / 3 : ℂ) = (((1 : ℝ) / 3 : ℝ) : ℂ) by norm_num, normSq_ofReal_sq]
      norm_num
    rw [hthird]
    constructor <;> intro h <;> linarith
  rw [hall]
  simp_rw [hcos_eq, hsin_eq, fourier3_neg_normSq_eq_three_halves_iff]
  have hNcos : (∑ j : Fin 3, Complex.normSq (p j * (Real.cos (θ j) : ℂ))) = ∑ j : Fin 3, Real.cos (θ j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_mul, hp j, one_mul, normSq_ofReal_sq]
  have hNsin : (∑ j : Fin 3, Complex.normSq (ξ j * p j * (Real.sin (θ j) : ℂ))) =
      3 - ∑ j : Fin 3, Real.cos (θ j) ^ 2 := by
    calc
      (∑ j : Fin 3, Complex.normSq (ξ j * p j * (Real.sin (θ j) : ℂ)))
          = ∑ j : Fin 3, Real.sin (θ j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.normSq_mul, Complex.normSq_mul, hξ j, hp j, one_mul, one_mul, normSq_ofReal_sq]
      _ = ∑ j : Fin 3, (1 - Real.cos (θ j) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            linarith [Real.cos_sq_add_sin_sq (θ j)]
      _ = 3 - ∑ j : Fin 3, Real.cos (θ j) ^ 2 := by
            simp [Finset.sum_sub_distrib]
  have hCcos : (∑ j : Fin 3, (p j * (Real.cos (θ j) : ℂ)) * star (p (j + 1) * (Real.cos (θ (j + 1)) : ℂ))) =
      ∑ j : Fin 3, (Real.cos (θ j) : ℂ) * Real.cos (θ (j + 1)) * (p j * star (p (j + 1))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_ofReal_c]
    ring
  have hCsin : (∑ j : Fin 3, (ξ j * p j * (Real.sin (θ j) : ℂ)) *
        star (ξ (j + 1) * p (j + 1) * (Real.sin (θ (j + 1)) : ℂ))) =
      ∑ j : Fin 3, (Real.sin (θ j) : ℂ) * Real.sin (θ (j + 1)) *
        (ξ j * star (ξ (j + 1)) * (p j * star (p (j + 1)))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_mul', star_ofReal_c]
    ring
  rw [hNcos, hNsin, hCcos, hCsin]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ⟨by linarith, h3⟩⟩

private lemma seed_nonzero (ξ p : Fin 3 → ℂ)
    (hξ : ∀ j : Fin 3, Complex.normSq (ξ j) = 1)
    (hp : ∀ j : Fin 3, Complex.normSq (p j) = 1)
    (θ : Fin 3 → ℝ)
    (hN : ∑ j : Fin 3, Real.cos (θ j) ^ 2 = (3 : ℝ) / 2)
    (hC1 : ∑ j : Fin 3, (Real.cos (θ j) : ℂ) * Real.cos (θ (j + 1)) * (p j * star (p (j + 1))) = 0)
    (hC2 : ∑ j : Fin 3, (Real.sin (θ j) : ℂ) * Real.sin (θ (j + 1)) *
        (ξ j * star (ξ (j + 1)) * (p j * star (p (j + 1)))) = 0) :
    ∀ j : Fin 3, Real.cos (θ j) ≠ 0 ∧ Real.sin (θ j) ≠ 0 := by
  have hc_le : ∀ j : Fin 3, Complex.normSq (p j * (Real.cos (θ j) : ℂ)) ≤ 1 := fun j => by
    rw [Complex.normSq_mul, hp j, one_mul, normSq_ofReal_sq]
    exact Real.cos_sq_le_one (θ j)
  have hc_N : (∑ j : Fin 3, Complex.normSq (p j * (Real.cos (θ j) : ℂ))) = 3 / 2 := by
    convert hN using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_mul, hp j, one_mul, normSq_ofReal_sq]
  have hc_C : (∑ j : Fin 3, (p j * (Real.cos (θ j) : ℂ)) * star (p (j + 1) * (Real.cos (θ (j + 1)) : ℂ))) = 0 := by
    convert hC1 using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_ofReal_c]; ring
  have hs_le : ∀ j : Fin 3, Complex.normSq (ξ j * p j * (Real.sin (θ j) : ℂ)) ≤ 1 := fun j => by
    rw [Complex.normSq_mul, Complex.normSq_mul, hξ j, hp j, one_mul, one_mul, normSq_ofReal_sq]
    exact Real.sin_sq_le_one (θ j)
  have hs_N : (∑ j : Fin 3, Complex.normSq (ξ j * p j * (Real.sin (θ j) : ℂ))) = 3 / 2 := by
    have hns : ∑ j : Fin 3, Real.sin (θ j) ^ 2 = 3 / 2 := by
      have h3 : ∑ j : Fin 3, (Real.cos (θ j) ^ 2 + Real.sin (θ j) ^ 2) = 3 := by
        simp [Real.cos_sq_add_sin_sq]
      rw [Finset.sum_add_distrib] at h3
      linarith
    convert hns using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_mul, Complex.normSq_mul, hξ j, hp j, one_mul, one_mul, normSq_ofReal_sq]
  have hs_C : (∑ j : Fin 3, (ξ j * p j * (Real.sin (θ j) : ℂ)) *
      star (ξ (j + 1) * p (j + 1) * (Real.sin (θ (j + 1)) : ℂ))) = 0 := by
    convert hC2 using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_mul', star_ofReal_c]; ring
  have hnz1 := nonvanishing_of_flat_corr _ hc_le hc_N hc_C
  have hnz2 := nonvanishing_of_flat_corr _ hs_le hs_N hs_C
  intro j
  refine ⟨?_, ?_⟩
  · intro hc0; exact hnz1 j (by simp [hc0])
  · intro hs0; exact hnz2 j (by simp [hs0])

private def skewJ (ξ : Fin 3 → ℂ) (v : Coord → ℂ) : Coord → ℂ :=
  fun r =>
    let ja := e32.symm r
    star (ξ ja.1) * (if ja.2 = 0 then star (v (e32 (ja.1, 1))) else -star (v (e32 (ja.1, 0))))

private lemma skewJ_apply0 (ξ : Fin 3 → ℂ) (v : Coord → ℂ) (j : Fin 3) :
    skewJ ξ v (e32 (j, 0)) = star (ξ j) * star (v (e32 (j, 1))) := by
  simp [skewJ]

private lemma skewJ_apply1 (ξ : Fin 3 → ℂ) (v : Coord → ℂ) (j : Fin 3) :
    skewJ ξ v (e32 (j, 1)) = -star (ξ j) * star (v (e32 (j, 0))) := by
  simp [skewJ, mul_neg]

private lemma normSq_star_c (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  rw [Complex.star_def, Complex.normSq_conj]

private lemma skewJ_normSq (ξ : Fin 3 → ℂ) (hξ : ∀ j, Complex.normSq (ξ j) = 1)
    (v : Coord → ℂ) (hv : ∀ r, Complex.normSq (v r) = (1 : ℝ) / 6) (r : Coord) :
    Complex.normSq (skewJ ξ v r) = (1 : ℝ) / 6 := by
  obtain ⟨⟨j, a⟩, rfl⟩ := e32.surjective r
  rcases fin2_cases a with rfl | rfl
  · rw [skewJ_apply0, Complex.normSq_mul, normSq_star_c, normSq_star_c, hξ j, hv, one_mul]
  · rw [skewJ_apply1, Complex.normSq_mul, Complex.normSq_neg, normSq_star_c, normSq_star_c, hξ j, hv, one_mul]

private lemma clock_pow_mulVec (ℓ : ℕ) (w : Coord → ℂ) (j : Fin 3) (a : Fin 2) :
    ((clockDiagT ^ ℓ).mulVec w) (e32 (j, a)) = omega ^ (j.val * ℓ) * w (e32 (j, a)) := by
  have hpow : clockDiagT ^ ℓ = Matrix.diagonal (fun k : Coord => (omega ^ (k.val / 2)) ^ ℓ) := by
    simp [clockDiagT, Matrix.diagonal_pow]
  have hdiv : (e32 (j, a)).val / 2 = j.val := by
    rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;> decide
  rw [hpow, Matrix.mulVec_diagonal, ← pow_mul, hdiv]

private lemma seedVec_clock_mulVec (p : Fin 3 → ℂ) (α : Fin 3 → ℝ)
    (q : Fin 3 → ℂ) (β : Fin 3 → ℝ) (r : Fin 3) :
    ∑ c : Coord, star (((clockDiagT ^ r.val).mulVec (seedVec p α)) c) * seedVec q β c =
      ((1 : ℝ) / 3 : ℂ) * ∑ j : Fin 3,
        star (omega ^ (j.val * r.val)) * (star (p j) * q j * (Real.cos (β j - α j) : ℂ)) := by
  have hsum : ∑ c : Coord, star (((clockDiagT ^ r.val).mulVec (seedVec p α)) c) * seedVec q β c =
      ∑ ja : Fin 3 × Fin 2,
        star (((clockDiagT ^ r.val).mulVec (seedVec p α)) (e32 ja)) * seedVec q β (e32 ja) :=
    Fintype.sum_equiv e32.symm _ _ fun c => by simp [e32]
  rw [hsum, Fintype.sum_prod_type]
  have hs6_sq : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((1 : ℝ) / 6 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqinv : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    apply Complex.ext <;> simp
  have hrow : ∀ j : Fin 3,
      (∑ a : Fin 2, star (((clockDiagT ^ r.val).mulVec (seedVec p α)) (e32 (j, a))) *
          seedVec q β (e32 (j, a))) =
        ((1 : ℝ) / 3 : ℂ) * (star (omega ^ (j.val * r.val)) * (star (p j) * q j * (Real.cos (β j - α j) : ℂ))) := by
    intro j
    rw [Fin.sum_univ_two, clock_pow_mulVec, clock_pow_mulVec, seedVec_apply0, seedVec_apply0,
      seedVec_apply1, seedVec_apply1]
    simp only [star_mul', star_add, star_sub, star_ofReal_c, star_I_c, hsqinv]
    have hcos_sub : (Real.cos (β j - α j) : ℂ) =
        (Real.cos (β j) : ℂ) * Real.cos (α j) + (Real.sin (β j) : ℂ) * Real.sin (α j) := by
      exact_mod_cast Real.cos_sub (β j) (α j)
    rw [hcos_sub]
    linear_combination
      2 * (star (omega ^ (j.val * r.val)) * (star (p j) * q j *
        ((Real.cos (β j) : ℂ) * Real.cos (α j) + (Real.sin (β j) : ℂ) * Real.sin (α j)))) * hs6_sq -
      (2 * star (omega ^ (j.val * r.val)) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) *
        star (p j) * q j * (Real.sin (α j) : ℂ) * (Real.sin (β j) : ℂ)) * Complex.I_sq
  simp_rw [hrow, ← Finset.mul_sum]

private lemma skewJ_seedVec_clock_mulVec (ξ p : Fin 3 → ℂ) (α : Fin 3 → ℝ)
    (q : Fin 3 → ℂ) (β : Fin 3 → ℝ) (r : Fin 3) :
    ∑ c : Coord, star (((clockDiagT ^ r.val).mulVec (skewJ ξ (seedVec p α))) c) * seedVec q β c =
      (Complex.I * ((1 : ℝ) / 3 : ℂ)) * ∑ j : Fin 3,
        star (omega ^ (j.val * r.val)) * (ξ j * p j * q j * (Real.sin (β j - α j) : ℂ)) := by
  have hsum : ∑ c : Coord, star (((clockDiagT ^ r.val).mulVec (skewJ ξ (seedVec p α))) c) * seedVec q β c =
      ∑ ja : Fin 3 × Fin 2,
        star (((clockDiagT ^ r.val).mulVec (skewJ ξ (seedVec p α))) (e32 ja)) * seedVec q β (e32 ja) :=
    Fintype.sum_equiv e32.symm _ _ fun c => by simp [e32]
  rw [hsum, Fintype.sum_prod_type]
  have hs6_sq : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((1 : ℝ) / 6 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqinv : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    apply Complex.ext <;> simp
  have hrow : ∀ j : Fin 3,
      (∑ a : Fin 2, star (((clockDiagT ^ r.val).mulVec (skewJ ξ (seedVec p α))) (e32 (j, a))) *
          seedVec q β (e32 (j, a))) =
        (Complex.I * ((1 : ℝ) / 3 : ℂ)) *
          (star (omega ^ (j.val * r.val)) * (ξ j * p j * q j * (Real.sin (β j - α j) : ℂ))) := by
    intro j
    rw [Fin.sum_univ_two, clock_pow_mulVec, clock_pow_mulVec, skewJ_apply0, skewJ_apply1,
      seedVec_apply0, seedVec_apply1, seedVec_apply0, seedVec_apply1]
    simp only [star_neg, star_mul', star_add, star_sub, star_star, star_ofReal_c, star_I_c, hsqinv]
    have hsin_sub : (Real.sin (β j - α j) : ℂ) =
        (Real.sin (β j) : ℂ) * Real.cos (α j) - (Real.cos (β j) : ℂ) * Real.sin (α j) := by
      exact_mod_cast Real.sin_sub (β j) (α j)
    rw [hsin_sub]
    have hs6_sq' : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) ^ 2 = ((1 : ℝ) / 6 : ℂ) := by rw [sq]; exact hs6_sq
    ring_nf
    simp only [hs6_sq', Complex.I_sq]
    ring
  simp_rw [hrow, ← Finset.mul_sum]

-- ============================================================================
-- Section 2: Theorem 7.3 (Three Amplitude Profiles) and Corollary 7.4
-- ============================================================================

private lemma heron_factor_nonneg {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h0 : a₀ ≤ a₁ + a₂) (h1 : a₁ ≤ a₂ + a₀) (h2 : a₂ ≤ a₀ + a₁) :
    0 ≤ 2 * (a₀ ^ 2 * a₁ ^ 2 + a₁ ^ 2 * a₂ ^ 2 + a₂ ^ 2 * a₀ ^ 2) -
      (a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4) := by
  have hprod : 0 ≤ (a₀ + a₁ + a₂) * (a₀ + a₁ - a₂) * (a₁ + a₂ - a₀) * (a₂ + a₀ - a₁) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> linarith
  linarith

private lemma single_profile_bounds (θ : Fin 3 → ℝ)
    (hN : ∑ j : Fin 3, Real.cos (θ j) ^ 2 = (3 : ℝ) / 2)
    (hTc : ∀ j : Fin 3, |Real.cos (θ j) * Real.cos (θ (j + 1))| ≤
      |Real.cos (θ (j + 1)) * Real.cos (θ (j + 2))| +
      |Real.cos (θ (j + 2)) * Real.cos (θ j)|)
    (hTs : ∀ j : Fin 3, |Real.sin (θ j) * Real.sin (θ (j + 1))| ≤
      |Real.sin (θ (j + 1)) * Real.sin (θ (j + 2))| +
      |Real.sin (θ (j + 2)) * Real.sin (θ j)|) :
    let v : Fin 3 → ℝ := fun j => Real.cos (2 * θ j)
    let r : ℝ := ∑ j : Fin 3, v j ^ 2
    let t : ℝ := v 0 * v 1 * v 2
    r + 4 * |t| + r ^ 2 / 12 ≤ 1 ∧ r + 2 * |t| < 1 ∧
      ∀ j : Fin 3, |v j| < 1 / Real.sqrt 2 := by
  intro v r t
  have hv_cos : ∀ j : Fin 3, Real.cos (θ j) ^ 2 = (1 + v j) / 2 := fun j => by
    dsimp [v]; rw [Real.cos_two_mul]; ring
  have hv_sin : ∀ j : Fin 3, Real.sin (θ j) ^ 2 = (1 - v j) / 2 := fun j => by
    dsimp [v]; rw [Real.cos_two_mul_eq_one_sub]; ring
  have hv_sum : v 0 + v 1 + v 2 = 0 := by
    simp only [Fin.sum_univ_three, hv_cos] at hN
    linarith
  have hc_heron := heron_factor_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (hTc 0) (hTc 1) (hTc 2)
  have hs_heron := heron_factor_nonneg (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (hTs 0) (hTs 1) (hTs 2)
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h12 : (1 : Fin 3) + 1 = 2 := rfl
  have h20 : (2 : Fin 3) + 1 = 0 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h10 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 2 = 1 := rfl
  rw [h01, h12, h20, h02, h10, h21] at hc_heron hs_heron
  have hsqc0 : |Real.cos (θ 0) * Real.cos (θ 1)| ^ 2 = ((1 + v 0) / 2) * ((1 + v 1) / 2) := by
    rw [sq_abs, mul_pow, hv_cos 0, hv_cos 1]
  have hsqc1 : |Real.cos (θ 1) * Real.cos (θ 2)| ^ 2 = ((1 + v 1) / 2) * ((1 + v 2) / 2) := by
    rw [sq_abs, mul_pow, hv_cos 1, hv_cos 2]
  have hsqc2 : |Real.cos (θ 2) * Real.cos (θ 0)| ^ 2 = ((1 + v 2) / 2) * ((1 + v 0) / 2) := by
    rw [sq_abs, mul_pow, hv_cos 2, hv_cos 0]
  have hsqs0 : |Real.sin (θ 0) * Real.sin (θ 1)| ^ 2 = ((1 - v 0) / 2) * ((1 - v 1) / 2) := by
    rw [sq_abs, mul_pow, hv_sin 0, hv_sin 1]
  have hsqs1 : |Real.sin (θ 1) * Real.sin (θ 2)| ^ 2 = ((1 - v 1) / 2) * ((1 - v 2) / 2) := by
    rw [sq_abs, mul_pow, hv_sin 1, hv_sin 2]
  have hsqs2 : |Real.sin (θ 2) * Real.sin (θ 0)| ^ 2 = ((1 - v 2) / 2) * ((1 - v 0) / 2) := by
    rw [sq_abs, mul_pow, hv_sin 2, hv_sin 0]
  have hr_def : r = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [r, Fin.sum_univ_three]
  have hv2 : v 2 = -(v 0 + v 1) := by linarith
  have hP_pos : 0 ≤ 12 - 12 * r - r ^ 2 + 48 * t := by
    have heq : 12 - 12 * r - r ^ 2 + 48 * t =
        64 * (2 * (|Real.cos (θ 0) * Real.cos (θ 1)| ^ 2 * |Real.cos (θ 1) * Real.cos (θ 2)| ^ 2 +
            |Real.cos (θ 1) * Real.cos (θ 2)| ^ 2 * |Real.cos (θ 2) * Real.cos (θ 0)| ^ 2 +
            |Real.cos (θ 2) * Real.cos (θ 0)| ^ 2 * |Real.cos (θ 0) * Real.cos (θ 1)| ^ 2) -
          (|Real.cos (θ 0) * Real.cos (θ 1)| ^ 4 + |Real.cos (θ 1) * Real.cos (θ 2)| ^ 4 +
            |Real.cos (θ 2) * Real.cos (θ 0)| ^ 4)) := by
      rw [show |Real.cos (θ 0) * Real.cos (θ 1)| ^ 4 =
            (|Real.cos (θ 0) * Real.cos (θ 1)| ^ 2) ^ 2 by ring,
          show |Real.cos (θ 1) * Real.cos (θ 2)| ^ 4 =
            (|Real.cos (θ 1) * Real.cos (θ 2)| ^ 2) ^ 2 by ring,
          show |Real.cos (θ 2) * Real.cos (θ 0)| ^ 4 =
            (|Real.cos (θ 2) * Real.cos (θ 0)| ^ 2) ^ 2 by ring,
          hsqc0, hsqc1, hsqc2, hr_def]
      dsimp [t]
      rw [hv2]
      ring
    rw [heq]
    linarith
  have hQ_pos : 0 ≤ 12 - 12 * r - r ^ 2 - 48 * t := by
    have heq : 12 - 12 * r - r ^ 2 - 48 * t =
        64 * (2 * (|Real.sin (θ 0) * Real.sin (θ 1)| ^ 2 * |Real.sin (θ 1) * Real.sin (θ 2)| ^ 2 +
            |Real.sin (θ 1) * Real.sin (θ 2)| ^ 2 * |Real.sin (θ 2) * Real.sin (θ 0)| ^ 2 +
            |Real.sin (θ 2) * Real.sin (θ 0)| ^ 2 * |Real.sin (θ 0) * Real.sin (θ 1)| ^ 2) -
          (|Real.sin (θ 0) * Real.sin (θ 1)| ^ 4 + |Real.sin (θ 1) * Real.sin (θ 2)| ^ 4 +
            |Real.sin (θ 2) * Real.sin (θ 0)| ^ 4)) := by
      rw [show |Real.sin (θ 0) * Real.sin (θ 1)| ^ 4 =
            (|Real.sin (θ 0) * Real.sin (θ 1)| ^ 2) ^ 2 by ring,
          show |Real.sin (θ 1) * Real.sin (θ 2)| ^ 4 =
            (|Real.sin (θ 1) * Real.sin (θ 2)| ^ 2) ^ 2 by ring,
          show |Real.sin (θ 2) * Real.sin (θ 0)| ^ 4 =
            (|Real.sin (θ 2) * Real.sin (θ 0)| ^ 2) ^ 2 by ring,
          hsqs0, hsqs1, hsqs2, hr_def]
      dsimp [t]
      rw [hv2]
      ring
    rw [heq]
    linarith
  have htabs : 48 * |t| ≤ 12 - 12 * r - r ^ 2 := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith
    · rw [abs_of_nonpos ht]; linarith
  have hmain : r + 4 * |t| + r ^ 2 / 12 ≤ 1 := by linarith
  have hr_nonneg : 0 ≤ r := by rw [hr_def]; positivity
  have ht_nonneg : 0 ≤ |t| := abs_nonneg t
  have hlt1 : r + 2 * |t| < 1 := by
    by_cases hr0 : r = 0
    · have hv0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
        rw [hr0] at hr_def
        have h0s : v 0 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        have h1s : v 1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
        have h2s : v 2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
        exact ⟨sq_eq_zero_iff.mp (le_antisymm h0s (sq_nonneg _)),
               sq_eq_zero_iff.mp (le_antisymm h1s (sq_nonneg _)),
               sq_eq_zero_iff.mp (le_antisymm h2s (sq_nonneg _))⟩
      have ht0 : t = 0 := by simp only [t, hv0.1, zero_mul]
      rw [hr0, ht0]; norm_num
    · have hrpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      nlinarith
  have hv_lt : ∀ j : Fin 3, |v j| < 1 / Real.sqrt 2 := by
    intro j
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    by_contra hge
    push Not at hge
    have hj_sq : (1 : ℝ) / 2 ≤ v j ^ 2 := by
      have hsq : 2 * |v j| ^ 2 ≥ 1 := by
        have h1 : 1 ≤ |v j| * Real.sqrt 2 := hge
        have h2 : (1 : ℝ) ^ 2 ≤ (|v j| * Real.sqrt 2) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
        linarith
      rw [sq_abs] at hsq; linarith
    have hpair : ∃ y z : ℝ, r = v j ^ 2 + y ^ 2 + z ^ 2 ∧ v j + y + z = 0 ∧ |t| = |v j| * |y * z| := by
      rcases fin3_cases j with rfl | rfl | rfl
      · refine ⟨v 1, v 2, hr_def, hv_sum, ?_⟩
        dsimp [t]; rw [mul_assoc, abs_mul]
      · refine ⟨v 0, v 2, by rw [hr_def]; ring, by linarith, ?_⟩
        have ht' : t = v 1 * (v 0 * v 2) := by dsimp [t]; ring
        rw [ht', abs_mul]
      · refine ⟨v 0, v 1, by rw [hr_def]; ring, by linarith, ?_⟩
        have ht' : t = v 2 * (v 0 * v 1) := by dsimp [t]; ring
        rw [ht', abs_mul]
    rcases hpair with ⟨y, z, hr_eq, hyz, ht_eq⟩
    have hr_pos : 0 < r := by
      have h1 : 0 < v j ^ 2 := by linarith
      nlinarith [sq_nonneg y, sq_nonneg z]
    have hx_gt : (1 : ℝ) / 2 < |v j| := by
      have hsq : ((1 : ℝ) / 2) ^ 2 < |v j| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (v j)]
    have hyz_sq : y ^ 2 + z ^ 2 = v j ^ 2 - 2 * (y * z) := by
      have h : (y + z) ^ 2 = (-v j) ^ 2 := by rw [show y + z = -v j by linarith]
      linarith
    have hr_u : r = 2 * (v j ^ 2 - y * z) := by rw [hr_eq]; linarith
    have hstrict : r + 4 * |t| < 1 := by nlinarith [sq_nonneg r]
    rcases le_total (y * z) 0 with hu | hu
    · have habs : |y * z| = -(y * z) := abs_of_nonpos hu
      rw [ht_eq, habs, hr_u] at hstrict
      nlinarith [abs_nonneg (v j)]
    · have habs : |y * z| = y * z := abs_of_nonneg hu
      rw [ht_eq, habs, hr_u] at hstrict
      nlinarith
  exact ⟨hmain, hlt1, hv_lt⟩

private lemma f3_cubic_cube_pos {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a < 1 / Real.sqrt 2) (hb : b < 1 / Real.sqrt 2) (hc : c < 1 / Real.sqrt 2) :
    0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by
  let k : ℝ := 1 / Real.sqrt 2
  have hk_pos : 0 < k := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hk_sq : k ^ 2 = 1 / 2 := by
    dsimp [k]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hk_gt_half : 1 / 2 < k := by
    have hk_eq : k = Real.sqrt 2 / 2 := by
      dsimp [k]; rw [div_eq_div_iff (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num), one_mul]
      exact (Real.mul_self_sqrt (by norm_num)).symm
    linarith
  let f : ℝ → ℝ → ℝ → ℝ := fun x y z => 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z
  have h1d : ∀ x y z : ℝ, 0 ≤ z → z < k → 0 ≤ f x y 0 → 0 ≤ f x y k →
      0 ≤ f x y z ∧ (0 < f x y 0 → 0 < f x y z) := by
    intro x y z hz0 hzk hf0 hfk
    have hid : f x y z = (1 - z / k) * f x y 0 + (z / k) * f x y k + z * (k - z) := by
      have hk_ne : k ≠ 0 := hk_pos.ne'
      dsimp [f]; field_simp; ring
    have hw1 : 0 < 1 - z / k := sub_pos.mpr ((div_lt_one hk_pos).mpr hzk)
    have hw2 : 0 ≤ z / k := div_nonneg hz0 hk_pos.le
    have hw3 : 0 ≤ z * (k - z) := mul_nonneg hz0 (sub_pos.mpr hzk).le
    rw [hid]
    exact ⟨by nlinarith, fun hf0pos => by nlinarith⟩
  have hxy : ∀ x y : ℝ, 0 ≤ x → x ≤ k → 0 ≤ y → y ≤ k →
      (x = 0 ∧ y = 0 → 0 < f x y 0) → 0 ≤ f x y 0 ∧ 0 ≤ f x y k := by
    intro x y hx0 hxk hy0 hyk _
    have hx2 : x ^ 2 ≤ k ^ 2 := by nlinarith
    have hy2 : y ^ 2 ≤ k ^ 2 := by nlinarith
    have f0 : 0 ≤ f x y 0 := by dsimp [f]; rw [hk_sq] at hx2 hy2; linarith
    have fk : 0 ≤ f x y k := by
      have hk_ne : k ≠ 0 := hk_pos.ne'
      have hmid : f x y k = (1 - x / k) * f 0 y k + (x / k) * f k y k + x * (k - x) := by
        dsimp [f]; field_simp; ring
      have hf0y : f 0 y k = 1 / 2 - y ^ 2 := by dsimp [f]; rw [hk_sq]; ring
      have hfky : f k y k = (y / k) * (k - 1 / 2) + y * (k - y) := by
        have hk2' : 2 * k ^ 2 - 1 = 0 := by linarith [hk_sq]
        have hfky1 : f k y k = y - y ^ 2 := by dsimp [f]; nlinarith [hk_sq]
        have hfky2 : (y / k) * (k - 1 / 2) + y * (k - y) = y - y ^ 2 := by
          field_simp
          linear_combination y * hk2'
        rw [hfky1, hfky2]
      have h0y_nn : 0 ≤ f 0 y k := by rw [hf0y]; rw [hk_sq] at hy2; linarith
      have hky_nn : 0 ≤ f k y k := by
        rw [hfky]
        have w1 : 0 ≤ y / k := div_nonneg hy0 hk_pos.le
        have w2 : 0 ≤ k - 1 / 2 := by linarith
        have w3 : 0 ≤ y * (k - y) := mul_nonneg hy0 (sub_nonneg.mpr hyk)
        nlinarith
      rw [hmid]
      have w1 : 0 ≤ 1 - x / k := sub_nonneg.mpr ((div_le_one hk_pos).mpr hxk)
      have w2 : 0 ≤ x / k := div_nonneg hx0 hk_pos.le
      have w3 : 0 ≤ x * (k - x) := mul_nonneg hx0 (sub_nonneg.mpr hxk)
      nlinarith
    exact ⟨f0, fk⟩
  have hfx_pos0 : 0 < f a b 0 := by
    have hb2 : b ^ 2 < 1 / 2 := by rw [← hk_sq]; nlinarith
    have ha2 : a ^ 2 < 1 / 2 := by rw [← hk_sq]; nlinarith
    dsimp [f]; linarith
  have hfa : 0 ≤ f a b 0 ∧ 0 ≤ f a b k :=
    hxy a b ha0 ha.le hb0 hb.le (fun _ => hfx_pos0)
  exact (h1d a b c hc0 hc hfa.1 hfa.2).2 hfx_pos0

private lemma row_arccos_sum_eq_pi {α₀ β₀ : ℝ}
    (ha_lt : |Real.cos (2 * α₀)| < 1 / Real.sqrt 2)
    (hb_lt : |Real.cos (2 * β₀)| < 1 / Real.sqrt 2)
    (hc_lt : |Real.cos (2 * (β₀ - α₀))| < 1 / Real.sqrt 2) :
    let a := |Real.cos (2 * α₀)|
    let b := |Real.cos (2 * β₀)|
    let c := |Real.cos (2 * (β₀ - α₀))|
    0 < a ∧ 0 < b ∧ 0 < c ∧
      Real.arccos a + Real.arccos b + Real.arccos c = Real.pi := by
  intro a b c
  let X := Real.cos (2 * α₀)
  let Y := Real.cos (2 * β₀)
  let Z := Real.cos (2 * (β₀ - α₀))
  have hrow_id : X ^ 2 + Y ^ 2 + Z ^ 2 - 2 * X * Y * Z = 1 := by
    have hZ : Z = Y * X + Real.sin (2 * β₀) * Real.sin (2 * α₀) := by
      dsimp [Z, X, Y]
      rw [show 2 * (β₀ - α₀) = 2 * β₀ - 2 * α₀ by ring, Real.cos_sub]
    have hsq : (Z - X * Y) ^ 2 = (1 - X ^ 2) * (1 - Y ^ 2) := by
      have hs1 : Real.sin (2 * α₀) ^ 2 = 1 - X ^ 2 := by
        dsimp [X]; linarith [Real.cos_sq_add_sin_sq (2 * α₀)]
      have hs2 : Real.sin (2 * β₀) ^ 2 = 1 - Y ^ 2 := by
        dsimp [Y]; linarith [Real.cos_sq_add_sin_sq (2 * β₀)]
      calc
        (Z - X * Y) ^ 2 = (Real.sin (2 * β₀) * Real.sin (2 * α₀)) ^ 2 := by rw [hZ]; ring
        _ = Real.sin (2 * α₀) ^ 2 * Real.sin (2 * β₀) ^ 2 := by ring
        _ = (1 - X ^ 2) * (1 - Y ^ 2) := by rw [hs1, hs2]
    linarith
  have hcube_pos : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c :=
    f3_cubic_cube_pos (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) ha_lt hb_lt hc_lt
  have ha2 : a ^ 2 = X ^ 2 := sq_abs X
  have hb2 : b ^ 2 = Y ^ 2 := sq_abs Y
  have hc2 : c ^ 2 = Z ^ 2 := sq_abs Z
  have hXYZ_neg : X * Y * Z < 0 := by
    by_contra hge
    push Not at hge
    have habc : a * b * c = X * Y * Z := by
      dsimp [a, b, c]
      rw [← abs_mul, ← abs_mul, abs_of_nonneg hge]
    have hsub : 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c =
        1 - (X ^ 2 + Y ^ 2 + Z ^ 2 - 2 * X * Y * Z) := by
      linarith [ha2, hb2, hc2, habc]
    rw [hrow_id] at hsub
    linarith
  have ha_pos : 0 < a := abs_pos.mpr fun h => by simp [h, X] at hXYZ_neg
  have hb_pos : 0 < b := abs_pos.mpr fun h => by simp [h, Y] at hXYZ_neg
  have hc_pos : 0 < c := abs_pos.mpr fun h => by simp [h, Z] at hXYZ_neg
  have habc_neg : a * b * c = -(X * Y * Z) := by
    dsimp [a, b, c]
    rw [← abs_mul, ← abs_mul, abs_of_neg hXYZ_neg]
  have heq1 : a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b * c = 1 := by
    linear_combination ha2 + hb2 + hc2 + 2 * habc_neg + hrow_id
  have hk_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have ha_lt1 : a < 1 := lt_trans ha_lt hk_lt1
  have hb_lt1 : b < 1 := lt_trans hb_lt hk_lt1
  have hc_lt1 : c < 1 := lt_trans hc_lt hk_lt1
  let A := Real.arccos a
  let B := Real.arccos b
  let C := Real.arccos c
  have hA : 0 < A ∧ A < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr ha_lt1, Real.arccos_lt_pi_div_two.mpr ha_pos⟩
  have hB : 0 < B ∧ B < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr hb_lt1, Real.arccos_lt_pi_div_two.mpr hb_pos⟩
  have hC : 0 < C ∧ C < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr hc_lt1, Real.arccos_lt_pi_div_two.mpr hc_pos⟩
  have hcos_eq : Real.cos (Real.pi - C) = Real.cos (A + B) := by
    rw [Real.cos_pi_sub, Real.cos_add, Real.cos_arccos (by linarith) ha_lt1.le,
      Real.cos_arccos (by linarith) hb_lt1.le, Real.cos_arccos (by linarith) hc_lt1.le,
      Real.sin_arccos, Real.sin_arccos]
    have ha_nn : 0 ≤ 1 - a ^ 2 := by nlinarith [ha_pos, ha_lt1]
    have hb_nn : 0 ≤ 1 - b ^ 2 := by nlinarith [hb_pos, hb_lt1]
    have hprod_sq : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2)) ^ 2 = (c + a * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      linarith [heq1]
    have hsqrt_eq : Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) = c + a * b := by
      have hdiff : (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) - (c + a * b)) *
          (Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) + (c + a * b)) = 0 := by linarith [hprod_sq]
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · have hpos_c : 0 < c + a * b := by positivity
        have hs_nn : 0 ≤ Real.sqrt (1 - a ^ 2) * Real.sqrt (1 - b ^ 2) := by positivity
        linarith
    linarith
  have hpiC : 0 ≤ Real.pi - C ∧ Real.pi - C ≤ Real.pi := ⟨by linarith, by linarith⟩
  have hAB : 0 ≤ A + B ∧ A + B ≤ Real.pi := ⟨by linarith, by linarith⟩
  have heq_ang : Real.pi - C = A + B := by
    have := congrArg Real.arccos hcos_eq
    rwa [Real.arccos_cos hpiC.1 hpiC.2, Real.arccos_cos hAB.1 hAB.2] at this
  exact ⟨ha_pos, hb_pos, hc_pos, by linarith⟩

private lemma col_arccos_sum_gt_pi {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx_lt : x < 1 / Real.sqrt 2) (hy_lt : y < 1 / Real.sqrt 2)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z < 1) :
    Real.pi < Real.arccos x + Real.arccos y + Real.arccos z := by
  have hk_lt1 : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  let A := Real.arccos x
  let B := Real.arccos y
  have hA : 0 < A ∧ A < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi_div_two.mpr hx⟩
  have hB : 0 < B ∧ B < Real.pi / 2 :=
    ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi_div_two.mpr hy⟩
  let z₀ := Real.cos (Real.pi - A - B)
  have hz₀_val : z₀ = -x * y + Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
    have hcos : z₀ = -Real.cos (A + B) := by
      dsimp [z₀]
      rw [show Real.pi - A - B = Real.pi - (A + B) by ring, Real.cos_pi_sub]
    rw [hcos, Real.cos_add, Real.cos_arccos (by linarith) (by linarith),
      Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, Real.sin_arccos]
    ring
  have hx2 : x ^ 2 < 1 / 2 := by
    have := mul_self_lt_mul_self hx.le hx_lt
    have hk2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    linarith [show x * x = x ^ 2 by ring]
  have hy2 : y ^ 2 < 1 / 2 := by
    have := mul_self_lt_mul_self hy.le hy_lt
    have hk2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    linarith [show y * y = y ^ 2 by ring]
  have hx_nn : 0 ≤ 1 - x ^ 2 := by linarith [hx2]
  have hy_nn : 0 ≤ 1 - y ^ 2 := by linarith [hy2]
  have hz₀_pos : 0 < z₀ := by
    rw [hz₀_val]
    have hsq : (x * y) ^ 2 < (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
      linarith
    have h1 : x * y < Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
      nlinarith [mul_nonneg hx.le hy.le, Real.sqrt_nonneg (1 - x ^ 2), Real.sqrt_nonneg (1 - y ^ 2)]
    linarith
  have hz₀_quad : z₀ ^ 2 + 2 * x * y * z₀ + x ^ 2 + y ^ 2 = 1 := by
    have h : (z₀ + x * y) ^ 2 = (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 := by
      rw [hz₀_val]; ring_nf
    rw [mul_pow, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn] at h
    linarith
  have hdiff : z < z₀ := by
    have hprod : 0 < (z₀ - z) * (z₀ + z + 2 * x * y) := by nlinarith
    have hpos : 0 < z₀ + z + 2 * x * y := by nlinarith [mul_nonneg hx.le hy.le]
    nlinarith
  have hpiAB : 0 ≤ Real.pi - A - B ∧ Real.pi - A - B ≤ Real.pi := ⟨by linarith, by linarith⟩
  have harc_z₀ : Real.arccos z₀ = Real.pi - A - B := by
    dsimp [z₀]
    exact Real.arccos_cos hpiAB.1 hpiAB.2
  have hlt_arc : Real.arccos z₀ < Real.arccos z :=
    Real.arccos_lt_arccos (by linarith) hdiff (Real.cos_le_one _)
  rw [harc_z₀] at hlt_arc
  linarith

private lemma three_amplitude_profiles_absurd (α β : Fin 3 → ℝ)
    (hNα : ∑ j : Fin 3, Real.cos (α j) ^ 2 = (3 : ℝ) / 2)
    (hTcα : ∀ j : Fin 3, |Real.cos (α j) * Real.cos (α (j + 1))| ≤
      |Real.cos (α (j + 1)) * Real.cos (α (j + 2))| +
      |Real.cos (α (j + 2)) * Real.cos (α j)|)
    (hTsα : ∀ j : Fin 3, |Real.sin (α j) * Real.sin (α (j + 1))| ≤
      |Real.sin (α (j + 1)) * Real.sin (α (j + 2))| +
      |Real.sin (α (j + 2)) * Real.sin (α j)|)
    (hNβ : ∑ j : Fin 3, Real.cos (β j) ^ 2 = (3 : ℝ) / 2)
    (hTcβ : ∀ j : Fin 3, |Real.cos (β j) * Real.cos (β (j + 1))| ≤
      |Real.cos (β (j + 1)) * Real.cos (β (j + 2))| +
      |Real.cos (β (j + 2)) * Real.cos (β j)|)
    (hTsβ : ∀ j : Fin 3, |Real.sin (β j) * Real.sin (β (j + 1))| ≤
      |Real.sin (β (j + 1)) * Real.sin (β (j + 2))| +
      |Real.sin (β (j + 2)) * Real.sin (β j)|)
    (hNδ : ∑ j : Fin 3, Real.cos (β j - α j) ^ 2 = (3 : ℝ) / 2)
    (hTcδ : ∀ j : Fin 3, |Real.cos (β j - α j) * Real.cos (β (j + 1) - α (j + 1))| ≤
      |Real.cos (β (j + 1) - α (j + 1)) * Real.cos (β (j + 2) - α (j + 2))| +
      |Real.cos (β (j + 2) - α (j + 2)) * Real.cos (β j - α j)|)
    (hTsδ : ∀ j : Fin 3, |Real.sin (β j - α j) * Real.sin (β (j + 1) - α (j + 1))| ≤
      |Real.sin (β (j + 1) - α (j + 1)) * Real.sin (β (j + 2) - α (j + 2))| +
      |Real.sin (β (j + 2) - α (j + 2)) * Real.sin (β j - α j)|) :
    False := by
  have hα := single_profile_bounds α hNα hTcα hTsα
  have hβ := single_profile_bounds β hNβ hTcβ hTsβ
  have hδ := single_profile_bounds (fun j => β j - α j) hNδ hTcδ hTsδ
  have hrow : ∀ j : Fin 3,
      0 < |Real.cos (2 * α j)| ∧ 0 < |Real.cos (2 * β j)| ∧ 0 < |Real.cos (2 * (β j - α j))| ∧
      Real.arccos |Real.cos (2 * α j)| + Real.arccos |Real.cos (2 * β j)| +
        Real.arccos |Real.cos (2 * (β j - α j))| = Real.pi := fun j =>
    row_arccos_sum_eq_pi (hα.2.2 j) (hβ.2.2 j) (hδ.2.2 j)
  have hcol : ∀ θ : Fin 3 → ℝ,
      (∑ j : Fin 3, Real.cos (2 * θ j) ^ 2) + 2 * |Real.cos (2 * θ 0) * Real.cos (2 * θ 1) * Real.cos (2 * θ 2)| < 1 →
      (∀ j : Fin 3, 0 < |Real.cos (2 * θ j)| ∧ |Real.cos (2 * θ j)| < 1 / Real.sqrt 2) →
      Real.pi < Real.arccos |Real.cos (2 * θ 0)| + Real.arccos |Real.cos (2 * θ 1)| +
        Real.arccos |Real.cos (2 * θ 2)| := by
    intro θ hlt hpos
    have hlt' : |Real.cos (2 * θ 0)| ^ 2 + |Real.cos (2 * θ 1)| ^ 2 + |Real.cos (2 * θ 2)| ^ 2 +
        2 * |Real.cos (2 * θ 0)| * |Real.cos (2 * θ 1)| * |Real.cos (2 * θ 2)| < 1 := by
      simp only [Fin.sum_univ_three] at hlt
      rw [sq_abs, sq_abs, sq_abs]
      have hab : |Real.cos (2 * θ 0)| * |Real.cos (2 * θ 1)| * |Real.cos (2 * θ 2)| =
          |Real.cos (2 * θ 0) * Real.cos (2 * θ 1) * Real.cos (2 * θ 2)| := by
        rw [abs_mul, abs_mul]
      linarith
    exact col_arccos_sum_gt_pi (hpos 0).1 (hpos 1).1 (hpos 2).1 (hpos 0).2 (hpos 1).2 hlt'
  have hcα := hcol α hα.2.1 (fun j => ⟨(hrow j).1, hα.2.2 j⟩)
  have hcβ := hcol β hβ.2.1 (fun j => ⟨(hrow j).2.1, hβ.2.2 j⟩)
  have hcδ := hcol (fun j => β j - α j) hδ.2.1 (fun j => ⟨(hrow j).2.2.1, hδ.2.2 j⟩)
  have hr0 := (hrow 0).2.2.2
  have hr1 := (hrow 1).2.2.2
  have hr2 := (hrow 2).2.2.2
  linarith

private lemma no_extra_ray_of_constructed_seedVec (ξ : Fin 3 → ℂ)
    (hξ : ∀ j : Fin 3, Complex.normSq (ξ j) = 1)
    (p : Fin 3 → ℂ) (hp : ∀ j : Fin 3, Complex.normSq (p j) = 1) (α : Fin 3 → ℝ)
    (hg : ∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * seedVec p α r) = (1 : ℝ) / 6)
    (v : Coord → ℂ) (hv_flat : ∀ r : Coord, Complex.normSq (v r) = (1 : ℝ) / 6)
    (hv_K : ∀ c : Coord, Complex.normSq (∑ r : Coord, star (sunK ξ r c) * v r) = (1 : ℝ) / 6)
    (hv_E0 : ∀ ℓ : Fin 3, Complex.normSq (∑ r : Coord,
      star (((clockDiagT ^ ℓ.val).mulVec (seedVec p α)) r) * v r) = (1 : ℝ) / 6)
    (hv_E1 : ∀ ℓ : Fin 3, Complex.normSq (∑ r : Coord,
      star (((clockDiagT ^ ℓ.val).mulVec (skewJ ξ (seedVec p α))) r) * v r) = (1 : ℝ) / 6) :
    False := by
  obtain ⟨σ, q, β, hσ, hq, _, hv_eq⟩ := exists_raw_seed_of_flat v hv_flat
  have hv_norm_drop : ∀ w : Coord → ℂ,
      Complex.normSq (∑ r : Coord, star (w r) * v r) =
        Complex.normSq (∑ r : Coord, star (w r) * seedVec q β r) := fun w => by
    have hsum : (∑ r : Coord, star (w r) * v r) = σ * ∑ r : Coord, star (w r) * seedVec q β r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hv_eq r]; ring
    rw [hsum, Complex.normSq_mul, hσ, one_mul]
  have hseed_α := (seed_unbiased_iff ξ p hξ hp α).mp hg
  have hseed_β := (seed_unbiased_iff ξ q hξ hq β).mp fun c => by rw [← hv_norm_drop]; exact hv_K c
  let a : Fin 3 → ℂ := fun j => star (p j) * q j
  let b : Fin 3 → ℂ := fun j => ξ j * p j * q j
  have ha_unit : ∀ j : Fin 3, Complex.normSq (a j) = 1 := fun j => by
    simp [a, Complex.normSq_mul, normSq_star_c, hp, hq]
  have hb_unit : ∀ j : Fin 3, Complex.normSq (b j) = 1 := fun j => by
    simp [b, Complex.normSq_mul, hξ, hp, hq]
  have hE0_four : ∀ r : Fin 3,
      Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * r.val)) *
        (a j * (Real.cos (β j - α j) : ℂ))) = (3 : ℝ) / 2 := by
    intro r
    have h0 := hv_E0 r
    rw [hv_norm_drop, seedVec_clock_mulVec, Complex.normSq_mul] at h0
    have hthird : Complex.normSq (((1 : ℝ) / 3 : ℂ)) = (1 : ℝ) / 9 := by
      rw [show ((1 : ℝ) / 3 : ℂ) = (((1 : ℝ) / 3 : ℝ) : ℂ) by norm_num, normSq_ofReal_sq]; norm_num
    rw [hthird] at h0
    have h1 : Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * r.val)) *
        (star (p j) * q j * (Real.cos (β j - α j) : ℂ))) = (3 : ℝ) / 2 := by linarith
    simpa [a] using h1
  have hE1_four : ∀ r : Fin 3,
      Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * r.val)) *
        (b j * (Real.sin (β j - α j) : ℂ))) = (3 : ℝ) / 2 := by
    intro r
    have h1 := hv_E1 r
    rw [hv_norm_drop, skewJ_seedVec_clock_mulVec, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_I, one_mul] at h1
    have hthird : Complex.normSq (((1 : ℝ) / 3 : ℂ)) = (1 : ℝ) / 9 := by
      rw [show ((1 : ℝ) / 3 : ℂ) = (((1 : ℝ) / 3 : ℝ) : ℂ) by norm_num, normSq_ofReal_sq]; norm_num
    rw [hthird] at h1
    have h2 : Complex.normSq (∑ j : Fin 3, star (omega ^ (j.val * r.val)) *
        (ξ j * p j * q j * (Real.sin (β j - α j) : ℂ))) = (3 : ℝ) / 2 := by linarith
    simpa [b] using h2
  obtain ⟨hNδ_c, hCcosδ⟩ := (fourier3_neg_normSq_eq_three_halves_iff _).mp hE0_four
  obtain ⟨_, hCsinδ⟩ := (fourier3_neg_normSq_eq_three_halves_iff _).mp hE1_four
  have hNδ : ∑ j : Fin 3, Real.cos (β j - α j) ^ 2 = (3 : ℝ) / 2 := by
    convert hNδ_c using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_mul, ha_unit j, one_mul, normSq_ofReal_sq]
  have htri_real : ∀ (z : Fin 3 → ℂ) (f : Fin 3 → ℝ),
      (∀ j : Fin 3, Complex.normSq (z j) = 1) →
      (∑ j : Fin 3, (f j : ℂ) * (f (j + 1) : ℂ) * z j = 0) →
      ∀ j : Fin 3, |f j * f (j + 1)| ≤ |f (j + 1) * f (j + 2)| + |f (j + 2) * f j| := by
    intro z f hz hsum j
    let T : Fin 3 → ℂ := fun k => (f k : ℂ) * (f (k + 1) : ℂ) * z k
    have hnorm : ∀ k : Fin 3, ‖T k‖ = |f k * f (k + 1)| := fun k => by
      have hz1 : ‖z k‖ = 1 := by
        have hsq : ‖z k‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hz k]
        nlinarith [norm_nonneg (z k)]
      calc
        ‖T k‖ = ‖((f k * f (k + 1) : ℝ) : ℂ) * z k‖ := by dsimp [T]; push_cast; ring_nf
        _ = ‖((f k * f (k + 1) : ℝ) : ℂ)‖ * ‖z k‖ := norm_mul _ _
        _ = |f k * f (k + 1)| * 1 := by rw [Complex.norm_real, Real.norm_eq_abs, hz1]
        _ = |f k * f (k + 1)| := mul_one _
    have hsum' : T j + T (j + 1) + T (j + 2) = 0 := by
      have hT : T 0 + T 1 + T 2 = 0 := by simpa [T, Fin.sum_univ_three] using hsum
      rcases fin3_cases j with rfl | rfl | rfl
      · have h01 : (0 : Fin 3) + 1 = 1 := rfl
        have h02 : (0 : Fin 3) + 2 = 2 := rfl
        rw [h01, h02]; exact hT
      · have h11 : (1 : Fin 3) + 1 = 2 := rfl
        have h12 : (1 : Fin 3) + 2 = 0 := rfl
        rw [h11, h12]; linear_combination hT
      · have h21 : (2 : Fin 3) + 1 = 0 := rfl
        have h22 : (2 : Fin 3) + 2 = 1 := rfl
        rw [h21, h22]; linear_combination hT
    have htri := weak_tri_of_sum_zero hsum'
    rw [hnorm j, hnorm (j + 1), hnorm (j + 2)] at htri
    have hj11 : j + 1 + 1 = j + 2 := by rcases fin3_cases j with rfl | rfl | rfl <;> rfl
    have hjcyc : j + 2 + 1 = j := by rcases fin3_cases j with rfl | rfl | rfl <;> rfl
    rw [hj11, hjcyc] at htri
    exact htri
  have hTcα := htri_real (fun j => p j * star (p (j + 1))) (fun j => Real.cos (α j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, hp]) hseed_α.2.1
  have hTsα := htri_real (fun j => ξ j * star (ξ (j + 1)) * (p j * star (p (j + 1))))
    (fun j => Real.sin (α j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, hξ, hp]) hseed_α.2.2
  have hTcβ := htri_real (fun j => q j * star (q (j + 1))) (fun j => Real.cos (β j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, hq]) hseed_β.2.1
  have hTsβ := htri_real (fun j => ξ j * star (ξ (j + 1)) * (q j * star (q (j + 1))))
    (fun j => Real.sin (β j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, hξ, hq]) hseed_β.2.2
  have hTcδ := htri_real (fun j => a j * star (a (j + 1))) (fun j => Real.cos (β j - α j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, ha_unit]) (by
      convert hCcosδ using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_ofReal_c]; ring)
  have hTsδ := htri_real (fun j => b j * star (b (j + 1))) (fun j => Real.sin (β j - α j))
    (fun j => by simp [Complex.normSq_mul, normSq_star_c, hb_unit]) (by
      convert hCsinδ using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_ofReal_c]; ring)
  exact three_amplitude_profiles_absurd α β hseed_α.1 hTcα hTsα hseed_β.1 hTcβ hTsβ hNδ hTcδ hTsδ

end
end MUB

