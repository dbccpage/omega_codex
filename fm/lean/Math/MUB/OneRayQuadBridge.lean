import QuantGapReduction
import QuantGapHeightProof
import QuantGapWitness

/-!
# MUB.OneRayQuadBridge

Scratch verification module proving:
1. The exact one-ray matrix equivalence (`isUnbiasedQuadMatrix_iff_common_ray`):
   a Hermitian `6 × 6` matrix `X` with `tr X = 0`, `X^2 = 4X + 5I`, and zero diagonal in three
   orthonormal bases `![1, A, B]` exists iff there is a unit vector `v ∈ ℂ⁶` unbiased to `![1, A, B]`.
   (Elementary proof via `P = (X + 1)/6`, `v_i = √6 P_{i,0}`, `tr((P - vv^*)ᴴ (P - vv^*)) = 0`.)
2. `q6ResidualPoly_pos_of_no_quad_matrix` and `q6_global_gap_witness_of_no_quad_matrix`:
   short composition from `¬ ∃ X, IsUnbiasedQuadMatrix ![1, A, B] X` to `GlobalGapWitness q6Eta`
   without importing `ExactTripleClockTerms` or `QuantGapTriples`.
3. Supporting proved `C⁰` / `C¹` structural lemmas (`mub_diag_orthogonality`,
   `diag_sq_eq_five_of_quad_matrix`, `cubic_trace_gap_identity`).

All theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MUB

open scoped BigOperators
open MUBN6Full

noncomputable section

/-- Predicate asserting that `X : CMatrix` is Hermitian, traceless, satisfies `X^2 = 4X + 5I`,
and has zero diagonal in each of the three bases `B 0, B 1, B 2`. -/
def IsUnbiasedQuadMatrix (B : Fin 3 → CMatrix) (X : CMatrix) : Prop :=
  X.conjTranspose = X ∧
    X.trace = 0 ∧
    X * X = (4 : ℂ) • X + (5 : ℂ) • (1 : CMatrix) ∧
    ∀ r : Fin 3, ∀ i : Coord, ((B r).conjTranspose * X * B r) i i = 0

private def rankOneMat (v : Coord → ℂ) : CMatrix :=
  Matrix.of fun i j => v i * star (v j)

private lemma c_mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma c_star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]
  exact c_mul_star_eq_normSq z

private lemma rankOneMat_conjTranspose (v : Coord → ℂ) :
    (rankOneMat v).conjTranspose = rankOneMat v := by
  ext i j
  simp [rankOneMat, mul_comm]

private lemma rankOneMat_diag_unitary_mul (M : CMatrix) (v : Coord → ℂ) (c : Coord) :
    (M.conjTranspose * rankOneMat v * M) c c =
      ((Complex.normSq (∑ r : Coord, star (M r c) * v r) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  have hL :
      (M.conjTranspose * rankOneMat v) c = fun k =>
        (∑ r : Coord, star (M r c) * v r) * star (v k) := by
    ext k
    simp [Matrix.mul_apply, rankOneMat, Matrix.conjTranspose_apply, mul_assoc, Finset.sum_mul]
  calc
    ∑ k : Coord, (M.conjTranspose * rankOneMat v) c k * M k c
        = ∑ k : Coord, (∑ r : Coord, star (M r c) * v r) * (star (v k) * M k c) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hL]
          ring
    _ = (∑ r : Coord, star (M r c) * v r) * ∑ k : Coord, star (v k) * M k c := by
          rw [← Finset.mul_sum]
    _ = (∑ r : Coord, star (M r c) * v r) * star (∑ k : Coord, star (M k c) * v k) := by
          congr 1
          simp [star_sum, star_mul, mul_comm]
    _ = ((Complex.normSq (∑ r : Coord, star (M r c) * v r) : ℝ) : ℂ) :=
          c_mul_star_eq_normSq _

private lemma common_ray_to_quad_matrix {A B : CMatrix}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1)
    {v : Coord → ℂ}
    (hv1 : ∑ i : Coord, Complex.normSq (v i) = 1)
    (hvI : ∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6)
    (hvA : ∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6)
    (hvB : ∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) :
    ∃ X : CMatrix, IsUnbiasedQuadMatrix ![1, A, B] X := by
  let P := rankOneMat v
  let X : CMatrix := (6 : ℂ) • P - 1
  have hv_sum1 : ∑ i : Coord, v i * star (v i) = 1 := by
    have hC : ∑ i : Coord, (Complex.normSq (v i) : ℂ) = 1 := by exact_mod_cast hv1
    calc
      ∑ i : Coord, v i * star (v i)
          = ∑ i : Coord, (Complex.normSq (v i) : ℂ) :=
            Finset.sum_congr rfl fun i _ => c_mul_star_eq_normSq (v i)
      _ = 1 := hC
  have hP_sq : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, rankOneMat]
    calc
      ∑ k : Coord, (v i * star (v k)) * (v k * star (v j))
          = ∑ k : Coord, v i * ((v k * star (v k)) * star (v j)) := by
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = v i * ∑ k : Coord, (v k * star (v k)) * star (v j) := by rw [← Finset.mul_sum]
      _ = v i * ((∑ k : Coord, v k * star (v k)) * star (v j)) := by rw [← Finset.sum_mul]
      _ = v i * star (v j) := by rw [hv_sum1, one_mul]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · ext i j
    have h6 : star (6 : ℂ) = 6 := by norm_num
    simp only [X, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [rankOneMat_conjTranspose, h6]
  · simp only [X, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    have hPtr : P.trace = 1 := by
      simpa [Matrix.trace, P, rankOneMat] using hv_sum1
    rw [hPtr]
    norm_num
  · ext i j
    simp only [X, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hPij := congrArg (fun M : CMatrix => M i j) hP_sq
    simp only [Matrix.mul_apply] at hPij
    have hstep :
        ∀ k : Coord,
          ((6 : ℂ) * P i k - (1 : CMatrix) i k) * ((6 : ℂ) * P k j - (1 : CMatrix) k j) =
            (36 : ℂ) * (P i k * P k j) - (6 : ℂ) * (P i k * (1 : CMatrix) k j) -
              (6 : ℂ) * ((1 : CMatrix) i k * P k j) + (1 : CMatrix) i k * (1 : CMatrix) k j :=
      fun k => by ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ k : Coord, P i k * (1 : CMatrix) k j) = P i j := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    have h2 : (∑ k : Coord, (1 : CMatrix) i k * P k j) = P i j := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    have h3 : (∑ k : Coord, (1 : CMatrix) i k * (1 : CMatrix) k j) = (1 : CMatrix) i j := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [hPij, h1, h2, h3]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro r i
    have hPdiag : ∀ (M : CMatrix), (∀ c, Complex.normSq (∑ k, star (M k c) * v k) = (1 : ℝ) / 6) →
        M.conjTranspose * M = 1 → (M.conjTranspose * X * M) i i = 0 := by
      intro M hMv hMu
      have h1 : M.conjTranspose * X * M = (6 : ℂ) • (M.conjTranspose * P * M) - M.conjTranspose * 1 * M := by
        simp [X, Matrix.mul_sub, Matrix.sub_mul]
      rw [h1, Matrix.mul_one, hMu]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, P, rankOneMat_diag_unitary_mul, hMv]
      rw [Matrix.one_apply_eq]
      norm_num
    fin_cases r
    · refine hPdiag 1 (fun c => ?_) (by simp)
      have hsum : (∑ k : Coord, star ((1 : CMatrix) k c) * v k) = v c := by
        trans ∑ k : Coord, (if k = c then v k else 0)
        · refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = c
          · subst hk; simp
          · simp [hk]
        · simp
      rw [hsum]
      exact hvI c
    · exact hPdiag A hvA hA
    · exact hPdiag B hvB hB

private lemma quad_matrix_to_common_ray {A B : CMatrix}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1)
    {X : CMatrix} (hX : IsUnbiasedQuadMatrix ![1, A, B] X) :
    ∃ v : Coord → ℂ,
      (∑ i : Coord, Complex.normSq (v i) = 1) ∧
      (∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6) ∧
      (∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) := by
  rcases hX with ⟨hHerm, hTr, hSq, hDiag⟩
  let P : CMatrix := ((6 : ℂ)⁻¹) • (X + 1)
  have hP_herm : P.conjTranspose = P := by
    ext i j
    have hij := congrArg (fun M : CMatrix => M i j) hHerm
    simp only [P, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [Matrix.conjTranspose_apply] at hij
    have h6 : star ((6 : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by norm_num
    rw [star_mul, h6, star_add, hij]
    have h1 : star ((1 : CMatrix) j i) = (1 : CMatrix) i j := by
      by_cases hji : j = i
      · subst hji; simp
      · have hij' : i ≠ j := fun h => hji h.symm
        simp [Matrix.one_apply_ne hji, Matrix.one_apply_ne hij']
    rw [h1]
    ring
  have hP_sq : P * P = P := by
    ext i j
    have hS := congrArg (fun M : CMatrix => M i j) hSq
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hS
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hstep :
        ∀ k : Coord,
          (6 : ℂ)⁻¹ * (X i k + (1 : CMatrix) i k) * ((6 : ℂ)⁻¹ * (X k j + (1 : CMatrix) k j)) =
            (36 : ℂ)⁻¹ * (X i k * X k j + X i k * (1 : CMatrix) k j +
              (1 : CMatrix) i k * X k j + (1 : CMatrix) i k * (1 : CMatrix) k j) :=
      fun k => by ring
    simp_rw [hstep, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h0 : ∑ k : Coord, X i k * X k j = (4 : ℂ) * X i j + (5 : ℂ) * (1 : CMatrix) i j := by
      simpa [Matrix.mul_apply] using hS
    have h1 : (∑ k : Coord, X i k * (1 : CMatrix) k j) = X i j := by
      rw [← Matrix.mul_apply, Matrix.mul_one]
    have h2 : (∑ k : Coord, (1 : CMatrix) i k * X k j) = X i j := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    have h3 : (∑ k : Coord, (1 : CMatrix) i k * (1 : CMatrix) k j) = (1 : CMatrix) i j := by
      rw [← Matrix.mul_apply, Matrix.one_mul]
    rw [h0, h1, h2, h3]
    ring
  have hP_tr : P.trace = 1 := by
    simp only [P, Matrix.trace_smul, Matrix.trace_add, hTr, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hP_diag_M : ∀ (M : CMatrix), M.conjTranspose * M = 1 →
      (∀ i : Coord, (M.conjTranspose * X * M) i i = 0) →
      ∀ i : Coord, (M.conjTranspose * P * M) i i = (6 : ℂ)⁻¹ := by
    intro M hMu hMX i
    have hmul : M.conjTranspose * P * M = ((6 : ℂ)⁻¹) • (M.conjTranspose * X * M + M.conjTranspose * M) := by
      simp [P, Matrix.mul_add, Matrix.add_mul]
    rw [hmul]
    simp [Matrix.smul_apply, Matrix.add_apply, hMX i, hMu]
  have hP_0 : ∀ i : Coord, P i i = (6 : ℂ)⁻¹ := by
    intro i
    have h := hP_diag_M 1 (by simp) (fun j => hDiag 0 j) i
    simpa using h
  have hP_A : ∀ i : Coord, (A.conjTranspose * P * A) i i = (6 : ℂ)⁻¹ :=
    hP_diag_M A hA (fun j => hDiag 1 j)
  have hP_B : ∀ i : Coord, (B.conjTranspose * P * B) i i = (6 : ℂ)⁻¹ :=
    hP_diag_M B hB (fun j => hDiag 2 j)
  let c : ℝ := Real.sqrt 6
  have hc2 : (c : ℂ) * (c : ℂ) = 6 := by
    dsimp [c]
    have hr : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast hr
  let v : Coord → ℂ := fun i => (c : ℂ) * P i 0
  have hv_col : ∑ i : Coord, Complex.normSq (v i) = 1 := by
    have h00 : ∑ i : Coord, star (P i 0) * P i 0 = (6 : ℂ)⁻¹ := by
      have h := congrArg (fun M : CMatrix => M 0 0) hP_sq
      rw [Matrix.mul_apply] at h
      calc
        ∑ i : Coord, star (P i 0) * P i 0
            = ∑ i : Coord, P 0 i * P i 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hij := congrArg (fun M : CMatrix => M i 0) hP_herm
              rw [Matrix.conjTranspose_apply] at hij
              have hij' : star (P i 0) = P 0 i := by
                have := congrArg star hij
                simpa using this.symm
              rw [hij']
        _ = P 0 0 := h
        _ = (6 : ℂ)⁻¹ := hP_0 0
    have hC : ∑ i : Coord, (Complex.normSq (v i) : ℂ) = 1 := by
      calc
        ∑ i : Coord, (Complex.normSq (v i) : ℂ)
            = ∑ i : Coord, v i * star (v i) :=
              Finset.sum_congr rfl fun i _ => (c_mul_star_eq_normSq (v i)).symm
        _ = ∑ i : Coord, ((c : ℂ) * (c : ℂ)) * (star (P i 0) * P i 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [v, star_mul, Complex.star_def, Complex.conj_ofReal]
              ring
        _ = (6 : ℂ) * ∑ i : Coord, star (P i 0) * P i 0 := by
              rw [← Finset.mul_sum, hc2]
        _ = (6 : ℂ) * (6 : ℂ)⁻¹ := by rw [h00]
        _ = 1 := by norm_num
    exact_mod_cast hC
  let Q : CMatrix := P - rankOneMat v
  have hQ_herm : Q.conjTranspose = Q := by
    rw [Matrix.conjTranspose_sub, hP_herm, rankOneMat_conjTranspose]
  have hP_vv : ∑ i : Coord, ∑ j : Coord, P i j * (v j * star (v i)) = 1 := by
    have h3 : (P * P * P) 0 0 = (6 : ℂ)⁻¹ := by
      rw [hP_sq, hP_sq]
      exact hP_0 0
    have hstar : ∀ i : Coord, star (P i 0) = P 0 i := by
      intro i
      have hij := congrArg (fun M : CMatrix => M i 0) hP_herm
      rw [Matrix.conjTranspose_apply] at hij
      have := congrArg star hij
      simpa using this.symm
    calc
      ∑ i : Coord, ∑ j : Coord, P i j * (v j * star (v i))
          = (6 : ℂ) * ∑ i : Coord, ∑ j : Coord, P 0 i * (P i j * P j 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hstep : P i j * (v j * star (v i)) = ((c : ℂ) * (c : ℂ)) * (P 0 i * (P i j * P j 0)) := by
              simp only [v, star_mul, Complex.star_def, Complex.conj_ofReal]
              have hs := hstar i
              rw [Complex.star_def] at hs
              rw [hs]
              ring
            rw [hstep, hc2]
      _ = (6 : ℂ) * (P * P * P) 0 0 := by
            congr 1
            simp only [Matrix.mul_apply]
            have hrw : ∀ i : Coord,
                ∑ j : Coord, P 0 i * (P i j * P j 0) = ∑ j : Coord, P 0 i * P i j * P j 0 := by
              intro i
              refine Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hrw]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul]
      _ = (6 : ℂ) * (6 : ℂ)⁻¹ := by rw [h3]
      _ = 1 := by norm_num
  have hQ_norm_zero : ∑ i : Coord, ∑ j : Coord, Complex.normSq (Q j i) = 0 := by
    have hC : ∑ i : Coord, ∑ j : Coord, (Complex.normSq (Q j i) : ℂ) = 0 := by
      have hterm : ∀ i j : Coord, (Complex.normSq (Q j i) : ℂ) = Q.conjTranspose i j * Q j i := by
        intro i j
        rw [Matrix.conjTranspose_apply]
        exact (c_star_mul_eq_normSq (Q j i)).symm
      simp_rw [hterm]
      have hQt : ∑ i : Coord, ∑ j : Coord, Q.conjTranspose i j * Q j i = (Q.conjTranspose * Q).trace := by
        simp [Matrix.trace, Matrix.mul_apply]
      rw [hQt, hQ_herm]
      have hQQ : (Q * Q).trace = 0 := by
        have hvv_tr : (rankOneMat v * rankOneMat v).trace = 1 := by
          have hv_tr1 : ∑ k : Coord, v k * star (v k) = 1 := by
            have hC1 : ∑ k : Coord, (Complex.normSq (v k) : ℂ) = 1 := by exact_mod_cast hv_col
            calc
              ∑ k : Coord, v k * star (v k) = ∑ k : Coord, (Complex.normSq (v k) : ℂ) :=
                Finset.sum_congr rfl fun k _ => c_mul_star_eq_normSq _
              _ = 1 := hC1
          calc
            (rankOneMat v * rankOneMat v).trace
                = ∑ i : Coord, ∑ k : Coord, (v i * star (v k)) * (v k * star (v i)) := by
                  simp [Matrix.trace, Matrix.mul_apply, rankOneMat]
            _ = ∑ i : Coord, (v i * star (v i)) * ∑ k : Coord, (v k * star (v k)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
            _ = (∑ i : Coord, v i * star (v i)) * ∑ k : Coord, v k * star (v k) := by
                  rw [← Finset.sum_mul]
            _ = 1 * 1 := by rw [hv_tr1]
            _ = 1 := mul_one 1
        have htr_left : (P * rankOneMat v).trace = 1 := by
          simpa [Matrix.trace, Matrix.mul_apply, rankOneMat] using hP_vv
        have htr_right : (rankOneMat v * P).trace = 1 := by
          rw [Matrix.trace_mul_comm]
          exact htr_left
        have hmul : Q * Q = P * P - P * rankOneMat v - rankOneMat v * P + rankOneMat v * rankOneMat v := by
          dsimp [Q]
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
          abel
        rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hP_sq, hP_tr, htr_left, htr_right, hvv_tr]
        norm_num
      exact hQQ
    exact_mod_cast hC
  have hQ_zero : Q = 0 := by
    have hnonneg : ∀ i ∈ (Finset.univ : Finset Coord), 0 ≤ ∑ j : Coord, Complex.normSq (Q j i) :=
      fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hQ_norm_zero
    ext j i
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hcol
  have hP_eq : P = rankOneMat v := sub_eq_zero.mp hQ_zero
  have hdiag_from_P : ∀ (M : CMatrix), (∀ i : Coord, (M.conjTranspose * P * M) i i = (6 : ℂ)⁻¹) →
      ∀ c : Coord, Complex.normSq (∑ r : Coord, star (M r c) * v r) = (1 : ℝ) / 6 := by
    intro M hM c
    have hc := hM c
    rw [hP_eq, rankOneMat_diag_unitary_mul] at hc
    exact_mod_cast (show ((Complex.normSq (∑ r : Coord, star (M r c) * v r) : ℝ) : ℂ) = (((1 : ℝ) / 6 : ℝ) : ℂ) by
      rw [hc]; push_cast; norm_num)
  refine ⟨v, hv_col, ?_, hdiag_from_P A hP_A, hdiag_from_P B hP_B⟩
  intro i
  have hi := hP_0 i
  rw [hP_eq] at hi
  have hnormC : (Complex.normSq (v i) : ℂ) = (6 : ℂ)⁻¹ := by
    rw [← c_mul_star_eq_normSq (v i)]
    simpa [rankOneMat] using hi
  exact_mod_cast (show ((Complex.normSq (v i) : ℝ) : ℂ) = (((1 : ℝ) / 6 : ℝ) : ℂ) by
    rw [hnormC]; push_cast; norm_num)

/-- Exact bidirectional equivalence for Question 0:
`∃ X, IsUnbiasedQuadMatrix ![1, A, B] X` holds iff there exists a unit vector `v` unbiased
to all three orthonormal bases `1, A, B`. -/
theorem isUnbiasedQuadMatrix_iff_common_ray {A B : CMatrix}
    (hA : A.conjTranspose * A = 1) (hB : B.conjTranspose * B = 1) :
    (∃ X : CMatrix, IsUnbiasedQuadMatrix ![1, A, B] X) ↔
      ∃ v : Coord → ℂ,
        (∑ i : Coord, Complex.normSq (v i) = 1) ∧
        (∀ i : Coord, Complex.normSq (v i) = (1 : ℝ) / 6) ∧
        (∀ c : Coord, Complex.normSq (∑ r : Coord, star (A r c) * v r) = (1 : ℝ) / 6) ∧
        (∀ c : Coord, Complex.normSq (∑ r : Coord, star (B r c) * v r) = (1 : ℝ) / 6) := by
  constructor
  · rintro ⟨X, hX⟩
    exact quad_matrix_to_common_ray hA hB hX
  · rintro ⟨v, hv1, hvI, hvA, hvB⟩
    exact common_ray_to_quad_matrix hA hB hv1 hvI hvA hvB

/-- Ruling out `IsUnbiasedQuadMatrix` for every exact `ℂ⁶` MUB triple directly gives
strict positivity of `q6ResidualPoly` on `Cube156`. -/
theorem q6ResidualPoly_pos_of_no_quad_matrix
    (hNoX : ∀ A B : CMatrix, MatrixMUBFamily ![1, A, B] → ¬ ∃ X : CMatrix, IsUnbiasedQuadMatrix ![1, A, B] X)
    (x : Cube156) : 0 < evalReal q6ResidualPoly (fun i => (x i).val) := by
  have hnonneg := evalReal_q6ResidualPoly_nonneg (fun i => (x i).val)
  rcases hnonneg.lt_or_eq with hpos | heq0
  · exact hpos
  · exfalso
    have hzero := (evalReal_q6ResidualPoly_eq_zero_iff (fun i => (x i).val)).mp heq0.symm
    dsimp only at hzero
    rcases hzero with ⟨hMUB, hv1, hvI, hvA, hvB⟩
    have hA : (decodeTriple (fun i => (x i).val)).1.conjTranspose * (decodeTriple (fun i => (x i).val)).1 = 1 :=
      hMUB.1 1
    have hB : (decodeTriple (fun i => (x i).val)).2.1.conjTranspose * (decodeTriple (fun i => (x i).val)).2.1 = 1 :=
      hMUB.1 2
    exact hNoX _ _ hMUB ((isUnbiasedQuadMatrix_iff_common_ray hA hB).mpr ⟨_, hv1, hvI, hvA, hvB⟩)

/-- Short Lean composition from `NoUnbiasedQuadMatrix` (independently of `ExactTripleClockTerms`)
to `GlobalGapWitness q6Eta`, preserving original basis and column indices. -/
theorem q6_global_gap_witness_of_no_quad_matrix
    (hNoX : ∀ A B : CMatrix, MatrixMUBFamily ![1, A, B] → ¬ ∃ X : CMatrix, IsUnbiasedQuadMatrix ![1, A, B] X) :
    GlobalGapWitness q6Eta := by
  have hPos : ∀ x : Cube156, 0 < evalReal q6ResidualPoly (fun i => (x i).val) :=
    q6ResidualPoly_pos_of_no_quad_matrix hNoX
  let hH : Q6AlgebraicHeightTerms q6ResidualPoly := q6ResidualPoly_heightTerms hPos
  have hMinBound : (10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤ 10 * hH.minVal :=
    ten_mu_ge_pow10 q6ResidualPoly hH
  refine ⟨q6Eta_pos, fun B hU => ?_⟩
  have hB0_comm : B 0 * (B 0).conjTranspose = 1 := mul_eq_one_comm.mp (hU 0)
  have hU0_left : ((B 0).conjTranspose).conjTranspose * (B 0).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact hB0_comm
  let A : CMatrix := (B 0).conjTranspose * B 1
  let B₂ : CMatrix := (B 0).conjTranspose * B 2
  let v : Coord → ℂ := fun i => ((B 0).conjTranspose * B 3) i 0
  have hA : A.conjTranspose * A = 1 := by
    dsimp [A]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 1),
      hU0_left, Matrix.one_mul, hU 1]
  have hB₂ : B₂.conjTranspose * B₂ = 1 := by
    dsimp [B₂]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 2),
      hU0_left, Matrix.one_mul, hU 2]
  have hB₃ : ((B 0).conjTranspose * B 3).conjTranspose * ((B 0).conjTranspose * B 3) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B 0).conjTranspose).conjTranspose (B 0).conjTranspose (B 3),
      hU0_left, Matrix.one_mul, hU 3]
  have hv_norm : ∑ i : Coord, Complex.normSq (v i) = 1 := by
    have h00 : ∑ i : Coord, star (v i) * v i = 1 := by
      have h := congrArg (fun M : CMatrix => M 0 0) hB₃
      rw [Matrix.mul_apply] at h
      simpa only [Matrix.conjTranspose_apply, v, Matrix.one_apply_eq] using h
    apply Complex.ofReal_injective
    push_cast
    calc
      ∑ i : Coord, (Complex.normSq (v i) : ℂ)
          = ∑ i : Coord, star (v i) * v i :=
            Finset.sum_congr rfl fun i _ => (c_star_mul_eq_normSq (v i)).symm
      _ = 1 := h00
  let x : Cube156 := fun k => ⟨encodeTriple A B₂ v k, encodeTriple_mem_cube hA hB₂ hv_norm k⟩
  have hx_min : hH.minVal ≤ evalReal q6ResidualPoly (encodeTriple A B₂ v) := hH.hMinIsInf.1 x
  have hEval := evalReal_q6ResidualPoly_eq_input B hU
  dsimp only at hEval
  have hSumMin : (10 : ℝ) ^ (-(12756 * (q6N : ℤ))) ≤
      10 * ∑ k : Fin 126, (6 * origProb B (tupleAt k) - 1) ^ 2 := by
    rw [← hEval]
    linarith
  obtain ⟨k, hk⟩ := exists_gt_two_eta_of_min_bound hU hSumMin
  have hetaPos : (0 : ℝ) < (q6Eta : ℝ) := Rat.cast_pos.mpr q6Eta_pos
  refine ⟨(tupleAt k).1, (tupleAt k).2.1, tupleAt_lt k, (tupleAt k).2.2.1, (tupleAt k).2.2.2, ?_⟩
  change |origProb B (tupleAt k) - (1 : ℝ) / 6| > (q6Eta : ℝ)
  linarith

-- ============================================================================
-- Verified C⁰ and C¹ Structural Lemmas
-- ============================================================================

/-- `C⁰` orthogonality of traceless diagonal subspaces for any two mutually unbiased bases `U, V`. -/
theorem mub_diag_orthogonality {U V : CMatrix}
    (hMUB : ∀ i j : Coord, Complex.normSq ((U.conjTranspose * V) i j) = (1 : ℝ) / 6)
    (a b : Coord → ℂ) (ha : ∑ i : Coord, a i = 0) (hb : ∑ j : Coord, b j = 0) :
    ((U * Matrix.diagonal a * U.conjTranspose) * (V * Matrix.diagonal b * V.conjTranspose)).trace = 0 := by
  have hcyc :
      ((U * Matrix.diagonal a * U.conjTranspose) * (V * Matrix.diagonal b * V.conjTranspose)).trace =
        (Matrix.diagonal a * (U.conjTranspose * V) * Matrix.diagonal b * (V.conjTranspose * U)).trace := by
    calc
      ((U * Matrix.diagonal a * U.conjTranspose) * (V * Matrix.diagonal b * V.conjTranspose)).trace
          = (U * (Matrix.diagonal a * U.conjTranspose * (V * Matrix.diagonal b * V.conjTranspose))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal a * U.conjTranspose * (V * Matrix.diagonal b * V.conjTranspose)) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal a * (U.conjTranspose * V) * Matrix.diagonal b * (V.conjTranspose * U)).trace := by
            simp only [Matrix.mul_assoc]
  rw [hcyc]
  have hUV : ∀ i j : Coord, (U.conjTranspose * V) i j * (V.conjTranspose * U) j i = (1 : ℂ) / 6 := by
    intro i j
    have hconj : (V.conjTranspose * U) j i = star ((U.conjTranspose * V) i j) := by
      have h := congrArg (fun M : CMatrix => M j i) (Matrix.conjTranspose_mul U.conjTranspose V)
      rw [Matrix.conjTranspose_conjTranspose] at h
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hconj, c_mul_star_eq_normSq]
    have hC := congrArg (fun x : ℝ => (x : ℂ)) (hMUB i j)
    push_cast at hC
    exact hC
  calc
    (Matrix.diagonal a * (U.conjTranspose * V) * Matrix.diagonal b * (V.conjTranspose * U)).trace
        = ∑ i : Coord, ∑ j : Coord,
            (Matrix.diagonal a * (U.conjTranspose * V) * Matrix.diagonal b) i j * (V.conjTranspose * U) j i := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    _ = ∑ i : Coord, ∑ j : Coord, a i * (U.conjTranspose * V) i j * b j * (V.conjTranspose * U) j i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    _ = ∑ i : Coord, ∑ j : Coord, (a i * b j) * ((1 : ℂ) / 6) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          calc
            a i * (U.conjTranspose * V) i j * b j * (V.conjTranspose * U) j i
                = (a i * b j) * ((U.conjTranspose * V) i j * (V.conjTranspose * U) j i) := by ring
            _ = (a i * b j) * ((1 : ℂ) / 6) := by rw [hUV i j]
    _ = ((∑ i : Coord, a i) * (∑ j : Coord, b j)) * ((1 : ℂ) / 6) := by
          have hfac : ∑ i : Coord, ∑ j : Coord, a i * b j * ((1 : ℂ) / 6) =
              (∑ i : Coord, ∑ j : Coord, a i * b j) * ((1 : ℂ) / 6) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
          have hmul : ∑ i : Coord, ∑ j : Coord, a i * b j =
              (∑ i : Coord, a i) * ∑ j : Coord, b j := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul]
          rw [hfac, hmul]
    _ = 0 := by rw [ha, hb]; simp

/-- `C¹` row-norm identity: if `X ∈ IsUnbiasedQuadMatrix B`, then `(B r)ᴴ * (X * X) * B r`
has diagonal identically `5`, so every row in every basis `B r` has squared off-diagonal norm `5`. -/
theorem diag_sq_eq_five_of_quad_matrix {B : Fin 3 → CMatrix} {X : CMatrix}
    (hU : ∀ r : Fin 3, (B r).conjTranspose * B r = 1)
    (hX : IsUnbiasedQuadMatrix B X) (r : Fin 3) (i : Coord) :
    ((B r).conjTranspose * (X * X) * B r) i i = 5 := by
  rcases hX with ⟨_, _, hSq, hDiag⟩
  have hmul : (B r).conjTranspose * (X * X) * B r =
      (4 : ℂ) • ((B r).conjTranspose * X * B r) + (5 : ℂ) • ((B r).conjTranspose * B r) := by
    rw [hSq]
    simp [Matrix.mul_add, Matrix.add_mul]
  rw [hmul]
  simp [Matrix.add_apply, Matrix.smul_apply, hDiag r i, hU r]

/-- Exact `C¹` cubic-eigenvalue gap identity on traceless Hermitian spectrum with `∑ λ_i^2 = 30`:
every `|λ_i| ≤ 5` and `120 - ∑ λ_i^3 = ∑ (5 - λ_i) * (λ_i + 1)^2 ≥ 0`, with equality iff
the spectrum is `{5^(1), (-1)^(5)}`. -/
theorem cubic_trace_gap_identity (lam : Coord → ℝ)
    (hSum : ∑ i : Coord, lam i = 0) (hSq : ∑ i : Coord, lam i ^ 2 = 30) :
    (∀ i : Coord, |lam i| ≤ 5) ∧
      (120 - ∑ i : Coord, lam i ^ 3 = ∑ i : Coord, (5 - lam i) * (lam i + 1) ^ 2) ∧
      (0 ≤ 120 - ∑ i : Coord, lam i ^ 3) ∧
      ((120 - ∑ i : Coord, lam i ^ 3 = 0) ↔
        ∀ i : Coord, lam i = 5 ∨ lam i = -1) := by
  have hBound : ∀ i : Coord, |lam i| ≤ 5 := by
    intro i
    have hrest : ∑ j ∈ Finset.univ.erase i, lam j ^ 2 = 30 - lam i ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun j => lam j ^ 2) (Finset.mem_univ i)
      linarith
    have hsum_rest : ∑ j ∈ Finset.univ.erase i, lam j = -lam i := by
      have h := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
      linarith
    have hcard : (Finset.univ.erase i : Finset Coord).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, (5 * lam j + lam i) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp_cs : ∑ j ∈ Finset.univ.erase i, (5 * lam j + lam i) ^ 2 = 750 - 30 * lam i ^ 2 := by
      have hp : ∀ j : Coord, (5 * lam j + lam i) ^ 2 =
          25 * lam j ^ 2 + 10 * lam i * lam j + lam i ^ 2 := fun j => by ring
      simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hcard, hrest, hsum_rest]
      ring
    have hsq25 : lam i ^ 2 ≤ 25 := by linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hId : 120 - ∑ i : Coord, lam i ^ 3 = ∑ i : Coord, (5 - lam i) * (lam i + 1) ^ 2 := by
    have hcard : (∑ _i : Coord, (5 : ℝ)) = 30 := by
      simp [Fintype.card_fin]; norm_num
    have hexp : ∑ i : Coord, (5 - lam i) * (lam i + 1) ^ 2 =
        3 * (∑ i : Coord, lam i ^ 2) + 9 * (∑ i : Coord, lam i) + (∑ _i : Coord, (5 : ℝ)) -
          ∑ i : Coord, lam i ^ 3 := by
      have hp : ∀ i : Coord, (5 - lam i) * (lam i + 1) ^ 2 =
          3 * lam i ^ 2 + 9 * lam i + 5 - lam i ^ 3 := fun i => by ring
      simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hSq, hSum, hcard]
    ring
  have hNonneg : 0 ≤ ∑ i : Coord, (5 - lam i) * (lam i + 1) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    have hi : lam i ≤ 5 := (abs_le.mp (hBound i)).2
    exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
  refine ⟨hBound, hId, ?_, ?_⟩
  · linarith
  · rw [hId, Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (sub_nonneg.mpr (abs_le.mp (hBound i)).2) (sq_nonneg _))]
    constructor
    · intro h i
      have hi0 := h i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with h5 | h1
      · left; linarith
      · right; have := sq_eq_zero_iff.mp h1; linarith
    · intro h i _
      rcases h i with h5 | h1
      · rw [h5]; ring
      · rw [h1]; ring

end

end MUB
