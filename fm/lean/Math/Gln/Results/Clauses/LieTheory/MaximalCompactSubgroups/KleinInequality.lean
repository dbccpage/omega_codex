import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix NormedSpace
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Klein

variable {n : Type} [Fintype n] [DecidableEq n]

def fn (U : Matrix n n ℂ) (x : n → ℝ) : Matrix n n ℂ := U * diagonal (fun i => (x i : ℂ)) * Uᴴ

theorem spec {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ∃ U : Matrix n n ℂ, U * Uᴴ = 1 ∧ X = fn U hX.eigenvalues :=
  ⟨hX.eigenvectorUnitary, hX.eigenvectorUnitary.2.2, hX.spectral_theorem⟩

theorem fn_herm (U : Matrix n n ℂ) (x : n → ℝ) : (fn U x).IsHermitian := by
  refine isHermitian_mul_mul_conjTranspose U ?_
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext i
  simp

theorem fn_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (x y : n → ℝ) : fn U x * fn U y = fn U fun i => x i * y i := by
  have h : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  calc fn U x * fn U y = U * (diagonal (fun i => (x i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (y i : ℂ))) * Uᴴ := by
        simp only [fn, Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, diagonal_mul_diagonal, fn]; simp only [Complex.ofReal_mul]

theorem fn_one {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) : fn U (fun _ => 1) = 1 := by
  simp [fn, hU]

theorem fn_neg (U : Matrix n n ℂ) (x : n → ℝ) : -fn U x = fn U fun i => -x i := by
  simp only [fn, Complex.ofReal_neg, ← diagonal_neg, Matrix.mul_neg, Matrix.neg_mul]

theorem fn_exp {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (x : n → ℝ) : exp (fn U x) = fn U fun i => Real.exp (x i) := by
  have h : U⁻¹ = Uᴴ := inv_eq_right_inv hU
  have hu : IsUnit U := IsUnit.of_mul_eq_one _ hU
  rw [fn, fn, ← h, Matrix.exp_conj _ _ hu, exp_diagonal, Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem pair (U V : Matrix n n ℂ) (a b : n → ℝ) :
    (fn U a * fn V b).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (a i * b j) := by
  have h : (fn U a * fn V b).trace =
      (diagonal (fun i => (a i : ℂ)) * (Uᴴ * V) * diagonal (fun i => (b i : ℂ)) * (Uᴴ * V)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc _ Vᴴ U, trace_mul_comm _ U]
    simp only [fn, Matrix.mul_assoc]
  rw [h]
  generalize Uᴴ * V = W
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  simp [Complex.normSq_apply]
  ring

theorem sq_le (u : ℝ) : u ^ 2 ≤ 2 * (Real.exp u + Real.exp (-u) - 2) := by
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-u)
  rcases le_total 0 u with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h)
    nlinarith

theorem scalar (x y B : ℝ) (hB : |x| ≤ B) :
    1 * (y * y) ≤ x * x * 1 + 2 * (x * Real.exp (-x) * Real.exp y - x * Real.exp (-x) * Real.exp x * 1) +
      (2 * B + 2) * (Real.exp (-x) * Real.exp y + Real.exp x * Real.exp (-y) - 2 * (1 * 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, y = x + u := ⟨y - x, by ring⟩
  have e1 : Real.exp (-x) * Real.exp (x + u) = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp x * Real.exp (-(x + u)) = Real.exp (-u) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  rw [mul_assoc x _ (Real.exp (x + u)), mul_assoc x _ (Real.exp x), e1, e2, e3]
  have h1 := Real.add_one_le_exp u
  have h2 := Real.add_one_le_exp (-u)
  have h3 := sq_le u
  have h4 := abs_le.1 hB
  have h5 : 0 ≤ (x + B) * (Real.exp u - 1 - u) := mul_nonneg (by linarith [h4.1]) (by linarith)
  have h6 : 0 ≤ B * (Real.exp (-u) - 1 + u) := mul_nonneg (by linarith [h4.1, h4.2]) (by linarith)
  nlinarith

theorem main {U V : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) (x y : n → ℝ) :
    (fn V y * fn V y).trace.re ≤ (fn U x * fn U x).trace.re +
      2 * (fn U x * exp (-fn U x) * (exp (fn V y) - exp (fn U x))).trace.re +
      (2 * ∑ i, |x i| + 2) * ((exp (-fn U x) * exp (fn V y)).trace.re + (exp (fn U x) * exp (-fn V y)).trace.re -
        2 * Fintype.card n) := by
  have l (a : n → ℝ) : (fn U a).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (a i * 1) := by
    rw [← pair U V a fun _ => 1, fn_one hV, Matrix.mul_one]
  have r (b : n → ℝ) : (fn V b).trace.re = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (1 * b j) := by
    rw [← pair U V (fun _ => 1) b, fn_one hU, Matrix.one_mul]
  have c : (Fintype.card n : ℝ) = ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) * (1 * 1) := by
    rw [← l fun _ => 1, fn_one hU]; simp
  rw [fn_neg, fn_neg, fn_exp hU, fn_exp hU, fn_exp hV, fn_exp hV, fn_mul hV, fn_mul hU, fn_mul hU, Matrix.mul_sub, trace_sub,
    Complex.sub_re, fn_mul hU, pair, pair, pair, l, l, r, c]
  generalize hB : ∑ i, |x i| = B
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi : |x i| ≤ B := hB ▸ Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have := mul_le_mul_of_nonneg_left (scalar (x i) (y j) B hi) (Complex.normSq_nonneg ((Uᴴ * V) i j))
  linarith

end Klein

open Klein in
theorem st_klein : St_Klein where
  log A hA := by
    obtain ⟨U, hU, h⟩ := spec hA.1
    refine ⟨fn U fun i => Real.log (hA.1.eigenvalues i), fn_herm _ _, ?_⟩
    rw [fn_exp hU]
    simp only [Real.exp_log (hA.eigenvalues_pos _)]
    exact h
  le X hX := by
    obtain ⟨U, hU, h⟩ := spec hX
    generalize hX.eigenvalues = x at h
    refine ⟨2 * ∑ i, |x i| + 2, fun Y hY => ?_⟩
    obtain ⟨V, hV, h'⟩ := spec hY
    generalize hY.eigenvalues = y at h'
    subst h h'
    exact main hU hV x y

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
