import Mathlib

namespace ShtukaTheory.Theta.Mx
open Matrix

variable {F m n : Type*} [Field F] [Fintype m] [Fintype n] [DecidableEq n]

theorem exists_minor_ne_zero (A : Matrix m n F) (h : ∀ x, A *ᵥ x = 0 → x = 0) : ∃ f : n → m, (A.submatrix f id).det ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := (toLin' A).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  obtain ⟨L, e⟩ : ∃ L : Matrix n m F, L * A = 1 :=
    ⟨LinearMap.toMatrix' g, by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg⟩
  by_contra! z
  have k : L * A = fun j => ∑ i, L j i • A i := by ext; simp [mul_apply]
  refine one_ne_zero (α := F) ((det_one (n := n)).symm.trans ?_)
  rw [← e, k]
  refine (detRowAlternating.toMultilinearMap.map_sum fun j i => L j i • A i).trans (Finset.sum_eq_zero fun f _ => ?_)
  exact (MultilinearMap.map_smul_univ _ _ _).trans (smul_eq_zero_of_right _ (z f))

theorem exists_left_inverse' (v : AbsoluteValue F ℝ) (A : Matrix m n F) {M : ℝ}
    (h : ∀ x, (∀ i, v ((A *ᵥ x) i) ≤ 1) → ∀ j, v (x j) ≤ M) (inj : ∀ x, A *ᵥ x = 0 → x = 0) :
    ∃ L : Matrix n m F, L * A = 1 ∧ ∀ j i, v (L j i) ≤ M := by
  classical
  obtain ⟨f₀, h₀⟩ := exists_minor_ne_zero A inj
  have : Nonempty (n → m) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : n → m => v (A.submatrix f id).det
  set B := A.submatrix f id with hB
  have pos : 0 < v B.det := (v.pos h₀).trans_le (hf f₀)
  have u : IsUnit B.det := (v.pos_iff.1 pos).isUnit
  have fi : Function.Injective f := fun a b e => by_contra fun ne =>
    u.ne_zero (det_zero_of_row_eq ne (by ext; simp [hB, e]))
  have cr (i k) : v ((A * B⁻¹) i k) ≤ 1 := by
    have e := congrFun (B.det_smul_inv_vecMul_eq_cramer_transpose (A i) u) k
    have s : B.updateRow k (A i) = A.submatrix (Function.update f k i) id := by
      ext a b; by_cases e : a = k <;> simp [e, hB]
    rw [cramer_transpose_apply, s] at e
    have := hf (Function.update f k i)
    rw [← e, Pi.smul_apply, smul_eq_mul, map_mul] at this
    exact (mul_le_iff_le_one_right pos).1 this
  refine ⟨B⁻¹ * (1 : Matrix m m F).submatrix f id, ?_, fun j i => ?_⟩
  · have : (1 : Matrix m m F).submatrix f id * A = B := by ext; simp [mul_apply, one_apply, hB]
    rw [Matrix.mul_assoc, this, nonsing_inv_mul _ u]
  · by_cases! e : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := e
      simpa [mul_apply, one_apply, fi.eq_iff] using h (fun j => B⁻¹ j k) (fun i => cr i k) j
    · simpa [mul_apply, one_apply, e] using h 0 (by simp) j

theorem exists_left_inverse {S : Type*} [SetLike S F] [SubfieldClass S F] (K : S) (v : AbsoluteValue F ℝ)
    (A : Matrix m n F) {M : ℝ} (hA : ∀ i j, A i j ∈ K)
    (h : ∀ (x : n → F) (r : ℝ), 0 < r → (∀ i, v ((A *ᵥ x) i) ≤ r) → ∀ j, v (x j) ≤ M * r) :
    ∃ L : Matrix n m F, L * A = 1 ∧ ∀ j i, L j i ∈ K ∧ v (L j i) ≤ M := by
  let e : K →+* F := SubringClass.subtype K
  let A' : Matrix m n K := .of fun i j => ⟨A i j, hA i j⟩
  have mv (x i) : (A *ᵥ (e ∘ x)) i = e ((A' *ᵥ x) i) := (e.map_mulVec A' x i).symm
  obtain ⟨L, k, le⟩ := exists_left_inverse' (v.comp e.injective) A' (M := M)
    (fun x k j => (h (e ∘ x) 1 one_pos (fun i => by rw [mv]; exact k i) j).trans_eq (mul_one M)) fun x z => by
      ext1 j
      refine e.injective ((v.nonpos_iff.1 ?_).trans e.map_zero.symm)
      have t : Filter.Tendsto (fun r : ℝ => M * r) (nhdsWithin 0 (.Ioi 0)) (nhds 0) :=
        ((continuous_const_mul M).tendsto' 0 0 (mul_zero M)).mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto t (eventually_nhdsWithin_of_forall fun r (p : 0 < r) =>
        h (e ∘ x) r p (fun i => by rw [mv, z]; simpa using p.le) j)
  refine ⟨L.map e, ?_, fun j i => ⟨(L j i).2, le j i⟩⟩
  exact (Matrix.map_mul (L := L) (M := A') (f := e)).symm.trans (by rw [k]; simp)

end ShtukaTheory.Theta.Mx
