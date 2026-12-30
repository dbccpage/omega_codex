import Mathlib

namespace AutomorphicGLn.Converse.Dual
open ComplexConjugate

variable {E ι : Type} [AddCommGroup E] [Module ℂ E] (I : Finset ι) (v : ι → E →ₗ[ℂ] ℂ)

theorem exists_leastSquares_linearMap : ∃ W : (ι → ℂ) →ₗ[ℂ] E, (∀ a, √(∑ n ∈ I, ‖v n (W a)‖ ^ 2) ≤ √(∑ n ∈ I, ‖a n‖ ^ 2)) ∧
    ∀ a φ, (∀ n ∈ I, a n = v n φ) → ∀ n ∈ I, v n (W a) = v n φ := by
  let vec : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ I := (WithLp.linearEquiv 2 ℂ (I → ℂ)).symm.toLinearMap ∘ₗ .funLeft ℂ ℂ Subtype.val
  let V := vec ∘ₗ LinearMap.pi v
  obtain ⟨R, hR⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  obtain ⟨W, hW⟩ : ∃ W : (ι → ℂ) →ₗ[ℂ] E, ∀ a, V (W a) = V.range.starProjection (vec a) :=
    ⟨R ∘ₗ V.range.orthogonalProjectionOnto.toLinearMap ∘ₗ vec, fun a => congrArg Subtype.val (LinearMap.congr_fun hR _)⟩
  have nv (a) : ‖vec a‖ = √(∑ n ∈ I, ‖a n‖ ^ 2) := by rw [EuclideanSpace.norm_eq, ← I.sum_coe_sort]; rfl
  refine ⟨W, fun a => ?_, fun a φ h n hn => ?_⟩
  · have := V.range.norm_starProjection_apply_le (vec a)
    rwa [← hW, LinearMap.comp_apply, nv, nv] at this
  · have e : vec a = V φ := by ext n; exact h n n.2
    have := hW a
    rw [e, Submodule.starProjection_eq_self_iff.2 (V.mem_range_self φ)] at this
    exact congrArg (·.ofLp ⟨n, hn⟩) this

theorem exists_frame : ∃ e : ι → E, ∀ (ℓ : E →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C → (∀ φ, ‖ℓ φ‖ ≤ C * √(∑ n ∈ I, ‖v n φ‖ ^ 2)) →
    (∀ φ, ∑ n ∈ I, ℓ (e n) * v n φ = ℓ φ) ∧ √(∑ n ∈ I, ‖ℓ (e n)‖ ^ 2) ≤ C := by
  classical
  obtain ⟨W, le, eq⟩ := exists_leastSquares_linearMap I v
  obtain ⟨e, he⟩ : ∃ e : ι → E, ∀ a : ι → ℂ, W (fun n => if n ∈ I then a n else 0) = ∑ n ∈ I, a n • e n :=
    ⟨fun n => W (Pi.single n 1), fun a => by simp only [← map_smul, ← map_sum]; congr 1; ext n; simp [Pi.single_apply]⟩
  refine ⟨e, fun ℓ C C0 h => ?_⟩
  have sum (a : ι → ℂ) : ℓ (W fun n => if n ∈ I then a n else 0) = ∑ n ∈ I, ℓ (e n) * a n := by simp [he, mul_comm]
  refine ⟨fun φ => ?_, ?_⟩
  · have := h (W (fun n => if n ∈ I then v n φ else 0) - φ)
    rw [Finset.sum_eq_zero fun n hn => by rw [map_sub, eq _ φ (by simp +contextual) n hn]; simp] at this
    simpa [sum, sub_eq_zero] using this
  · have := (h _).trans (mul_le_mul_of_nonneg_left (le fun n => if n ∈ I then conj (ℓ (e n)) else 0) C0)
    simp +contextual only [sum, ↓reduceIte, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.norm_real,
      Complex.norm_conj] at this
    set S := ∑ n ∈ I, ‖ℓ (e n)‖ ^ 2
    have S0 : 0 ≤ S := by positivity
    rw [Real.norm_of_nonneg S0] at this
    nlinarith [Real.mul_self_sqrt S0, Real.sqrt_nonneg S]

end AutomorphicGLn.Converse.Dual
