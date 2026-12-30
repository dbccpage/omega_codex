import Gln.GaussianModel.Foundations.Laurent.Clifford.LocalEstimates

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie TensorProduct
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Kronecker
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]
  {m : Type} [Fintype m] [DecidableEq m] {σ : G →* Matrix m m ℂ}

variable (σ) in
noncomputable def act : Alg G ⊗[ℝ] Alg G →ₗ[ℝ] Matrix m m ℂ := lift ((LinearMap.mul ℝ _).compl₁₂ (diff σ).toLinearMap (diff σ).toLinearMap)

@[simp] theorem act_tmul (X Y : Alg G) : act σ (X ⊗ₜ Y) = diff σ X * diff σ Y := rfl

theorem hasDerivAt_entry (c : Continuous σ) (X : Alg G) (p q) : HasDerivAt (fun t : ℝ => σ (Exp (t • X)) p q) (diff σ X p q) 0 :=
  (Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_diff c X)

variable {T : Alg G ⊗[ℝ] Alg G} (h : ∀ ρ : Irrep G, act ρ.hom T = 0)
include h

theorem act_eq_zero (c : Continuous σ) (u : ∀ g, star (σ g) = σ g⁻¹) : act σ T = 0 := Irrep.eq_zero σ c u fun ρ S i => by
  have d (X : Alg G) : S * diff σ X = diff ρ.hom X * S := by
    ext p q
    refine (HasDerivAt.fun_sum fun r _ => (hasDerivAt_entry c X r q).const_mul (S p r)).unique ?_
    simp only [← Matrix.mul_apply, i]
    exact HasDerivAt.fun_sum (u := .univ) fun r _ => (hasDerivAt_entry ρ.continuous X p r).mul_const (S r q)
  suffices ∀ T, S * act σ T = act ρ.hom T * S by simp [this, h]
  exact fun T => TensorProduct.inductionOn T (fun X Y => by rw [act_tmul, act_tmul, ← Matrix.mul_assoc, d, Matrix.mul_assoc, d, Matrix.mul_assoc])
    fun _ _ a b => by simp [Matrix.mul_add, Matrix.add_mul, a, b]

theorem symbol_self (u : Alg G) : ⟪u ⊗ₜ[ℝ] u, T⟫ = 0 := by
  obtain ⟨n, σ, c, s, i⟩ := Lie.exists_faithful G
  obtain ⟨C, k⟩ : ∃ C : Matrix (Fin n) (Fin n) ℂ, ∀ X, (C * diff σ X).trace = (⟪u, X⟫ : ℝ) := by
    obtain ⟨l, e⟩ := LinearMap.dualMap_surjective_of_injective (f := (diff σ).toLinearMap) (diff_injective c i) (innerₗ _ u)
    obtain ⟨C, k⟩ := exists_matrix l
    refine ⟨(2⁻¹ : ℂ) • (C - star C), fun X => ?_⟩
    have : (starRingEnd ℂ) (C * diff σ X).trace = (star (C * diff σ X)).trace := (Matrix.trace_conjTranspose _).symm
    rw [← show l (diff σ X) = ⟪u, X⟫ from congr($e X), ← k, Complex.re_eq_add_conj, this, star_mul, star_diff c s]
    simp [sub_mul, Matrix.trace_mul_comm (star C)]; ring
  let π : G →* Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := ⟨⟨fun g => σ g ⊗ₖ σ g, by simp⟩, by simp [Matrix.mul_kronecker_mul]⟩
  have b : Continuous π := continuous_matrix fun _ _ => (c.matrix_elem _ _).mul (c.matrix_elem _ _)
  have d (X : Alg G) : diff π X = diff σ X ⊗ₖ 1 + 1 ⊗ₖ diff σ X := by
    ext p q
    exact ((hasDerivAt_entry b X p q).unique ((hasDerivAt_entry c X p.1 q.1).mul (hasDerivAt_entry c X p.2 q.2))).trans (by simp)
  have (T : Alg G ⊗[ℝ] Alg G) : (C ⊗ₖ C * act π T).trace = 2 * (C.trace * (C * act σ T).trace + (⟪u ⊗ₜ[ℝ] u, T⟫ : ℝ)) :=
    TensorProduct.inductionOn T (fun X Y => by simp [d, mul_add, add_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, k]; ring)
      fun _ _ a b => by simp [mul_add, a, b, inner_add_right]; ring
  simpa [act_eq_zero h c s, act_eq_zero h b fun g => by simp [π, ← s, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]] using this T

theorem symbol (u w : Alg G) : ⟪u ⊗ₜ[ℝ] w, T⟫ + ⟪w ⊗ₜ[ℝ] u, T⟫ = 0 := by
  simpa [add_tmul, tmul_add, inner_add_left, symbol_self h u, symbol_self h w] using symbol_self h (w + u)

end GaussianFoundations.Laurent.Clifford
