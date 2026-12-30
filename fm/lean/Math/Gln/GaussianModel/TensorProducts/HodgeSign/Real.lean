import Gln.GaussianModel.TensorProducts.RingOfClasses
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricDivisorLimits

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset Polynomial TensorProduct

variable {P A : Type} [Divisors P] [CommRing A] [Algebra ℝ A]

theorem Cls.exists_deg (f : (P → ℝ) → A) (add : ∀ u v, IsDivisor u → IsDivisor v → f (u + v) = f u + f v)
    (smul : ∀ (c : ℝ) u, IsDivisor u → f (c • u) = c • f u) (unit : ∀ u ∈ units P, f u = 0)
    (apart : ∀ {k : ℕ} {u : Fin k → P → ℝ}, (∀ i, IsDivisor (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → ∏ i, f (u i) = 0) (δ : A →ₗ[ℝ] ℝ) :
    ∃ deg : Cls P →ₗ[ℂ] ℂ, ∀ {j} {u : Fin j → P → ℝ}, (∀ i, IsDivisor (u i)) → deg (∏ i, cl (u i)) = δ (∏ i, f (u i)) := by
  let e : A →ₐ[ℝ] ℂ ⊗[ℝ] A := Algebra.TensorProduct.includeRight
  obtain ⟨F, h⟩ := Cls.exists_lift (fun u => e (f u)) (fun u v a b => by rw [add u v a b, map_add])
    (fun c u a => by rw [smul c u a, map_smul]; exact (algebraMap_smul ℂ c _).symm) (fun u m => by rw [unit u m, map_zero])
    fun a b c => by rw [← map_prod, apart a b c, map_zero]
  refine ⟨(Algebra.linearMap ℝ ℂ ∘ₗ δ).liftBaseChange ℂ ∘ₗ F.toLinearMap, fun d => ?_⟩
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_prod, Fintype.prod_congr _ _ fun i => h _ (d i), ← map_prod]
  exact LinearMap.liftBaseChange_one_tmul ..

def Sign.rees (V : Submodule ℝ A) : Subalgebra ℝ A[X] where
  carrier := {f | ∀ j, f.coeff j ∈ V ^ j}
  add_mem' a b j := coeff_add (R := A) .. ▸ add_mem (a j) (b j)
  mul_mem' a b j := coeff_mul (R := A) .. ▸ sum_mem fun i m => by rw [← mem_antidiagonal.1 m, pow_add]; exact Submodule.mul_mem_mul (a _) (b _)
  algebraMap_mem' c j := by cases j <;> simp [Submodule.algebraMap_mem]

theorem Sign.exists_graded (V : Submodule ℝ A) (δ : A →ₗ[ℝ] ℝ) (N : ℕ) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℝ R) (e : V →ₗ[ℝ] R) (f : R →ₗ[ℝ] ℝ),
    (∀ a : V, (∀ y ∈ V ^ N, δ (a * y) = 0) → e a = 0) ∧ (∀ {j} (a : Fin j → V), ∏ i, (a i).1 = 0 → ∏ i, e (a i) = 0) ∧
      ∀ a : Fin (N + 1) → V, f (∏ i, e (a i)) = δ (∏ i, (a i).1) := by
  obtain ⟨R, _, _, κ, f, -, eq, null⟩ := FormsAsCovers.Graph.Measure.exists_quotient (δ ∘ₗ (lcoeff A (N + 1)).restrictScalars ℝ ∘ₗ (rees V).val.toLinearMap)
  let e : V →ₗ[ℝ] rees V :=
    { toFun a := ⟨C a.1 * X, fun j => by rw [coeff_C_mul_X]; split_ifs <;> simp [*]⟩
      map_add' _ _ := Subtype.ext (by simp [add_mul])
      map_smul' _ _ := Subtype.ext (by simp [← smul_C]) }
  have prod {j} (a : Fin j → V) : (∏ i, e (a i)).1 = C (∏ i, (a i).1) * X ^ j := by simp [e, prod_mul_distrib]
  refine ⟨R, _, _, κ.toLinearMap ∘ₗ e, f, fun a h => null _ fun y => ?_, fun a h => (map_prod κ ..).symm.trans ?_, fun a => ?_⟩
  · simpa [e, mul_assoc] using h _ (y.2 N)
  · rw [show ∏ i, e (a i) = 0 from Subtype.ext (by rw [prod, h]; simp), map_zero]
  · exact ((congrArg f (map_prod κ ..).symm).trans (eq _)).trans (congrArg δ (show (∏ i, e (a i)).1.coeff _ = _ by rw [prod, coeff_C_mul_X_pow]; simp))

end GaussianTensorProducts
