import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Kernels
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

set_option linter.unusedSectionVars false

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {w w' : ℝ} {A B : Addr → ℝ} {M N L : Set (Mark F K)} {μ ν : Mark F K} {Y Y' : K.Sub Unit}

theorem countAt_shift (hz : LinearIndependent ℚ_[ℓ] z) (hm : σ.Poly fun i => ℓ ^ m i) (hw : 0 < w) (hM : IsProblem M) (v : Fin 3 → F) :
    countAt 𝒜 z m w ((fun μ => ⟨μ.shift + v, μ.thick, μ.sub⟩) '' M) = countAt 𝒜 z m w M := by
  obtain ⟨B, d⟩ := exists_hasBoundedDistortion hz
  have le (u v : Fin 3 → F) : countAt 𝒜 z m w ((fun μ => ⟨μ.shift + u, μ.thick, μ.sub⟩) '' M) ≤
      countAt 𝒜 z m w ((fun μ => ⟨μ.shift + v, μ.thick, μ.sub⟩) '' M) := by
    simp only [countAt_eq_portion, portion_image]
    refine (portion_le_of_reflects 𝒜 (hasSize_idx hm hw.le) (hasSize_idx hm hw.le) hM.finite
      (fun μ _ => Mark.isCond ⟨μ.shift + v, μ.thick, μ.sub⟩ hz hm) (fun μ _ => Mark.isCond _ hz hm)
      (fun i => polyInverse z m w i ∘ₗ (shifted (v - u)).toLinearMap ∘ₗ poly z i) (fun x k => ?_) fun μ _ x _ k => ?_).trans (by simp)
    · exact d.moderate_polyInverse hm (d.tame_shifted hm (v := fun _ => v - u) (ofDegree_poly z x) ((d.tame_poly hm).2 k) (.of_forall fun _ => le_rfl)) w
    · have := vanishes_shifted.1 (Vanishes.congr k (.of_forall fun i => d.poly_polyInverse (shifted_mem_below (poly_mem_below (x i)) (v - u))))
      rwa [add_add_sub_cancel] at this
  simpa using (le v 0).antisymm (le 0 v)

theorem count_shift (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (v : Fin 3 → F) :
    count 𝒜 z w ((fun μ => ⟨μ.shift + v, μ.thick, μ.sub⟩) '' M) = count 𝒜 z w M := countAt_shift 𝒜 hz (isLevel_stdLevel σ).poly hw hM v

open Polynomial in
theorem jetRows_smul {c : F} (hc : c ≠ 0) (s i p k) : jetRows (c • z) (c • ζ) m w s i p k = c⁻¹ ^ p.1.2.degree * jetRows z ζ m w s i p k := by
  have b (m k v) : (binom (c • z) m k).taylor (c * v) = ((binom z m k).taylor v).comp (C c⁻¹ * X) := by
    simp only [binom, taylor_apply, Polynomial.prod_comp, dot_smul_left, mul_comp, sub_comp, add_comp, C_comp, X_comp, mul_inv, C_mul]
    refine Finset.prod_congr rfl fun t _ => ?_
    have e : C c⁻¹ * C c = (1 : F[X]) := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    linear_combination C (dot z (node m k - node m t))⁻¹ * (C v - C (dot z (node m t))) * e
  have e (z : Fin 3 → F) (m k) : binom₃ z m k = pure₃ fun j => binom z m (k j) := rfl
  simp only [jetRows, Matrix.of_apply, e, shifted_pure₃, coeff_pure₃, Pi.add_apply, Pi.smul_apply, site_apply, dot_smul_left, smul_eq_mul, ← mul_add, b,
    comp_C_mul_X_coeff, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  exact mul_comm ..

theorem Vanishes.smul_column {x : ∀ i, Idx m w i → F} (h : Vanishes z m ζ A fun i => poly z i (x i)) (hA : IsThickness A) {c : F} (hc : c ≠ 0) :
    Vanishes (c • z) m (c • ζ) A fun i => poly (c • z) i (x i) := by
  obtain ⟨t, -, l⟩ := hA.exists_le
  refine (congrFun vanishes_eq_kills x).mpr (Null.mono ((congrFun vanishes_eq_kills x).mp h) (‖c⁻¹‖ * t) (.of_forall fun i r _ k p => ?_))
  simp only [Matrix.mulVec, dotProduct, jetRows_smul hc, mul_assoc, ← Finset.mul_sum, norm_mul, norm_pow] at k ⊢
  refine mul_le_mul ?_ (k p) (norm_nonneg _) (Real.exp_nonneg _)
  calc _ ≤ Real.exp ‖c⁻¹‖ ^ p.1.2.degree := by gcongr; linarith [Real.add_one_le_exp ‖c⁻¹‖]
    _ ≤ _ := by rw [← Real.exp_nat_mul, mul_comm]; grw [p.2.2.le, l]

theorem count_smul (hM : IsProblem M) {c : F} (hc : c ≠ 0) :
    count 𝒜 (c • z) w ((fun μ => ⟨c • μ.shift, μ.thick, μ.sub⟩) '' M) = count 𝒜 z w M := by
  simp only [count, countAt_eq_portion, portion_image]
  refine congrArg _ (portion_congr 𝒜 fun μ k x _ => ⟨fun h => ?_, fun h => Vanishes.smul_column h (hM.thick μ k) hc⟩)
  have := Vanishes.smul_column h (hM.thick μ k) (inv_ne_zero hc)
  rwa [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at this

theorem count_rename {J : Type*} (μ : J → Mark F K) (a : J → D) (s : Set J) :
    count 𝒜 z w ((fun j => ⟨(μ j).shift + site z (matL (a j)), fun u => (μ j).thick (u + addr (a j)), (μ j).sub⟩) '' s) = count 𝒜 z w (μ '' s) := by
  simp only [count, countAt_eq_portion, portion_image, Mark.cond_rename (isLevel_stdLevel σ)]

theorem count_insert_rename (a : D) :
    count 𝒜 z w (insert ⟨ζ + site z (matL a), fun u => A (u + addr a), Y⟩ M) = count 𝒜 z w (insert ⟨ζ, A, Y⟩ M) := by
  simp only [count, countAt, sol_insert, Set.forall_mem_insert, kernel_rename 𝒜 _ (isLevel_stdLevel σ)]

theorem count_perm (g : Equiv.Perm Site) : count 𝒜 z w ((fun μ => ⟨μ.shift, μ.thick, perm g μ.sub⟩) '' M) = count 𝒜 z w M := by
  simp only [count, countAt_eq_portion, portion_image]; exact congrArg _ (portion_perm 𝒜 g)

theorem countAt_map {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') :
    countAt (𝒜.map j) z m w ((fun μ => ⟨μ.shift, μ.thick, j μ.sub⟩) '' M) = countAt 𝒜 z m w M := by
  simp only [countAt_eq_portion, portion_image]; exact congrArg _ (portion_map 𝒜 j)

theorem count_map {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') :
    count (𝒜.map j) z w ((fun μ => ⟨μ.shift, μ.thick, j μ.sub⟩) '' M) = count 𝒜 z w M := countAt_map 𝒜 j

end SteinbergRankThree.Coordinates
