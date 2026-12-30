import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.CurvePower
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.HermitianTwist
import Mathlib.Analysis.Matrix.Order
noncomputable section
namespace SteinbergRankThree.Isogeny
open Matrix Module
open scoped UpperHalfPlane ComplexOrder
variable {τ : ℍ} {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ} {c : ι → ℂ}

theorem posDef_intCast (h : M.PosDef) : (M.map ((↑) : ℤ → ℂ)).PosDef := by
  classical
  have re (x : ι → ℝ) : 0 ≤ ∑ i, x i * ∑ j, M i j * x j := by
    refine (DenseRange.piMap fun _ : ι => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    obtain ⟨n, k⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z k using k
    have e i : (z i : ℝ) = n.1 * q i := by simpa using congrArg ((↑) : ℚ → ℝ) (k i)
    refine nonneg_of_mul_nonneg_right (a := (n.1 : ℝ) ^ 2) ?_ (by have := nonZeroDivisors.coe_ne_zero n; positivity)
    convert Int.cast_nonneg (R := ℝ) (h.posSemidef.dotProduct_mulVec_nonneg z) using 1
    simp [dotProduct, mulVec, e, Finset.mul_sum]; congr! 2; ring
  have s : (M.map ((↑) : ℤ → ℂ)).IsHermitian := h.1.map _ fun _ => by simp
  refine (PosSemidef.of_dotProduct_mulVec_nonneg s fun x => Complex.nonneg_iff.2 ⟨?_, (s.im_star_dotProduct_mulVec_self x).symm⟩).posDef_iff_det_ne_zero.2 ?_
  · simpa [dotProduct, mulVec, Finset.sum_add_distrib] using add_nonneg (re fun i => (x i).re) (re fun i => (x i).im)
  · rw [← Int.cast_det, Int.cast_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    exact fun ⟨v, n, z⟩ => by simpa [z] using h.dotProduct_mulVec_pos n

theorem thetaSections_le_axial [DecidableEq ι] : ThetaFunctionSpace τ M c ≤ Axial (fun _ => τ) (M.map (↑)) c := fun f h => ⟨h.1, fun i x p => by
  convert h.2 x (Pi.single i 1) p 0 using 1
  · congr 2; ext j; by_cases e : j = i <;> simp [e]
  · simp [multiplier_eq_axisFactor, ← Pi.zero_def, lineTwist, Pi.single_apply, mulVec, dotProduct]⟩

theorem thetaSections_eq_axial_of_isSymm [DecidableEq ι] (hM : M.IsSymm) : ThetaFunctionSpace τ M c = Axial (fun _ => τ) (M.map (↑)) c :=
  thetaSections_le_axial.antisymm fun f h => (ThetaFunctionSpace.mem_iff hM).2 ⟨h.1, fun x i p => by simp [h.2 i x p, multiplier_eq_axisFactor, mulVec, dotProduct]⟩

instance : FiniteDimensional ℂ (ThetaFunctionSpace τ M c) := by
  classical
  have := Axial.finiteDimensional (τ := fun _ => τ) (M := M.map (↑)) (c := c) fun i => ⟨_, rfl⟩
  exact Submodule.finiteDimensional_of_le thetaSections_le_axial

theorem finrank_thetaSections_eq_det [DecidableEq ι] (h : M.PosDef) : (finrank ℂ (ThetaFunctionSpace τ M c) : ℤ) = M.det := by
  apply Int.cast_injective (α := ℂ)
  rw [thetaSections_eq_axial_of_isSymm (isHermitian_iff_isSymm.1 h.1), Int.cast_det, Int.cast_natCast]
  exact IsPolarisation.finrank_eq (τ := fun _ => τ) ⟨posDef_intCast h, fun i j => int_mem_homs (M i j)⟩ c
