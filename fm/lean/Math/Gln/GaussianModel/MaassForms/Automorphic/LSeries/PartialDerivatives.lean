import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Fourier
import Gln.GaussianModel.MaassForms.Automorphic.LSeries.Laplace

noncomputable section
namespace Maass.Automorphic.Series
open UpperHalfPlane hiding I
open Complex (I)
open scoped Laplacian ContDiff

def along (v : ℂ) (F : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ F z v

def IsSmooth (F : ℂ → ℂ) : Prop := ContDiffOn ℝ ∞ F {z : ℂ | 0 < z.im}

variable {F : ℂ → ℂ} {f : ℍ → ℂ} {μ : ℂ} {y : ℝ}

theorem IsSmooth.hasFDerivAt (h : IsSmooth F) (p : 0 < y) (x : ℝ) : HasFDerivAt F (fderiv ℝ F (x + y * I)) (x + y * I) :=
  (h.differentiableOn (by simp)).hasFDerivAt (isOpen_upperHalfPlaneSet.mem_nhds (by simpa))

theorem IsSmooth.re (h : IsSmooth F) (p : 0 < y) (x : ℝ) : HasDerivAt (fun x : ℝ => F (x + y * I)) (along 1 F (x + y * I)) x :=
  (h.hasFDerivAt p x).comp_hasDerivAt x ((hasDerivAt_id' x).ofReal_comp.add_const (y * I))

theorem IsSmooth.im (h : IsSmooth F) (p : 0 < y) (x : ℝ) : HasDerivAt (fun y : ℝ => F (x + y * I)) (along I F (x + y * I)) y :=
  (h.hasFDerivAt p x).comp_hasDerivAt y ((hasDerivAt_mul_const I).comp_ofReal.const_add (x : ℂ))

theorem IsSmooth.along (h : IsSmooth F) (v : ℂ) : IsSmooth (along v F) :=
  (h.fderiv_of_isOpen isOpen_upperHalfPlaneSet (by simp)).clm_apply contDiffOn_const

theorem comp_ofComplex_eq (f : ℍ → ℂ) (p : 0 < y) (x : ℝ) : (f ∘ ofComplex) (x + y * I) = f (pt x y) := congrArg f (ofComplex_eq_pt p rfl)

theorem HasEigenvalue.isSmooth (h : HasEigenvalue μ f) : IsSmooth (f ∘ ofComplex) := h.smooth

theorem HasEigenvalue.equation (h : HasEigenvalue μ f) (p : 0 < y) (x : ℝ) :
    along 1 (along 1 (f ∘ ofComplex)) (x + y * I) + along I (along I (f ∘ ofComplex)) (x + y * I) = -μ / y ^ 2 * f (pt x y) := by
  have q : 0 < (x + y * I).im := by simpa
  have e := h.laplacian q
  have k (v : ℂ) := ((hasFDerivAt_fderiv (h.twice q)).clm_apply (hasFDerivAt_const v _)).fderiv
  unfold along
  simpa [k, laplacian_eq, ofComplex_eq_pt p rfl] using e

end Maass.Automorphic.Series
