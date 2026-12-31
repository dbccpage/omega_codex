import Gln.GaussianModel.TensorProducts.Windows.Construction

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory

instance (n : ℕ) : Nonempty (AdmissibleWindowData n) := nonempty_windowData n

@[irreducible] def admissibleWindowData₂ (n : ℕ) : AdmissibleWindowData n := Classical.arbitrary _

variable {n : ℕ} {c : Chain n} {x top : ℝ}

theorem after_nonneg {φ : Test (Fin n) ℝ} (_ : c.z = 0) (_ : ∀ s < x, s ∈ c.times 1) (i : ∫ u, φ u = 0) (p : ∀ ξ, 0 ≤ Test.mirror φ ξ) :
    0 ≤ after c x φ := after_nonneg' i p

theorem AdmissibleWindowData.depth_mono (K : AdmissibleWindowData n) (z : c.z = 0) (h : ∀ s < x, s ∈ c.times 1) (t : 0 ≤ top) : Monotone (K.depth c x top) :=
  K.monotone_depth t fun k _ => after_nonneg z h (K.unborn_spec k).2.1 (K.unborn_spec k).2.2

theorem over_frame {I P : Type} {n : I → ℕ} [Factors I n P] (i : I) {p : P} {q : ℕ} {σ : ℝ} (g : GL (Fin (n i)) 𝔸) (h : 0 < zp q p) (odd : zp 2 p = 0) (pos : 0 < top)
    (le : top ≤ tau p σ) (near : |σ - position g| ≤ 1 / 2) : Over (g⁻¹ • chain i p) top := over_of_factors i g h odd pos le near

end GaussianTensorProducts.Window
