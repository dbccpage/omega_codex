import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField

namespace QuaternionForms
open GaussianFoundations.Laurent

variable {E F : Type} [VField E] [VField F]

structure Scales (c : ℝ) (φ : E →ₒ F) : Prop where
  pos : 0 < c
  v_map (a : E) : v (φ a) = c * v a

def ValuedFieldHom.Dense (φ : E →ᵥ F) : Prop := ∀ (x : F) (s : ℝ), ∃ a, s ≤ v (x - φ a)

end QuaternionForms
