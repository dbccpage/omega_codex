import Gln.GaussianModel.TensorProducts.FibreProduct.Compositum.Existence
import Gln.GaussianModel.TensorProducts.FibreProduct.Compositum.OneFactor

noncomputable section
namespace GaussianTensorProducts.Product
open GaussianFoundations Grand

variable {J : Type} [Fintype J] [DecidableEq J] {r : J → ℕ} [∀ j, NeZero (r j)]

@[simps Y Q] def Fibre.geometry {L : Lin} [World L] [Arith L] (F : Fibre L r) : Geometry {c : Tuple r | Matched c} where
  Y := F.Y
  powers := F.hasPowers
  steady := F.isSteady
  Q := F.Q
  polytope := F.polytope
  big := F.big
  size := F.exists_gauge
  lives := F.livesOn
  own j := .of (F.𝓖 j)
  ruzsa := F.ruzsa

theorem exists_fibre (two : ∃ j, 2 ≤ r j) : ∃ (L : Lin) (_ : World L) (_ : Arith L), Nonempty (Fibre L r) :=
  let ⟨L, _, ⟨_⟩⟩ := exists_arith; ⟨L, _, _, nonempty_fibre L two⟩

end GaussianTensorProducts.Product
