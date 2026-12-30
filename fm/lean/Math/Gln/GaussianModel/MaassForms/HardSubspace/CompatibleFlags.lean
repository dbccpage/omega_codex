import Gln.GaussianModel.MaassForms.HardSubspace.Letters
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SeparatingFlags

namespace Maass.HardSubspace₂
open GaussianFoundations
variable {L : Lin} [Ranked L] {ι : Type} [Fintype ι]

def Obeys (T : Letters ι) (y : GaussianFoundations.Flag (L.Sub ι)) : Prop :=
  ∀ p ∈ T, ∀ t, ∀ x ∈ y t, (fun i => ∑ j, p.1 i j • x j) ∈ y (t - p.2)

structure IsFar (T : Letters ι) (D : ℝ) (y : GaussianFoundations.Flag (L.Sub ι)) : Prop where
  bounded : ∃ B, y (-B) = ⊤ ∧ y B = ⊥
  obeys : Obeys T y
  far : D ≤ displacement y unimodular_swap ^ 2

end Maass.HardSubspace₂
