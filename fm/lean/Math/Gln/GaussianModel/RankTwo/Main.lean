import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.Main
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.Main
import Gln.GaussianModel.RankTwo.Automorphic.GeometricDatum
import Gln.GaussianModel.RankTwo.Automorphic.Main

namespace RankTwoForms.Main

theorem riemann_hypothesis_gl2_cusp_forms : Statement.Claims := Automorphic.claims (forall_settles settles)
theorem tensors : Statement.TensorClaim := Automorphic.tensors (forall_settles settles)
theorem galois : Automorphic.GaloisClaim := Automorphic.galois (forall_settles settles)

theorem forms_exist (F : Type) [Field F] [NumberField F] : Nonempty (Statement.Eigenform F) := Automorphic.Existence.nonempty_eigenform F

theorem level_one {f a} (h : Maass.Statement.IsEigenform 1 f a) : Maass.Statement.ObeysRiemann a ∧ ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 2 :=
  Automorphic.Example.classical_claims riemann_hypothesis_gl2_cusp_forms h

end RankTwoForms.Main
