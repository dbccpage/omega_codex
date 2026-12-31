import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.BijectivityViaCocycles
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.InducedModules.LevelLemma
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients

open CategoryTheory ChangeOfWeight

noncomputable section
namespace IntegralDuality

theorem hcNat : IntegralDuality.LevelLemmaSplit.HcNat := by
  intro T Γ Y _ _ _ hY j
  let τ : ∀ N : Rep.{0} T Γ, groupCohomology N j ≃ₗ[T] Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) InvariantDownwardFamily.emp N j := fun N =>
    LinearEquiv.ofBijective (toBd InvariantDownwardFamily.all N j) (IntegralDuality.cmp Γ Y T InvariantDownwardFamily.all InvariantDownwardFamily.all N hY j)
  refine ⟨fun N => (LinearEquiv.ofBijective (CocycleClassComparison.hcB InvariantDownwardFamily.all InvariantDownwardFamily.emp N j) (CocycleClassComparison.cohomologyComparison_bijective _ _ N j)).trans (τ N).symm,
    fun N N' u y => ?_⟩
  apply (τ N').injective
  show τ N' ((τ N').symm _) = τ N' _
  rw [LinearEquiv.apply_symm_apply]
  show CocycleClassComparison.hcB InvariantDownwardFamily.all InvariantDownwardFamily.emp N' j _ = _
  rw [CocycleClassComparison.cohomologyComparison_naturality]
  have hz := (τ N).apply_symm_apply (CocycleClassComparison.hcB InvariantDownwardFamily.all InvariantDownwardFamily.emp N j y)
  rw [← hz]
  exact mapLaw.2.2 Γ Γ Y Y T InvariantDownwardFamily.all InvariantDownwardFamily.all N N' (Mor.ofLe (fun _ h => h) fun _ _ h => h) u j _

end IntegralDuality
