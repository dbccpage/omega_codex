import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.ArchimedeanExactness.UnitarySumLift
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.Uniqueness
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations

set_option autoImplicit false

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation

namespace RecIsoAux
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem recAt_place (π : Rep F n) (τ : F →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (w : InfinitePlace F)
    (h : InfinitePlace.mk τ = w) (H : π.RecAt τ a) : (∀ e : w.Completion ≃+* ℝ, ArchimedeanLanglandsParameter.IsRealParameterOf (π.Receives (infinitePlaceEmbedding w e)) a) ∧
    ∀ e : w.Completion ≃+* ℂ, Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) → ArchimedeanLanglandsParameter.IsComplexParameterOf (π.Receives (infinitePlaceEmbedding w e)) a := by
  subst h
  exact H
end RecIsoAux

theorem recIso : RecIso := by
  intro F _ _ n r π φ h
  refine ⟨fun φ' i => ⟨fun v => ?_, fun τ => ?_⟩, fun w => ?_, fun w => ?_⟩
  · obtain ⟨σ, a, b⟩ := h.1 v
    exact ⟨σ, a, AutomorphicRepComparison.ParameterUniqueness.wd_trans b (i.1 v)⟩
  · obtain ⟨E⟩ := i.2 τ
    exact ⟨fun e => ArchimedeanWeilGroup.StandardParameterSorting.realReciprocity_of_equiv E ((h.2 τ).1 e), fun e c d => ArchimedeanWeilGroup.WeakRelationFormalLift.recC_tr E ((h.2 τ).2 e c d)⟩
  · exact (RecIsoAux.recAt_place π _ _ w.1 (mk_embedding w.1) (h.2 _)).1 _
  · have cE : Continuous (ringEquivComplexOfIsComplex w.2) := (isometry_extensionEmbedding _).continuous
    have eE : ∀ x : F, ringEquivComplexOfIsComplex w.2 (algebraMap F _ x) = w.1.embedding x := fun x => RamanujanSelberg.AdelicModelIsomorphism.co_alg w x
    exact (RecIsoAux.recAt_place π _ _ w.1 (mk_embedding w.1) (h.2 _)).2 _ cE eE

end MainClauses.ArithmeticGeometry.FlathDecomposition
