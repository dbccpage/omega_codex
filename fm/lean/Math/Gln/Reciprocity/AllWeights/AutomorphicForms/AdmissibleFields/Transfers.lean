import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.Prerequisites
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Statement

open NumberField

namespace ReciprocityAllWeights.AdmissibleFields₃

structure Fields : Prop where
  realOrCM : ∀ (K : Type) [Field K] [NumberField K], IsTotallyReal K ∨ IsCMField K → SolubleTowers.Admissible K
  soluble : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'],
    SolubleTowers.SolubleClosure K K' → SolubleTowers.Admissible K → SolubleTowers.Admissible K'

structure Transfers : Prop where
  pair : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible F → SolubleTowers.Admissible K → RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K
  tensor : ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → SolubleTowers.TensorProductWithTemperedFactor F

def Exact : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F], SolubleTowers.Admissible F → FontaineMazurTheory.InducesExactly F

theorem Fields.rat (fields : Fields) : SolubleTowers.Admissible ℚ := fields.realOrCM ℚ (.inl inferInstance)

theorem solubleClosure_of_finrank_two {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (two : Module.finrank F K = 2) : SolubleTowers.SolubleClosure F K :=
  have := Module.Free.of_divisionRing F K
  have : Algebra.IsQuadraticExtension F K := ⟨two⟩
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    Group.isSolvable_of_comm (Algebra.IsQuadraticExtension.isMulCommutative_galoisGroup F K).is_comm.comm, ⟨AlgHom.id F K⟩⟩

theorem Fields.quadratic (fields : Fields) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (h : SolubleTowers.Admissible F) (two : Module.finrank F K = 2) : SolubleTowers.Admissible K :=
  fields.soluble F K (solubleClosure_of_finrank_two two) h

end ReciprocityAllWeights.AdmissibleFields₃
