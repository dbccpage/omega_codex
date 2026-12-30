import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.Prerequisites

set_option autoImplicit false

namespace ReciprocityAllWeights

def ExactInduction : Prop := ∀ (k K : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField K] (le : k ≤ K) (π : AutomorphicRepresentationsGL.UC K),
  ∃ S : TotallyRealAndCMFunctoriality.FormalIsobaricSum k, TotallyRealAndCMFunctoriality.Unitary S ∧ TotallyRealAndCMFunctoriality.IsInd le (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S)

def FormTransfers : Prop :=
  (∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], RamanujanSelberg.C1 F K ∧ RamanujanSelberg.BaseChangeExists F K) ∧
  ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.TensorProductWithTemperedFactor F

def ExactInductionAndTransfers : Prop := ExactInduction ∧ FormTransfers

end ReciprocityAllWeights
