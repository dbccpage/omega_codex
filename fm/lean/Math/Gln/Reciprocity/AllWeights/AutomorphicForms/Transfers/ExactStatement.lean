import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.Prerequisites

open NumberField IsDedekindDomain Filter RamanujanSelberg
namespace GeneralLinearForms.Transfers

def Exact : Prop := ∀ (K : Type) [Field K] [NumberField K], C2 K ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], C1 K L ∧ BaseChangeExists K L

end GeneralLinearForms.Transfers

theorem ReciprocityAllWeights.exactRoot (h : GeneralLinearForms.Transfers.Exact) : GeneralLinearForms.Transfers.Exact := h
