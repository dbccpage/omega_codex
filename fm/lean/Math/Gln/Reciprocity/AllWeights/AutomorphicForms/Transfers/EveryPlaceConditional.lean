import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InductionBaseChangeTensor
import Gln.Functoriality.AllFields.Main

set_option backward.isDefEq.respectTransparency false

theorem ReciprocityAllWeights.unit_singleton {k : CharactersWithLocalConditions.Fld} [NumberField k] {a : AutomorphicTensorProduct.CF k} (u : a.f.Unitary) : AutomorphicTensorProduct.Unit ({a} : AutomorphicTensorProduct.Isob k) := fun π m => by
  rw [Multiset.mem_singleton.1 m]; exact u

theorem ReciprocityAllWeights.end_of_head (h : ArtinAllFields.EF.Head) : AutomorphicRepresentation.TransfersOverAllFields.End := by
  refine FunctorialityAllFields.top (fun k K _ _ le b u => ?_) fun k K _ _ le a u => ?_
  · obtain ⟨A, x⟩ := ((ReciprocityAllWeights.cls_of_head h).mix k K le trivial trivial).1 {b} (ReciprocityAllWeights.unit_singleton u)
    exact ⟨A, x.1, (ArtinSoluble.H.Cls.exactTransferInputs_holds.xw k K le A {b}).1 (ReciprocityAllWeights.unit_singleton u) x⟩
  · obtain ⟨A, x⟩ := ((ReciprocityAllWeights.cls_of_head h).mix k K le trivial trivial).2 {a} (ReciprocityAllWeights.unit_singleton u)
    exact ⟨A, x.1, (ArtinSoluble.H.Cls.exactTransferInputs_holds.xw k K le {a} A).2.1 (ReciprocityAllWeights.unit_singleton u) x⟩
