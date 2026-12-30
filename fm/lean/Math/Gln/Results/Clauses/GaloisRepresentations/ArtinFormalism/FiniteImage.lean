import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.ZetaStatement
import Gln.Results.Clauses.NumberFields.ReciprocityModels.FiniteGroupUnitary
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Formal

theorem s_finite : ForAll FiniteImage := fun F L _ _ _ _ _ n ρ c => by
  obtain ⟨h, f⟩ := ArtinSatoTate.openKer F L n ρ
  have fin := f (h.1 c)
  obtain ⟨M, fd, hM⟩ := h.1 c
  obtain ⟨a, ha⟩ := Model.exists_unitary_conj ρ.range
  exact ⟨Subgroup.isOpen_mono (H₁ := M.fixingSubgroup) hM M.fixingSubgroup_isOpen, Set.finite_coe_iff.1 fin,
    a, fun g => Matrix.mem_unitaryGroup_iff'.2 (ha _ ⟨g, rfl⟩)⟩

end MainClauses.ArithmeticGeometry.Formal
