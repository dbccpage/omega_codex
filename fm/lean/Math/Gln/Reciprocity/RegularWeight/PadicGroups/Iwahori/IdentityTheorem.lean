import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum

noncomputable section
namespace Classicality
open PhiModuleTheory.IwahoriTorusMembership PhiModuleTheory.IwahoriTriangularSubgroups PhiModuleTheory.IwahoriTorusDoubleCoset PhiModuleTheory.IwahoriFactorMembership PhiModuleTheory.TorusDiagonalAction

theorem ptsId_holds : T.PtsId := PhiModuleTheory.RescaledSeriesIdentity.ptsId

theorem locIw_holds : T.LocalIwahoriFactorisation := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N
  exact ⟨fun g => mem_iwahori_iff_forall_place₂ L g, fun t => mem_dominantTorus_iff L t, fun g => mem_iwahoriMonoid_iff g, ⟨UpperUnipotentIwahori L, LowerTriangularIwahoriSubgroup L, iwFac, fun g => mem_upperUnipotentIwahori_iff g⟩,
    fun C β η 𝔞 hP hId a h ha => torus_diag hO hP hId h ha⟩

end Classicality
