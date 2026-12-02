import Mathlib
import algebraic_geometry.seshadri.projective.ProjectiveCartier
import algebraic_geometry.seshadri.intersection.FiniteLineEuler
import algebraic_geometry.seshadri.nodal.NodalDivisorDegree
import algebraic_geometry.seshadri.nodal.NodalIdealEuler
import algebraic_geometry.seshadri.projective.QuarticDivision
import algebraic_geometry.seshadri.intersection.CurveSectionDegree
import algebraic_geometry.seshadri.sheaves.ClosedPushforwardExact
import algebraic_geometry.seshadri.cohomology.CycleStructures
import algebraic_geometry.seshadri.intersection.ArbitraryCartierEuler
import algebraic_geometry.seshadri.sheaves.BaseChangeNatural
import algebraic_geometry.seshadri.interpolation.SurfaceQuadrilateral
import algebraic_geometry.seshadri.geometry.AmplePowers
import algebraic_geometry.seshadri.blowup.BoundaryNef
import algebraic_geometry.seshadri.interpolation.SeshadriUpper

namespace OAI


                                  
section

namespace MaximalSeshadri.Geometry

theorem maximalSeshadriConstants (S : Surface) (L : LineBundle S.scheme)
    (hL : LineBundle.IsAmple S.scheme L) : EventualMaximalSeshadri S L := by
  obtain ⟨r₀,hr₀,h⟩ := S.eventual_very_general_curve_lower L hL
  refine ⟨r₀,hr₀,fun r hr => ?_⟩
  obtain ⟨Z,hZ,hne,hC⟩ := h r hr
  refine ⟨Z,hZ,hne,fun p hp => ?_⟩
  have hrpos : 0 < r := hr₀.trans_le hr
  obtain ⟨B⟩ := S.pointBlowup_exists L hL r p
  exact ⟨⟨B,B.boundaryNef_of_curve_bound S L hL hrpos (hC p hp)⟩,
    S.seshadri_eq_of_curve_lower L hL hrpos p (hC p hp)⟩

end MaximalSeshadri.Geometry

end



end OAI
