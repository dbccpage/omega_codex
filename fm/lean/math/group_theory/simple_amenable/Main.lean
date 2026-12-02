import Mathlib
import group_theory.simple_amenable.polygon_geometry.AlignedFiniteTables
import group_theory.simple_amenable.configurations.FiniteAlignedConfiguration
import group_theory.simple_amenable.central_covers.FullSectorCompatibility
import group_theory.simple_amenable.central_covers.ControlCalculus
import group_theory.simple_amenable.central_covers.CoordinateFamilyCompare
import group_theory.simple_amenable.central_covers.UniformTangentTransport
import group_theory.simple_amenable.central_covers.PolygonAtomLaw
import group_theory.simple_amenable.central_covers.AxisSplitting
import group_theory.simple_amenable.central_covers.SectorDifferenceRange
import group_theory.simple_amenable.polygon_geometry.AnchorConstants
import group_theory.simple_amenable.central_covers.GrowthGeneration
import group_theory.simple_amenable.central_covers.ClippedLineSlideAction
import group_theory.simple_amenable.central_covers.GlobalSignControl
import group_theory.simple_amenable.polygon_geometry.InactiveQuadrantAction
import group_theory.simple_amenable.central_covers.AllWindowAction
import group_theory.simple_amenable.central_covers.ConcurrentCellSlopeAction
import group_theory.simple_amenable.central_covers.PrimitiveChartActions
import group_theory.simple_amenable.polygon_geometry.ConcurrentCellDecisions
import group_theory.simple_amenable.central_covers.ConstantCellTemplates
import group_theory.simple_amenable.central_covers.GridPrimitiveInputs
import group_theory.simple_amenable.random_fields.FormalLawCovariance
import group_theory.simple_amenable.simplicial.FormalLawReindex
import group_theory.simple_amenable.central_covers.FormalSectorSubfamily
import group_theory.simple_amenable.central_covers.TemplateActualRelators
import group_theory.simple_amenable.central_covers.ClosedLocalAssignments
import group_theory.simple_amenable.central_covers.SimultaneousActiveActions
import group_theory.simple_amenable.central_covers.CoordinateTemplateControl
import group_theory.simple_amenable.polygon_geometry.InwardMargins
import group_theory.simple_amenable.central_covers.InitialGridActions
import group_theory.simple_amenable.central_covers.SelectedInwardActions
import group_theory.simple_amenable.central_covers.ConcurrentCoordinateGates
import group_theory.simple_amenable.central_covers.PrimitiveStarCoherence
import group_theory.simple_amenable.central_covers.ExteriorClippedModels
import group_theory.simple_amenable.central_covers.FarClippedModels
import group_theory.simple_amenable.polygon_geometry.ExteriorPhaseGeometry
import group_theory.simple_amenable.central_covers.PhaseClippedModels
import group_theory.simple_amenable.central_covers.PrimitiveGermActions
import group_theory.simple_amenable.central_covers.PrimitiveGlobalTemplates
import group_theory.simple_amenable.central_covers.GlobalAlignedCentrality
import group_theory.simple_amenable.random_fields.CanonicalPolygonCovariance
import group_theory.simple_amenable.central_covers.FrameCentrality
import group_theory.simple_amenable.polygon_geometry.FrameCompatibility
import group_theory.simple_amenable.central_covers.CommonFrameTransport
import group_theory.simple_amenable.central_covers.PrivateBankFixer
import group_theory.simple_amenable.central_covers.DistinctSlotFixer
import group_theory.simple_amenable.simplicial.SmallEvenRouting
import group_theory.simple_amenable.central_covers.CanonicalSlotStars
import group_theory.simple_amenable.polygon_geometry.TranslationTransport
import group_theory.simple_amenable.central_covers.GenerationUpstairs
import group_theory.simple_amenable.amenability.LocalBarrierTransport
import group_theory.simple_amenable.amenability.ChartLineTransport
import group_theory.simple_amenable.configurations.PolygonVerticalStrings
import group_theory.simple_amenable.simplicial.PolygonBarFaces
import group_theory.simple_amenable.simplicial.IntervalEssSurj
import group_theory.simple_amenable.homology.RestrictedPolygon
import group_theory.simple_amenable.simplicial.StageMonoidal
import group_theory.simple_amenable.homology.ProductHomologyMaps
import group_theory.simple_amenable.homology.FiberSumHomology
import group_theory.simple_amenable.simplicial.TripleAllNatural
import group_theory.simple_amenable.simplicial.RegularBlockFaces
import group_theory.simple_amenable.simplicial.PointFiberMonoidal
import group_theory.simple_amenable.simplicial.CellMonoidal
import group_theory.simple_amenable.simplicial.TranslationFiberMonoidal
import group_theory.simple_amenable.homology.RegularTotalFiniteDifferentials
import group_theory.simple_amenable.configurations.SymmetricComponents
import group_theory.simple_amenable.simplicial.BarBinaryBoundary

namespace OAI

section
open _root_.CategoryTheory _root_.OAI.CategoryTheory Limits MonoidalCategory Simplicial Opposite
namespace SimpleAmenable
open FreeChains IntervalBar.Diagram

attribute [local instance 1200] Rep.hV2

lemma polygon_triple_homology_finite (a:ℕ) (ha:0<a) (n:ℕ) (hn:n≤5) :
    Module.Finite ℤ ((bar₃ (C:=PolygonObject a)).homology Z n:A) := by
  apply PolygonObject.LabelledStage.polygon_bar₃_finite_of_symmetric a ha _ n hn
  intro q _ hq
  exact SymmetricConfiguration.triple_homology_finite q hq

lemma polygon_bar_homology_finite (a:ℕ) (ha:0<a) (n:ℕ) (hn:n≤3) :
    Module.Finite ℤ ((bar (C:=PolygonObject a)).homology Z n:A) :=
  bar_finite_of_triple (polygon_triple_homology_finite a ha) n hn

lemma polygon_full_low_homology_finite (a m:ℕ) (ha:0<a) (hm : 34 ≤ m) :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ (polygonFullGroup a m) ℤ) 1) ∧
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ (polygonFullGroup a m) ℤ) 2) := by
  have barH1Finite := polygon_bar_homology_finite a ha 1 (by omega)
  have barH2Finite := polygon_bar_homology_finite a ha 2 (by omega)
  have barH3Finite := polygon_bar_homology_finite a ha 3 (by omega)
  exact ⟨PolygonTracks.fullH1_finite_of_bar a m (by omega),
    PolygonTracks.fullH2_finite_of_bar a m hm⟩

lemma polygon_alternating_H2_finite (a m:ℕ) (ha:0<a) (hm : 205 < m) :
    Module.Finite ℤ (groupHomology.H2 (IntegralHomology.coefficients (polygonAlternatingGroup a m))) := by
  obtain ⟨fullH1Finite,fullH2Finite⟩:=polygon_full_low_homology_finite a m ha (by omega)
  exact PolygonTracks.finite_alternating_H2_of_full a m hm

theorem main : ∃ (G : Type) (_ : Group G),
    Infinite G ∧ Group.IsFinitelyPresented G ∧ IsSimpleGroup G ∧ FolnerAmenable G := by
  obtain ⟨a,ha,h⟩:=fixed_track_polygon_progress
  obtain ⟨hinfinite,hsimple,hfolner,H,hH,q,hpres,hsur,hcentral⟩:=h 206 (by omega)
  let:=hH
  have:=hpres
  have:=polygonAlternatingGroup_perfect a 206 (by omega)
  have:=polygon_alternating_H2_finite a 206 ha (by omega)
  exact ⟨polygonAlternatingGroup a 206,inferInstance,hinfinite,
    finitelyPresented_of_central_cover_h2 q hsur hcentral,hsimple,hfolner⟩
end SimpleAmenable

end

end OAI
