import Mathlib
import GroupTheory.SimpleAmenable.PolygonGeometry.AlignedFiniteTables
import GroupTheory.SimpleAmenable.Configurations.FiniteAlignedConfiguration
import GroupTheory.SimpleAmenable.CentralCovers.FullSectorCompatibility
import GroupTheory.SimpleAmenable.CentralCovers.ControlCalculus
import GroupTheory.SimpleAmenable.CentralCovers.CoordinateFamilyCompare
import GroupTheory.SimpleAmenable.CentralCovers.UniformTangentTransport
import GroupTheory.SimpleAmenable.CentralCovers.PolygonAtomLaw
import GroupTheory.SimpleAmenable.CentralCovers.AxisSplitting
import GroupTheory.SimpleAmenable.CentralCovers.SectorDifferenceRange
import GroupTheory.SimpleAmenable.PolygonGeometry.AnchorConstants
import GroupTheory.SimpleAmenable.CentralCovers.GrowthGeneration
import GroupTheory.SimpleAmenable.CentralCovers.ClippedLineSlideAction
import GroupTheory.SimpleAmenable.CentralCovers.GlobalSignControl
import GroupTheory.SimpleAmenable.PolygonGeometry.InactiveQuadrantAction
import GroupTheory.SimpleAmenable.CentralCovers.AllWindowAction
import GroupTheory.SimpleAmenable.CentralCovers.ConcurrentCellSlopeAction
import GroupTheory.SimpleAmenable.CentralCovers.PrimitiveChartActions
import GroupTheory.SimpleAmenable.PolygonGeometry.ConcurrentCellDecisions
import GroupTheory.SimpleAmenable.CentralCovers.ConstantCellTemplates
import GroupTheory.SimpleAmenable.CentralCovers.GridPrimitiveInputs
import GroupTheory.SimpleAmenable.RandomFields.FormalLawCovariance
import GroupTheory.SimpleAmenable.Simplicial.FormalLawReindex
import GroupTheory.SimpleAmenable.CentralCovers.FormalSectorSubfamily
import GroupTheory.SimpleAmenable.CentralCovers.TemplateActualRelators
import GroupTheory.SimpleAmenable.CentralCovers.ClosedLocalAssignments
import GroupTheory.SimpleAmenable.CentralCovers.SimultaneousActiveActions
import GroupTheory.SimpleAmenable.CentralCovers.CoordinateTemplateControl
import GroupTheory.SimpleAmenable.PolygonGeometry.InwardMargins
import GroupTheory.SimpleAmenable.CentralCovers.InitialGridActions
import GroupTheory.SimpleAmenable.CentralCovers.SelectedInwardActions
import GroupTheory.SimpleAmenable.CentralCovers.ConcurrentCoordinateGates
import GroupTheory.SimpleAmenable.CentralCovers.PrimitiveStarCoherence
import GroupTheory.SimpleAmenable.CentralCovers.ExteriorClippedModels
import GroupTheory.SimpleAmenable.CentralCovers.FarClippedModels
import GroupTheory.SimpleAmenable.PolygonGeometry.ExteriorPhaseGeometry
import GroupTheory.SimpleAmenable.CentralCovers.PhaseClippedModels
import GroupTheory.SimpleAmenable.CentralCovers.PrimitiveGermActions
import GroupTheory.SimpleAmenable.CentralCovers.PrimitiveGlobalTemplates
import GroupTheory.SimpleAmenable.CentralCovers.GlobalAlignedCentrality
import GroupTheory.SimpleAmenable.RandomFields.CanonicalPolygonCovariance
import GroupTheory.SimpleAmenable.CentralCovers.FrameCentrality
import GroupTheory.SimpleAmenable.PolygonGeometry.FrameCompatibility
import GroupTheory.SimpleAmenable.CentralCovers.CommonFrameTransport
import GroupTheory.SimpleAmenable.CentralCovers.PrivateBankFixer
import GroupTheory.SimpleAmenable.CentralCovers.DistinctSlotFixer
import GroupTheory.SimpleAmenable.Simplicial.SmallEvenRouting
import GroupTheory.SimpleAmenable.CentralCovers.CanonicalSlotStars
import GroupTheory.SimpleAmenable.PolygonGeometry.TranslationTransport
import GroupTheory.SimpleAmenable.CentralCovers.GenerationUpstairs
import GroupTheory.SimpleAmenable.Amenability.LocalBarrierTransport
import GroupTheory.SimpleAmenable.Amenability.ChartLineTransport
import GroupTheory.SimpleAmenable.Configurations.PolygonVerticalStrings
import GroupTheory.SimpleAmenable.Simplicial.PolygonBarFaces
import GroupTheory.SimpleAmenable.Simplicial.IntervalEssSurj
import GroupTheory.SimpleAmenable.Homology.RestrictedPolygon
import GroupTheory.SimpleAmenable.Simplicial.StageMonoidal
import GroupTheory.SimpleAmenable.Homology.ProductHomologyMaps
import GroupTheory.SimpleAmenable.Homology.FiberSumHomology
import GroupTheory.SimpleAmenable.Simplicial.TripleAllNatural
import GroupTheory.SimpleAmenable.Simplicial.RegularBlockFaces
import GroupTheory.SimpleAmenable.Simplicial.PointFiberMonoidal
import GroupTheory.SimpleAmenable.Simplicial.CellMonoidal
import GroupTheory.SimpleAmenable.Simplicial.TranslationFiberMonoidal
import GroupTheory.SimpleAmenable.Homology.RegularTotalFiniteDifferentials
import GroupTheory.SimpleAmenable.Configurations.SymmetricComponents
import GroupTheory.SimpleAmenable.Simplicial.BarBinaryBoundary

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
