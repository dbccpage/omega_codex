import Mathlib
import Probability.LatticeSurface.Coercivity.BadClusters
import Probability.LatticeSurface.Coercivity.ConnectedPin
import Probability.LatticeSurface.Coercivity.DenseSpread
import Probability.LatticeSurface.Coercivity.FilledHull
import Probability.LatticeSurface.Coercivity.GridClosedLabels
import Probability.LatticeSurface.Coercivity.GridSpreadTrace
import Probability.LatticeSurface.Coercivity.GridTrace
import Probability.LatticeSurface.Coercivity.GridTraceAnalytic
import Probability.LatticeSurface.Coercivity.GridTraceGeometry
import Probability.LatticeSurface.Coercivity.GridTraceKernel
import Probability.LatticeSurface.Coercivity.GridTraceMain
import Probability.LatticeSurface.Coercivity.GridTraceScale
import Probability.LatticeSurface.Coercivity.GridTraceTelescope
import Probability.LatticeSurface.Coercivity.HoleEdges
import Probability.LatticeSurface.Coercivity.HoleExtension
import Probability.LatticeSurface.Coercivity.HoleGeometry
import Probability.LatticeSurface.Coercivity.HoleGoodEvent
import Probability.LatticeSurface.Coercivity.HoleIncident
import Probability.LatticeSurface.Coercivity.HoleLocal
import Probability.LatticeSurface.Coercivity.HoleMoments
import Probability.LatticeSurface.Coercivity.HolePointwise
import Probability.LatticeSurface.Coercivity.HoleSize
import Probability.LatticeSurface.Coercivity.HoleStar
import Probability.LatticeSurface.Coercivity.HoleTail
import Probability.LatticeSurface.Coercivity.HullMore
import Probability.LatticeSurface.Coercivity.HullRims
import Probability.LatticeSurface.Coercivity.MomentBuffer
import Probability.LatticeSurface.Coercivity.MomentMarkov
import Probability.LatticeSurface.Coercivity.NaturalTailMoments
import Probability.LatticeSurface.Coercivity.OuterHulls
import Probability.LatticeSurface.Coercivity.PinSpread
import Probability.LatticeSurface.Coercivity.SparseAmbient
import Probability.LatticeSurface.Coercivity.SparseClusters
import Probability.LatticeSurface.Coercivity.SparseColor
import Probability.LatticeSurface.Coercivity.SparseEntropy
import Probability.LatticeSurface.Coercivity.SparseGeodesic
import Probability.LatticeSurface.Coercivity.SparseGeometry
import Probability.LatticeSurface.Coercivity.SparseGradients
import Probability.LatticeSurface.Coercivity.SparseModel
import Probability.LatticeSurface.Coercivity.SparseParameters
import Probability.LatticeSurface.Coercivity.SparsePaths
import Probability.LatticeSurface.Coercivity.SparseProb
import Probability.LatticeSurface.Coercivity.SparseSeparated
import Probability.LatticeSurface.Coercivity.SparseWitnessModel
import Probability.LatticeSurface.Coercivity.ThreeEvents
import Probability.LatticeSurface.Coercivity.TraceCoercivity
import Probability.LatticeSurface.Coercivity.ZeroPinnedSparse
import Probability.LatticeSurface.Convexity.BoundedBase
import Probability.LatticeSurface.Convexity.BrunnMinkowski
import Probability.LatticeSurface.Convexity.CubePrekopa
import Probability.LatticeSurface.Convexity.FacetDeficitAnalytic
import Probability.LatticeSurface.Convexity.FacetQuantile
import Probability.LatticeSurface.Convexity.GradientWindows
import Probability.LatticeSurface.Convexity.InteriorQuantile
import Probability.LatticeSurface.Convexity.ProductVolume
import Probability.LatticeSurface.Convexity.QuantileCentroid
import Probability.LatticeSurface.Convexity.QuantileTransport
import Probability.LatticeSurface.Convexity.QuantitativeTransport
import Probability.LatticeSurface.Convexity.RadialExposure
import Probability.LatticeSurface.Convexity.RetainedBody
import Probability.LatticeSurface.Convexity.RetainedCoordinates
import Probability.LatticeSurface.Convexity.RetainedShell
import Probability.LatticeSurface.Convexity.SliceDensity
import Probability.LatticeSurface.Convexity.SliceGeometry
import Probability.LatticeSurface.Convexity.SliceMoments
import Probability.LatticeSurface.Convexity.SoftThreshold
import Probability.LatticeSurface.Convexity.WeightedHolder
import Probability.LatticeSurface.Convexity.WeightedPrekopa
import Probability.LatticeSurface.Dynamics.DisplacementInequality
import Probability.LatticeSurface.Geometry.BlockAnalytic
import Probability.LatticeSurface.Geometry.BlockEdgeGeometry
import Probability.LatticeSurface.Geometry.BlockFacetGeometry
import Probability.LatticeSurface.Geometry.BlockGeometry
import Probability.LatticeSurface.Geometry.BlockRadial
import Probability.LatticeSurface.Geometry.BlockTelescope
import Probability.LatticeSurface.Geometry.BlockVolume
import Probability.LatticeSurface.Geometry.CapCentral
import Probability.LatticeSurface.Geometry.CapCompact
import Probability.LatticeSurface.Geometry.CapContract
import Probability.LatticeSurface.Geometry.CapCoordinates
import Probability.LatticeSurface.Geometry.CapMatching
import Probability.LatticeSurface.Geometry.CapOrient
import Probability.LatticeSurface.Geometry.CapReflection
import Probability.LatticeSurface.Geometry.CapSmall
import Probability.LatticeSurface.Geometry.CapSplit
import Probability.LatticeSurface.Geometry.CapUnpin
import Probability.LatticeSurface.Geometry.CapWeld
import Probability.LatticeSurface.Geometry.EdgeCoordinates
import Probability.LatticeSurface.Geometry.FacetBody
import Probability.LatticeSurface.Geometry.FacetExposure
import Probability.LatticeSurface.Geometry.TriangularBlock
import Probability.LatticeSurface.Geometry.TriangularCover
import Probability.LatticeSurface.Geometry.TriangularGeometry
import Probability.LatticeSurface.Geometry.UniformFacet
import Probability.LatticeSurface.Moments.AverageCoercivity
import Probability.LatticeSurface.Moments.CoercivityEnergy
import Probability.LatticeSurface.Moments.ControlledGradients
import Probability.LatticeSurface.Moments.EnergyDeficits
import Probability.LatticeSurface.Moments.OrderedGradients
import Probability.LatticeSurface.Moments.ScaledEnergy

namespace OAI

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace TriangularLipschitz

end TriangularLipschitz

namespace FacetExposure

end FacetExposure

namespace TriangularLipschitz

end TriangularLipschitz

namespace TriangularLipschitz

end TriangularLipschitz

namespace TriangularLipschitz

end TriangularLipschitz

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace EdgeCoordinates

end EdgeCoordinates

namespace EdgeCoordinates

end EdgeCoordinates

namespace EdgeCoordinates

end EdgeCoordinates

namespace TriangularLipschitz

end TriangularLipschitz

namespace TriangularLipschitz

end TriangularLipschitz

namespace TriangularLipschitz

end TriangularLipschitz

open Set MeasureTheory Filter

open scoped Topology

noncomputable section

namespace FacetVolume

end FacetVolume

open Set MeasureTheory Filter

open scoped Topology

noncomputable section

namespace SliceTransport

end SliceTransport

namespace FacetVolume

end FacetVolume

namespace FacetVolume

end FacetVolume

namespace TriangularLipschitz

end TriangularLipschitz

open scoped BigOperators

namespace TriangularLipschitz

end TriangularLipschitz

namespace TriangularLipschitz

end TriangularLipschitz

open Set MeasureTheory Filter

open scoped Topology ENNReal

namespace ExtremalEdges

open scoped ENNReal

end ExtremalEdges

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*}

end ExtremalEdges

noncomputable section

namespace ExtremalEdges

open Finset

variable {V I : Type*} [Fintype V] [Fintype I]

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

variable {V I : Type*} [Fintype V] [Fintype I]

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

end ExtremalEdges

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

end SparseBlocks

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

end ExtremalEdges

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

noncomputable section

open scoped BigOperators

namespace SparsePaths

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparsePaths

noncomputable section

open scoped BigOperators

namespace SparseWitness

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseWitness

noncomputable section

open Set MeasureTheory

open scoped BigOperators

namespace SparseWitness

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseWitness

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

namespace SparseBlocks

open Filter

open scoped Topology

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable
attribute [local instance_reducible, local instance] Classical.typeDecidableEq

end SparseBlocks

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace ProductVolume

universe u v

variable {ι : Type u} [Fintype ι] {J : ι → Type v} [∀ i, Fintype (J i)]

end ProductVolume

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace SparseBlocks

end SparseBlocks

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

noncomputable section

open scoped BigOperators

namespace GridClosedLabels

end GridClosedLabels

namespace GridClosedLabels

end GridClosedLabels

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

open scoped BigOperators

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

open Classical

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

attribute [local instance] Classical.propDecidable

end SparseHoles

open scoped BigOperators

namespace SparseHoles

end SparseHoles

noncomputable section

open scoped BigOperators

namespace GridTrace

namespace NatGrid

end NatGrid

end GridTrace

namespace GridTrace.NatGrid

end GridTrace.NatGrid

namespace GridTrace.NatGrid

end GridTrace.NatGrid

namespace GridTrace.NatGrid

end GridTrace.NatGrid

noncomputable section

open scoped BigOperators

namespace GridTrace

end GridTrace

namespace GridTrace

end GridTrace

namespace GridTrace.NatGrid

end GridTrace.NatGrid

noncomputable section

open scoped BigOperators

namespace GridTrace

end GridTrace

namespace SparseHoles

end SparseHoles

namespace SparseHoles

attribute [local instance] Classical.propDecidable

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace GridTrace

end GridTrace

namespace GridTrace

end GridTrace

namespace GridTrace

end GridTrace

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

namespace SparseHoles

end SparseHoles

open Set MeasureTheory

namespace SparseClusters

variable {V : Type*} [Fintype V] [DecidableEq V]

end SparseClusters

namespace SparseClusters

variable {V : Type*} [Fintype V] [DecidableEq V]

end SparseClusters

namespace SparseHoles

open MeasureTheory

end SparseHoles

namespace SparseHoles

open MeasureTheory

attribute [local instance] Classical.propDecidable

end SparseHoles

namespace SparseHoles

open MeasureTheory

attribute [local instance] Classical.propDecidable

end SparseHoles

open MeasureTheory

open scoped NNReal ENNReal

namespace SparseHoles

end SparseHoles

namespace SparseHoles

open MeasureTheory

open scoped NNReal ENNReal

end SparseHoles

open MeasureTheory

open scoped NNReal ENNReal

namespace SparseHoles

end SparseHoles

open MeasureTheory

open scoped NNReal ENNReal

namespace SparseHoles

open MeasureTheory

open scoped NNReal ENNReal

end SparseHoles

namespace SparseHoles

open MeasureTheory

open scoped ENNReal NNReal

end SparseHoles

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace TriangularLipschitz

end TriangularLipschitz

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

noncomputable def actualBad (p : SparseBlocks.Parameters) (V : Finset Vertex) (h : V → ℝ) : Finset Vertex :=
  (ordinary p V).filter (SparseBlocks.bad p V h)

end RetainedShell

namespace SparseBlocks

open MeasureTheory

lemma measurableSet_bad (p : Parameters) (V : Finset Vertex) (z : Vertex) :
    MeasurableSet {h : V → ℝ | bad p V h z} := by
  unfold bad
  apply MeasurableSet.inter (MeasurableSet.const _)
  apply MeasurableSet.union
  · change MeasurableSet (Set.ofPred _)
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro x
    apply MeasurableSet.inter (MeasurableSet.const _)
    change MeasurableSet (Set.ofPred _)
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro y
    apply MeasurableSet.inter (MeasurableSet.const _)
    exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
      (((continuous_height V x).sub (continuous_height V y)).abs.measurable))
  · apply MeasurableSet.union
    · change MeasurableSet (Set.ofPred _)
      simp only [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro x
      apply MeasurableSet.inter (MeasurableSet.const _)
      change MeasurableSet (Set.ofPred _)
      simp only [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro y
      apply MeasurableSet.inter (MeasurableSet.const _)
      exact (MeasurableSet.const _).inter (measurableSet_lt measurable_const
        (((continuous_height V x).sub (continuous_height V y)).abs.measurable))
    · change MeasurableSet (Set.ofPred _)
      simp only [Set.ofPred_exists]
      apply MeasurableSet.iUnion
      intro i
      exact measurableSet_lt (((continuous_height V _).sub (continuous_height V _)).abs.measurable) measurable_const

end SparseBlocks

namespace RetainedShell

open TriangularLipschitz MeasureTheory

attribute [local instance] Classical.propDecidable

lemma measurable_actualBad (p : SparseBlocks.Parameters) (V : Finset Vertex) : Measurable (actualBad p V) := by
  rw [measurable_finset_iff]
  intro z
  apply measurableSet_setOfPred.mp
  change MeasurableSet {h : V → ℝ | z∈actualBad p V h}
  change MeasurableSet {h : V → ℝ | z∈(ordinary p V).filter (SparseBlocks.bad p V h)}
  simp only [Finset.mem_filter]
  exact (MeasurableSet.const _).inter (SparseBlocks.measurableSet_bad p V z)

lemma actualBad_subset (p : SparseBlocks.Parameters) (V : Finset Vertex) (h : V → ℝ) :
    actualBad p V h ⊆ ordinary p V := Finset.filter_subset _ _

lemma actualBad_sparse : ∃ p : SparseBlocks.Parameters,∀ V S : Finset Vertex,
    (SparseBlocks.law V) {h | S⊆actualBad p V h}≤(1/1024:ENNReal)^S.card := by
  obtain ⟨p,hp⟩ := SparseBlocks.zero_pinned_sparse (1/1024) (by norm_num) 0
  refine ⟨p,?_⟩
  intro V S
  have hs := hp V S
  let E := {h : V → ℝ | ∀ z∈S,SparseBlocks.thickBad p V h 0 z}
  have hsub : {h : V → ℝ | S⊆actualBad p V h}⊆E := by
    intro h hh z hz
    refine ⟨z,by simp,by simp,?_⟩
    exact (Finset.mem_filter.mp (hh hz)).2
  have hr : (SparseBlocks.law V).real E≤(1/1024:ℝ)^S.card := by
    rw [SparseBlocks.law_real_all]
    exact hs
  apply (measure_mono hsub).trans
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  simpa only [measureReal_def,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hr

lemma goodSite_not_bad (p : SparseBlocks.Parameters) (V : Finset Vertex) (h : V → ℝ)
    (lo hi z : Vertex) (hbox : ordinary p V⊆SparseHoles.box lo hi) (hz : z∈ordinary p V)
    (hg : SparseHoles.goodSite (SparseHoles.holes (actualBad p V h) lo hi) z) :
    ¬SparseBlocks.bad p V h z := by
  intro hb
  let B := actualBad p V h
  have hzB : z∈B := Finset.mem_filter.mpr ⟨hz,hb⟩
  let C := SparseHoles.badCluster B ⟨z,hzB⟩
  have hC : C∈SparseHoles.badClusters B := Finset.mem_image.mpr ⟨⟨z,hzB⟩,Finset.mem_univ _,rfl⟩
  obtain ⟨H,hH,hCH⟩ := SparseHoles.hull_subset_outer (SparseHoles.badClusters B) lo hi hC
  exact hg H hH (hCH (SparseHoles.subset_filled C lo hi ((SparseHoles.badCluster_subset B ⟨z,hzB⟩).trans ((actualBad_subset p V h).trans hbox)) (SparseHoles.badCluster_self B ⟨z,hzB⟩)))

end RetainedShell

end
end
end
end
end
end
end
end
end
end
end
end
end

end OAI
