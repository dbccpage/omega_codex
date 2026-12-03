import Mathlib
import probability.lattice_surface.coercivity.BadClusters
import probability.lattice_surface.coercivity.ConnectedPin
import probability.lattice_surface.coercivity.DenseSpread
import probability.lattice_surface.coercivity.FilledHull
import probability.lattice_surface.coercivity.GridClosedLabels
import probability.lattice_surface.coercivity.GridSpreadTrace
import probability.lattice_surface.coercivity.GridTrace
import probability.lattice_surface.coercivity.GridTraceAnalytic
import probability.lattice_surface.coercivity.GridTraceGeometry
import probability.lattice_surface.coercivity.GridTraceKernel
import probability.lattice_surface.coercivity.GridTraceMain
import probability.lattice_surface.coercivity.GridTraceScale
import probability.lattice_surface.coercivity.GridTraceTelescope
import probability.lattice_surface.coercivity.HoleEdges
import probability.lattice_surface.coercivity.HoleExtension
import probability.lattice_surface.coercivity.HoleGeometry
import probability.lattice_surface.coercivity.HoleGoodEvent
import probability.lattice_surface.coercivity.HoleIncident
import probability.lattice_surface.coercivity.HoleLocal
import probability.lattice_surface.coercivity.HoleMoments
import probability.lattice_surface.coercivity.HolePointwise
import probability.lattice_surface.coercivity.HoleSize
import probability.lattice_surface.coercivity.HoleStar
import probability.lattice_surface.coercivity.HoleTail
import probability.lattice_surface.coercivity.HullMore
import probability.lattice_surface.coercivity.HullRims
import probability.lattice_surface.coercivity.MomentBuffer
import probability.lattice_surface.coercivity.MomentMarkov
import probability.lattice_surface.coercivity.NaturalTailMoments
import probability.lattice_surface.coercivity.OuterHulls
import probability.lattice_surface.coercivity.PinSpread
import probability.lattice_surface.coercivity.SparseAmbient
import probability.lattice_surface.coercivity.SparseClusters
import probability.lattice_surface.coercivity.SparseColor
import probability.lattice_surface.coercivity.SparseEntropy
import probability.lattice_surface.coercivity.SparseGeodesic
import probability.lattice_surface.coercivity.SparseGeometry
import probability.lattice_surface.coercivity.SparseGradients
import probability.lattice_surface.coercivity.SparseModel
import probability.lattice_surface.coercivity.SparseParameters
import probability.lattice_surface.coercivity.SparsePaths
import probability.lattice_surface.coercivity.SparseProb
import probability.lattice_surface.coercivity.SparseSeparated
import probability.lattice_surface.coercivity.SparseWitnessModel
import probability.lattice_surface.coercivity.ThreeEvents
import probability.lattice_surface.coercivity.TraceCoercivity
import probability.lattice_surface.coercivity.ZeroPinnedSparse
import probability.lattice_surface.convexity.BoundedBase
import probability.lattice_surface.convexity.BrunnMinkowski
import probability.lattice_surface.convexity.Concentration
import probability.lattice_surface.convexity.CubePrekopa
import probability.lattice_surface.convexity.DensityOverlap
import probability.lattice_surface.convexity.DensityPrekopa
import probability.lattice_surface.convexity.EvenIntegral
import probability.lattice_surface.convexity.FacetDeficitAnalytic
import probability.lattice_surface.convexity.FacetQuantile
import probability.lattice_surface.convexity.GeneralMarginal
import probability.lattice_surface.convexity.GeneralMarginalFin
import probability.lattice_surface.convexity.GradientWindows
import probability.lattice_surface.convexity.InteriorQuantile
import probability.lattice_surface.convexity.LinearConcentration
import probability.lattice_surface.convexity.MarginalBody
import probability.lattice_surface.convexity.MarginalOverlap
import probability.lattice_surface.convexity.ProductDeficit
import probability.lattice_surface.convexity.ProductVolume
import probability.lattice_surface.convexity.QuantileCentroid
import probability.lattice_surface.convexity.QuantileTransport
import probability.lattice_surface.convexity.QuantitativeTransport
import probability.lattice_surface.convexity.RadialExposure
import probability.lattice_surface.convexity.RetainedBody
import probability.lattice_surface.convexity.RetainedCoordinates
import probability.lattice_surface.convexity.RetainedShell
import probability.lattice_surface.convexity.SliceDensity
import probability.lattice_surface.convexity.SliceGeometry
import probability.lattice_surface.convexity.SliceMoments
import probability.lattice_surface.convexity.SoftThreshold
import probability.lattice_surface.convexity.Survival
import probability.lattice_surface.convexity.USCEnvelope
import probability.lattice_surface.convexity.USCGlobal
import probability.lattice_surface.convexity.USCMarginal
import probability.lattice_surface.convexity.USCPrekopa
import probability.lattice_surface.convexity.USCProduct
import probability.lattice_surface.convexity.Unimodal
import probability.lattice_surface.convexity.WeightedHolder
import probability.lattice_surface.convexity.WeightedPrekopa
import probability.lattice_surface.dynamics.CompactOverlap
import probability.lattice_surface.dynamics.DisplacementInequality
import probability.lattice_surface.geometry.BlockAnalytic
import probability.lattice_surface.geometry.BlockEdgeGeometry
import probability.lattice_surface.geometry.BlockFacetGeometry
import probability.lattice_surface.geometry.BlockGeometry
import probability.lattice_surface.geometry.BlockRadial
import probability.lattice_surface.geometry.BlockTelescope
import probability.lattice_surface.geometry.BlockVolume
import probability.lattice_surface.geometry.CapCentral
import probability.lattice_surface.geometry.CapCompact
import probability.lattice_surface.geometry.CapContract
import probability.lattice_surface.geometry.CapCoordinates
import probability.lattice_surface.geometry.CapMatching
import probability.lattice_surface.geometry.CapOrient
import probability.lattice_surface.geometry.CapReflection
import probability.lattice_surface.geometry.CapSmall
import probability.lattice_surface.geometry.CapSplit
import probability.lattice_surface.geometry.CapUnpin
import probability.lattice_surface.geometry.CapWeld
import probability.lattice_surface.geometry.EdgeCoordinates
import probability.lattice_surface.geometry.FacetBody
import probability.lattice_surface.geometry.FacetExposure
import probability.lattice_surface.geometry.TriangularBlock
import probability.lattice_surface.geometry.TriangularCover
import probability.lattice_surface.geometry.TriangularGeometry
import probability.lattice_surface.geometry.UniformFacet
import probability.lattice_surface.moments.ActualCoercivity
import probability.lattice_surface.moments.ActualCoercivitySupport
import probability.lattice_surface.moments.AverageCoercivity
import probability.lattice_surface.moments.CoercivityEnergy
import probability.lattice_surface.moments.ControlledGradients
import probability.lattice_surface.moments.EnergyDeficits
import probability.lattice_surface.moments.OrderedGradients
import probability.lattice_surface.moments.ScaledEnergy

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

local instance shellRegularityMatchingDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end ExtremalEdges

namespace ExtremalEdges

attribute [local instance] Classical.propDecidable

local instance shellRegularityCapDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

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

local instance shellRegularityBlocksModelDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseBlocks

noncomputable section

open scoped BigOperators

namespace SparsePaths

attribute [local instance] Classical.propDecidable

local instance shellRegularityPathsDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparsePaths

noncomputable section

open scoped BigOperators

namespace SparseWitness

attribute [local instance] Classical.propDecidable

local instance shellRegularityWitnessModelDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseWitness

noncomputable section

open Set MeasureTheory

open scoped BigOperators

namespace SparseWitness

attribute [local instance] Classical.propDecidable

local instance shellRegularityWitnessDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseWitness

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

local instance shellRegularityBlocksSeparatedDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

local instance shellRegularityBlocksGradientsDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseBlocks

namespace SparseBlocks

open Filter

open scoped Topology

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

local instance shellRegularityBlocksGeometryDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

local instance shellRegularityBlocksAmbientDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

end SparseBlocks

namespace SparseBlocks

attribute [local instance] Classical.propDecidable

local instance shellRegularityBlocksGeodesicDecidableEq (carrier : Sort*) : DecidableEq carrier :=
  Classical.typeDecidableEq carrier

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

end RetainedShell

namespace SparseBlocks

open MeasureTheory

end SparseBlocks

namespace RetainedShell

open TriangularLipschitz MeasureTheory

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

end RetainedShell

namespace RetainedShell

open TriangularLipschitz MeasureTheory

end RetainedShell

open Set Filter

open scoped Topology NNReal

namespace USCEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end USCEnvelope

namespace FacetVolume

end FacetVolume

namespace FacetVolume

end FacetVolume

namespace FacetVolume

end FacetVolume

open Set Filter

open scoped Topology

noncomputable section

namespace Overlap

end Overlap

namespace USCEnvelope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end USCEnvelope

namespace FacetVolume

end FacetVolume

namespace FacetVolume

end FacetVolume

namespace Density

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

end Density

namespace FacetVolume

end FacetVolume

namespace Overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

end Overlap

namespace FacetVolume

end FacetVolume

namespace Density

open FacetVolume

end Density

namespace Density

end Density

namespace Density

end Density

namespace Density

end Density

namespace FacetVolume

end FacetVolume

namespace FacetVolume

end FacetVolume

namespace RetainedDensity

end RetainedDensity

namespace RetainedDensity

open MeasureTheory

end RetainedDensity

namespace FacetVolume

end FacetVolume

namespace RetainedDensity

open MeasureTheory

end RetainedDensity

open scoped NNReal ENNReal

namespace Density

open MeasureTheory

end Density

namespace RetainedDensity

end RetainedDensity

namespace RetainedShell

open TriangularLipschitz MeasureTheory

theorem shell_regularity {L : ℕ} (hL : 0<L) (V J : Finset Vertex)
    (hf : ∀ z∈J,∀ x∈box L,base L z+x∈V) :
    UpperSemicontinuous (realDensity L V J) ∧ (∀ s,0≤realDensity L V J s) ∧
    Density.LogConcave (realDensity L V J) ∧
    (∀ s,realDensity L V J (-s)=realDensity L V J s) ∧
    (∃ R : ℝ,0<R ∧ ∀ s,R<‖s‖ → realDensity L V J s=0) ∧
    (∫ s,realDensity L V J s)=volume.real (SparseBlocks.body V) := by
  classical
  let H := retainedBody hL V J hf
  have hH := compact_retainedBody hL V J hf
  have hHm : MeasurableSet H := (split hL V J hf).symm.measurable (SparseBlocks.closed_body V).measurableSet
  have hi (s : retained L V J → ℝ) : realDensity L V J s=RetainedDensity.marginal H s := by
    have he : Prod.mk s ⁻¹' H=fiber L V J s := by
      ext a;exact body_fiber hL V J hf s a
    have hm : MeasurableSet (fiber L V J s) := by
      rw [← he];exact hHm.preimage (measurable_const.prodMk measurable_id)
    have heI : (fun a => H.indicator (fun _ => (1:ℝ)) (s,a))=
        (fiber L V J s).indicator (fun _ => (1:ℝ)) := by
      funext a
      by_cases ha : a∈fiber L V J s
      · have hh : (s,a)∈H := by change a∈Prod.mk s ⁻¹' H;rw [he];exact ha
        rw [Set.indicator_of_mem hh,Set.indicator_of_mem ha]
      · have hh : (s,a)∉H := by change a∉Prod.mk s ⁻¹' H;rw [he];exact ha
        rw [Set.indicator_of_notMem hh,Set.indicator_of_notMem ha]
    unfold RetainedDensity.marginal
    rw [heI]
    exact (integral_indicator_one hm).symm
  obtain ⟨hu,h0,hl,he,hR,hmass⟩ := RetainedDensity.compact_convex_marginal_general H hH
    (convex_retainedBody hL V J hf) (neg_retainedBody hL V J hf)
  have hfun : realDensity L V J=RetainedDensity.marginal H := funext hi
  rw [hfun]
  refine ⟨hu,h0,hl,he,hR,?_⟩
  rw [hmass]
  change (volume H).toReal=(volume (SparseBlocks.body V)).toReal
  have hh := (preserving_split hL V J hf).measure_preimage_emb
    (split hL V J hf).measurableEmbedding H
  have hp : (split hL V J hf) ⁻¹' H=SparseBlocks.body V := by
    ext h
    change (split hL V J hf).symm (split hL V J hf h)∈SparseBlocks.body V ↔ h∈SparseBlocks.body V
    simp
  rw [hp] at hh
  rw [hh]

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
end

end OAI
