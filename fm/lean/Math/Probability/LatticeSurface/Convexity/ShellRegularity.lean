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
import Probability.LatticeSurface.Convexity.Concentration
import Probability.LatticeSurface.Convexity.CubePrekopa
import Probability.LatticeSurface.Convexity.DensityOverlap
import Probability.LatticeSurface.Convexity.DensityPrekopa
import Probability.LatticeSurface.Convexity.EvenIntegral
import Probability.LatticeSurface.Convexity.FacetDeficitAnalytic
import Probability.LatticeSurface.Convexity.FacetQuantile
import Probability.LatticeSurface.Convexity.GeneralMarginal
import Probability.LatticeSurface.Convexity.GeneralMarginalFin
import Probability.LatticeSurface.Convexity.GradientWindows
import Probability.LatticeSurface.Convexity.InteriorQuantile
import Probability.LatticeSurface.Convexity.LinearConcentration
import Probability.LatticeSurface.Convexity.MarginalBody
import Probability.LatticeSurface.Convexity.MarginalOverlap
import Probability.LatticeSurface.Convexity.ProductDeficit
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
import Probability.LatticeSurface.Convexity.Survival
import Probability.LatticeSurface.Convexity.USCEnvelope
import Probability.LatticeSurface.Convexity.USCGlobal
import Probability.LatticeSurface.Convexity.USCMarginal
import Probability.LatticeSurface.Convexity.USCPrekopa
import Probability.LatticeSurface.Convexity.USCProduct
import Probability.LatticeSurface.Convexity.Unimodal
import Probability.LatticeSurface.Convexity.WeightedHolder
import Probability.LatticeSurface.Convexity.WeightedPrekopa
import Probability.LatticeSurface.Dynamics.CompactOverlap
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
import Probability.LatticeSurface.Moments.ActualCoercivity
import Probability.LatticeSurface.Moments.ActualCoercivitySupport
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
