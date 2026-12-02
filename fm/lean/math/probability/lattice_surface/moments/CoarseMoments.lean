import Mathlib
import probability.lattice_surface.coercivity.BadClusters
import probability.lattice_surface.coercivity.ConnectedPin
import probability.lattice_surface.coercivity.DenseSpread
import probability.lattice_surface.coercivity.ExponentialTail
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
import probability.lattice_surface.convexity.IntegralDeficit
import probability.lattice_surface.convexity.IntegratedOverlap
import probability.lattice_surface.convexity.InteriorQuantile
import probability.lattice_surface.convexity.LinearConcentration
import probability.lattice_surface.convexity.LinearCoordinates
import probability.lattice_surface.convexity.MarginalBody
import probability.lattice_surface.convexity.MarginalOverlap
import probability.lattice_surface.convexity.PointwiseOverlap
import probability.lattice_surface.convexity.PointwiseOverlapSupport
import probability.lattice_surface.convexity.ProductDeficit
import probability.lattice_surface.convexity.ProductVolume
import probability.lattice_surface.convexity.QuantileCentroid
import probability.lattice_surface.convexity.QuantileTransport
import probability.lattice_surface.convexity.QuantitativeTransport
import probability.lattice_surface.convexity.RadialExposure
import probability.lattice_surface.convexity.RetainedBody
import probability.lattice_surface.convexity.RetainedCoordinates
import probability.lattice_surface.convexity.RetainedLaw
import probability.lattice_surface.convexity.RetainedShell
import probability.lattice_surface.convexity.ShellEndpoints
import probability.lattice_surface.convexity.ShellRegularity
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

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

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

end RetainedShell

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace Density

end Density

namespace RetainedShell

open TriangularLipschitz

attribute [local instance] Classical.propDecidable

end RetainedShell

namespace RetainedShell

open TriangularLipschitz MeasureTheory

end RetainedShell

namespace RetainedShell

open TriangularLipschitz MeasureTheory

end RetainedShell

namespace Density

open MeasureTheory Set

end Density

namespace RetainedShell

open TriangularLipschitz MeasureTheory Set

end RetainedShell

namespace RetainedShell

open TriangularLipschitz MeasureTheory

end RetainedShell

open scoped ENNReal NNReal

open MeasureTheory Measure

namespace Overlap

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

end Overlap

open scoped ENNReal NNReal

open MeasureTheory Set

open MeasureTheory Set

open scoped NNReal ENNReal

noncomputable section

namespace RetainedShell

open TriangularLipschitz MeasureTheory

theorem actual_coarse_moments (C R : ℝ) (hC : 1≤C) (hR : 1≤R) :
    ∃ p : SparseBlocks.Parameters,∃ a : ℝ,0<a ∧ ∃ M : ℝ≥0,
    ∀ (V : Finset Vertex) (N : ℕ),1≤N → ∀ (w : Vertex → ℝ) (P : Finset Vertex),
    (∑ z∈GridTrace.square N,|w z|)≤C →
    (∀ z∈GridTrace.square N,|w z|≤C/(N:ℝ)^2) → P⊆GridTrace.square N →
    (∀ z∈P,z∉ordinary p V) →
    ((∑ z∈GridTrace.square N,w z)=0 ∨
      ((SparseHoles.star.induce (P:Set Vertex)).Connected ∧ (N:ℝ)≤R*(SparseHoles.diameter P:ℝ))) →
    ∀ lo hi : Vertex,ordinary p V⊆SparseHoles.box lo hi →
    (∫⁻ h,ENNReal.ofReal (Real.exp (a*|coarseFunctional p.L V (ordinary p V) N w
      (split (SparseBlocks.L_pos p) V (ordinary p V) (ordinary_free p V) h).1|)) ∂SparseBlocks.law V)≤M := by
  classical
  obtain ⟨p,T,hT,hdef⟩ := actual_integrated_overlap C R hC hR
  let ρ := (1-Real.exp (-1))/2
  have he : Real.exp (-1)<1 := by rw [← Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  have hρ : 0<ρ := by dsimp [ρ];linarith
  have hρ1 : ρ<1 := by dsimp [ρ];linarith [Real.exp_pos (-1)]
  obtain ⟨a,ha,M,hM⟩ := geometric_exponential_moment hT (by linarith : 0≤1-ρ) (by linarith : 1-ρ<1)
  refine ⟨p,a,ha,M,?_⟩
  intro V N hN w P hw hw' hP hP' hanchor lo hi hbox
  let J := ordinary p V
  let d := realDensity p.L V J
  let l := coarseFunctional p.L V J N w
  let F := fun h => (split (SparseBlocks.L_pos p) V J (ordinary_free p V) h).1
  have hF : Measurable F := measurable_fst.comp (split (SparseBlocks.L_pos p) V J (ordinary_free p V)).measurable
  obtain ⟨hdu,hd0,hdl,hde,⟨S,hS,hdK⟩,hdM⟩ := shell_regularity (SparseBlocks.L_pos p) V J (ordinary_free p V)
  have hZ : 0<volume.real (SparseBlocks.body V) :=
    ENNReal.toReal_pos (SparseBlocks.volume_body_positive V).ne' (SparseBlocks.volume_body_finite V)
  have hmass : 0<∫ x,d x := by rw [hdM];exact hZ
  have hdef' : (∫ x,Overlap.overlap d l T S x)≤(1-ρ)*(∫ x,d x) := by
    rw [hdM]
    exact hdef V N hN w P hw hw' hP hP' hanchor lo hi hbox S
  have htail := linear_overlap_geometric_tail l hS hT hρ hρ1 hdu hd0 hdK hde hdl hmass hdef'
  have htail' (j : ℕ) : SparseBlocks.law V {h | (j:ℝ)*T≤|l (F h)|}≤ENNReal.ofReal (1-ρ)^j*SparseBlocks.law V Set.univ := by
    have hBm : MeasurableSet {s | (j:ℝ)*T≤|l s|} :=
      (isClosed_le continuous_const l.continuous.abs).measurableSet
    have hreal := retained_law_real (SparseBlocks.L_pos p) V J (ordinary_free p V) hBm
    have hr : (SparseBlocks.law V).real {h | (j:ℝ)*T≤|l (F h)|}≤(1-ρ)^j := by
      change (SparseBlocks.law V).real ((fun h => (split (SparseBlocks.L_pos p) V J (ordinary_free p V) h).1) ⁻¹' {s | (j:ℝ)*T≤|l s|})≤_
      rw [hreal]
      apply (div_le_iff₀ hZ).mpr
      simpa only [hdM] using htail j
    rw [measure_univ,mul_one,← ENNReal.ofReal_pow (by linarith : 0≤1-ρ)]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (SparseBlocks.law V) _)]
    exact ENNReal.ofReal_le_ofReal hr
  have hm := hM (SparseBlocks.law V) (fun h => l (F h)) (l.continuous.measurable.comp hF) htail'
  simpa only [measure_univ,mul_one] using hm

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
end

end OAI
