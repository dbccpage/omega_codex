import Mathlib
import Probability.LatticeSurface.Coercivity.BadClusters
import Probability.LatticeSurface.Coercivity.ConnectedPin
import Probability.LatticeSurface.Coercivity.DenseSpread
import Probability.LatticeSurface.Coercivity.ExponentialTail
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
import Probability.LatticeSurface.Convexity.IntegralDeficit
import Probability.LatticeSurface.Convexity.IntegratedOverlap
import Probability.LatticeSurface.Convexity.InteriorQuantile
import Probability.LatticeSurface.Convexity.LinearConcentration
import Probability.LatticeSurface.Convexity.LinearCoordinates
import Probability.LatticeSurface.Convexity.MarginalBody
import Probability.LatticeSurface.Convexity.MarginalOverlap
import Probability.LatticeSurface.Convexity.PointwiseOverlap
import Probability.LatticeSurface.Convexity.PointwiseOverlapSupport
import Probability.LatticeSurface.Convexity.ProductDeficit
import Probability.LatticeSurface.Convexity.ProductVolume
import Probability.LatticeSurface.Convexity.QuantileCentroid
import Probability.LatticeSurface.Convexity.QuantileTransport
import Probability.LatticeSurface.Convexity.QuantitativeTransport
import Probability.LatticeSurface.Convexity.RadialExposure
import Probability.LatticeSurface.Convexity.RetainedBody
import Probability.LatticeSurface.Convexity.RetainedCoordinates
import Probability.LatticeSurface.Convexity.RetainedLaw
import Probability.LatticeSurface.Convexity.RetainedShell
import Probability.LatticeSurface.Convexity.ShellEndpoints
import Probability.LatticeSurface.Convexity.ShellRegularity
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

namespace BoundedData

open MeasureTheory ExtremalEdges Set

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V]

lemma compact_body (G : SimpleGraph V) (hc : G.Connected) (pins : Set V) (hp : pins.Nonempty)
    (b : V → ℝ) : IsCompact (conditionalBody G pins b) := by
  classical
  obtain ⟨p,hp⟩ := hp
  let path (x : V) : G.Walk x p := Classical.choice (hc x p)
  let R (x : Free pins) : ℝ := |b p|+(path x).length
  apply isCompact_Icc.of_isClosed_subset (closed_conditionalBody G pins b) (s := Icc (-R) R)
  intro h hh
  have hb (x : Free pins) : |h x|≤R x := by
    have hbnd := bound_along_walk G (restore pins b h) hh (path x)
    have hx : restore pins b h x=h x := by simp [restore,x.property]
    have hp' : restore pins b h p=b p := by simp [restore,hp]
    rw [hx,hp'] at hbnd
    have ht : |h x|≤|h x-b p|+|b p| := by simpa only [sub_add_cancel] using abs_add_le (h x-b p) (b p)
    dsimp [R]
    linarith
  exact ⟨fun x => (abs_le.mp (hb x)).1,fun x => (abs_le.mp (hb x)).2⟩

lemma neighbor_nonempty (G : SimpleGraph V) (hc : G.Connected) (pins : Set V) (hp : pins.Nonempty)
    (x : Free pins) : (G.neighborFinset x).Nonempty := by
  classical
  obtain ⟨p,hp⟩ := hp
  have hxp : (x:V)≠p := fun h => x.property (h ▸ hp)
  obtain ⟨w⟩ := hc x p
  cases w with
  | nil => exact (hxp rfl).elim
  | cons hxy w => exact ⟨_,by simpa using hxy⟩

noncomputable def lower (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty)
    (b : V → ℝ) (h : Free pins → ℝ) (x : Free pins) : ℝ :=
  (G.neighborFinset x).sup' (hn x) (fun y => restore pins b h y-1)

noncomputable def upper (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty)
    (b : V → ℝ) (h : Free pins → ℝ) (x : Free pins) : ℝ :=
  (G.neighborFinset x).inf' (hn x) (fun y => restore pins b h y+1)

lemma continuous_lower (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ) (x : Free pins) :
    Continuous (fun h => lower G pins hn b h x) := by
  unfold lower
  exact Continuous.finset_sup'_apply _ (fun y hy => (continuous_restore pins b y).sub continuous_const)

lemma continuous_upper (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ) (x : Free pins) :
    Continuous (fun h => upper G pins hn b h x) := by
  unfold upper
  exact Continuous.finset_inf'_apply _ (fun y hy => (continuous_restore pins b y).add continuous_const)

lemma lower_le (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ)
    (h : Free pins → ℝ) (hh : h∈conditionalBody G pins b) (x : Free pins) : lower G pins hn b h x≤h x := by
  apply Finset.sup'_le
  intro y hy
  have hb := (abs_le.mp (hh y x (by simpa [SimpleGraph.adj_comm] using hy))).2
  simpa [restore,x.property] using (show restore pins b h y-1≤restore pins b h x by linarith)

lemma le_upper (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ)
    (h : Free pins → ℝ) (hh : h∈conditionalBody G pins b) (x : Free pins) : h x≤upper G pins hn b h x := by
  apply Finset.le_inf'
  intro y hy
  have hb := (abs_le.mp (hh x y (by simpa using hy))).2
  simpa [restore,x.property] using (show restore pins b h x≤restore pins b h y+1 by linarith)

omit [Fintype V] in
lemma restore_update (pins : Set V) (b : V → ℝ) (h : Free pins → ℝ) (x : Free pins) (t : ℝ) (y : V) :
    restore pins b (Function.update h x t) y=if y=x then t else restore pins b h y := by
  classical
  by_cases hy : y=(x:V)
  · subst y
    simp [restore,x.property]
  · by_cases hp : y∈pins
    · simp [restore,hp,hy]
    · have hne : (⟨y,hp⟩:Free pins)≠x := fun he => hy (congrArg Subtype.val he)
      simp [restore,hp,hy,Function.update_of_ne hne]

lemma update_body (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ)
    (h : Free pins → ℝ) (hh : h∈conditionalBody G pins b) (x : Free pins) (t : ℝ)
    (ht : lower G pins hn b h x≤t ∧ t≤upper G pins hn b h x) :
    Function.update h x t∈conditionalBody G pins b := by
  classical
  have ha (y : V) (hy : G.Adj x y) : |t-restore pins b h y|≤1 := by
    have hl := (Finset.le_sup' (s := G.neighborFinset x) (f := fun y => restore pins b h y-1) (by simpa using hy)).trans ht.1
    have hu := ht.2.trans (Finset.inf'_le (s := G.neighborFinset x) (f := fun y => restore pins b h y+1) (by simpa using hy))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro y z hyz
  rw [restore_update,restore_update]
  by_cases hy : y=(x:V)
  · subst y
    have hz : z≠(x:V) := hyz.ne.symm
    simpa [hz] using ha z hyz
  · by_cases hz : z=(x:V)
    · subst z
      simpa [hy,abs_sub_comm] using ha y hyz.symm
    · simpa [hy,hz] using hh y z hyz

noncomputable def update (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ)
    (x : Free pins) (h : Free pins → ℝ) (t : ℝ) : Free pins → ℝ :=
  Function.update h x ((1-t)*lower G pins hn b h x+t*upper G pins hn b h x)

lemma update_mem (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ)
    (x : Free pins) (h : Free pins → ℝ) (hh : h∈conditionalBody G pins b)
    {t : ℝ} (ht : t∈Icc 0 1) : update G pins hn b x h t∈conditionalBody G pins b := by
  apply update_body G pins hn b h hh x
  have hl := lower_le G pins hn b h hh x
  have hu := le_upper G pins hn b h hh x
  constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr (hl.trans hu)),mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hl.trans hu))]

lemma ascending_comparison (G : SimpleGraph V) (pins : Set V) (f g : V → ℝ)
    {bound : ℝ} (hpin : ∀ x∈pins,f x-g x≤bound) (hg : ∀ x y,G.Adj x y → |g x-g y|≤1)
    (hasc : ∀ x∉pins,∃ y,G.Adj x y ∧ f y=f x+1) : ∀ x,f x-g x≤bound := by
  classical
  intro x
  by_contra hx
  let S := Finset.univ.filter (fun x => bound<f x-g x)
  have hxS : x∈S := by simp [S];exact lt_of_not_ge hx
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image S f ⟨x,hxS⟩
  have hz' : bound<f z-g z := (Finset.mem_filter.mp hz).2
  have hzpin : z∉pins := fun hp => (not_lt_of_ge (hpin z hp)) hz'
  obtain ⟨y,hzy,hy⟩ := hasc z hzpin
  have hg' := (abs_le.mp (hg y z hzy.symm)).2
  have hyS : y∈S := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and];linarith
  have := hmax y hyS
  linarith

lemma lower_fixed_comparison (G : SimpleGraph V) (pins : Set V) (hn : ∀ x : Free pins,(G.neighborFinset x).Nonempty) (b : V → ℝ) (B : ℝ)
    (hb : ∀ x∈pins,|b x|≤B) (h k : Free pins → ℝ)
    (hh : h∈conditionalBody G pins b) (hk : k∈conditionalBody G pins (fun _ => 0))
    (hf : ∀ x,lower G pins hn b h x=h x) (hg : ∀ x,lower G pins hn (fun _ => 0) k x=k x) :
    ∀ x,|restore pins b h x-restore pins (fun _ => 0) k x|≤B := by
  have asc (b : V → ℝ) (h : Free pins → ℝ) (he : ∀ x,lower G pins hn b h x=h x)
      (x : V) (hx : x∉pins) : ∃ y,G.Adj x y ∧ restore pins b h y=restore pins b h x+1 := by
    obtain ⟨y,hy,hval⟩ := Finset.exists_mem_eq_sup' (hn ⟨x,hx⟩) (fun y => restore pins b h y-1)
    refine ⟨y,by simpa using hy,?_⟩
    have hf' := he ⟨x,hx⟩
    change (G.neighborFinset x).sup' _ _=h ⟨x,hx⟩ at hf'
    rw [hval] at hf'
    have hxv : restore pins b h x=h ⟨x,hx⟩ := by simp [restore,hx]
    rw [hxv]
    linarith
  have hupper := ascending_comparison G pins (restore pins b h) (restore pins (fun _ => 0) k)
    (fun x hx => by simpa [restore,hx] using (abs_le.mp (hb x hx)).2) hk (asc b h hf)
  have hlower := ascending_comparison G pins (restore pins (fun _ => 0) k) (restore pins b h)
    (fun x hx => by simpa [restore,hx] using (show -b x≤B by linarith [(abs_le.mp (hb x hx)).1])) hh (asc _ k hg)
  intro x
  exact abs_le.mpr ⟨by linarith [hlower x],hupper x⟩

end BoundedData

end OAI
