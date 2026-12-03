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
