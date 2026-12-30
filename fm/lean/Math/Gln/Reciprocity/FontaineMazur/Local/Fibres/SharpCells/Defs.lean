import Gln.Reciprocity.FontaineMazur.Local.Fibres.PlaceSums
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}

structure IsMarkValue (u₀ M : ℝ) (y : RealFiltration G.Sub) : Prop where
  mean_eq : y.mean = 0
  approx : ∀ R ≥ (1 : ℝ), ∃ y', dist y y' ≤ R⁻¹ ∧ y'.IsBounded (M * R) ∧ HtLE y' (M * R * exp u₀)

variable (g) in
structure IsStepMarking (u₀ M : ℝ) (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) : Prop where
  mem_strip : ∀ {w}, z w ≠ 0 → w ∈ strip (u₀ - M) u₀
  value : ∀ w, IsMarkValue u₀ M (z w)
  thin : ∀ r ∈ Ioc (0 : ℝ) 1, volume {w | ∃ w', g.dist w w' ≤ r ∧ z w' ≠ z w} ≤ .ofReal (M * r)

namespace Sites

variable (T : Sites K Λ)

def simpleCentre (w : T.Place → ℝ) (x : SimpleFunc T.Place (RealFiltration G.Sub)) : RealFiltration G.Sub :=
  barycentre x.range (fun a => T.chart ((x ⁻¹' {a}).indicator w)) id

def stepData (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (X : Pt K) : SimpleFunc T.Place (RealFiltration G.Sub) :=
  z.comp (fun v => (T.frob v)⁻¹ * X) (T.measurable_frob_inv_mul.comp (f := fun v => (X, v)) (by fun_prop))

@[simp] theorem stepData_apply (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (X : Pt K) (v : T.Place) :
    T.stepData z X v = z ((T.frob v)⁻¹ * X) := rfl

def stepEta (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (X : Pt K) : RealFiltration G.Sub :=
  X.freq⁻¹.toNNReal • T.simpleCentre ({v | T.stepData z X v ≠ 0}.indicator fun v => X.freq / T.prime v) (T.stepData z X)

def AgreesOn (δ : T.Place → ℝ) (h : RealFiltration G.Sub) (y : T.Place → RealFiltration G.Sub) (ε : ℝ) : Prop :=
  ∃ (s : Finset T.Place) (B : T.Place → Set T.Place), (s : Set T.Place).PairwiseDisjoint B ∧
    (1 - ε) * ∫ v, δ v ≤ ∑ i ∈ s, ∫ v in B i, δ v ∧ ∀ i ∈ s, MeasurableSet (B i) ∧ i ∈ B i ∧
      (∀ v ∈ B i, 0 < δ v ∧ dist (y i) (y v) ≤ ε) ∧ defect (T.chart ((B i).indicator δ)) h (y i) ≤ ε * ∫ v in B i, δ v

end Sites

structure IsAmple (Z : Set (Pt K)) (X₀ ω : ℝ) : Prop where
  measurableSet : MeasurableSet Z
  eventually_mem : ∀ᶠ X in comap Pt.u atTop, X ∈ Z
  volume_le : ∀ {u}, X₀ ≤ exp u → volume (strip u (u + 1) \ Z) ≤ .ofReal ω

structure IsSmoothing (T : Sites K Λ) (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (z' : Marking G g) (Z : Set (Pt K))
    (u₀ M : ℝ) : Prop where
  high_eq : z'.high = u₀
  hasSize : z'.HasSize (M ^ 200)
  isBounded : ∀ X, (z'.eta T X).IsBounded (M ^ 12)
  isAmple : IsAmple Z (M ^ 640 * exp u₀) (M⁻¹ ^ 40)
  dist_le : ∀ X ∈ Z, dist ((z'.eta T X).translate (-z'.mean)) (T.stepEta z X) ≤ M⁻¹ ^ 6
  mean_le : ∀ X ∈ Z, |(z'.eta T X).mean - z'.mean| ≤ M⁻¹ ^ 19

end FontaineMazurTheory.Local
