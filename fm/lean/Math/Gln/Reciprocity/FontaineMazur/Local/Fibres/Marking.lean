import Gln.Reciprocity.FontaineMazur.Local.Fibres.GaugeCurves
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}

def strip (a b : ℝ) : Set (Pt K) := {x | x.u ∈ Icc a b}

def Sites.markDepth (T : Sites K Λ) (D : Pt K → ℝ) (X : Pt K) : Λ := X.freq • T.chart (T.weight D X)

variable (G g) in
structure Marking where
  Cell : Type
  [fintype : Fintype Cell]
  divisor : Cell → Pt K → ℝ
  value : Cell → RealFiltration G.Sub
  isDivisor : ∀ i, g.IsDivisor (divisor i)
  disjoint : ∀ {i j}, i ≠ j → ∀ x, divisor i x = 0 ∨ divisor j x = 0
  low : ℝ
  high : ℝ
  low_le : low ≤ high
  mem_range : ∀ {i x}, divisor i x ≠ 0 → x.u ∈ Icc low high
  const_le : ∀ i, const (-1) ≤ value i
  le_const : ∀ i, value i ≤ const (-(1 / 3))
  room : ℝ
  room_pos : 0 < room
  admissible : ∀ i, Admissible room (divisor i)
  room_le : 12 * room ≤ ∑ i, ∫ x, divisor i x

namespace Marking

attribute [instance] fintype

variable (z : Marking G g) (T : Sites K Λ)

def lat (X : Pt K) : G.Lat := dataLat Finset.univ (fun i => T.markDepth (z.divisor i) X) z.value

def eta (X : Pt K) : RealFiltration G.Sub := X.freq⁻¹.toNNReal • (z.lat T X).hn

def mean : ℝ := ∑ i, (∫ x, z.divisor i x) * (z.value i).mean

def rangeDepth (X : Pt K) : Λ := T.markDepth ((strip (z.low - 1) (z.high + 1)).indicator 1) X

def span : ℝ := 10 * (z.high - z.low + 3)

structure HasOrder (τ A : ℝ) : Prop where
  nonneg : 0 ≤ τ
  lipschitz_nonneg : 0 ≤ A
  le : ∀ i x, z.divisor i x ≤ τ
  lipschitz : ∀ i, g.Lipschitz A (z.divisor i)

structure HasSize (M : ℝ) : Prop extends z.HasOrder M M where
  span_le : z.span ≤ M
  le_room : M⁻¹ ≤ z.room
  htLE : ∀ i, HtLE (z.value i) (M * exp z.high)

def Avoids (L : Pt K → ℝ) : Prop := ∀ i x, z.divisor i x = 0 ∨ L x = 0

def Clears (bad : Finset ℕ) (X : Pt K) : Prop := ∀ p ∈ bad, p * exp z.high < X.freq

def IsSections (S : (Pt K → ℝ) → G.Sub) (V : G.Sub) : Prop :=
  ∀ i, ∀ σ ∈ Icc (0 : ℝ) 1, V ≤ G.tensor.left (S (σ • z.divisor i)) ⊔ G.tensor.right ((z.value i).step (-σ))

def _root_.FontaineMazurTheory.Local.weightAbove (y : RealFiltration G.Sub) (c : ℝ) : ℝ := (y ⊔ const c).mean - c

def limitAbove (c : ℝ) : ℝ := limUnder (hyperfilter ℕ : Filter ℕ) fun n => weightAbove (z.eta T (.central n)) c

def IsFibre (bad : Finset ℕ) (x : Pt K) (h : RealFiltration G.Sub) (r X₀ δ ε κ : ℝ) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (A : ι → Set T.Place) (X : ι → Pt K), (s : Set ι).PairwiseDisjoint A →
    (∀ i ∈ s, MeasurableSet (A i) ∧ volume (A i) ≠ ⊤ ∧ X₀ ≤ (X i).freq ∧ ∀ v ∈ A i,
      (T.prime v).Prime ∧ T.prime v ∉ bad ∧ ∃ j : ℕ, 1 ≤ j ∧ g.dist (T.frob v ^ j * x) (X i) ≤ r) →
    ∑ i ∈ s, relVal (filtLat (δ • T.depth (A i)) h) (filtLat (δ • T.depth (A i)) (z.eta T (X i))) ≤
      δ * (ε * ∑ i ∈ s, volume.real (A i) + κ)

end Marking

end FontaineMazurTheory.Local
