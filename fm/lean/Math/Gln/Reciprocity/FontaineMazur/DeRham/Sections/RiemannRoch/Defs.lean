import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Limit.FiltrationLaw
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration

namespace FontaineMazurTheory.DeRham

open Cover

variable {Λ : DepthSpace} {W : Bundle Λ} {K : Type} {ι : Type*}

def meanAbove (h : RealFiltration W.Sub) (c : ℝ) : ℝ := relVal h (const c)

structure IsStep (b : ℝ) (z : Fibres.Marking K W) (s : Finset ι) (u r : ι → ℝ)
    (y : ι → K → RealFiltration W.Sub) : Prop where
  scale_pos : 0 < b
  pos : ∀ j ∈ s, 0 < r j
  apart : (s : Set ι).PairwiseDisjoint fun j => Ico (u j) (u j + r j)
  eq : ∀ j ∈ s, ∀ v, log b + v ∈ Ioo (u j) (u j + r j) → z v = y j
  eq_zero : ∀ v, (∀ j ∈ s, log b + v ∉ Icc (u j) (u j + r j)) → z v = 0

variable [Group K] [SheetGroup K] {P : PrimeDepths Λ} {law : FrobeniusLaw K}

structure IsProfile (D : Pt K → ℝ) : Prop extends IsDivisor D where
  approx : ∀ ε > (0 : ℝ), ∃ f g, IsBump f ∧ IsBump g ∧ f ≤ D ∧ D ≤ g ∧ deg g ≤ deg f + ε

structure IsMarked (s : Finset ι) (D : ι → Pt K → ℝ) (y : ι → RealFiltration W.Sub) (a : ι → ℝ) : Prop where
  divisor : ∀ i ∈ s, IsDivisor (D i)
  apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, D i x = 0 ∨ D j x = 0
  nonneg : ∀ i ∈ s, 0 ≤ a i
  mem : ∀ i ∈ s, y i ∈ Icc (const (-a i)) (const 0)

def farLat (X : Scales ℕ) [X.IsFar] (V : Places P law) (s : Finset ι) (D : ι → Pt K → ℝ)
    (y : ι → RealFiltration W.Sub) : (X.farBundle W).Lat :=
  dataLat s (fun i => X.farDepth V (D i)) fun i => (X.farLimit W).filtrationInLimit (y i)

def etaAt (V : Places P law) (s : Finset ι) (D : ι → Pt K → ℝ) (y : ι → RealFiltration W.Sub) (x : Pt K) :
    RealFiltration W.Sub := x.freq⁻¹.toNNReal • barycentre s (fun i => V.depthAt (D i) x) y

end FontaineMazurTheory.DeRham
