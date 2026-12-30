import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Filter MetricLattice

namespace FontaineMazurTheory.Scales

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} (X : Scales ℕ) [X.IsFar] (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (t : Tensor E W T)

structure _root_.FontaineMazurTheory.Cover.HasJets (c : ℝ → ℝ) : Prop where
  curve : IsWeakCurve V d S
  nonneg : 0 ≤ c
  integrable : MeasureTheory.Integrable c
  lt : Weil.deg c < d

def fibreLength (U : T.Sub) (Y : (X.farBundle W).Lat) (ψ : Pt K → ℝ) : ℝ :=
  d / deg ψ * mapLength (X.old U) (X.farBundle T).o
    ((X.farTensor t).left (X.farSections S ψ)) ((X.farTensor t).lat (X.farBundle E).o Y)

def farLength (U : T.Sub) (Y : (X.farBundle W).Lat) : ℝ := limsup (X.fibreLength d S t U Y) (thin K)

structure HasDefect (c : ℝ → ℝ) (U : T.Sub) (Y : (X.farBundle W).Lat) (η : ℝ) : Prop where
  jets : HasJets V d S c
  ge : t.left (S (base c)) ≤ U
  lat_ge : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y
  lat_le : Y ≤ (X.farBundle W).o
  le : 2 * X.farLength d S t U Y + (d * (1 - val U) + val Y) ≤ η

def HasLattice (c : ℝ → ℝ) (U : T.Sub) (Y : (X.farBundle W).Lat) (η : ℝ) : Prop :=
  ∃ U', X.HasDefect V d S t c U' Y (η - d * dist U U')

end FontaineMazurTheory.Scales
