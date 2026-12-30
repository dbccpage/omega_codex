import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E : Bundle Λ}

def halfSquare (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (D : Pt K → ℝ) : ℝ := d * ((S D).deg + wt D)

def crossTerm (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (D D' : Pt K → ℝ) : ℝ :=
  halfSquare d S (D + D') - halfSquare d S D - halfSquare d S D'

def probe (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (D Δ : Pt K → ℝ) (x : Pt K) : ℝ :=
  (halfSquare d S (D + left x Δ) - halfSquare d S D) / deg Δ

structure IsControlled (d : ℝ) (S : (Pt K → ℝ) → E.Sub) (M : ℝ) (D : Pt K → ℝ) : Prop where
  isBump : IsBump D
  admissible : Admissible d D
  slopesGE : SlopesGE Bundle.Sub.deg ⊥ (S D) (-M)
  slopesLE : SlopesLE Bundle.Sub.deg (S D) ⊤ M

structure Controls (G : Ground Λ) (V : Places P law) (R C : ℝ) : Prop where
  exp_le : exp R ≤ C
  isControlled : ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → ∀ {u τ D},
    IsSmall u R τ D → C * τ < d → IsControlled d S (C * d * exp u) D

end FontaineMazurTheory.Cover
