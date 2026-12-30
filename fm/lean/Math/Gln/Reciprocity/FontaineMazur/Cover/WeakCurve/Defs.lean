import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}

class IsSpace (W : Bundle Λ) : Prop extends W.IsNeutral where
  dim_eq : W.dim = 1

instance (G : Ground Λ) : IsSpace G.toBundle := { dim_eq := G.dim_eq }

structure IsWeakCurve {E : Bundle Λ} (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) : Prop extends
    IsPrecurve V d S where
  approx : ∀ {D}, IsBump D → ∀ ε > 0, ∃ h : ℝ, ∀ᶠ u in atTop,
    ∃ Y : E.Sub, dist Y (S (left (.central u) D)) ≤ ε ∧ Y.DegGE (-(h * exp u))
  approx_thin : ∀ {χ}, IsBump χ → ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ u in atBot ⊔ atTop,
    ∃ Y : E.Sub, dist Y (S (left (.central u) (t • χ))) ≤ t * ε ∧ Y.DegGE (-(t * (exp u * (wt χ + ε) + ε)))

structure IsWeakCurveIn {E : Bundle Λ} (G : Ground Λ) (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) :
    Prop extends IsWeakCurve V d S where
  nonempty_subquotient : Nonempty (Subquotient E G.toBundle)

variable (G : Ground Λ) (V : Places P law)

def HasWeakCurve : Prop := ∃ S : (Pt K → ℝ) → G.Sub, IsWeakCurve V 1 S

structure IsFree (A B : ℝ) (D : Pt K → ℝ) : Prop where
  isDivisor : IsDivisor D
  exists_null : ∃ c, Weil.IsNullDivisor c ∧ D ≤ base c ∧ Weil.deg c ≤ A ∧ Weil.wt c ≤ B
  slopesGE : ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → 2 * A < d →
    SlopesGE Bundle.Sub.deg ⊥ (S D) (-B)

def HasFreeBumps : Prop := ∀ ε > (0 : ℝ), ∃ C > 0, ∀ u, ∃ f : Pt K → ℝ, LivesNear 0 1 f ∧ (∀ x, f x ≤ C) ∧
  C⁻¹ ≤ deg f ∧ ∫ x, dist x.sheet 1 * f x ≤ ε * deg f ∧ IsFree G V C (C * exp u) (left (.central u) f)

def SmallAreFree : Prop := ∀ R, ∃ C > 0, ∀ {u τ} {D : Pt K → ℝ}, 0 < τ → IsSmall u R τ D →
  IsFree G V (C * τ) (C * τ * exp u) D

def HasBoundedSlopes : Prop := ∀ R, ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub},
  IsWeakCurveIn G V d S → ∀ {u τ D}, 0 < τ → IsSmall u R τ D → C * τ < d →
    SlopesGE Bundle.Sub.deg ⊥ (S D) (-(C * τ * exp u)) ∧ SlopesLE Bundle.Sub.deg (S D) ⊤ (C * d * exp u)

def HasHeights (Q : Form K) : Prop := ∀ R, ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub},
  IsWeakCurveIn G V d S → ∀ {u τ D}, 0 < τ → IsSmall u R τ D → C * τ < d →
    d * (S D).deg = Q.prod D D / 2 - d * wt D

def HasSlopes (Q : Form K) : Prop := ∀ R, ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub},
  IsWeakCurveIn G V d S → ∀ {u τ a L D}, 0 < τ → IsSmall u R τ L → IsSmall u R τ D → C * τ < d →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → d * x.freq - (Q L x + t * Q D x) ≤ a) →
    SlopesLE Bundle.Sub.deg (S (L + D)) (S L) a

end FontaineMazurTheory.Cover
