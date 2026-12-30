import Gln.Reciprocity.FontaineMazur.Cover.FrobeniusElements
import Gln.Reciprocity.FontaineMazur.BaseCurve.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E : Bundle Λ}

def Dominates (φ : Pt K) (δ : ℝ) (D D' : Pt K → ℝ) : Prop :=
  ∀ x, 0 < D' x → D' x + δ / min x.freq (φ * x).freq ≤ D (φ * x)

structure IsPrecurve (V : Places P law) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) : Prop where
  pos : 0 < d
  dim_eq : E.dim = 1
  isBaseCurve : IsBaseCurve P fun D => S (right (.central (log d)) (base D))
  map_sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → S (D ⊔ D') = S D ⊓ S D'
  val_sub_le : ∀ {D D'}, IsDivisor D → IsDivisor D' → D ≤ D' → d * (val (S D) - val (S D')) ≤ deg D' - deg D
  fermat : ∀ {p : ℕ} {j : ℤ} {δ : ℝ} {A : Set K} {L D D'}, law.Good p → j ≠ 0 → 0 < δ → MeasurableSet A →
    IsDivisor L → IsDivisor D → IsDivisor D' → Admissible d (L + D') →
    (∀ g ∈ A, Dominates (Pt.frob p g ^ j) δ D D') →
    (S (L + D)).red (δ • V.above p A) ≤ (S (L + D')).red (δ • V.above p A)

variable (K) in
structure Form where
  toFun : (Pt K → ℝ) → Pt K → ℝ
  map_add : ∀ {D D'}, IsTest D → IsTest D' → ∀ x, toFun (D + D') x = toFun D x + toFun D' x
  map_smul : ∀ {D}, IsTest D → ∀ (a : ℝ) x, toFun (a • D) x = a * toFun D x
  continuous : ∀ {D}, IsTest D → Continuous (toFun D)
  map_left : ∀ {D}, IsTest D → ∀ g x, toFun (left g D) (g * x) = g.freq * toFun D x
  map_right : ∀ {D}, IsTest D → ∀ k x, toFun (right k D) x = toFun D (x * k)
  symm : ∀ {D D'}, IsTest D → IsTest D' → ∫ x, toFun D x * D' x = ∫ x, toFun D' x * D x
  map_base : ∀ {D}, Weil.IsTest D → ∀ x, toFun (base D) x = Weil.pairing D x.u

instance : CoeFun (Form K) fun _ => (Pt K → ℝ) → Pt K → ℝ := ⟨Form.toFun⟩

attribute [coe] Form.toFun

def Form.prod (Q : Form K) (D D' : Pt K → ℝ) : ℝ := ∫ x, Q D x * D' x

structure IsCurve (V : Places P law) (Q : Form K) (d : ℝ) (S : (Pt K → ℝ) → E.Sub) : Prop extends
    IsPrecurve V d S where
  deg_eq : ∀ {D}, IsTestDivisor D → Admissible d D → d * (S D).deg = Q.prod D D / 2 - d * wt D
  slopesLE : ∀ {L D} {a : ℝ}, IsTestDivisor L → IsTestDivisor D → Admissible d (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → d * x.freq - (Q L x + t * Q D x) ≤ a) →
    SlopesLE Bundle.Sub.deg (S (L + D)) (S L) a

def _root_.FontaineMazurTheory.Ground.HasCurve (G : Ground Λ) (V : Places P law) (Q : Form K) : Prop :=
  ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q 1 S

end FontaineMazurTheory.Cover
