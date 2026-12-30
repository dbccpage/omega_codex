import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Extension.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}

structure Off (f : Pt K → ℝ) : Prop extends IsBump f where
  one_notMem : 1 ∉ tsupport f

def Exceeds (E f D : Pt K → ℝ) : Prop := ∀ φ ∈ tsupport f, ∀ x ∈ tsupport D, D x + f φ / x.freq < E (φ * x)

structure Tame (Q : Form K) (C : ℝ) (D : Pt K → ℝ) : Prop extends IsTestDivisor D where
  livesNear : LivesNear 0 C D
  le : ∀ x, D x ≤ C
  pairing : ∀ x, |Q D x| ≤ C * (1 + x.freq)

structure Thin (θ : ℝ) (x : Pt K) (ξ : Pt K → ℝ) : Prop where
  le : ∀ y, ξ y ≤ θ
  near : ∀ y, ξ y ≠ 0 → dist y x ≤ θ

structure IsKernel (G : Ground Λ) (V : Places P law) (Q : Form K) (κ : (Pt K → ℝ) → Λ) : Prop where
  split : G.SplitPlaces
  hasCurve : G.HasCurve V Q
  nonneg : ∀ {f}, Off f → 0 ≤ κ f
  map_add : ∀ {f g}, Off f → Off g → κ (f + g) = κ f + κ g
  map_smul : ∀ {f} {a : ℝ}, Off f → 0 ≤ a → κ (a • f) = a • κ f
  map_reflect : ∀ {f}, Off f → κ (reflect f) = κ f
  size_le : ∀ {f}, Off f → IsTest f → size (κ f) ≤ Q f 1
  thin : ∀ C, ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q d S → ∀ {D x}, Tame Q C D →
    x ∉ tsupport D → ∀ ε > 0, ∃ θ > 0, ∀ {L ξ}, Tame Q C L → Tame Q C ξ → Thin θ x ξ → ∀ δ : Λ, 0 ≤ δ →
    |d * contact δ (S (L + D)) (S (L + ξ)) - deg ξ * size (δ ⊓ κ (right x D))| ≤ ε * deg ξ

end FontaineMazurTheory.Local.Kernel
