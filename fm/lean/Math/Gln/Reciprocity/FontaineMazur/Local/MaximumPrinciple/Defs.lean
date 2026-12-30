import Gln.Reciprocity.FontaineMazur.Local.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}

structure IsLip (g : Gauge K) (A : ℝ) (D : Pt K → ℝ) : Prop where
  nonneg : 0 ≤ D
  hasCompactSupport : HasCompactSupport D
  lipschitz : g.Lipschitz A D

structure IsThin (g : Gauge K) (θ : ℝ) (x : Pt K) (ξ : Pt K → ℝ) : Prop extends IsLip g θ ξ where
  le : ∀ y, ξ y ≤ θ
  support_subset : Function.support ξ ⊆ g.ball x θ

structure Path (g : Gauge K) (A θ : ℝ) (D : Pt K → ℝ) where
  length : ℕ
  divisor : ℕ → Pt K → ℝ
  point : ℕ → Pt K
  first : divisor 0 = 0
  last : divisor length = D
  isLip : ∀ j ≤ length, IsLip g A (divisor j)
  isThin : ∀ j < length, IsThin g θ (point j) (divisor (j + 1) - divisor j)
  point_mem : ∀ j < length, point j ∈ tsupport D

structure HasMeasures (T : Sites K Λ) (g : Gauge K) (S : ℝ → (Pt K → ℝ) → G.Sub) : Prop where
  map_sup : ∀ {d A A' D D'}, 0 < d → IsLip g A D → IsLip g A' D' → S d (D ⊔ D') = S d D ⊓ S d D'
  val_eq : ∀ {d A D}, 0 < d → IsLip g A D → val (S d D) = max (1 - (∫ x, D x) / d) 0
  schwarz : ∀ {A E f D}, IsLip g A E → IsLip g A f → IsLip g A D → IsOff f → Swallows E f D →
    ∀ᶠ d in atTop, (S d E).red (T.chart (T.green f 1)) ≤ (S d D).red (T.chart (T.green f 1))
  thin : ∀ {A D E}, IsLip g A D → IsLip g A E → Disjoint (tsupport D) (tsupport E) →
    ∀ᶠ d in atTop, ∀ ε > (0 : ℝ), ∃ θ > 0, ∀ {L ξ x}, IsLip g A L → IsThin g θ x ξ → L + ξ ≤ D →
      x ∈ tsupport D → ∀ δ : Λ, 0 ≤ δ →
      |d * contact δ (S d (L + E)) (S d (L + ξ)) - (∫ y, ξ y) * size (δ ⊓ T.chart (T.green E x))| ≤
        ε * ∫ y, ξ y
  thick : ∀ {A D E}, IsLip g A D → IsLip g A E → Disjoint (tsupport D) (tsupport E) →
    ∀ᶠ d in atTop, ∀ {𝒱 : Set T.Place}, MeasurableSet 𝒱 → volume 𝒱 ≠ ⊤ →
      Tendsto (fun t : ℝ => d * contact (t • T.depth 𝒱) (S d D) (S d E)) atTop
        (𝓝 (∫ x, D x * ∫ v in 𝒱, T.green E x v))

variable (G) in
def shortfall (δ : Λ) (X X' Y V : G.Sub) : ℝ :=
  relVal ((G.tensor.left X ⊓ G.tensor.right Y).red δ) (V.red δ ⊔ (G.tensor.left X').red δ)

def HasSections (g : Gauge K) (S : ℝ → (Pt K → ℝ) → G.Sub) (η : Pt K → RealFiltration G.Sub)
    (ω r : ℝ) (B : Set (Pt K)) (D : Pt K → ℝ) (δ : Λ) (e : ℝ) : Prop :=
  ∃ A, ∃ᶠ d in atTop, ∀ θ > 0, ∃ p : Path g A θ D, ∀ c : ℝ, ∃ V : G.Sub,
    (∀ z ∈ B, ∀ {A' E}, IsLip g A' E → (∀ y, E y ≤ r) → Function.support E ⊆ g.ball z r →
      V ≤ G.tensor.left (S d E) ⊔ G.tensor.right ((η z).step (c - ω))) ∧
    d * ∑ j ∈ Finset.range p.length, shortfall G δ (S d (p.divisor j)) (S d (p.divisor (j + 1)))
      ((η (p.point j)).step (c + ω)) (V ⊓ G.tensor.left (S d (p.divisor j))) ≤ e

def HasFarSections (T : Sites K Λ) (g : Gauge K) (S : ℝ → (Pt K → ℝ) → G.Sub)
    (y : Pt K → RealFiltration G.Sub) (ε R ω r : ℝ) : Prop :=
  ∀ {B : Set (Pt K)} {A D} {𝒱 : Set T.Place} {t e : ℝ}, IsCompact B → IsLip g A D → tsupport D ⊆ B →
    MeasurableSet 𝒱 → volume 𝒱 ≠ ⊤ → 0 < t → 0 < e → ∀ᶠ l : ℝ in atTop,
    ∃ (η : Pt K → RealFiltration G.Sub) (m : ℝ),
      (∀ x ∈ (Pt.central l * ·) '' B, (η x).IsBounded R ∧ dist (η x) (y x) ≤ ε ∧ |(η x).mean - m| ≤ ω) ∧
      HasSections g S η ω r ((Pt.central l * ·) '' B) (Cover.left (.central l) D)
        ((exp l * t) • T.depth 𝒱) (exp l * e)

end FontaineMazurTheory.Local.Principle
