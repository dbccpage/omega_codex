import Gln.GaussianModel.QuaternionForms.Zeros.Defs
import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Defs

noncomputable section
namespace QuaternionForms.Variety
open Walls Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] (Z : Variety B R ι) (y : Pt B)

def coords : Set (Z.space y → ℝ≥0∞) := (fun h x => h x.1) '' {h | Z.Coord y h}

def zerosOn (ψ : ι → Pt R → ℝ≥0∞) : Measure (Z.space y) := (Z.zeros y ψ).comap Subtype.val

def IsMinimum (i : ι) (ψ : Pt R → ℝ≥0∞) : Prop := ∃ (n b : ℝ≥0) (m : ℕ) (c : Fin m → ℝ≥0) (h : Fin m → Pt R → ℝ≥0∞), 0 < n ∧ 0 < b ∧
  (∀ a, 0 < c a ∧ Z.Coord y (h a)) ∧ ∀ x ∈ Z.space y, ψ x = min (min (n * Z.depth i x) b) (⨅ a, c a + h a x)

structure IsForm (K : Set (Z.space y)) (δ : ℝ) (i : ι) (f : Z.space y → ℝ) (ψ : Pt R → ℝ≥0∞) : Prop where
  minimum : Z.IsMinimum y i ψ
  polyhedral : PolyhedralOn (Z.coords y) (fun x => (ψ x).toReal) K
  near : ∃ l ∈ linearOn (Z.coords y) K, ∀ x ∈ K, |(ψ x).toReal - l x - f x| ≤ δ

structure IsInter (I : (Z.space y → ℝ) → Multiset (Form (Z.space y)) → ℝ) : Prop extends IsCurrent (Z.coords y) I where
  card {φ c} : c.card ≠ Fintype.card ι → I φ c = 0
  zeros {K φ} {f : ι → Z.space y → ℝ} {ψ : ℕ → ι → Pt R → ℝ≥0∞} {δ : ℕ → ℝ} : Continuous φ → HasCompactSupport φ →
    (∀ x ∈ tsupport φ, K ∈ boxes (Z.coords y) x ∧ ∀ i, SmoothAt (Z.coords y) (f i) x) → Tendsto δ atTop (𝓝 0) →
    (∀ n i, Z.IsForm y K (δ n) i (f i) (ψ n i)) →
      Tendsto (fun n => ∫ x, φ x ∂Z.zerosOn y (ψ n)) atTop (𝓝 (I φ (Finset.univ.val.map fun i => .hess (-f i))))

@[irreducible] def inter : (Z.space y → ℝ) → Multiset (Form (Z.space y)) → ℝ := Classical.epsilon (Z.IsInter y)

def realDepth (i : ι) (x : Z.space y) : ℝ := (Z.depth i x).toReal

end QuaternionForms.Variety
