import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {K : Lin} [Tensor K] {ι J : Type} [Finite J]

variable (K) in
structure Val where
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  emb : SitedFieldEmbedding K L

attribute [instance] Val.tensor Val.valued

abbrev Val.red (P : Val K) {κ : Type} [Finite κ] (X : K.Sub κ) : P.L.Res.Sub κ := ValuedField.red (P.emb X)

namespace Coords
variable [Datum] (𝒞 : Coords K) (P : Val K)

def gap (a : 𝒞.A) (y y' : CMPoint) (u u' : Addr) : ℝ := dist (P.red (𝒞.val a y 0 u)) (P.red (𝒞.val a y' 0 u'))

def meanGap (R : ℝ) (a : 𝒞.A) (y y' : CMPoint) (u u' : Addr) : ℝ := mean R fun t => 𝒞.gap P a y y' (u + t) (u' + t)

structure Gauge (ι J : Type) where
  letter : J → 𝒞.Letter ι
  inner : ℝ
  outer : ℝ := 0

namespace Gauge
variable {𝒞} (Γ : 𝒞.Gauge ι J) (y : ι → CMPoint)

def result (Y : Addr → P.L.Res.Sub (J × Unit)) (u : ι → Addr) : ℝ :=
  mean Γ.outer fun t => mean Γ.inner fun v => exc (pi fun j => P.red ((Γ.letter j).val y (u · + t) v)) (Y v)

def Even (η : ℝ) : Prop :=
  ∀ j, ∃ α, ∀ u : ι → Addr, |mean Γ.outer (fun t => mean Γ.inner fun v => rk ((Γ.letter j).val y (u · + t) v)) - α| ≤ η

end Gauge

structure Charts (ι : Type) [Fintype ι] where
  Sep : Val K → (ι → CMPoint) → Set Addr → ℝ → ((ι → Addr) → Set (ι → Addr) → Prop) → Prop
  zero (P y c) : Sep P y c 0 fun _ s => s = ∅
  mono {P y c c' κ κ' R} {R' : (ι → Addr) → Set (ι → Addr) → Prop} : Sep P y c κ R → c' ⊆ c → κ ≤ κ' →
    (∀ u s, s.Nonempty → R' u s → ∃ s' ⊇ s, R u s') → Sep P y c' κ' R'
  add {P y c κ κ' R R'} : Sep P y c κ R → Sep P y c κ' R' → Sep P y c (κ + κ') fun u s => ∃ s₁ s₂, s ⊆ s₁ ∪ s₂ ∧ R u s₁ ∧ R' u s₂
  bezout : ∃ C > 0, ∀ {P y c κ R}, Sep P y c κ R → c ⊆ unitCell → IsOpen c → ∀ (n : ℕ) (u : Fin n → ι → Addr),
    (∀ i, R (u i) (u '' Set.Iio i)) → n * volume.real c ^ Fintype.card ι ≤ C * (1 + κ) ^ (3 * Fintype.card ι)
  test {J : Type} [Finite J] (a : J → 𝒞.A) {δ : ℝ} : 0 < δ → ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ (P y c κ) (Γ : 𝒞.Gauge ι J), Γ.Even y η → 0 ≤ κ →
    (∀ j, (Γ.letter j).coord = a j ∧ ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (a j)) →
    (∀ i j, (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale) →
      Sep P y c (C * κ) fun u s => ∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y u' + δ ≤ Γ.result P y Y u
  tiles {P y} (F : Finset Addr) (H : Set Addr) {R : (ι → Addr) → Set (ι → Addr) → Prop} : (∀ v v' : ι → Addr, (∀ i, v i ∈ F ∧ v' i ∈ F) →
    ∃ (J : Type) (_ : Finite J) (l : J → 𝒞.Letter ι), (∀ j, ∀ w ∈ H, w * (l j).isogeny.1.1 ∈ 𝒞.periods (l j).coord) ∧
      ∃ δ > 0, ∀ η > 0, ∃ Γ : 𝒞.Gauge ι J, Γ.letter = l ∧ Γ.Even y η ∧
        ∀ u s, R u s → ∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y (u' + v') + δ ≤ Γ.result P y Y (u + v)) →
    ∃ κ, ∃ V ∈ 𝓝 (0 : Addr), Sep P y (↑F + (V + H)) κ R

def Good (δ R₀ R₁ : ℝ) (P : Val K) (y : CMPoint) : Prop := ∀ u, ‖u‖ ≤ R₁ → ∀ v ∈ shell, δ ≤ 𝒞.meanGap P R₀ 𝒞.ruler y y (re u) (re u + re v)

variable (good : Val K → CMPoint → Prop)

structure Windows : Prop where
  clear : ∃ δ > 0, ∀ᶠ R in atTop, ∀ P y, good P y → ∀ u, ∀ v ∈ shell, δ ≤ 𝒞.meanGap P R 𝒞.ruler y y u (u + re v)
  uniform {J : Type} [Finite J] (a : J → 𝒞.A) {ε : ℝ} : 0 < ε → ∃ R₀, ∀ P y, good P y → ∀ (v : J → Addr) (Y), ∃ r, ∀ R ≥ R₀, ∀ u,
    |mean R (fun t => exc (pi fun j => P.red (𝒞.val (a j) y 0 (u + t + v j))) Y) - r| ≤ ε
  tendsto {J : Type} [Finite J] (l : J → 𝒞.Letter Unit) {P y} : good P y → ∀ Y, ∃ r, ∀ u,
    Tendsto (fun R => mean R fun t => exc (pi fun j => P.red ((l j).val (fun _ => y) (fun _ => u + t) 0)) Y) atTop (𝓝 r)

def Addition : Prop := ∀ a, ∀ ε > 0, ∃ (n : ℕ) (w : Fin n → RealAddress) (R₀ : ℝ), ∀ P y, good P y →
  ∃ X : P.L.Res.Sub ((Fin n × Unit ⊕ Fin n × Unit) ⊕ Unit), ∀ R ≥ R₀, ∀ R' ≥ R₀, ∀ u v,
    let B u := pi fun j => P.red (𝒞.val a y 0 (u + re (w j)))
    mean R (fun t => mean R' fun t' => dist (P.red (𝒞.val a y 0 (u + t + (v + t')))) (X.relImage ((B (u + t)).prod (B (v + t'))))) ≤ ε

def Fits (R ε : ℝ) (a : 𝒞.A) (y y' : CMPoint) (μ : Addr) : Prop := ∀ u, 𝒞.meanGap P R a y y' (re u) (re u * μ) ≤ ε

def Matching : Prop := ∀ s : Finset 𝒞.A, (∀ a ∈ s, ↑(Addr.lattice 1) ⊆ 𝒞.periods a) → ∀ ε > 0, ∀ᶠ R in atTop, ∀ O ∈ 𝓝 (1 : Addr),
  ∃ t : Finset 𝒞.A, ∃ δ > 0, ∀ P y y', good P y → good P y' → (∀ a ∈ t, 𝒞.gap P a y y' 0 0 ≤ δ) → ∃ μ ∈ O, ∀ a ∈ s, 𝒞.Fits P R ε a y y' μ

structure IsFrobenius (y : CMPoint) (s : ℕ → ℝ) (h : ℕ → Addrˣ) : Prop where
  tendsto : Tendsto h atTop (𝓝 1)
  near (a) {ε : ℝ} : 0 < ε → ∀ᶠ n in atTop, ∀ u, dist (P.red (𝒞.val a y 0 (u * h n))) (P.red (𝒞.val a y (s n) u)) ≤ ε

def Commutes : Prop := ∃ ε > 0, ∀ᶠ R in atTop, ∀ᶠ μ in 𝓝 (1 : Addr), ∀ P y y', good P y → good P y' → 𝒞.Fits P R ε 𝒞.ruler y y' μ →
  ∀ s h h', 𝒞.IsFrobenius P y s h → 𝒞.IsFrobenius P y' s h' → ∀ᶠ n in atTop, realMat (h n * μ) = realMat (μ * h' n)

def Distinct {Z : Flow} (W : Weil Z) (σ : Action Z K) : Prop := ∀ V ∈ 𝓝 (1 : Gt), ∃ t : Finset 𝒞.A, ∃ δ > 0, ∀ᶠ p : ℕ in atTop,
  ∀ [Fact p.Prime] (P : Val K) {H} (𝒟 : W.Local p H) (s : Split ℚ_[p]) (v), s.IsAt v → s.Integral → (∀ z ∈ H, ∀ X : K.Sub Unit, P.red (σ z X) = P.red X) →
    ∀ y y', good P y → good P y' → y.Ordinary 𝒟.emb s → y'.Ordinary 𝒟.emb s → (∀ a ∈ t, 𝒞.gap P a y y' 0 0 ≤ δ) → ∃ g ∈ V, g • y = y'

end Coords
end SteinbergRankThree.Separation
