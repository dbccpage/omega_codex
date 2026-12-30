import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.SeparatingCharts

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

def boundedElementaryDivisorRank {L : Lin} [Tensor L] [ValuedField L] {κ : Type} [Finite κ] (a : ℝ) (X Y : L.Sub κ) : ℝ := rk (lead a (lat X ⊔ lat Y)) - rk Y

namespace Coords
variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {J : Type} [Finite J]

def letterSum (P : Val K) (y : CMPoint) (l : J → 𝒞.Letter Unit) (u v : Addr) : P.L.Sub (J × Unit) :=
  pi fun j => P.emb ((l j).val (fun _ => y) (fun _ => u) v)

structure Gauge.Suits (Γ : 𝒞.Gauge Unit J) (a : J → 𝒞.A) (y : CMPoint) (η κ : ℝ) (V c : Set Addr) : Prop where
  even : Γ.Even (fun _ => y) η
  nonneg : 0 ≤ κ
  cell (j) : (Γ.letter j).coord = a j ∧ ∀ v ∈ c, v * (Γ.letter j).isogeny.1.1 ∈ V + 𝒞.periods (a j)
  cost (i j) : (Γ.letter i).degree ≤ κ * Real.exp (Γ.letter j).scale

structure Denominators (ch : 𝒞.Charts Unit) where
  apart {J : Type} [Finite J] (a : J → 𝒞.A) {δ : ℝ} : 0 < δ → ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ P y c κ l ρ, Gauge.Suits ⟨l, 0, ρ⟩ a y η κ V c → ∀ b ≥ 0, ∀ Y,
    ch.Apart P (fun _ => y) c (C * κ) fun u u' =>
      mean ρ (fun t => boundedElementaryDivisorRank b (letterSum P y l (u' () + t) 0) Y) + δ ≤ mean ρ fun t => boundedElementaryDivisorRank b (letterSum P y l (u () + t) 0) Y
  Deep : Val K → CMPoint → Set Addr → (κ a b : ℝ) → (Addr → Addr → Prop) → Prop
  zero (P y c b) : Deep P y c 0 0 b fun _ _ => False
  mono {P y c c' κ a b r} {r' : Addr → Addr → Prop} : Deep P y c κ a b r → c' ⊆ c → (∀ u u', r' u u' → r u u') → Deep P y c' κ a b r'
  add {P y c κ κ' a a' b r r'} : Deep P y c κ a b r → Deep P y c κ' a' b r' → Deep P y c (κ + κ') (a + a') b fun u u' => r u u' ∨ r' u u'
  cost {P y c κ κ' a b r} : Deep P y c κ a b r → κ ≤ κ' → Deep P y c κ' a b r
  bezout : ∃ C > 0, ∀ {P y c κ a b r}, Deep P y c κ a b r → a < b → c ⊆ unitCell → IsOpen c → ∀ (n : ℕ) (u : Fin n → Addr),
    (∀ i j, i ≠ j → r (u i) (u j)) → n * volume.real c ≤ C * (1 + κ) ^ 3
  test {J : Type} [Finite J] (a : J → 𝒞.A) (s : J → ℝ) {δ : ℝ} : 0 < δ → ∃ η > 0, ∃ C > 0, ∃ V ∈ 𝓝 (0 : Addr), ∀ P y c κ l R ρ, Gauge.Suits ⟨l, R, ρ⟩ a y η κ V c →
    (∀ j, (l j).scale = s j) → ∀ m ≥ 1, ∀ b ≥ 0, ∀ b' ≥ 0, ∀ Y : Addr → Addr → P.L.Sub (J × Unit), (∀ u, Continuous (Y u)) →
      Deep P y c (C * m * κ) (C * m * b) (m * b' / C) fun u u' =>
        mean ρ (fun t => mean R fun v => boundedElementaryDivisorRank b' (letterSum P y l (u' + t) v) (Y u v)) + δ ≤
          mean ρ fun t => mean R fun v => boundedElementaryDivisorRank b (letterSum P y l (u + t) v) (Y u v)

end Coords
end SteinbergRankThree.Separation
