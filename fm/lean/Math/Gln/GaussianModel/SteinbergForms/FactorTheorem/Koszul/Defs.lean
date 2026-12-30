import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

namespace SteinbergForms.Factor

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory
open SteinbergRankThree (AdicField)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

def growth (t : ℝ) (i : σ) (_ : H) (z : P) : ℝ≥0 := size t i * height z ^ expo t i

structure IsLocal (L : Cuts K P H) (μ : σ → H → P → ℝ≥0) (Φ : L.End) : Prop where
  continuous : Continuous Φ
  commute_only {Z} : MeasurableSet Z → Commute (L.only Z) Φ
  commute_mul {f} : IsMult f → Commute (L.mul f) Φ
  le {ρ s} : IsWeight ρ → L.Le s ρ → L.Le (Φ s) (μ * ρ)

structure IsForm (L : Label K P Γ H) (j : Cocycle σ P Γ) (μ : σ → H → P → ℝ≥0) (Φ : L.End) : Prop extends IsLocal L.toCuts μ Φ where
  act (j' : Cocycle σ P Γ) (γ s) : L.act (j' * j) γ (Φ s) = Φ (L.act j' γ s)

structure Row (L : Label K P Γ H) (n : ℕ) (j : Cocycle σ P Γ) (μ : σ → H → P → ℝ≥0) where
  (Φ e : Fin n → L.End)
  form (a) : ∃ t, IsForm L j (fun i g z => size t i * μ i g z) (Φ a)
  proj (a) : IsForm L 1 1 (e a)
  e_mul_e (a) : e a * e a = e a
  e_mul (a) : e a * Φ a = Φ a
  commute {a b} : a ≠ b → Commute (Φ a) (Φ b) ∧ Commute (Φ a) (e b) ∧ Commute (e a) (e b)

namespace Row

variable {L : Label K P Γ H} {n : ℕ} {j : Cocycle σ P Γ} {μ : σ → H → P → ℝ≥0} (R : Row L n j μ)

def target : L.Sub := ⨅ a, LinearMap.eqLocus (R.e a) 1

def image (j' : Cocycle σ P Γ) : L.Sub := ⨆ a, (L.sections j' ⊓ ⨅ (b) (_ : b ≠ a), LinearMap.eqLocus (R.e b) 1).map (R.Φ a)

open Classical in
def Onto (Z : Set H) (Y : Set P) : Prop := ∀ a, ∃ (C : L.End) (t : ℝ), IsLocal L.toCuts (growth t) C ∧
  (∀ b ≠ a, Commute C (R.Φ b) ∧ Commute C (R.e b)) ∧
    IsLocal L.toCuts (fun i g z => if z ∈ Y then size (-1) i else growth t i g z) (L.only Z * (R.Φ a * C - R.e a))

end Row

end

end SteinbergForms.Factor
