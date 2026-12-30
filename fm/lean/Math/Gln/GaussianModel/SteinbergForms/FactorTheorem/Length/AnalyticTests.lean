import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half

variable [SteinbergRankThree.Datum] {σ : Scale} {P ι : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {η : ℝ}
  {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

variable (ι V η) in
structure Thin where
  act : ∀ i, MvPowerSeries ι Cl →ₐ[Cl] Matrix (V i) (V i) Cl
  int : ∃ 𝕜 : Coef, ∀ i j u v, act i (.X j) u v ∈ 𝕜.int
  null : ∀ᶠ i in σ.𝒰, ∀ F : MvPowerSeries ι Cl, (∀ d : ι →₀ ℕ, d.degree < η * σ.N i → F.coeff d = 0) → act i F = 0

def Thin.at (Λ : Thin (Var P) η V) (C : ℕ) (z : P) (i : σ) (f : P → Cl) : Matrix (V i) (V i) Cl :=
  Λ.act i (MvPowerSeries.rescale (fun _ => (ℓ : Cl) ^ C) (taylor z f))

variable (K) in
structure Test (Y : Set P) where
  Row : σ → Type
  [fintype : ∀ i, Fintype (Row i)]
  [decEq : ∀ i, DecidableEq (Row i)]
  chart : Chart Row
  (Index Col : Type)
  [finite : Fintype Index]
  [finiteCol : Fintype Col]
  mat : Index → P → ∀ i, Matrix (Row i) (Row i) Cl
  int : ∃ 𝕜, ∀ j i u v, (mat j · i u v) ∈ Integral 𝕜 Y
  (left right : Col → Index → Bop K)

attribute [instance] Test.fintype Test.decEq Test.finite Test.finiteCol

protected def Test.len {Y : Set P} (a : Test (σ := σ) K Y) (R : Chart V) (d : Disjoint R.sites a.chart.sites)
    (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (θ : ℝ) : ℝ :=
  len (Finset.univ.sup fun k => (∑ j, a.left k j * ordOp K (R.tens a.chart d) (actOn μ (a.mat j)) * a.right k j).lattice) (ball θ)

variable (K) in
def IsLength (Y : Set P) (u : ℝ → P → ℝ) : Prop := ∀ Θ ≥ 0, ∀ ε > 0, ∃ (a : Test (σ := σ) K Y) (S : Set Site) (C : ℕ) (η w κ κ' : ℝ),
  S.Countable ∧ 0 < η ∧ 0 ≤ w ∧ ∀ {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (Λ : Thin (Var P) η V) (R : Chart V) (d),
    Disjoint S R.sites → ordOp K R (fun _ => 1) = 1 → ∀ z ∈ Y, ∀ θ ∈ Set.Icc 0 Θ, |κ * θ + κ' - w * a.len R d (Λ.at C z) θ - u θ z| ≤ ε

end SteinbergForms.Length
