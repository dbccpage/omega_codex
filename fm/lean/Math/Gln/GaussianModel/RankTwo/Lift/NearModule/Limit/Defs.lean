import Gln.GaussianModel.RankTwo.Lift.NearModule.Defs
import Gln.GaussianModel.RankTwo.Descent.Module

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Heights Descent MeasureTheory

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) {j : SitedFieldEmbedding S.const.lin E}

abbrev turned (e : Leg) : SitedFieldEmbedding Ω Ω := (S.act (.ofLegs e 1)).comp S.mirror

variable {S}

def SubspacePairCondition.Gives (q : SubspacePairCondition Ω) (A : Ω.Sub Unit) (Λ m : ℝ) : Prop := q.Λ ≤ Λ ∧ (1 - rk A) * m + Λ * dist (q.A ⊔ q.A') A ≤ q.rank * q.m

def Pad.Gives (Z : Pad S) (N A : Ω.Sub Unit) (δ h : ℝ) : Prop := Z.err + exc Z.A A ≤ δ ∧ exc N (S.const.incl Z.N) + Z.rank * Z.v / 2 ≤ h

structure Suffice (V : Set Lattices.Lat) (𝒟 : Set (SubspacePairCondition Ω)) (𝒵 : Set (Pad S)) (e : Leg) : Prop where
  sides {U} {α β : ℝ} : (U, α, β) ∈ [(V, (1 : ℝ), 2 / (e : ℝ)), (Vᶜ, 2, 1 / e)] → ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ p in late, ∃ A A', On (zone 1) A ∧ On (zone 3) A' ∧
    sys ⊤ A = S.prod (blocksOf p a 0) ∧ sys ⊤ A' = S.prod (blocksOf p 0 a) ∧ ∃ q ∈ 𝒟, q.U = U ∧
      q.ρ * (1 - rk q.A) ≤ a * (1 + ε) / α * (1 - rk A) ∧ q.ρ' * (1 - rk q.A') ≤ a * (1 + ε) / β * (1 - rk A') ∧
      q.Gives (turned S e (A ⊔ A')) (e * a ^ 2) (e * a ^ 2 * (volume.real U - ε))
  generates : ∀ ε > 0, ∃ᶠ z in atTop, ∃ s A, Descent.IsBox S z ε (S.prod s) ∧ On (zone 1 ∪ zone 3) A ∧ sys ⊤ A = S.prod s ∧
    ∃ q ∈ 𝒟, q.Gives (turned S e A) (e * z ^ 2) (e * z ^ 2 * (1 - ε))
  pads : ∃ (N : ℕ → S.const.lin.Sub Unit) (A : ℕ → Ω.Sub Unit) (δ h : ℕ → ℝ),
    (∀ n, On (zone 1) (N n) ∧ On (zone 1) (A n) ∧ ∃ Z ∈ 𝒵, Z.Gives (turned S e (S.const.incl (N n))) (turned S e (A n)) (δ n) (h n)) ∧
    ∀ z ≥ 1, ∀ t, ∀ ε > 0, ∃ n κ, letI X := sys (S.const.incl (N n)) (A n)
      IsPad S t z ε X κ ∧ δ n ≤ ε * X.rank ∧ h n ≤ e / 2 * X.rank * ((z + (2 - volume.real V + (1 + volume.real V) / e) / 2) ^ 2 + ε)

def HasDemands (𝓛 : Legs S j) : Prop := ∀ V, MeasurableSet V → volume.real V ∈ Set.Ioo 0 1 → ∃ (𝒟 : Set (SubspacePairCondition Ω)) (𝒵 : Set (Pad S)),
  𝒟.Countable ∧ 𝒵.Countable ∧ (∀ (s : Finset (SubspacePairCondition Ω)) (t : Finset (Pad S)), ↑s ⊆ 𝒟 → ↑t ⊆ 𝒵 → HasModules 𝓛 s t) ∧ ∀ e, Suffice V 𝒟 𝒵 e

end RankTwoForms.Lift.Near
