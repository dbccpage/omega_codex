import Gln.GaussianModel.RankTwo.GenericSurface.Defs

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Topology
variable {Ω : Lin} [Tensor Ω] (S : GenericSurface Ω)

structure Base (T₀ : Set Site) (t : Finset (Sys Ω)) (a ε : ℝ) where
  T : Set Site
  countable : T.Countable
  off : Disjoint T₀ T
  (N A : Ω.Sub Unit)
  on_N : On T N
  on_A : On T A
  κ : ℝ
  pos : 0 < κ
  box : ∃ B, Height.IsBox S.height B (fun _ => a) ε ε ∧ ∏ i, B i = sys N A
  tilt (i) : ∀ Λ ≥ 0, (S.height i).tilt (sys N A) Λ ≤ a + ε
  hull : ∀ X ∈ t, X.Over S.const ⊤ → ∀ Λ ≥ 0, |(sys N A * X).hull S.const (Λ * κ) / κ - S.hull X (fun _ => a) Λ| ≤ ε * (1 + Λ)

variable {S} {T₀ T₁ : Set Site} {t t' : Finset (Sys Ω)} {a a' ε : ℝ}

theorem Base.over (O : Base S T₀ t a ε) : (sys O.N O.A).Over S.const ⊤ := by
  obtain ⟨B, b, e⟩ := O.box
  exact e ▸ .prod fun i _ => b.over i

structure Base.Extends (O : Base S T₀ t a ε) (𝒜 : Finset (Ω.Sub Unit)) (c θ : ℝ) (K : Ω.Sub Unit) (O' : Base S T₁ t' a' ε) (K' : Ω.Sub Unit) : Prop where
  on : On (O.T ∪ O'.T) K'
  le : K ≤ K'
  rank : exc (O.N ⊓ O'.N) K' / (exc O.N K * exc O'.N O'.A * (O'.κ / O.κ)) ∈ Set.Icc (1 - ε) (1 + ε)
  share_le : ∀ B ∈ 𝒜, ∀ C, S.const C → C ≤ O.N ⊓ O'.N → exc C (O.A ⊔ O'.A ⊔ B) ≤ c * (exc O.N O.A * exc O'.N O'.A * (1 - rk B)) →
    exc C (K' ⊔ B) ≤ θ * (exc (O.N ⊓ O'.N) K' * (1 - rk B))
  le_share : ∀ C, S.const C → C ≤ O.N → On O.T C → exc O.N (O.A ⊔ C) ≤ c * exc O.N O.A → (1 - θ) * exc (O.N ⊓ O'.N) K' ≤ exc (C ⊓ O'.N) K'

variable (S) in
def HasDiagonals : Prop := ∀ θ > 0, ∃ c > 0, ∀ e > 0, ∀ᶠ a in 𝓝[>] 0, ∀ δ > 0, ∀ᶠ a' in 𝓝[>] 0,
  ∀ (T₀ : Set Site) (𝒜 : Finset (Ω.Sub Unit)) t, T₀.Countable → (∀ B ∈ 𝒜, On T₀ B) → ∀ ε > 0, ∀ Λ ≥ 0,
  ∃ (O : Base S T₀ t a ε) (K : _) (J : Sys Ω), On O.T K ∧ 0 < exc O.N K ∧ J.Over S.const ⊤ ∧
    (∀ i, (S.height i).tilt (sys O.N K) Λ ≤ e ∧ (S.height i).tilt J Λ ≤ e) ∧ ∀ (T : Set Site) t', T.Countable →
      ∃ (O' : Base S (T₀ ∪ O.T ∪ T) t' a' ε) (K' : _), O.Extends 𝒜 c θ K O' K' ∧ Sys.Covers S.const δ J (sys (O.N ⊓ O'.N) K')

end RankTwoForms.Descent
