import Gln.Motives.Shtukas.AbelianVarieties.Statement.TateModule

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Filter Topology
open scoped Kronecker

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def hodgeEnd (R : Type) [Field R] (μ : Matrix ι ι ℂ) : Submodule R (Matrix ι ι R) :=
  .span R {u | ∃ a : Matrix ι ι ℚ, Commute (a.map (↑)) μ ∧ u = a.map (↑)}

structure Summand {R : Type} [Ring R] (A : Matrix ι ι R) (B : Matrix κ κ R) (i : Matrix ι κ R) (q : Matrix κ ι R) :
    Prop where
  one : q * i = 1
  incl : A * i = i * B
  proj : q * A = B * q

end

structure Hodge (ℓ : ℕ) [Fact ℓ.Prime] where
  e : Qbar →+* ℂ
  IsMotive {ι : Type} (w : ℤ) (μ : Matrix ι ι ℂ) (ρ : GalQ → Matrix ι ι ℚ_[ℓ]) : Prop
  types {ι : Type} [Fintype ι] {w μ ρ} {y : ι → ℂ} {k : ℂ} : IsMotive w μ ρ → y ≠ 0 → μ *ᵥ y = k • y → ∃ m : ℤ, k = m
  sum {ι κ : Type} [Fintype ι] [Fintype κ] {w} {μ : Matrix ι ι ℂ} {μ' : Matrix κ κ ℂ} {ρ ρ'} :
    IsMotive w μ ρ → IsMotive w μ' ρ' → IsMotive w (fromBlocks μ 0 0 μ') fun σ => fromBlocks (ρ σ) 0 0 (ρ' σ)
  tensor {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {w w'} {μ : Matrix ι ι ℂ}
      {μ' : Matrix κ κ ℂ} {ρ ρ'} :
    IsMotive w μ ρ → IsMotive w' μ' ρ' → IsMotive (w + w') (μ ⊗ₖ 1 + 1 ⊗ₖ μ') fun σ => ρ σ ⊗ₖ ρ' σ
  variety (K : Type) [Field K] [NumberField K] [Algebra K Qbar] {ι : Type} [Fintype ι] [DecidableEq ι]
      {A : AbelianVariety K} {τ : Representation ℚ_[ℓ] Gal(Qbar/K) (ι → ℚ_[ℓ])} : TateModule A τ →
    ∃ (μ : Matrix ι ι ℂ) (ρ : _) (b : GL ι ℚ_[ℓ]), IsMotive 1 μ ρ ∧ μ * μ = μ ∧
      ∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) → ρ γ * b = b * (τ σ).toMatrix'
  deligne {ι κ : Type} [Fintype ι] [Fintype κ] {w} {μ : Matrix ι ι ℂ} {μ' : Matrix κ κ ℂ}
      {ρ : GalQ → Matrix ι ι ℚ_[ℓ]} {f : Matrix ι κ ℚ} : IsMotive w μ ρ →
    Function.Injective f.mulVec → μ * f.map ((↑) : ℚ → ℂ) = f.map ((↑) : ℚ → ℂ) * μ' →
    ∃ ρ' : GalQ → Matrix κ κ ℚ_[ℓ], IsMotive w μ' ρ' ∧
      ∀ᶠ σ in 𝓝 1, ρ σ * f.map ((↑) : ℚ → ℚ_[ℓ]) = f.map ((↑) : ℚ → ℚ_[ℓ]) * ρ' σ
  riemann {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Matrix ι ι ℂ} {ρ} : IsMotive 1 μ ρ → μ * μ = μ →
    ∃ s : Finset Qbar, ∀ (K : Type) [Field K] [NumberField K] [Algebra K Qbar], ↑s ⊆ Set.range (algebraMap K Qbar) →
      ∃ (A : AbelianVariety K) (τ : Representation ℚ_[ℓ] Gal(Qbar/K) (ι → ℚ_[ℓ])), Nonempty (TateModule A τ) ∧
        ∀ (σ : Gal(Qbar/K)) (γ : GalQ), (∀ a, σ a = γ a) → τ σ = toLin' (ρ γ)
  faltings {ι : Type} [Fintype ι] {μ ρ} {u : Matrix ι ι ℚ_[ℓ]} : IsMotive 1 μ ρ → μ * μ = μ →
    (∀ᶠ σ in 𝓝 1, Commute (ρ σ) u) → u ∈ hodgeEnd ℚ_[ℓ] μ
  henniart {ι : Type} [Fintype ι] [DecidableEq ι] (j : ℚ_[ℓ] →+* ℂ) {H : Subgroup GalQ} {ρ : H →* Matrix ι ι ℚ_[ℓ]}
      {p₀ : ℕ} {y : ι → ℂ} {ϑ : GalQ → ℂ} : IsOpen (H : Set GalQ) → Continuous ρ →
    (∀ p v (σ : H), IsPrimeOver p v → p₀ ≤ p → IsFrob v 1 σ → ρ σ = 1) →
    (∀ p v f (σ : H), IsPrimeOver p v → p₀ ≤ p → IsFrob v (p ^ f) σ → ∃ a : ℚ, (ρ σ).trace = a) →
    y ≠ 0 → (∀ σ, (ρ σ).map j *ᵥ y = ϑ σ • y) →
    ∃ (n : ℕ) (w μ ρ' : _) (i : Matrix (Fin n) Unit ℂ) (q : _), IsMotive w μ ρ' ∧
      (∀ᶠ σ in 𝓝 1, Summand ((ρ' σ).map j) (ϑ σ • 1) i q) ∧ i * q ∈ hodgeEnd ℂ μ
  shimuraTaniyama {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (j : ℚ_[ℓ] →+* ℂ) {w} {μ : Matrix ι ι ℂ}
      {ρ : GalQ → Matrix ι ι ℚ_[ℓ]} {i : Matrix ι κ ℂ} {q : Matrix κ ι ℂ} :
    IsMotive w μ ρ → q * i = 1 → i * q ∈ hodgeEnd ℂ μ →
    ∃ p₀, ∀ᶠ σ in 𝓝 1, ∀ p v, IsPrimeOver p v → p₀ ≤ p → IsFrob v p σ → ∃ a, e a = (q * (ρ σ).map j * i).det ∧
      v a = (p : ℝ) ^ (-(q * μ * i).trace.re) ∧ ‖e a‖ ^ 2 = (p : ℝ) ^ (w * Fintype.card κ)

end ShtukaTheory.Abelian
