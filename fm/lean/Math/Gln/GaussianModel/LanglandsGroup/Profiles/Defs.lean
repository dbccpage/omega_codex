import Gln.GaussianModel.Foundations.CurveSquare.Profile
import Gln.GaussianModel.Foundations.Zeros.Energy

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Rules

variable {Z : Flow}

structure IsBump (ψ : Z → ℝ) : Prop where
  nonneg : 0 ≤ ψ
  continuous : Continuous ψ
  compact : HasCompactSupport ψ

theorem IsBump.profile {ψ : Z → ℝ} (h : IsBump ψ) : IsProfile ψ := ⟨h.nonneg, h.continuous.integrable_of_hasCompactSupport h.compact, h.compact⟩

theorem IsBump.isOpen {ψ : Z → ℝ} (h : IsBump ψ) : IsOpenProfile ψ := .of_continuous h.profile h.continuous

theorem IsBump.sum {ι : Type*} (s : Finset ι) {ψ : ι → Z → ℝ} (h : ∀ i, IsBump (ψ i)) : IsBump (∑ i ∈ s, ψ i) :=
  Finset.sum_induction _ _ (fun _ _ a b => ⟨add_nonneg a.1 b.1, a.2.add b.2, a.3.add b.3⟩) ⟨le_rfl, continuous_const, .zero⟩ fun i _ => h i

def Composes (φ ψ Ψ : Z → ℝ) : Prop := ∀ σ τ, 0 < φ σ → 0 < ψ τ → φ σ + ψ τ / Z.exp σ ≤ Ψ (σ * τ)

variable (Z) in
structure Letters where
  ψ (n : ℕ) : Fin n → Bool → Z → ℝ
  bump (n l b) : IsBump (ψ n l b)
  central (n l b) (u z : Z) : ψ n l b (u * z) = ψ n l b (z * u)
  mass_eq (n l b) : mass (ψ n l b) = 1 / n
  pos_mem {n l b z} : ψ n l b z ≠ 0 → Z.pos z ∈ Set.Ioo 0 1
  disjoint {n l l' b b' z z'} : ψ n l b z ≠ 0 → ψ n l' b' z' ≠ 0 → Z.pos z = Z.pos z' → l = l' ∧ b = b'
  ρ : Z → ℝ
  continuous_ρ : Continuous ρ
  ρ_pos {g} : Z.pos g = 0 → g ≠ 1 → 0 < ρ g
  mass_inf (n l b) {g} : Z.pos g = 0 → mass (ψ n l b ⊓ fun z => ψ n l b (g * z)) = (1 - ρ g) / n

namespace Letters
variable (P : Letters Z) {n : ℕ} (y : Fin n → Bool)

def word : Z → ℝ := ∑ l, P.ψ n l (y l)

theorem word_apply (z) : P.word y z = ∑ l, P.ψ n l (y l) z := Finset.sum_apply ..

theorem bump_word : IsBump (P.word y) := .sum _ fun _ => P.bump ..

theorem mass_word (p : 0 < n) : mass (P.word y) = 1 := by
  have := P.mass_eq n
  simp only [mass, word_apply] at this ⊢
  rw [MeasureTheory.integral_finsetSum _ fun _ _ => (P.bump ..).profile.integrable]
  simp [this, p.ne']

theorem pos_word {z} (h : P.word y z ≠ 0) : Z.pos z ∈ Set.Ioo 0 1 := by
  rw [word_apply] at h
  obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact P.pos_mem h

end Letters

structure Margins (𝓔 : Zeros.Energy Z) {A : Type} (Ψ : A → Z → ℝ) (δ : ℝ) where
  fin (y) : 𝓔.Fin (Ψ y)
  β : Z → ℝ
  bump_β : IsBump β
  fin_β : 𝓔.Fin β
  pos_β {z} : β z ≠ 0 → |Z.pos z| < 1 / 2
  N : ℕ
  N_pos : 0 < N
  mass_β : mass β = 1 / N
  mass_β_le : mass β ≤ δ / 2
  error : comass β + 𝓔.E β ≤ (1 + δ) * mass β
  χ : A → Z → ℝ
  bump_χ (y) : IsBump (χ y)
  χ_le (y) : χ y ≤ Ψ y
  mass_χ (y) : 1 - δ ≤ mass (χ y)
  composes_χ (y) : Composes β (χ y) (Ψ y)
  φ : A → Z → ℝ
  bump_φ (y) : IsBump (φ y)
  φ_le (y) : φ y ≤ Ψ y
  mass_φ (y) : 1 - δ * mass β ≤ mass (φ y)
  α : Z → ℝ
  bump_α : IsBump α
  fin_α : 𝓔.Fin α
  pos_α {z} : α z ≠ 0 → |Z.pos z| < 1 / 2
  composes_φ (y) : Composes (φ y) (Z.adj α) (Ψ y)
  (w e : ℕ)
  w_pos : 0 < w
  mass_α : 2 ^ e * mass α = w
  mass_α_lt : mass α < 1
  wide (y) : mass β * comass (Ψ y) + 𝓔.E (Ψ y) ≤ δ * mass β * w

def Moderate (𝓔 : Zeros.Energy Z) : Prop := ∃ (P : Letters Z) (C : ℝ), ∀ n > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
  ∃ M : Margins 𝓔 (P.word (n := n)) δ, M.e ≤ C * (1 + Real.log (n / δ))

end LanglandsGroupTheory
