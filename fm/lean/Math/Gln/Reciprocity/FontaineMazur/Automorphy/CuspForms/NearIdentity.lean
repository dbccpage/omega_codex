import Gln.Reciprocity.FontaineMazur.Automorphy.Defs

open NumberField Filter Real

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n j : ℕ}

def SmallNearSeries (a : Place K → Fin n → ℂ) (j : ℕ) (θ : ℝ) : Prop :=
  ∃ c₁ : ℕ, ∀ B m c : ℕ, ∃ N₀ ≥ 2, (discr K).natAbs ∣ N₀ ∧ ∀ᶠ e : ℕ in atTop, ∃ w : G K j → ℂ, IsSeed (N₀ ^ e) m w ∧
    ∀ (u : Fin j → Adele K) h (M : ℕ), 0 < M → (∀ i, ‖(u i).1‖ ≤ M) → (∀ i v, ‖at_ v ((M : Adele K) * u i)‖ ≤ 1) →
      c₁ * log M ≤ degree h → e * log N₀ ≤ degree h → degree h ≤ c * (e * log N₀) → SlopesLE (θ * degree h) h →
      ‖series (lower (off N₀ a) w) u h‖ ≤ exp (-B * degree h)

theorem SmallSeries.near {a : Place K → Fin n → ℂ} {θ : ℝ} (h : SmallSeries a j θ) : SmallNearSeries a j θ :=
  ⟨0, fun B m c => (h B m c).imp fun _ h => ⟨h.1, h.2.1, h.2.2.mono fun _ => .imp fun _ h =>
    ⟨h.1, fun u g _ _ _ _ _ => h.2 u g⟩⟩⟩

end FontaineMazurTheory.Automorphy
