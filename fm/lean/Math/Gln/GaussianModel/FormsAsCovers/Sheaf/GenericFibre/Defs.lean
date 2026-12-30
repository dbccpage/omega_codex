import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.RanksVolumes

noncomputable section

namespace FormsAsCovers.Sheaf.Same

open GaussianFoundations.Laurent Grand Grand.Variety Filter Topology

variable {K k EB EY EX : Type} [OpField K] [OpField k] [Consts K k] [AddCommGroup EB] [Module ℚ EB] [AddCommGroup EY] [Module ℚ EY]
  [AddCommGroup EX] [Module ℚ EX] {dB dY dX : ℕ}

def lift (f : EY →+ EX) (g : EB →+ EX) (a : Val EY → ℝ) (D : Val EB → ℝ) (G : Val EX) : ℝ := a (G.comp f) + D (G.comp g)

structure TotalSpaceStructure (B : Variety K EB dB) (Y : Variety k EY dY) (X : Variety K EX dX) where
  onB : k →ₒ B.Lim
  onX : Y.F →ₒ X.Lim
  up : B.Lim →ₒ X.Lim
  up_onB (c : k) : up (onB c) = onX (emb k Y.F c)
  const (a : K) : up (onB (emb K k a)) = emb _ X.Lim (UltraPower.diag late a)
  disjoint {V : Set Y.F} {Λ : ℝ} : V.Finite → 0 < Λ → excess k Λ V ∅ ≤ @excess B.Lim X.Lim _ _ ⟨up⟩ Λ (onX '' V) ∅
  fibre : EY →+ EX
  base : EB →+ EX
  unit_fibre (φ : EY) : onX (Y.x φ) = X.unit (fibre φ)
  unit_base (φ : EB) : up (B.unit φ) = X.unit (base φ)
  absorbs : ∃ t > (0 : ℝ), t • X.H ≤ lift fibre base Y.H B.H
  up_mem {D s} : IsPolytope D → s ∈ B.𝒜 D → up s ∈ X.𝒜 (lift fibre base 0 D)
  ratio (c : k) {ε : ℝ} : 0 < ε → ∃ D, IsPolytope D ∧ ∃ σ ∈ B.𝒜 D, IsUnit σ ∧ ∃ β ∈ B.𝒜 D, ‖onB c * σ - β‖ ≤ ε
  narrow {t ε : ℝ} : 0 < t → 0 < ε → ∀ᶠ i in late, ∃ D, IsPolytope D ∧ ∃ σ ∈ X.𝒜 (lift fibre base (t • Y.H) D), IsUnit σ ∧
    ∃ y : X.Lim, ‖y‖ ≤ ε ∧ ∀ s ∈ Y.base i, ∃ β ∈ X.𝒜 (lift fibre base (t • Y.H) D), y ∣ σ * onX s - β
  c : ℝ
  pos : 0 < c
  vol {a D} : IsPolytope a → IsPolytope D →
    Tendsto (fun N : ℕ => X.vol (lift fibre base a ((N : ℝ) • D)) / N ^ dB) atTop (𝓝 (c * Y.vol a * B.vol D))

end FormsAsCovers.Sheaf.Same
