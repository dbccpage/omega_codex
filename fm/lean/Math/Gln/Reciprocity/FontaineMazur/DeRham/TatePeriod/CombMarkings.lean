import Gln.Reciprocity.FontaineMazur.Registers.Equivariant

noncomputable section

open Real Set Discrete FontaineMazurTheory.Fibres

namespace FontaineMazurTheory.DeRham.Tate

def tooth (J i : ℕ) : Set ℝ := Ico (-((i + 1 : ℝ) / J)) (-((i : ℝ) / J))

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G]

open Classical in
def teethMarking (ρ : K →* LocalPerm) (y : RealFiltration G.Sub) (J : ℕ) (A : Finset ℕ) : Marking K G.toBundle :=
  fun u κ => if ∃ i ∈ A, u ∈ tooth J i then (ρ κ)⁻¹ • y else 0

def LosesNothing (loss : (K → RealFiltration G.Sub) → ℝ) (C : ℕ) (γ : ℝ) : Prop :=
  ∀ (ρ : K →* LocalPerm) ⦃y : RealFiltration G.Sub⦄ ⦃J : ℕ⦄ ⦃A : Finset ℕ⦄ ⦃M b x δ : ℝ⦄, C ≤ M → γ ≤ M →
    J + 1 ≤ M → A ⊆ .range J → y.IsBounded M → HtLE y 0 → 0 < b → M ^ C ≤ exp x →
    b * exp x / M ≤ δ → δ ≤ b * exp x →
    (∀ p : ℕ, p.Prime → p ∉ bad → x ≤ log p → log p ≤ C * x →
      mismatch V p δ (eta V b (teethMarking ρ y J A) x 1) (eta V b (teethMarking ρ y J A) (x + log p)) ≤
        δ * log p / M ^ C) →
    loss (δ.toNNReal • eta V b (teethMarking ρ y J A) x) ≤ δ ^ 2 / M

end FontaineMazurTheory.DeRham.Tate
