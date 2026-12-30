import Gln.GaussianModel.TensorProducts.LocalCalculus.Global
import Gln.GaussianModel.TensorProducts.Cycles.Defs
import Gln.GaussianModel.TensorProducts.CuspForms.Defs
import Gln.GaussianModel.TensorProducts.Base.Fibres

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real

variable {I P ι : Type} {n : I → ℕ} [Fintype I] {R : ι → ℝ}

def volumeClass [Factors I n P] (x E : I → P → ℝ) : Loc P := ∏ j, (-dv (x j) * (dv (x j) - dv (E j))) ^ (n j - 1)

def least (E : I → P → ℝ) (p : P) : ℝ := ⨅ j, E j p

variable [Setting I n P]

def squares (F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ) (a : ℝ → ℂ) (p : P) : ℂ := ∑ᶠ σ, a σ * (∏ j, ‖valueAt (F j) (chain j p) σ‖ ^ 2 : ℝ)

def Volume.HasPrime (R : ι → ℝ) (G : ι → Set P) : Prop :=
  ∃ q : ι → ℕ, Bounded R (fun i => (q i : ℝ)) ∧ ∀ i, (q i).Prime ∧ ∀ p, 0 < zp (q i) p → p ∈ G i

structure Volume.Profiles {𝕜 : Type} [RCLike 𝕜] (R : ι → ℝ) (ρ : ℝ) (α : ι → ℝ) (a : ι → ℝ → 𝕜) : Prop where
  position : Bounded R fun i => exp |α i|
  short {i σ} : a i σ ≠ 0 → |σ - α i| ≤ ρ
  lipschitz : ∃ K : ι → ℝ, Bounded R K ∧ ∀ i σ σ', ‖a i σ - a i σ'‖ ≤ K i * |σ - σ'|

variable (P) in
def HasVolume (N : I → ℕ) (F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ) (v : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ ⦃R α : ι → ℝ⦄ ⦃𝒯 : Theory R P⦄ ⦃B : I → ι → ℝ⦄ ⦃x E : I → ι → P → ℝ⦄ ⦃a : ι → ℝ → ℂ⦄ ⦃C : ι → P → ℝ⦄ ⦃y : ι → Cls P⦄,
    Volume.HasPrime R 𝒯.good → (∀ j i, N j ∈ 𝒯.levels (fun _ => chain j) i) → Volume.Profiles R (1 / 5) α a → (∀ j, 𝒯.Ends (fun _ => chain j) (B j) α (x j) (E j)) →
    (∀ j i, HeightLE (B j i) fun h => a i (position h) * trunc (F j) (R i) h) →
    Evals R 𝒯.good C (fun i => lab (squares (fun j => trunc (F j) (R i)) (a i)) * volumeClass (x · i) (E · i)) (fun i => least (E · i)) y →
    (_ : 𝒯.Label (fun i => least (E · i)) fun i => squares (fun j => trunc (F j) (R i)) (a i) := by assumption) →
    Negligible R fun i => deg (cl z * y i) - v * ∫ σ, a i σ * exp (-(half n * σ))

end GaussianTensorProducts
