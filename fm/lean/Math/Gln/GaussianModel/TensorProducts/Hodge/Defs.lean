import Gln.GaussianModel.TensorProducts.Cycles.Defs
import Gln.GaussianModel.TensorProducts.CuspForms.Defs
import Gln.GaussianModel.TensorProducts.Base.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ}

def factorCutoff (ρ σ : ℝ) : ℂ := plateau (-(ρ / 2)) (ρ / 2) (ρ / 2) σ

variable (F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ) (ρ : ℝ)

abbrev cuspLabel (r a : ℝ) (k : I) (p : P) : ℂ := weight (cuspWeight (F k) (factorCutoff ρ) r a) (chain k p)

def core (r a : ℝ) : Set P := {p | ∀ k, cuspLabel F ρ r a k p ≠ 0}

def Theory.IsProduct (𝒯 : Theory R P) (α : ι → ℝ) (X : ι → Loc P) : Prop := ∃ (B : I → ι → ℝ) (x E : I → ι → P → ℝ),
  (∀ k, 𝒯.Weighs (fun _ => chain k) (B k) α (x k) (E k) fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)) ∧
    X = fun i => ∏ k, test (n k) (cuspLabel F ρ (R i) (α i) k) (x k i) (E k i)

end GaussianTensorProducts
