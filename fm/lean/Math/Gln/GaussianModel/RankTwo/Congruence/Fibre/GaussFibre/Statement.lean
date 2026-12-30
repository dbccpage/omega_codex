import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P)

structure Keeps (X : Frame K P) (r C n ε ℓ : ℝ) (f : Fin 2 → Level) (Y M : Fin 2 → K.Mod Unit) : Prop where
  between (j) : Between 𝓢 X (Kind.far r C n (f j)).m (C * r) 0 ℓ (M j)
  near (j) : X.len (M j) (Y j) ≤ ℓ
  values (j) : (𝓢.g fun z => len (M 0 ⊔ M 1) (Y j ⊔ sub (X.kernel z)) + len (Y j) (M j ⊔ sub (X.kernel z))) ≤ ℓ * X.rank
  le_hull (c : Chart (M 0 ⊔ M 1)) (j) : (n ^ 2 - (∫ Λ, f j Λ ^ 2) - ε) * (r ^ 2 * X.κ * X.rank) ≤ (c.fibre X.kernel (M j)).hull 𝓢.g (n ^ 2 * r ^ 2 * X.κ)

variable {𝓢} (𝓕 : Frames 𝓢)

open Integers.Frames in
def Fibres : Prop := ∀ C₀, ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ C ≤ C₀, ∀ n ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ f : Level,
  (∀ Λ, |f Λ| ≤ C - 1) → |∫ Λ, f Λ| ≤ 1 / r ^ 2 → ∫ Λ, f Λ ^ 2 ≤ 1 / 8 →
  ∀ H, ∀ ℓ > 0, ∃ η > 0, ∀ᶠ X in 𝓕.frames (n * r ^ 2) (C * r), ∀ Y : Fin 2 → K.Mod Unit,
    (∀ j, let τ := Kind.far r C n (![f, 0] j); X.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η (Y j) ∧ twist H X.lat ≤ Y j) →
    ∃ (ρ : Fin 2 → ℝ) (δ k γ η' : ℝ), (∀ j, 0 < ρ j) ∧ 0 < δ ∧ 0 < k ∧ γ ∈ Set.Ioc 0 1 ∧ 0 < η' ∧ Flat 𝓢.g X.kernel ρ δ k Y ∧
      ∀ M : Fin 2 → K.Mod Unit, (∀ j, M j ≤ X.lat ∧ X.lat ≲ M j ∧ len (M j) (Y j) + len (twist k (Y j)) (M j) ≤ η') →
        (∀ θ > 0, Flat 𝓢.g X.kernel (fun j => (1 + γ) * ρ j) (10 * δ / γ) θ M) → Keeps 𝓢 X r C n ε ℓ ![f, 0] Y M

end RankTwoForms.Congruence.Fibre
