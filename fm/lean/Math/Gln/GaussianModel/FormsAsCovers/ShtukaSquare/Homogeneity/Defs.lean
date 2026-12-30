import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Defs

noncomputable section
namespace FormsAsCovers.Blur.Homog
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

variable {R : Type} [Sections R]

structure Lattices (Y : Space R) (ℬ : Type) where
  O : Subring Y.Λ
  Len : Gauge O
  L (b : ℬ) (t r : ℝ) : Submodule O Y.Amb
  A (b : ℬ) (t r : ℝ) : AddSubgroup R
  mem_Γ {b t r ξ} : ξ ∈ L b t r → ξ ∈ Y.Γ t
  anti (b t) : Antitone (L b t)
  A_anti (b t) : Antitone (A b t)
  mul_mem {b a t r r' s s'} : s ∈ A b a r → s' ∈ A b t r' → s * s' ∈ A b (a + t) (r + r')
  smul_mem {b a t r r' s ξ} : s ∈ A b a r → ξ ∈ L b t r' → s • ξ ∈ L b (a + t) (r + r')
  len (b) {t r r'} : 0 < t → r ≤ r' → Len (L b t r) (L b t r') = .ofReal ((r' - r) * Y.len (Y.Γ t))
  le_len (b) {t r r'} (X : Submodule Y.Λ Y.Amb) : 0 < t → r ≤ r' → .ofReal (r' - r) * Y.G (Y.Γ t) X ≤ Len (L b t r) (X.restrictScalars O ⊔ L b t r')

namespace Lattices
variable {Y : Space R} {ℬ : Type} (V : Lattices Y ℬ)

def mul (s : R) : Y.Amb →ₗ[V.O] Y.Amb := (DistribSMul.toLinearMap Y.Λ Y.Amb s).restrictScalars V.O

@[simp] theorem mul_apply (s : R) (ξ) : V.mul s ξ = s • ξ := rfl

def ker (b : ℬ) (σ : R) (w t r r' : ℝ) : ℝ≥0∞ := V.Len (V.L b t r ⊓ (V.L b (w + t) r').comap (V.mul σ)) (V.L b t r')

structure Symmetric (𝔾 : Type) [Group 𝔾] [MulSemiringAction 𝔾 R] [MulAction 𝔾 ℬ] : Prop where
  mem (g : 𝔾) {b a r s} : s ∈ V.A b a r → g • s ∈ V.A (g • b) a r
  ker (g : 𝔾) {b w σ} (t r r') : σ ∈ V.A b w 0 → V.ker (g • b) (g • σ) w t r r' = V.ker b σ w t r r'

def Integral (o : ℬ) : Prop :=
  ∀ ⦃w σ⦄, 0 < w → σ ∈ sec R w → σ ≠ 0 → ∀ δ > 0, ∀ S : Finset ℝ,
    ∃ τ ∈ AddSubgroup.closure {s | ∃ c ∈ consts R, ∃ b ∈ sec R w, s = c * σ * b}, τ ∈ V.A o (2 * w) 0 ∧
      ∀ T ∈ S, 0 < T → ∀ᶠ M in atTop, V.ker o τ (2 * w) T 0 M ≤ .ofReal (δ * M)

end Lattices
end FormsAsCovers.Blur.Homog
