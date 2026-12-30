import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.MixedDegrees

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms
open scoped ENNReal

section
variable {R Λ V 𝔻 Ω : Type} [Ring R] [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] [AddCommGroup 𝔻]

variable (Λ V) in
def column (n : Ω → R) : V →ₗ[Λ] Ω → V := .pi fun ω => DistribSMul.toLinearMap Λ V (n ω)

@[simp] theorem column_apply (n : Ω → R) (ξ : V) (ω) : column Λ V n ξ ω = n ω • ξ := rfl

def spanOf (Γ : 𝔻 → Submodule Λ V) (𝓢 : Set (𝔻 × (Ω → R))) (D : 𝔻) : Submodule Λ (Ω → V) := ⨆ p ∈ 𝓢, (Γ (D - p.1)).map (column Λ V p.2)

def tensorLen (G : Gauge Λ) (Γ Z : 𝔻 → Submodule Λ V) (Gen Rel : Set (𝔻 × (Ω → R))) (D : 𝔻) : ℝ≥0∞ :=
  G (spanOf Γ Gen D) (spanOf Γ Rel D ⊔ spanOf Z Gen D)

def mapColumns (φ : R → R) (𝓢 : Set (𝔻 × (Ω → R))) : Set (𝔻 × (Ω → R)) := (fun p => (p.1, fun ω => φ (p.2 ω))) '' 𝓢

end

variable {R : Type} [Sections R]

structure Space.Quotient (Y : Space R) extends Space R where
  mult : ℝ
  len_eq {ι : Type} [Fintype ι] {s : ι → R} {w : ι → ℝ} (T : ℝ) : (∀ j, s j ∈ sec R (w j)) →
    toSpace.len (⨆ j, toSpace.im (s j) (T - w j)) = mult * Y.len (⨆ j, Y.im (s j) (T - w j))
  Z : ℝ → Submodule Λ Amb
  le (t : ℝ) : Z t ≤ Γ t
  stable {a t : ℝ} {s : R} {ξ : Amb} : s ∈ sec R a → ξ ∈ Z t → s • ξ ∈ Z (a + t)

def Space.Quotient.size {Y : Space R} (M : Y.Quotient) (t : ℝ) : ℝ := (M.G (M.Γ t) (M.Z t)).toReal

end FormsAsCovers.Blur
