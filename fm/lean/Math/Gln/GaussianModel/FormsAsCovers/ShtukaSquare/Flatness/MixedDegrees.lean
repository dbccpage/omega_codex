import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Torsion

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology

variable {R : Type} [Sections R] (𝔾 : Type) [Group 𝔾] [MulSemiringAction 𝔾 R]

structure Space.Strong (Y : Space R) : Prop where
  kernel {ι : Type} [Fintype ι] {g p : ι → R} {t : ι → ℝ} {ξ : ι → Y.Amb} : (∀ j, ξ j ∈ Y.Γ (t j)) → ∑ j, g j • ξ j = 0 → ∑ j, p j • ξ j ≠ 0 →
    ∃ b : ι → R, (∀ j, b j ∈ sec R (t j)) ∧ ∑ j, g j * b j = 0 ∧ ∑ j, p j * b j ≠ 0
  len (g : 𝔾) {ι : Type} [Fintype ι] {s : ι → R} {w : ι → ℝ} (T : ℝ) : (∀ j, s j ∈ sec R (w j)) →
    Y.len (⨆ j, Y.im (g • s j) (T - w j)) = Y.len (⨆ j, Y.im (s j) (T - w j))

def Space.Uniform (Y : Space R) (C : ℝ) : Prop := ∀ ⦃w t ε : ℝ⦄, 0 < w → C * w ≤ w + t → 0 < ε → ∃ N : ℕ, ∀ σ ∈ sec R w, ε ≤ ‖σ‖ →
  ∃ (g : Fin N → 𝔾) (c : Fin N → consts R), Y.G (Y.Γ (w + t)) (⨆ i, Y.im (c i * g i • σ) t) ≤ .ofReal ε

end FormsAsCovers.Blur
