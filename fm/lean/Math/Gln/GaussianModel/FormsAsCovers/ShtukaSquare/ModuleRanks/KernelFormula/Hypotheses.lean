import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ShtukaSquare

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Grand FormsAsCovers.Blur.True Diagonal
open scoped ENNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ H Λ : Type} [Group 𝔎] [Group H] [Preorder ℒ] [OrderBot ℒ] [Ring Λ]

namespace Formula

variable (M) in
abbrev sequences (ι : H →* 𝔾) : MulSemiringAction (ℕ → H) M.X.Lim := .compHom _ (ι.compLeft ℕ)

structure IsLabelled (𝓒 : Cells n 𝔎 ℒ) (ι : H →* 𝔾) (C : ℝ) : Prop where
  dense : ∃ incl : H →* 𝔎, (∀ g l, ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l) ∧ ∀ h, (𝓒.label (incl h)).1 = ι h
  hom : letI := sequences M ι; M.X.geometry.Uniform (ℕ → H) C
  pos : 0 < C
  small : ∃ C₀, 𝓒.IsSmall (Q.square mem) C₀
  settles : NearlyContainsFixedTheta γ

def Always (P : ℝ → Graded (ℚ × ℚ) (Q.square mem).R → (ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim) → Graded ℚ M.X.Lim → Prop) : Prop :=
  ∀ᶠ τ in atTop, ∀ᶠ 𝓢 in (Q.square mem).graded.large, ∀ ν Φ, IsDirect Q mem true ν τ 𝓢 Φ → ∀ᶠ 𝓡 in (sections M.X.Lim).large, 𝓢.Maps 𝓡 Prod.snd Φ → P ν 𝓢 Φ 𝓡

def total (𝓒 : Cells n 𝔎 ℒ) (𝓢 : Graded (ℚ × ℚ) (Q.square mem).R) (Φ : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim) (G : QuaternionForms.Gauge Λ) (N : SubquotientModule₂ ℚ M.X.Lim Λ)
    (l : ℒ) (t T : ℚ) : ℝ≥0∞ := ∑ i, (N.blur Φ (fun s => (Q.square mem).fst s) ((Q.square mem).eqs 𝓢 (𝓒.coset l i)) T).len G t

end Formula
end FormsAsCovers.Blur.ModuleRanks
