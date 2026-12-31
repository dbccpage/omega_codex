import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
variable {R Λ : Type} [Sections R] [Ring Λ]

variable (R) in
structure Formula where
  (src tgt : ℚ)
  (L E : R)

namespace Formula

def Over (f : Formula R) (𝓡 : Graded ℚ R) (T : ℚ) : Prop := f.L ∈ 𝓡.sec (f.tgt - T) ∧ f.E ∈ 𝓡.sec (f.tgt - f.src)

def val (f : Formula R) (N : SubquotientModule₂ ℚ R Λ) (T : ℚ) : Submodule Λ N.V := ((N.top f.src).map (N.act f.src f.tgt f.E) ⊔ N.bot f.tgt).comap (N.act T f.tgt f.L)

end Formula
end FormsAsCovers.Blur.ModuleRanks

namespace FormsAsCovers.Blur.Diagonal.Cells
open Grand GaussianFoundations GaussianFoundations.Laurent ModuleRanks
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 ℒ Λ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [Ring Λ]

def kernel (𝓒 : Cells n 𝔎 ℒ) (S : Square L n) (𝓢 : Graded (ℚ × ℚ) S.R) (B : SubquotientModule₂ (ℚ × ℚ) S.R Λ) (D : ℚ × ℚ) : Submodule Λ B.V :=
  ⨆ l, ⨅ i, (B.cut (S.eqs 𝓢 (𝓒.coset l i))).bot D

end FormsAsCovers.Blur.Diagonal.Cells
