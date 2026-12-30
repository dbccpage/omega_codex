import Gln.GaussianModel.MaassForms.Curve.Defs

noncomputable section
namespace Maass
open GaussianFoundations Filter Function

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

def Frame.diagonalRank (T T' : Frame k G P) (ψ : Profile G) : ℝ := rk (T.D T' ψ) / (T.unit * T'.unit)

namespace Curve
variable (C : Curve k G P)

def HasEnergy (ψ : Profile G) (e : ℝ) : Prop := ∀ ε > 0, ∀ w, ∃ T ∈ C.frames, ∃ T' ∈ C.frames, Disjoint T.sites T'.sites ∧
  w ≤ T.width ∧ w ≤ T'.width ∧ |(T.width - ψ.mass) * (T'.width - ψ.mass) - T.diagonalRank T' ψ - e| ≤ ε

def Obstructed (ψ : Profile G) (r : ℝ) : Prop := ∀ a > 0, ∀ b > 0, a * b < r ^ 2 → ∃ T ∈ C.frames, ∃ T' ∈ C.frames,
  Disjoint T.sites T'.sites ∧ T.width = ψ.mass + a ∧ T'.width = ψ.mass + b ∧ T.D T' ψ = ⊥

def Jensen (c : ℝ) : Prop := ∀ (ψ : Profile G) (t : ℝ), (∀ g, ψ g ≤ t) → ∀ δ > 0, ∀ᶠ β in thin G, ∀ T ∈ C.frames, ∀ T' ∈ C.frames,
  Disjoint T.sites T'.sites → ∀ (n : ℕ) (x : Fin n → P), Pairwise (Disjoint on fun i => β.about (x i)) →
    T.width + T'.width + c * t < n * β.mass → ∀ X ≤ T.K 0 ⊓ T'.K 0,
      (∀ i, X ≤ T.box T' (ψ.about (x i)) (β.about (x i))) → X ≤ T.D T' (ψ.lower δ)

structure HasSpectrum (Smooth : Profile G → Prop) (hs op : Profile G → ℝ) : Prop where
  energy {ψ} : Smooth ψ → C.HasEnergy ψ (hs ψ ^ 2)
  obstructed {ψ} : Smooth ψ → C.Obstructed ψ (op ψ)
  jensen : ∃ c, C.Jensen c

end Curve
end Maass
