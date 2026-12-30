import Gln.GaussianModel.RankTwo.Square.Defs

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations

def principalPosition : MainLog →+ Posn := .mk' (fun x => (x.1, fun i => x.2 i, 0)) fun _ _ => Prod.ext rfl (Prod.ext rfl (add_zero _).symm)

@[simp] theorem principalPosition_fst (x) : (principalPosition x).1 = x.1 := rfl

def Semiconcave (M : ℝ) (φ : Posn → ℝ) : Prop := ∀ y, ∃ s : MainLog →ₗ[ℝ] ℝ, ∀ x, φ (y + principalPosition x) ≤ φ y + s x + M * ‖x‖ ^ 2

structure Gentle (R M : ℝ) (φ : Posn → ℝ) : Prop where
  nonneg (σ) : 0 ≤ φ σ
  near {σ} : φ σ ≠ 0 → |σ.1| ≤ R
  semiconcave : Semiconcave M φ

class Margins {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) : Prop where
  out (R) : ∃ C > 0, ∀ {M φ}, Gentle R M φ → Q.Tame φ ∧
    ∀ (F : Q.Factor) {w}, C * M ≤ w → w ≤ F.width → SlopesGe 0 ⊥ (F.K φ ⊓ F.T w) (-(C * M))

end RankTwoForms.Square
