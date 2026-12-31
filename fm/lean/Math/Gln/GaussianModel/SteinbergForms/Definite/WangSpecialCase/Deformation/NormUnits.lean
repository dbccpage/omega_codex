import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RemainingPrimes
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Defs

noncomputable section

namespace SteinbergForms.Deform
open Abelian SteinbergRankThree.Half Filter NumberField GaussianFoundations.Ideles
open scoped NNReal

variable [Datum]

def ellUnits : Subgroup D'ˣ where
  carrier := {d | ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → absReducedNorm v d.1 = 1}
  one_mem' := by simp
  mul_mem' a b v m := by rw [Units.val_mul, map_mul, a v m, b v m, one_mul]
  inv_mem' a v m := by rw [Units.val_inv_eq_inv_val, map_inv₀, a v m, inv_one]

theorem le_ellUnits : Γ ≤ ellUnits := fun _ m _ _ => by simp [absReducedNorm_apply, mem_Γ.1 m]

theorem ellUnits.norm_det (d : ellUnits) (i) : ‖(unitMat d.1 i).1.det‖₊ = 1 := NNReal.eq <| by
  have : ‖embL i (baseReducedNorm d.1.1)‖ = 1 := (norm_embL ..).trans (d.2 _ (Hasse.ell_mem_lam i))
  fin_cases i <;> simpa using this

theorem ellUnits.norm_matM {τ : M →+* PadicAlgCl ℓ} (h : ∀ i, τ.comp (algebraMap F M) ≠ (algebraMap ℚ_[ℓ] _).comp (embL i)) (d : ellUnits) (j k) :
    ‖τ (matM d.1.1 j k)‖ ≤ 1 :=
  have ⟨_, o, m, e⟩ := exists_place_rest h
  (ramified_D' o m).norm_matM_le_one τ e (by simp [d.2 _ m]) j k

theorem IsFrame.turn {R h} (f : IsFrame R h) (d : ellUnits) : IsFrame R (unitMat d.1 * h) := fun i => by
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, nnnorm_mul, ellUnits.norm_det, one_mul]; exact f i

variable {ι : Type} [Fintype ι] [DecidableEq ι] {block : ι → Option (Fin 2)} {q : ℕ} {φ log : Abelian.Germ ι ι Cl} {Lifts : Γ → ℕ → Abelian.Germ ι ι Cl → Prop}

def Tubes.Admits (E : Tubes block q φ log Lifts) (L : ellUnits → ℕ → Abelian.Germ ι ι Cl → Prop) : Prop := ∀ d j, ∃ A : GL ι Cl,
  (∀ b c, A.1 b c ∈ E.field.int ∧ A⁻¹.1 b c ∈ E.field.int) ∧ (∀ b c, block b ≠ none ∨ block c ≠ none → A.1 b c = (1 : Matrix ι ι Cl) b c) ∧
    ∀ R h, IsFrame R h → ∀ ε > 0, ∀ᶠ k in atTop, ∀ ψ, L d j ψ → ∀ z ∈ region (Fin 2 → Hs m) R, E.Carries ψ A (unitMat d.1 * h) h z R j k ε

end SteinbergForms.Deform
