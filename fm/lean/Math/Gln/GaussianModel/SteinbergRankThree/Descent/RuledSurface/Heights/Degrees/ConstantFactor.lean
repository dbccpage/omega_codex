import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Cost

namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Slopes
variable {Ω Ω' : Lin} {ι : Type} [Finite ι] {X Y : Ω.Sub ι} {C E : Ω.Sub Unit} {u v m : ℝ}

def pullClass (φ : Hom Ω Ω') (P : Class Ω') : Class Ω where
  Mem X := P (φ X)
  top := by simp
  inf x y := by simpa only [Hom.map_inf] using P.inf x y
  map x := by simpa only [Hom.map_map] using P.map x
  comap x := by simpa only [Hom.map_comap] using P.comap x

@[simp] theorem pullClass_apply {φ : Hom Ω Ω'} {P : Class Ω'} : pullClass φ P X ↔ P (φ X) := .rfl

variable [Tensor Ω]

theorem spectator_le {P : Ω.Sub ι → Prop} {t : Ω.Sub ι → ℝ} (H : ∀ X, P X → m ≤ t X + u * exc X Y + v * exc Y X) (x : P X) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (c : IsCompl C E) (i : Indep Y C) (j : Indep Y E) (copy : ∀ g X, P X → P (perm g X) ∧ t (perm g X) = t X)
    (sup : ∀ Z, P Z → Indep Z E → P (X ⊔ Z ⊓ E.pow ι) ∧ t (X ⊔ Z ⊓ E.pow ι) ≤ t X + rk E * t Z) :
    rk C * m ≤ t X + u * exc X Y + v * exc (Y ⊓ C.pow ι) X := by
  have : Nonempty {X // P X} := ⟨X, x⟩
  let f (X : {X // P X}) := t X + u * exc X.1 Y + v * exc Y X.1
  have le := ciInf_le (f := f) ⟨m, Set.forall_mem_range.2 fun X => H X X.2⟩
  have r : rk E = 1 - rk C := by have := rk_sup_add_inf C E; simp [c.sup_eq_top, c.inf_eq_bot] at this; linarith
  suffices h : iInf f - (t X + u * exc X Y + v * exc (Y ⊓ C.pow ι) X) ≤ rk E * ⨅ X, f X by
    rw [r] at h; linear_combination h + mul_le_mul_of_nonneg_left (le_ciInf (f := f) fun X => H X X.2) (rk_nonneg C)
  rw [Real.mul_iInf_of_nonneg (rk_nonneg E)]
  refine le_ciInf fun ⟨Z, p⟩ => ?_
  obtain ⟨σ, fix, z⟩ := exists_away j Z
  obtain ⟨q, e⟩ := copy σ Z p
  dsimp only [f] at le ⊢
  rw [← (perm σ).excess_hom_eq Z, ← (perm σ).excess_hom_eq Y Z, fix, ← e]
  generalize perm σ Z = Z at z q
  have e₁ := excess_sup_sup X (Z ⊓ E.pow ι) Y (Y ⊓ E.pow ι)
  have e₂ := excess_sup_sup (Y ⊓ C.pow ι) (Y ⊓ E.pow ι) X (Z ⊓ E.pow ι)
  rw [sup_inf_self, excess_inf_pow₃ z j] at e₁
  rw [← inf_pow_sup i j, c.sup_eq_top, Lin.Sub.pow_top, inf_top_eq, excess_inf_pow₃ j z] at e₂
  linear_combination le ⟨_, (sup Z q z).1⟩ + u * e₁ + v * e₂ + (sup Z q z).2

end SteinbergRankThree.Descent.Heights
