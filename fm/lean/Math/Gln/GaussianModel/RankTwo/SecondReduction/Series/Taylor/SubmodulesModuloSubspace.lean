import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Integers.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

theorem inf_sup_of_sup_inf {A : Type*} [Lattice A] [IsModularLattice A] {X Y Z : A} (h : (Y ⊔ Z) ⊓ X = Y ⊓ X ⊔ Z ⊓ X) : Y ⊓ Z ⊔ X = (Y ⊔ X) ⊓ (Z ⊔ X) := by
  refine le_antisymm (by order) ?_
  rw [sup_comm Y X, sup_inf_assoc_of_le _ le_sup_right]; refine sup_le le_sup_right ?_
  calc Y ⊓ (Z ⊔ X) ≤ (Z ⊔ X) ⊓ (Y ⊔ Z) ⊓ Y := by order
    _ ≤ (Y ⊓ X ⊔ Z) ⊓ Y := by rw [sup_inf_assoc_of_le X le_sup_right, inf_comm X, h]; order
    _ ≤ _ := by rw [sup_inf_assoc_of_le _ inf_le_left]; order

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {E : K.Sub Unit} {Y Z : K.Mod ι}

theorem len_sup_sup_right (X Y Z : K.Mod ι) : len (X ⊔ Z) (Y ⊔ Z) = len X (Y ⊔ Z) := len_sup_of_le le_sup_right

variable (e : On S E) (y : Lies Sᶜ Y) (z : Lies Sᶜ Z)
include e y z

theorem len_sup_pow (w : Y ≲ Z := by within) : len Y (Z ⊔ sub (E.pow ι)) = (1 - rk E) * len Y Z := by
  have h := len_smul_right (lat E) (Y ⊔ Z) Z
  have s := len_split ((sub E).pow ι) (le_sup_right : Z ≤ Y ⊔ Z)
  rw [lat_smul, lat_smul, len_inf_of_le inf_le_right, fibreRank_lat, len_sup] at h
  rw [h, len_sup_of_le le_sup_left, len_sup] at s
  rw [Lax.map_pow]; linarith

theorem sup_inf_pow : (Y ⊔ Z) ⊓ sub (E.pow ι) = Y ⊓ sub (E.pow ι) ⊔ Z ⊓ sub (E.pow ι) := by
  rw [Lax.map_pow, ← lat_smul, ← lat_smul, ← lat_smul, smul_sup_eq]

theorem inf_sup_pow : Y ⊓ Z ⊔ sub (E.pow ι) = (Y ⊔ sub (E.pow ι)) ⊓ (Z ⊔ sub (E.pow ι)) := inf_sup_of_sup_inf (sup_inf_pow e y z)

omit z in
theorem comap_sup_pow (f : Mat κ ι) : Y.comap f ⊔ sub (E.pow κ) = (Y ⊔ sub (E.pow ι)).comap f := by
  have m : (sub (E.pow κ)).map f = sub (E.pow ι) ⊓ Lin.Sub.map f ⊤ := by
    have := smul_map (I := lat E) (Y := (⊤ : K.Mod κ)) f
    rw [lat_smul, lat_smul] at this; simpa [inf_comm] using this.symm
  have k : Lin.Sub.ker f ≤ Y.comap f ⊔ sub (E.pow κ) := le_sup_of_le_left (comap_mono f bot_le)
  have i (X : K.Mod ι) : (X.comap f).map f = Lin.Sub.map f ⊤ ⊓ X := by simpa using map_inf_comap f ⊤ X
  rw [← sup_eq_left.2 k, ← Lin.Sub.comap_map, Lin.Sub.map_sup, m, i, ← sup_inf_assoc_of_le _ inf_le_left, inf_sup_pow e (by sites) y,
    ← (gc f).u_l_u_eq_u (Y ⊔ _), i]
  congr 1; order

end RankTwoForms.Integers.Taylor
