import Gln.Reciprocity.FontaineMazur.Ground.Bundle

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace}

structure Tensor (E F P : Bundle Λ) where
  left : BoundedLatticeHom E.Sub P.Sub
  right : BoundedLatticeHom F.Sub P.Sub
  val_inf : ∀ S T, val (left S ⊓ right T) = val S * val T
  lat : E.Lat → F.Lat → P.Lat
  lat_o : lat E.o F.o = P.o
  inf_lat : ∀ Y Y' Z, lat (Y ⊓ Y') Z = lat Y Z ⊓ lat Y' Z
  lat_inf : ∀ Y Z Z', lat Y (Z ⊓ Z') = lat Y Z ⊓ lat Y Z'
  vadd_lat : ∀ (δ : Λ) Y Z, lat (δ +ᵥ Y) Z = δ +ᵥ lat Y Z
  lat_vadd : ∀ (δ : Λ) Y Z, lat Y (δ +ᵥ Z) = δ +ᵥ lat Y Z
  val_lat : ∀ Y Z, val (lat Y Z) = F.dim * val Y + E.dim * val Z
  cut_left : ∀ S Y Y' Z, (left S).cut (lat Y Z) (lat Y' Z) = lat (S.cut Y Y') Z
  cut_right : ∀ T Y Z Z', (right T).cut (lat Y Z) (lat Y Z') = lat Y (T.cut Z Z')
  finDeg_left : ∀ {S}, S.FinDeg → (left S).FinDeg
  finDeg_right : ∀ {T}, T.FinDeg → (right T).FinDeg
  lat_deg_inf : ∀ Y Z {S T}, S.FinDeg → T.FinDeg →
    (lat Y Z).deg (left S ⊓ right T) = val T * Y.deg S + val S * Z.deg T
  lat_deg_sup : ∀ Y Z {S T}, S.FinDeg → T.FinDeg →
    (lat Y Z).deg (left S ⊔ right T) + (lat Y Z).deg (left S ⊓ right T) =
      (lat Y Z).deg (left S) + (lat Y Z).deg (right T)
  lat_slopesLE : ∀ {Y Z S' S T' T a b}, SlopesLE Y.deg S' S a → SlopesLE Z.deg T' T b →
    SlopesLE (lat Y Z).deg (left S' ⊓ right T ⊔ left S ⊓ right T') (left S ⊓ right T) (a + b)

namespace Tensor

attribute [simp] val_inf lat_o vadd_lat lat_vadd val_lat

variable {E F P : Bundle Λ} (t : Tensor E F P)

@[simps] def swap : Tensor F E P where
  left := t.right
  right := t.left
  val_inf S T := by rw [inf_comm, t.val_inf, mul_comm]
  lat Z Y := t.lat Y Z
  lat_o := t.lat_o
  inf_lat _ _ _ := t.lat_inf ..
  lat_inf _ _ _ := t.inf_lat ..
  vadd_lat _ _ _ := t.lat_vadd ..
  lat_vadd _ _ _ := t.vadd_lat ..
  val_lat _ _ := by rw [t.val_lat, add_comm]
  cut_left _ _ _ _ := t.cut_right ..
  cut_right _ _ _ _ := t.cut_left ..
  finDeg_left := t.finDeg_right
  finDeg_right := t.finDeg_left
  lat_deg_inf Z Y _ _ hT hS := by rw [inf_comm, t.lat_deg_inf Y Z hS hT, add_comm]
  lat_deg_sup Z Y _ _ hT hS := by rw [inf_comm, sup_comm, t.lat_deg_sup Y Z hS hT, add_comm]
  lat_slopesLE h h' := by simpa only [inf_comm, sup_comm, add_comm] using t.lat_slopesLE h' h

@[simp] theorem val_left (S : E.Sub) : val (t.left S) = val S * F.dim := by
  have := t.val_inf S ⊤
  rwa [map_top, inf_top_eq] at this

@[simp] theorem val_right (T : F.Sub) : val (t.right T) = E.dim * val T :=
  (t.swap.val_left T).trans (mul_comm ..)

include t in
theorem dim_eq : P.dim = E.dim * F.dim := by
  have := t.val_left ⊤
  rwa [map_top] at this

end Tensor

end FontaineMazurTheory
