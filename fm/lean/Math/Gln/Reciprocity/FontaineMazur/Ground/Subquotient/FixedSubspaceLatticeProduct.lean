import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.NearlyIndependentSums
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Term

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} (t : Tensor E F P) (T : F.Sub) {N N' δ : Λ} {X Y Z : E.Lat}

theorem vol_inf (Y : E.Lat) (Z : F.Lat) (S : E.Sub) :
    (t.lat Y Z).vol (t.left S ⊓ t.right T) = val T * Y.vol S + val S * Z.vol T := by
  refine congrFun (Continuous.ext_on (E.dense_finDeg.prod F.dense_finDeg)
    (f := fun p => (t.lat Y Z).vol (t.left p.1 ⊓ t.right p.2))
    (g := fun p => val p.2 * Y.vol p.1 + val p.1 * Z.vol p.2) (by fun_prop) (by fun_prop) fun p hp => ?_) (S, T)
  have := t.lat_deg_inf Y Z hp.1 hp.2
  simp only [Lat.deg, t.deg_inf hp.1 hp.2] at this ⊢
  linarith

theorem relVal_sub (S S' : E.Sub) :
    relVal (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) = val T * relVal S S' := by
  rw [relVal_inf_eq_of_le inf_le_right, t.relVal_inf_left, mul_comm]

theorem lat_le_lat (h : Y ≤ Z) (U : F.Lat) : t.lat Y U ≤ t.lat Z U := by
  rw [← inf_eq_left, ← t.inf_lat, inf_eq_left.2 h]

theorem vadd_le_lat (h : N +ᵥ E.o ≤ Y) : N +ᵥ P.o ≤ t.lat Y F.o := by simpa using lat_le_lat t h F.o

def lat (N : Λ) (Y : E.Lat) : P.Lat := (t.right T).cut (t.lat Y F.o) (N +ᵥ P.o)

theorem le_lat (N : Λ) (Y : E.Lat) : N +ᵥ P.o ≤ lat t T N Y := Sub.le_cut ..

theorem lat_mono (h : Y ≤ Z) (N : Λ) : lat t T N Y ≤ lat t T N Z := Sub.cut_mono le_rfl (lat_le_lat t h _) le_rfl

theorem lat_le (h : N +ᵥ E.o ≤ Y) (h' : Y ≤ δ +ᵥ E.o) : lat t T N Y ≤ δ +ᵥ P.o :=
  (Sub.cut_le _ (vadd_le_lat t h)).trans (by simpa using lat_le_lat t h' F.o)

theorem lat_vadd (δ N : Λ) (Y : E.Lat) : lat t T (δ + N) (δ +ᵥ Y) = δ +ᵥ lat t T N Y := by
  simp only [lat, Sub.vadd_cut, t.vadd_lat, add_vadd]

theorem val_lat (h : N +ᵥ E.o ≤ Y) :
    val (lat t T N Y) = size N * P.dim + val T * (val Y - size N * E.dim) := by
  have h₁ := Lat.vol_sub_vol (vadd_le_lat t h) (t.right T)
  have h₂ := vol_inf t T Y F.o ⊤
  simp only [map_top, top_inf_eq, Lat.vol_top, Lat.o_vol, Lat.vadd_vol, t.val_right, Lat.val_vadd, val_o] at h₁ h₂
  rw [lat]; linarith

theorem lat_eq_inf (h : N +ᵥ E.o ≤ Y) (le : Y ≤ X) : lat t T N Y = lat t T N X ⊓ t.lat Y F.o := by
  rw [lat, lat, Sub.cut_inf _ _ (vadd_le_lat t h), inf_eq_right.2 (lat_le_lat t le _)]

theorem lat_inf (hY : N +ᵥ E.o ≤ Y) (hZ : N +ᵥ E.o ≤ Z) : lat t T N (Y ⊓ Z) = lat t T N Y ⊓ lat t T N Z := by
  rw [lat_eq_inf t T (le_inf hY hZ) inf_le_sup, lat_eq_inf t T hY (le_sup_left (b := Z)),
    lat_eq_inf t T hZ (le_sup_right (a := Y)), t.inf_lat, inf_inf_distrib_left]

theorem lat_sup (hY : N +ᵥ E.o ≤ Y) (hZ : N' +ᵥ E.o ≤ Z) :
    lat t T (N ⊔ N') (Y ⊔ Z) = lat t T N Y ⊔ lat t T N' Z := by
  have raise {M} (h : N ⊓ N' ≤ M) (X) : lat t T M X = lat t T (N ⊓ N') X ⊔ (M +ᵥ P.o) := by
    rw [lat, lat, Sub.cut_sup, sup_eq_right.2 (Lat.vadd_le_vadd h le_rfl)]
  replace hY := (Lat.vadd_le_vadd (inf_le_left (b := N')) le_rfl).trans hY
  replace hZ := (Lat.vadd_le_vadd (inf_le_right (a := N)) le_rfl).trans hZ
  rw [raise inf_le_sup, raise inf_le_left, raise inf_le_right, sup_sup_sup_comm, Lat.sup_vadd]
  congr 1
  refine (eq_of_le_of_val_le (sup_le (lat_mono t T le_sup_left _) (lat_mono t T le_sup_right _)) ?_).symm
  have h := val_sup_add_val_inf (lat t T (N ⊓ N') Y) (lat t T (N ⊓ N') Z)
  rw [← lat_inf t T hY hZ, val_lat t T hY, val_lat t T hZ, val_lat t T (le_inf hY hZ)] at h
  rw [val_lat t T (le_sup_of_le_left hY)]
  linear_combination val T * val_sup_add_val_inf Y Z - h

theorem lat_red (h : 0 ≤ δ) (S : E.Sub) : lat t T (-δ) (S.red δ) = (t.left S ⊓ t.right T).red δ := by
  refine (eq_of_le_of_val_le ?_ ?_).symm
  · rw [lat_eq_inf t T (S.le_red δ) (S.red_le_o h), lat, Sub.red, Sub.red, ← t.cut_left, t.vadd_lat, t.lat_o]
    exact le_inf (Sub.cut_mono_left inf_le_right ..) (Sub.cut_mono_left inf_le_left ..)
  · rw [val_lat t T (S.le_red δ), Sub.val_red h, Sub.val_red h, t.val_inf, size_neg]
    linarith

theorem lengthMod_sub (h : 0 ≤ δ) (S S' : E.Sub) :
    lengthMod δ (t.left S ⊓ t.right T) (t.left S' ⊓ t.right T) = val T * lengthMod δ S S' := by
  simp only [lengthMod, relVal, ← lat_red t T h, ← lat_inf t T (S.le_red δ) (S'.le_red δ),
    val_lat t T (S.le_red δ), val_lat t T (le_inf (S.le_red δ) (S'.le_red δ))]
  ring

variable {T} [F.IsNeutral] (hT : T.DegGE 0) {S : E.Sub}
include hT

theorem deg_sub (h : S.FinDeg) : (t.left S ⊓ t.right T).deg = val T * S.deg := by
  rw [t.deg_inf h hT.1, (IsNeutral.deg_nonpos hT.1).antisymm hT.2]; ring

theorem degGE_sub {a : ℝ} (h : S.DegGE a) : (t.left S ⊓ t.right T).DegGE (val T * a) :=
  ⟨by fin_deg, deg_sub t hT h.1 ▸ mul_le_mul_of_nonneg_left h.2 (CompleteMetricLattice.val_nonneg T)⟩

theorem slopeDeficit_le (fin : S.FinDeg) (h : N +ᵥ E.o ≤ Y) {U : P.Lat} (le : lat t T N Y ≤ U) (a : ℝ) :
    slopeDeficit U.deg ⊥ (t.left S ⊓ t.right T) a ≤ val T * slopeDeficit Y.deg ⊥ S a := by
  refine FontaineMazurTheory.slopeDeficit_le (.bot (by fin_deg)) fun X hX _ hle => ?_
  have h₁ := t.slopeDeficit_bot_le Y.deg Sub.deg fin hT.1 a 0
  have h₂ := le_slopeDeficit (t.lat Y F.o).deg a hX bot_le hle
  have h₃ := Lat.vol_sub_vol_mono le hle
  rw [(hT.slopesGE .bot bot_le).slopeDeficit_eq, add_zero] at h₁
  rw [lat, Sub.cut_vol_of_le inf_le_right (vadd_le_lat t h),
    Sub.cut_vol_of_le (hle.trans inf_le_right) (vadd_le_lat t h)] at h₃
  simp only [Lat.deg] at h₂ ⊢
  linarith

end FontaineMazurTheory.Term
