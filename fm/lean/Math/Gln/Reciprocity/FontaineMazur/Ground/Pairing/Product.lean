import Gln.Reciprocity.FontaineMazur.Ground.Pairing.ProductLemmas

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ} {δ : Λ} {R R' h k : ℝ}

namespace Tensor

variable (t : Tensor E F P) {x x' : RealFiltration E.Sub} {y y' : RealFiltration F.Sub}

theorem filtLat_sum (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hy : y.IsBounded R') :
    filtLat δ (t.sum x y) = t.lat (filtLat δ x) (filtLat δ y) := by
  refine (eq_of_le_of_val_le (Pairing.Sum.lat_le_filtLat t hδ hx hy) ?_).symm
  rw [t.val_lat, val_filtLat hδ hx, val_filtLat hδ hy, val_filtLat hδ (t.isBounded_sum hx hy), t.mean_sum]
  linarith

theorem filtLat_inl (hδ : 0 ≤ δ) (hx : x.IsBounded R) : filtLat δ (t.inl x) = t.lat (filtLat δ x) F.o := by
  simpa [filtLat_zero hδ] using t.filtLat_sum hδ hx Pairing.isBounded_zero

theorem filtLat_inr (hδ : 0 ≤ δ) (hy : y.IsBounded R) : filtLat δ (t.inr y) = t.lat E.o (filtLat δ y) :=
  t.swap.filtLat_inl hδ hy

theorem lovasz_vol_sum (Y : E.Lat) (Z : F.Lat) (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) :
    (t.sum x y).lovasz (t.lat Y Z).vol =
      F.dim * x.lovasz Y.vol + E.dim * y.lovasz Z.vol + (x.mean * val Z + y.mean * val Y) := by
  have cont {E : Bundle Λ} (Y : E.Lat) := Pairing.continuous_lovasz Y.exists_lipschitzWith_vol.choose_spec
  have hY := cont Y
  have hZ := cont Z
  have hP := cont (t.lat Y Z)
  have mE : Continuous (mean (L := E.Sub)) := Pairing.continuous_lovasz lipschitzWith_val
  have mF : Continuous (mean (L := F.Sub)) := Pairing.continuous_lovasz lipschitzWith_val
  have one {E F : Bundle Λ} (t : Tensor E F P) (Y Z) {x : RealFiltration E.Sub} (fin : x.IsFinite) :
      (t.inl x).lovasz (t.lat Y Z).vol = F.dim * x.lovasz Y.vol + val Z * x.mean := by
    rw [lovasz_inl, mean, ← lovasz_const_mul, ← lovasz_const_mul, ← fin.lovasz_add]
    exact congrArg (lovasz · x) (funext (Pairing.Sum.lat_vol_left t Y Z))
  induction x using Pairing.Sum.finite_induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | finite x fx hx =>
  induction y using Pairing.Sum.finite_induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | finite y fy hy =>
  have exact (Y Z a b) : Pairing.Sum.Exact (t.lat Y Z) ((t.inl x).step a) ((t.inr y).step b) :=
    ⟨t.finDeg_left (hx a), t.finDeg_right (hy b), (t.lat_deg_sup Y Z (hx a) (hy b)).le⟩
  rw [sum, Pairing.Sum.lovasz_vol_coneAdd (exact Y Z) (t.lat_o ▸ exact E.o F.o), one t Y Z fx,
    show (t.inr y).lovasz (t.lat Y Z).vol = _ from one t.swap Z Y fy]
  ring

section

variable (hδ : 0 ≤ δ) (x x' : RealFiltration E.Sub) (y y' : RealFiltration F.Sub)
include hδ

theorem pairing_sum : pairing δ (t.sum x y) (t.sum x' y') =
    F.dim * pairing δ x x' + E.dim * pairing δ y y' + size δ * (x.mean * y'.mean + y.mean * x'.mean) := by
  have cont {E : Bundle Λ} (y : RealFiltration E.Sub) : Continuous (pairing δ y) :=
    continuous_iff_continuousAt.2 fun _ => tendsto_const_nhds.pairing tendsto_id hδ
  have mE : Continuous (mean (L := E.Sub)) := Pairing.continuous_lovasz lipschitzWith_val
  have mF : Continuous (mean (L := F.Sub)) := Pairing.continuous_lovasz lipschitzWith_val
  induction x' using Pairing.Sum.bounded_induction with
  | closed =>
    exact isClosed_eq ((cont _).comp (by fun_prop)) ((((cont x).const_mul _).add continuous_const).add (by fun_prop))
  | bounded x' _ hx =>
  induction y' using Pairing.Sum.bounded_induction with
  | closed =>
    exact isClosed_eq ((cont _).comp (by fun_prop)) ((continuous_const.add ((cont y).const_mul _)).add (by fun_prop))
  | bounded y' _ hy =>
  rw [pairing_eq_lovasz_vol hδ hx, pairing_eq_lovasz_vol hδ hy, pairing_eq_lovasz_vol hδ (t.isBounded_sum hx hy),
    t.filtLat_sum hδ hx hy, lovasz_vol_sum, val_filtLat hδ hx, val_filtLat hδ hy]
  ring

theorem pairing_inl_inl : pairing δ (t.inl x) (t.inl x') = F.dim * pairing δ x x' := by
  simpa [pairing_zero_left hδ] using t.pairing_sum hδ x x' 0 0

theorem pairing_inr_inr : pairing δ (t.inr y) (t.inr y') = E.dim * pairing δ y y' :=
  t.swap.pairing_inl_inl hδ y y'

theorem pairing_inl_inr : pairing δ (t.inl x) (t.inr y) = size δ * (x.mean * y.mean) := by
  simpa [pairing_zero_left hδ, pairing_zero_right hδ] using t.pairing_sum hδ x 0 0 y

theorem pairing_inr_inl : pairing δ (t.inr y) (t.inl x) = size δ * (y.mean * x.mean) :=
  t.swap.pairing_inl_inr hδ y x

theorem defect_sum : defect δ (t.sum x y) (t.sum x' y') = F.dim * defect δ x x' + E.dim * defect δ y y' +
    size δ * ((x.mean - x'.mean) * (y.mean - y'.mean)) := by
  simp only [defect, t.pairing_sum hδ, norm_sum_sq]; ring

end

theorem congruentMod_sum (hδ : 0 ≤ δ) (hx : CongruentMod δ x x') (hy : CongruentMod δ y y') :
    CongruentMod δ (t.sum x y) (t.sum x' y') := by
  have means := hx (translate 0 1)
  simp only [pairing_translate_left hδ, pairing_zero_left hδ] at means
  rw [congruentMod_iff_defect hδ] at hx hy ⊢
  rw [t.defect_sum hδ]
  linear_combination mul_nonpos_of_nonneg_of_nonpos F.dim_nonneg hx +
    mul_nonpos_of_nonneg_of_nonpos E.dim_nonneg hy + (y.mean - y'.mean) * means

theorem htLE_inl [F.IsNeutral] (hx : HtLE x h) : HtLE (t.inl x) (F.dim * h) := by
  refine ⟨mul_nonneg F.dim_nonneg hx.1, ?_⟩
  grw [ENNReal.ofReal_mul F.dim_nonneg, ← hx.2, height, height, ← lintegral_const_mul _ (measurable_height_step x)]
  refine lintegral_mono_ae (hx.ae_finDeg.mono fun a h => ?_)
  simp [Bundle.Sub.height, h, t.finDeg_left h, t.deg_left h, ← ENNReal.ofReal_mul F.dim_nonneg]

theorem htLE_inr [E.IsNeutral] (hy : HtLE y k) : HtLE (t.inr y) (E.dim * k) := t.swap.htLE_inl hy

theorem htLE_sum [E.IsNeutral] [F.IsNeutral] (hx : HtLE x h) (hy : HtLE y k) :
    HtLE (t.sum x y) (F.dim * h + E.dim * k) := by
  have := t.isNeutral
  exact (t.htLE_inl hx).coneAdd (t.htLE_inr hy)

end Tensor

namespace Ground

variable {ι : Type*} [Countable ι] {G : Ground Λ}

section

variable {s : Set ι} {x x' y y' : RealFiltration G.Sub}

theorem FiltOn.pairing_coneAdd (hx : G.FiltOn s x) (hx' : G.FiltOn s x') (hy : G.FiltOn sᶜ y)
    (hy' : G.FiltOn sᶜ y') (hδ : 0 ≤ δ) : pairing δ (x ∔ y) (x' ∔ y') =
      pairing δ x x' + pairing δ y y' + size δ * (x.mean * y'.mean + y.mean * x'.mean) := by
  simp [← Pairing.Sum.split_sum_eq hx hy, ← Pairing.Sum.split_sum_eq hx' hy', Tensor.pairing_sum _ hδ]

theorem FiltOn.pairing_eq (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) (hδ : 0 ≤ δ) :
    pairing δ x y = size δ * (x.mean * y.mean) := by
  rw [← (G.split s).pairing_inl_inr hδ]
  exact congrArg₂ _ (RealFiltration.ext fun a => (hx a).left.symm) (RealFiltration.ext fun a => (hy a).right.symm)

theorem FiltOn.congruentMod_coneAdd (hx : G.FiltOn s x) (hx' : G.FiltOn s x') (hy : G.FiltOn sᶜ y)
    (hy' : G.FiltOn sᶜ y') (hδ : 0 ≤ δ) (h : CongruentMod δ x x') (h' : CongruentMod δ y y') :
    CongruentMod δ (x ∔ y) (x' ∔ y') := by
  rw [← Pairing.Sum.split_sum_eq hx hy, ← Pairing.Sum.split_sum_eq hx' hy']
  exact Tensor.congruentMod_sum _ hδ h h'

end

variable (G) {s : Finset ι} {x y : ι → RealFiltration G.Sub}

theorem pairing_copySum (hδ : 0 ≤ δ) (centred : ∀ i ∈ s, (x i).mean = 0) (y : ι → RealFiltration G.Sub) :
    pairing δ (G.copySum s y) (G.copySum s x) = ∑ i ∈ s, pairing δ (y i) (x i) := by
  refine (Pairing.Sum.copySum_rec G s x y (fun u X Y => X.mean = 0 ∧ pairing δ Y X = ∑ i ∈ u, pairing δ (y i) (x i))
    (by simp [pairing_zero_left hδ]) fun i mem u hi X Y t h => ?_).2
  simp [t.pairing_sum hδ, h.1, h.2, centred i mem]

theorem defect_copySum (hδ : 0 ≤ δ) (means : ∀ i ∈ s, (x i).mean = (y i).mean) :
    defect δ (G.copySum s x) (G.copySum s y) = ∑ i ∈ s, defect δ (x i) (y i) := by
  refine Pairing.Sum.copySum_rec G s x y (fun u X Y => defect δ X Y = ∑ i ∈ u, defect δ (x i) (y i))
    (by simp [defect, pairing_zero_left hδ]) fun i mem u hi X Y t h => ?_
  simp [t.defect_sum hδ, h, means i mem]

theorem congruentMod_copySum (hδ : 0 ≤ δ) (h : ∀ i ∈ s, CongruentMod δ (x i) (y i)) :
    CongruentMod δ (G.copySum s x) (G.copySum s y) :=
  Pairing.Sum.copySum_rec G s x y (fun _ => CongruentMod δ) (.refl _ _) fun i mem _ _ _ _ t =>
    t.congruentMod_sum hδ (h i mem)

theorem htLE_copySum {h : ι → ℝ} (hx : ∀ i ∈ s, HtLE (x i) (h i)) : HtLE (G.copySum s x) (∑ i ∈ s, h i) :=
  Pairing.Sum.copySum_rec G s x x (fun u X _ => HtLE X (∑ i ∈ u, h i)) htLE_zero fun i mem _ _ _ _ t le => by
    simpa using t.htLE_sum (hx i mem) le

end Ground

end FontaineMazurTheory
