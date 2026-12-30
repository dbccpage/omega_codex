import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height
import Gln.Reciprocity.FontaineMazur.Ground.Product.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Semicontinuity

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F : Bundle Λ} {δ : Λ} {R h : ℝ} {x x' : RealFiltration E.Sub}

namespace Embedding

variable (e : Embedding E F)

theorem filtLat_filt (hδ : 0 ≤ δ) (hx : x.IsBounded R) : filtLat δ (e.filt x) = e.lat (filtLat δ x) := by
  have hx' : (e.filt x).IsBounded R := IsBounded.map e.hom hx
  refine eq_of_le_of_val_le ((filtLat_le_iff hδ hx').2 fun a => ?_) ?_
  · simpa [e.lat_cut] using OrderHomClass.mono e.lat ((filtLat_le_iff hδ hx).1 le_rfl a)
  · rw [e.val_lat, val_filtLat hδ hx, val_filtLat hδ hx', filt, mean_map]

theorem lovasz_vol_filt (Y : E.Lat) (y : RealFiltration E.Sub) :
    (e.filt y).lovasz (e.lat Y).vol = y.lovasz Y.vol := by
  rw [filt, lovasz_map]
  exact congrArg (lovasz · y) (funext fun S => e.vol_sub S Y)

theorem pairing_filt (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) :
    pairing δ (e.filt y) (e.filt x) = pairing δ y x := by
  have h : Tendsto (fun R => e.filt (x.truncate R)) atTop (𝓝 (e.filt x)) :=
    ((lipschitzWith_map e.hom).continuous.tendsto x).comp x.tendsto_truncate
  refine tendsto_nhds_unique (tendsto_const_nhds.pairing h hδ)
    ((tendsto_const_nhds.pairing x.tendsto_truncate hδ).congr fun R => ?_)
  have hx := x.isBounded_truncate R
  rw [pairing_eq_lovasz_vol hδ hx, pairing_eq_lovasz_vol hδ (x := e.filt _) (IsBounded.map e.hom hx),
    e.filtLat_filt hδ hx, lovasz_vol_filt]

theorem defect_filt (hδ : 0 ≤ δ) (x x' : RealFiltration E.Sub) :
    defect δ (e.filt x) (e.filt x') = defect δ x x' := by
  rw [defect, e.pairing_filt hδ, filt, filt, RealFiltration.norm_map, RealFiltration.norm_map, defect]

theorem congruentMod_filt (hδ : 0 ≤ δ) : CongruentMod δ (e.filt x) (e.filt x') ↔ CongruentMod δ x x' := by
  rw [congruentMod_iff_defect hδ, congruentMod_iff_defect hδ, e.defect_filt hδ]

theorem height_sub_le (S : E.Sub) : (e.sub S).height ≤ S.height := by
  by_cases h : S.FinDeg <;> simp [Bundle.Sub.height, h, e.finDeg_sub, e.deg_sub]

@[simp] theorem height_sub (S : E.Sub) : (e.sub S).height = S.height := by
  by_cases h : S.FinDeg <;> simp [Bundle.Sub.height, h, e.deg_sub]

@[simp] theorem height_filt (x : RealFiltration E.Sub) : height (e.filt x) = height x := by simp [height]

@[simp] theorem htLE_filt : HtLE (e.filt x) h ↔ HtLE x h := by simp only [htLE_iff, height_filt]

end Embedding

protected theorem HtLE.filt (hx : HtLE x h) (e : Embedding E F) : HtLE (e.filt x) h :=
  ⟨hx.1, (lintegral_mono fun _ => e.height_sub_le _).trans hx.2⟩

protected theorem CongruentMod.filt (h : CongruentMod δ x x') (hδ : 0 ≤ δ) (e : Embedding E F) :
    CongruentMod δ (e.filt x) (e.filt x') := (e.congruentMod_filt hδ).2 h

end FontaineMazurTheory
