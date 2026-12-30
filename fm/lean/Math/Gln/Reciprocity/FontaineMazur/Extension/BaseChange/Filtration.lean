import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Slope
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.BarycentreSum
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Defs

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {φ : DepthHom Λ Λ'} {E : Bundle Λ} {F : Bundle Λ'} {δ : Λ} {R h : ℝ}

namespace BundleMap

variable (b : BundleMap φ E F) (x y : RealFiltration E.Sub) (S T : E.Sub)

instance : IsDimensionScalingReading b.sub 1 := ⟨zero_le_one, by simp⟩

theorem sub_iSup {ι : Sort*} (S : ι → E.Sub) : b.sub (⨆ i, S i) = ⨆ i, b.sub (S i) := IsDimensionScalingReading.map_iSup b.sub S

theorem sub_iInf {ι : Sort*} (S : ι → E.Sub) : b.sub (⨅ i, S i) = ⨅ i, b.sub (S i) := IsDimensionScalingReading.map_iInf b.sub S

theorem red_smul_sub (s : ℝ) (δ : Λ) : (b.sub S).red (s • φ δ) = b.lat (S.red (s • δ)) := by
  rw [← _root_.map_smul, red_sub]

@[simp] theorem lengthMod_smul_sub (s : ℝ) (δ : Λ) :
    lengthMod (s • φ δ) (b.sub S) (b.sub T) = lengthMod (s • δ) S T := by rw [← _root_.map_smul, lengthMod_sub]

@[simp] theorem contact_smul_sub (s : ℝ) (δ : Λ) :
    contact (s • φ δ) (b.sub S) (b.sub T) = contact (s • δ) S T := by rw [← _root_.map_smul, contact_sub]

@[simps] def grading {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (γ : Grading E.Sub μ) : Grading F.Sub μ where
  toFun A := b.sub (γ A)
  measure_eq h := by rw [γ.measure_eq h, b.val_sub]
  map_univ := by simp
  map_inter h k := by rw [γ.map_inter h k, InfHomClass.map_inf]

@[simp] theorem splits_grading {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (γ : Grading E.Sub μ) :
    (b.grading γ).Splits (b.sub S) ↔ γ.Splits S := by
  simp only [Grading.Splits, grading_toFun, ← InfHomClass.map_inf, ← SupHomClass.map_sup, sub_le_sub]

def filt : RealFiltration F.Sub := IsDimensionScalingReading.filt b.sub x

@[simp] theorem step_filt (a : ℝ) : (b.filt x).step a = b.sub (x.step a) := rfl

theorem lovasz_filt (χ : F.Sub → ℝ) : lovasz χ (b.filt x) = lovasz (fun S => χ (b.sub S)) x :=
  IsDimensionScalingReading.lovasz_filt ..

@[simp] theorem mean_filt : (b.filt x).mean = x.mean := (IsDimensionScalingReading.mean_filt ..).trans (one_mul _)

@[simp] theorem inner_filt : ⟪b.filt x, b.filt y⟫ = ⟪x, y⟫ := (IsDimensionScalingReading.inner_filt ..).trans (one_mul _)

theorem isConeEmbedding_filt : IsConeEmbedding b.filt := ⟨b.inner_filt⟩

@[simp] theorem dist_filt : dist (b.filt x) (b.filt y) = dist x y := by simp [filt, IsDimensionScalingReading.dist_filt]

@[fun_prop] theorem continuous_filt : Continuous b.filt := IsDimensionScalingReading.continuous_filt _

@[simp] theorem filt_zero : b.filt 0 = 0 := IsDimensionScalingReading.filt_zero _

@[simp] theorem norm_filt : ‖b.filt x‖ = ‖x‖ := b.isConeEmbedding_filt.norm_map x

@[simp] theorem filt_const (a : ℝ) : b.filt (const a) = const a := IsDimensionScalingReading.filt_const ..

@[simp] theorem filt_indicator : b.filt (.indicator S) = .indicator (b.sub S) := IsDimensionScalingReading.filt_indicator ..

theorem filt_smul (a : ℝ≥0) : b.filt (a • x) = a • b.filt x := IsDimensionScalingReading.filt_smul ..

theorem filt_coneAdd : b.filt (x ∔ y) = b.filt x ∔ b.filt y := IsDimensionScalingReading.filt_coneAdd ..

theorem filt_translate (a : ℝ) : b.filt (x.translate a) = (b.filt x).translate a := rfl

theorem filt_truncate (R : ℝ≥0) : b.filt (x.truncate R) = (b.filt x).truncate R := IsDimensionScalingReading.filt_truncate ..

theorem filt_sup : b.filt (x ⊔ y) = b.filt x ⊔ b.filt y := IsDimensionScalingReading.filt_sup ..

theorem filt_inf : b.filt (x ⊓ y) = b.filt x ⊓ b.filt y := IsDimensionScalingReading.filt_inf ..

@[simp] theorem relVal_filt : relVal (b.filt x) (b.filt y) = relVal x y := by
  rw [relVal, relVal, ← filt_inf]
  exact congrArg₂ _ (b.mean_filt _) (b.mean_filt _)

variable {x y}

@[simp] theorem filt_le_filt : b.filt x ≤ b.filt y ↔ x ≤ y := by
  rw [← relVal_eq_zero_iff, relVal_filt, relVal_eq_zero_iff]

theorem isBounded_filt (h : x.IsBounded R) : (b.filt x).IsBounded R := IsDimensionScalingReading.isBounded_filt _ h

theorem filtLat_filt (hδ : 0 ≤ δ) (hx : x.IsBounded R) : filtLat (φ δ) (b.filt x) = b.lat (filtLat δ x) := by
  have hx' := b.isBounded_filt hx
  refine eq_of_le_of_val_le ((filtLat_le_iff (φ.nonneg hδ) hx').2 fun a => ?_) ?_
  · simpa [b.lat_cut] using OrderHomClass.mono b.lat ((filtLat_le_iff hδ hx).1 le_rfl a)
  · rw [b.val_lat, val_filtLat hδ hx, val_filtLat (φ.nonneg hδ) hx', mean_filt, φ.size_map]

theorem pairing_filt (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) :
    pairing (φ δ) (b.filt y) (b.filt x) = pairing δ y x := by
  refine tendsto_nhds_unique
    (tendsto_const_nhds.pairing ((b.continuous_filt.tendsto x).comp x.tendsto_truncate) (φ.nonneg hδ))
    ((tendsto_const_nhds.pairing x.tendsto_truncate hδ).congr fun R => ?_)
  have hx := x.isBounded_truncate R
  rw [Function.comp, pairing_eq_lovasz_vol hδ hx, pairing_eq_lovasz_vol (φ.nonneg hδ) (b.isBounded_filt hx),
    b.filtLat_filt hδ hx, lovasz_filt]
  simp only [vol_sub]

theorem defect_filt (hδ : 0 ≤ δ) (x y : RealFiltration E.Sub) :
    defect (φ δ) (b.filt x) (b.filt y) = defect δ x y := by simp [defect, b.pairing_filt hδ]

theorem congruentMod_filt (hδ : 0 ≤ δ) : CongruentMod (φ δ) (b.filt x) (b.filt y) ↔ CongruentMod δ x y := by
  rw [congruentMod_iff_defect hδ, congruentMod_iff_defect (φ.nonneg hδ), b.defect_filt hδ]

theorem Carries.filt {b : BundleMap φ E F} {e f} (h : b.Carries e f) (x) : b.filt (e.filt x) = f.filt (b.filt x) := by
  ext a; exact h.sub _

end BundleMap

namespace BaseChange

variable (b : BaseChange φ E F) {x : RealFiltration E.Sub}

@[simp] theorem height_sub (S : E.Sub) : (b.sub S).height = S.height := by
  by_cases h : S.FinDeg <;> simp [Bundle.Sub.height, h, b.deg_sub]

@[simp] theorem height_filt (x : RealFiltration E.Sub) : height (b.filt x) = height x := by simp [height]

@[simp] theorem htLE_filt : HtLE (b.filt x) h ↔ HtLE x h := by simp only [htLE_iff, height_filt]

variable [E.IsNeutral] [F.IsNeutral]

theorem harderNarasimhan_lat_eq_filt (Y : E.Lat) : (b.lat Y).hn = b.filt Y.hn := by
  ext a; simpa [Bundle.Lat.step_harderNarasimhan] using b.lat_harderNarasimhanStep Y .bot_top a

theorem barycentre_filt {ι : Type*} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ)
    (x : ι → RealFiltration E.Sub) :
    barycentre s (fun i => φ (δ i)) (fun i => b.filt (x i)) = b.filt (barycentre s δ x) := by
  have h := isBarycentre_barycentre apart fun i => b.toEmbedding.filt (x i)
  have eq (y : RealFiltration F.Sub) : ∑ i ∈ s, pairing (φ (δ i)) y (b.filt (x i)) =
      ∑ i ∈ s, pairing (E := F.restrictDepths φ) (δ i) y (b.toEmbedding.filt (x i)) :=
    Finset.sum_congr rfl fun i hi => (F.ofRestrictDepths φ).pairing_filt (apart.nonneg i hi) y (b.filt (x i))
  rw [FontaineMazurTheory.barycentre_filt apart] at h
  refine IsBarycentre.barycentre_eq ⟨fun k => ?_, ?_⟩ <;> rw [eq]
  · exact h.1 ⟨k.1, k.2⟩
  · exact ⟨h.2.1, h.2.2⟩

end BaseChange

namespace Ground.Extension

variable {G : Ground Λ} {G' : Ground Λ'} (e : G.Extension G' φ) (x y : RealFiltration G.Sub)
  {ι : Type*} [Countable ι] {s : Set ι}

@[simp] theorem filt_rename (f) : e.filt ((G.rename f).filt x) = (G'.rename f).filt (e.filt x) := (e.rename f).filt x

@[simp] theorem filt_copy (i : ι) : e.filt ((G.copy i).filt x) = (G'.copy i).filt (e.filt x) := e.filt_rename x _

@[simp] theorem filt_inl : e.filt (G.tensor.inl x) = G'.tensor.inl (e.filt x) := by ext; simp

@[simp] theorem filt_inr : e.filt (G.tensor.inr x) = G'.tensor.inr (e.filt x) := by ext; simp

@[simp] theorem filt_sum : e.filt (G.tensor.sum x y) = G'.tensor.sum (e.filt x) (e.filt y) := by
  simp only [Tensor.sum, e.filt_coneAdd, filt_inl, filt_inr]

theorem filtOn_filt {x : RealFiltration G.Sub} (h : G.FiltOn s x) : G'.FiltOn s (e.filt x) := fun a => e.on_sub (h a)

theorem latOn_lat {Y : G.Lat} (h : G.LatOn s Y) : G'.LatOn s (e.lat Y) := fun f hf => by
  rw [← (e.rename f).lat, h f hf]

end Ground.Extension

end FontaineMazurTheory
