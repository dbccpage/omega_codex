import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Gluing

noncomputable section

open MetricLattice RealFiltration

namespace FontaineMazurTheory

open Bundle.Lat

variable {Λ : DepthSpace} {E : Bundle Λ} {ι : Type*} {s : Finset ι} {δ : ι → Λ} {x x' : ι → RealFiltration E.Sub}
  {R R' : ℝ} {i : ι} {Y : E.Lat}

def dataLat (s : Finset ι) (δ : ι → Λ) (x : ι → RealFiltration E.Sub) : E.Lat :=
  glue s fun i => filtLat (δ i) (x i)

theorem supportedOn_filtLat {δ : Λ} {x : RealFiltration E.Sub} (hδ : 0 ≤ δ) (hx : x.IsBounded R) :
    (filtLat δ x).SupportedOn δ := ⟨hδ, _, boundedBy_filtLat hδ (hx.mono (le_abs_self R)) (abs_nonneg R)⟩

theorem dataLat_congr {δ' : ι → Λ} (h : ∀ i ∈ s, filtLat (δ i) (x i) = filtLat (δ' i) (x' i)) :
    dataLat s δ x = dataLat s δ' x' := glue_congr h

@[simp] theorem dataLat_empty : dataLat ∅ δ x = E.o := glue_empty _

@[simp] theorem dataLat_singleton : dataLat {i} δ x = filtLat (δ i) (x i) := glue_singleton ..

variable (apart : Depth.Apart s δ)
include apart

theorem dataLat_const {x : RealFiltration E.Sub} (hx : x.IsBounded R) :
    dataLat s δ (fun _ => x) = filtLat (∑ i ∈ s, δ i) x := by
  refine (eq_glue apart (fun i hi => supportedOn_filtLat (apart.nonneg i hi) hx)
    (supportedOn_filtLat apart.sum_nonneg hx) fun i hi => ?_).symm
  have disj := apart.inf_sum_sub hi
  have hx' := hx.mono (le_abs_self R)
  refine Within.agreeOn ⟨filtLat_le_vadd_filtLat apart.sum_nonneg (apart.nonneg i hi) hx' (abs_nonneg R), ?_⟩ ?_
  · rw [abs_sub_comm]; exact filtLat_le_vadd_filtLat (apart.nonneg i hi) apart.sum_nonneg hx' (abs_nonneg R)
  · rw [abs_of_nonneg (Depth.nonneg_right disj)]
    simpa only [one_smul] using Depth.smul_inf_smul_eq_zero disj zero_le_one (abs_nonneg R)

variable (hx : ∀ i ∈ s, (x i).IsBounded R)
include hx

theorem supportedOn_data : ∀ i ∈ s, (filtLat (δ i) (x i)).SupportedOn (δ i) :=
  fun i hi => supportedOn_filtLat (apart.nonneg i hi) (hx i hi)

theorem supportedOn_dataLat : (dataLat s δ x).SupportedOn (∑ i ∈ s, δ i) :=
  supportedOn_glue apart (supportedOn_data apart hx)

theorem agreeOn_dataLat (hi : i ∈ s) : AgreeOn (δ i) (dataLat s δ x) (filtLat (δ i) (x i)) :=
  agreeOn_glue apart (supportedOn_data apart hx) hi

theorem boundedBy_dataLat (hR : 0 ≤ R) : (dataLat s δ x).BoundedBy (R • ∑ i ∈ s, δ i) := by
  rw [Finset.smul_sum]
  exact boundedBy_glue (apart.smul fun _ _ => hR) fun i hi => boundedBy_filtLat (apart.nonneg i hi) (hx i hi) hR

theorem val_dataLat : val (dataLat s δ x) = ∑ i ∈ s, size (δ i) * (x i).mean :=
  (val_glue apart (supportedOn_data apart hx)).trans
    (Finset.sum_congr rfl fun i hi => val_filtLat (apart.nonneg i hi) (hx i hi))

theorem vol_dataLat (S : E.Sub) : (dataLat s δ x).vol S = ∑ i ∈ s, (filtLat (δ i) (x i)).vol S :=
  vol_glue apart (supportedOn_data apart hx) S

theorem lovasz_vol_dataLat (y : RealFiltration E.Sub) :
    y.lovasz (dataLat s δ x).vol = ∑ i ∈ s, pairing (δ i) y (x i) := by
  rw [Finset.sum_congr rfl fun i hi => pairing_eq_lovasz_vol (apart.nonneg i hi) (hx i hi) y]
  simp only [lovasz]
  rw [← MeasureTheory.integral_finset_sum _ fun i _ =>
    y.integrable_layerCakeIntegrand (filtLat (δ i) (x i)).exists_lipschitzWith_vol.choose_spec]
  simp only [layerCakeIntegrand, vol_dataLat apart hx, Finset.sum_sub_distrib]

theorem dataLat_translate (c : ι → ℝ) :
    dataLat s δ (fun i => (x i).translate (c i)) = (∑ i ∈ s, c i • δ i) +ᵥ dataLat s δ x := by
  rw [dataLat, glue_congr fun i hi => filtLat_translate (apart.nonneg i hi) (hx i hi) (c i)]
  exact (sum_smul_vadd_glue apart (supportedOn_data apart hx) c).symm

theorem le_dataLat_iff (nonpos : ∀ i ∈ s, x i ≤ 0) :
    Y ≤ dataLat s δ x ↔ Y ≤ E.o ∧ ∀ i ∈ s, Y ≤ filtLat (δ i) (x i) := by
  exact le_glue_iff apart (supportedOn_data apart hx) fun i hi =>
    (filtLat_mono (apart.nonneg i hi) (hx i hi) (isInterleaved_self 0 le_rfl) (nonpos i hi)).trans
      (filtLat_zero (apart.nonneg i hi)).le

variable (hx' : ∀ i ∈ s, (x' i).IsBounded R')
include hx'

theorem dataLat_mono (le : ∀ i ∈ s, x i ≤ x' i) : dataLat s δ x ≤ dataLat s δ x' :=
  glue_mono apart (supportedOn_data apart hx) (supportedOn_data apart hx') fun i hi =>
    filtLat_mono (apart.nonneg i hi) (hx i hi) (hx' i hi) (le i hi)

theorem relVal_dataLat :
    relVal (dataLat s δ x) (dataLat s δ x') = ∑ i ∈ s, relVal (filtLat (δ i) (x i)) (filtLat (δ i) (x' i)) :=
  relVal_glue apart (supportedOn_data apart hx) (supportedOn_data apart hx')

theorem dist_dataLat :
    dist (dataLat s δ x) (dataLat s δ x') = ∑ i ∈ s, dist (filtLat (δ i) (x i)) (filtLat (δ i) (x' i)) := by
  simp only [dist_eq_relVal_add_relVal, relVal_dataLat apart hx hx', relVal_dataLat apart hx' hx, Finset.sum_add_distrib]

theorem relVal_dataLat_le : relVal (dataLat s δ x) (dataLat s δ x') ≤ ∑ i ∈ s, size (δ i) * relVal (x i) (x' i) :=
  (relVal_dataLat apart hx hx').trans_le
    (Finset.sum_le_sum fun i hi => relVal_filtLat_le (apart.nonneg i hi) (hx i hi) (hx' i hi))

end FontaineMazurTheory
