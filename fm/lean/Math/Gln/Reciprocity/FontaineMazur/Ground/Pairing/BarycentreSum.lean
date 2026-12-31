import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Barycentre
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactorFiltrations

noncomputable section

open Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F P : Bundle Λ} [E.IsNeutral] [F.IsNeutral]

theorem Bundle.Lat.isBarycentre_harderNarasimhan (Y : E.Lat) : IsBarycentre (lovasz Y.vol) Y.hn := by
  obtain ⟨C, lip⟩ := Y.exists_lipschitzWith_vol
  have key (y : RealFiltration E.Sub) :
      MeasureTheory.Integrable (fun a => ⟪indicator (y.step a), Y.hn⟫ - Y.vol (y.step a)) ∧
        ∫ a, (⟪indicator (y.step a), Y.hn⟫ - Y.vol (y.step a)) = ⟪y, Y.hn⟫ - y.lovasz Y.vol := by
    have eq (a : ℝ) : ⟪indicator (y.step a), Y.hn⟫ - Y.vol (y.step a) =
        layerCakeIntegrand (fun S : E.Sub => ⟪RealFiltration.indicator S, Y.hn⟫) y.step a - layerCakeIntegrand Y.vol y.step a := by
      simp only [layerCakeIntegrand]; split_ifs <;> simp [inner_indicator_top, inner_indicator_bot]
    have i₁ := integrable_layerCakeIntegrand_inner_indicator y Y.hn
    have i₂ := y.integrable_layerCakeIntegrand lip
    simp only [eq]
    exact ⟨i₁.sub i₂, by rw [MeasureTheory.integral_sub i₁ i₂, inner_eq_lovasz y]; rfl⟩
  refine ⟨fun {y h} hy => ?_, ?_⟩
  · obtain ⟨fin, int, le⟩ := htLE_iff_integral.1 hy
    linarith [(key y).2, MeasureTheory.integral_mono_ae int (key y).1
      (fin.mono fun _ h => le_sub_iff_add_le.2 (Y.deg_le_inner_harderNarasimhan h))]
  · have := key Y.hn
    simp only [← Y.deg_step_harderNarasimhan, Bundle.Lat.deg, add_sub_cancel_right, inner_self] at this
    exact htLE_iff_integral.2 ⟨.of_forall Y.finDeg_step_harderNarasimhan, this.1, by linarith [this.2]⟩

variable {ι : Type*} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ)
include apart

theorem harderNarasimhan_dataLat_eq_barycentre {x : ι → RealFiltration E.Sub} {R : ℝ} (hx : ∀ i ∈ s, (x i).IsBounded R) :
    (dataLat s δ x).hn = barycentre s δ x :=
  (IsBarycentre.barycentre_eq (funext (lovasz_vol_dataLat apart hx) ▸ (dataLat s δ x).isBarycentre_harderNarasimhan)).symm

theorem tendsto_harderNarasimhan_dataLat (x : ι → RealFiltration E.Sub) :
    Tendsto (fun R => (dataLat s δ fun i => (x i).truncate R).hn) atTop (𝓝 (barycentre s δ x)) :=
  (tendsto_barycentre apart fun i _ => (x i).tendsto_truncate).congr fun R =>
    (harderNarasimhan_dataLat_eq_barycentre apart fun i _ => (x i).isBounded_truncate R).symm

theorem barycentre_mono {x x' : ι → RealFiltration E.Sub} (le : ∀ i ∈ s, x i ≤ x' i) :
    barycentre s δ x ≤ barycentre s δ x' :=
  le_of_tendsto_of_tendsto' (tendsto_harderNarasimhan_dataLat apart x) (tendsto_harderNarasimhan_dataLat apart x') fun R =>
    Bundle.Lat.harderNarasimhan_mono <| dataLat_mono apart (fun i _ => (x i).isBounded_truncate R)
      (fun i _ => (x' i).isBounded_truncate R) fun i hi => sup_le_sup_right (inf_le_inf_right _ (le i hi)) _

theorem barycentre_const (c : ι → ℝ) :
    barycentre s δ (fun i => (const (c i) : RealFiltration E.Sub)) = const (∑ i ∈ s, size (δ i) * c i) := by
  simp only [const, barycentre_translate apart, barycentre_zero apart]

theorem barycentre_le_const {x : ι → RealFiltration E.Sub} {c : ι → ℝ} (le : ∀ i ∈ s, x i ≤ const (c i)) :
    barycentre s δ x ≤ const (∑ i ∈ s, size (δ i) * c i) := (barycentre_mono apart le).trans (barycentre_const apart c).le

theorem const_le_barycentre {x : ι → RealFiltration E.Sub} {c : ι → ℝ} (le : ∀ i ∈ s, const (c i) ≤ x i) :
    const (∑ i ∈ s, size (δ i) * c i) ≤ barycentre s δ x := (barycentre_const apart c).ge.trans (barycentre_mono apart le)

theorem isBounded_barycentre {x : ι → RealFiltration E.Sub} {R : ι → ℝ} (hx : ∀ i ∈ s, (x i).IsBounded (R i)) :
    (barycentre s δ x).IsBounded (∑ i ∈ s, size (δ i) * R i) :=
  ⟨by simpa [const] using const_le_barycentre apart fun i hi => (hx i hi).1,
    barycentre_le_const apart fun i hi => (hx i hi).2⟩

theorem relVal_barycentre_le (x x' : ι → RealFiltration E.Sub) :
    relVal (barycentre s δ x) (barycentre s δ x') ≤ ∑ i ∈ s, size (δ i) * relVal (x i) (x' i) := by
  have := mean_mono (le_inf (barycentre_mono apart fun i _ => inf_le_left (a := x i) (b := x' i))
    (barycentre_mono apart fun i _ => inf_le_right))
  simp only [relVal, val_eq_mean, mean_barycentre apart, mul_sub, Finset.sum_sub_distrib] at this ⊢
  linarith

theorem barycentre_filt (e : Embedding E F) (x : ι → RealFiltration E.Sub) :
    barycentre s δ (fun i => e.filt (x i)) = e.filt (barycentre s δ x) := by
  refine tendsto_nhds_unique (tendsto_harderNarasimhan_dataLat apart _)
    (((e.continuous_filt.tendsto _).comp (tendsto_harderNarasimhan_dataLat apart x)).congr fun R => ?_)
  have hx i (_ : i ∈ s) := (x i).isBounded_truncate R
  have : e.lat (dataLat s δ fun i => (x i).truncate R) = dataLat s δ fun i => (e.filt (x i)).truncate R :=
    (Bundle.Lat.map_glue apart (supportedOn_data apart hx) e).trans
      (Bundle.Lat.glue_congr fun i hi => by rw [← e.filtLat_filt (apart.nonneg i hi) (hx i hi), e.filt_truncate])
  rw [← this]
  exact RealFiltration.ext fun a => (e.step_harderNarasimhan_lat _ a).symm

theorem barycentre_sum [P.IsNeutral] (t : Tensor E F P) (x : ι → RealFiltration E.Sub)
    (y : ι → RealFiltration F.Sub) :
    barycentre s δ (fun i => t.sum (x i) (y i)) = t.sum (barycentre s δ x) (barycentre s δ y) := by
  have cont {u v x y} (hu : Tendsto u (atTop : Filter ℝ≥0) (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
      Tendsto (fun R => t.sum (u R) (v R)) atTop (𝓝 (t.sum x y)) :=
    (((t.continuous_sum continuous_fst continuous_snd).tendsto (x, y)).comp (hu.prodMk_nhds hv) :)
  refine tendsto_nhds_unique (tendsto_barycentre apart fun i _ => cont (x i).tendsto_truncate (y i).tendsto_truncate)
    ((cont (tendsto_harderNarasimhan_dataLat apart x) (tendsto_harderNarasimhan_dataLat apart y)).congr fun R => ?_)
  have hx i (_ : i ∈ s) := (x i).isBounded_truncate R
  have hy i (_ : i ∈ s) := (y i).isBounded_truncate R
  have : t.lat (dataLat s δ fun i => (x i).truncate R) (dataLat s δ fun i => (y i).truncate R) =
      dataLat s δ fun i => t.sum ((x i).truncate R) ((y i).truncate R) :=
    (Bundle.Lat.tensor_glue apart (supportedOn_data apart hx) (supportedOn_data apart hy) t).trans
      (Bundle.Lat.glue_congr fun i hi => (t.filtLat_sum (apart.nonneg i hi) (hx i hi) (hy i hi)).symm)
  rw [← harderNarasimhan_dataLat_eq_barycentre apart fun i hi => t.isBounded_sum (hx i hi) (hy i hi), ← this]
  exact (eq_coneAdd_of_step_mem_uIcc (t.step_harderNarasimhan_lat_mem_uIcc _ _)).symm

variable {G : Ground Λ} {κ : Type*} [Countable κ] {A : Set κ} {x y : ι → RealFiltration G.Sub}

theorem filtOn_barycentre (hx : ∀ i ∈ s, G.FiltOn A (x i)) : G.FiltOn A (barycentre s δ x) :=
  Ground.filtOn_iff.2 fun _ hf => (barycentre_filt apart ..).symm.trans
    (barycentre_congr fun i hi => by rw [(hx i hi).rename_eq hf])

theorem barycentre_coneAdd_of_filtOn (hx : ∀ i ∈ s, G.FiltOn A (x i)) (hy : ∀ i ∈ s, G.FiltOn Aᶜ (y i)) :
    barycentre s δ (fun i => x i ∔ y i) = barycentre s δ x ∔ barycentre s δ y := by
  rw [← (filtOn_barycentre apart hx).sum (filtOn_barycentre apart hy), ← barycentre_sum apart]
  exact barycentre_congr fun i hi => by rw [(hx i hi).sum (hy i hi)]

theorem barycentre_copySum (A : Finset κ) (x : κ → ι → RealFiltration G.Sub) :
    barycentre s δ (fun i => G.copySum A (x · i)) = G.copySum A fun j => barycentre s δ (x j) := by
  induction A using Finset.cons_induction with
  | empty => simpa using barycentre_zero (E := G.toBundle) apart
  | cons j A hj ih =>
    simp only [G.copySum_cons]
    rw [barycentre_coneAdd_of_filtOn apart (fun _ _ => G.filtOn_copy_self j _) (fun _ _ => G.filtOn_copySum_compl hj _),
      ih, barycentre_filt apart]

end FontaineMazurTheory
