import Gln.Reciprocity.FontaineMazur.Ground.Pairing.StepHeight
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Opposite
import Gln.ForMathlib.CatZeroCone.Embedding
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice RealFiltration
open scoped NNReal ENNReal CatZeroCone RealInnerProductSpace
open ProbabilityTheory

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E F E' F' : Bundle Λ} {δ : Λ} {R h : ℝ}

private theorem ext_of_ae {x y : RealFiltration E.Sub} (h : ∀ᵐ a, x.step a = y.step a) : x = y :=
  RealFiltration.ext fun _ => le_antisymm
    (y.step_mem_of_ae (K := Ici _) isClosed_Ici (h.mono fun _ e lt => e ▸ x.antitone_step lt.le))
    (x.step_mem_of_ae (K := Ici _) isClosed_Ici (h.mono fun _ e lt => e ▸ y.antitone_step lt.le))

private theorem ae_neg {p : ℝ → Prop} (h : ∀ᵐ a, p a) : ∀ᵐ a, p (-a) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h

namespace Dual

variable (d : Dual E F) (x y : RealFiltration E.Sub)

private theorem iSup_step_eq {a : ℝ} (h : ContinuousAt x.step a) : ⨆ b ∈ Ioi a, x.step b = x.step a :=
  tendsto_nhds_unique (x.tendsto_step_nhdsGT a) (h.tendsto.mono_left nhdsWithin_le_nhds)

private theorem ae_iSup_step : ∀ᵐ a : ℝ, ⨆ b ∈ Ioi (-a), x.step b = x.step (-a) :=
  (ae_neg (x.antitone_step.countable_not_continuousAt_of_val.ae_notMem volume)).mono fun _ h =>
    iSup_step_eq x (not_not.1 h)

private theorem layerCakeIntegrand_opposite_ae_eq (χ : F.Sub → ℝ) :
    layerCakeIntegrand χ (fun a => d.sub (⨆ b ∈ Ioi (-a), x.step b)) =ᵐ[volume]
      fun a => layerCakeIntegrand (fun S => χ (d.sub S)) x.step (-a) := by
  filter_upwards [ae_iSup_step x, volume.ae_ne (0 : ℝ)] with a e ne
  simp only [layerCakeIntegrand, e]
  rcases ne.lt_or_gt with h | h <;> simp [h.le, h.not_ge]

def filt : RealFiltration F.Sub where
  step a := d.sub (⨆ b ∈ Ioi (-a), x.step b)
  antitone_step _ _ h := d.sub_le_sub.2 (biSup_mono fun _ hb => (neg_le_neg h).trans_lt hb)
  iInf_le_step a := by
    simp only [← d.sub_iSup, sub_le_sub]
    refine iSup₂_le fun b hb => ?_
    obtain ⟨c, h, h'⟩ := exists_between (neg_lt.1 (mem_Ioi.1 hb))
    exact le_iSup₂_of_le c h' (le_iSup₂_of_le b (neg_lt.1 h) le_rfl)
  integrable_mul := x.integrable_mul.comp_neg.congr <| (d.layerCakeIntegrand_opposite_ae_eq x val).mono fun a e => by
    beta_reduce at e ⊢
    rw [e]; simp only [layerCakeIntegrand, val_sub]; ring

theorem step_filt (a : ℝ) : (d.filt x).step a = d.sub (⨆ b ∈ Ioi (-a), x.step b) := rfl

theorem sub_step_le (a : ℝ) : d.sub (x.step (-a)) ≤ (d.filt x).step a :=
  d.sub_le_sub.2 (iSup₂_le fun _ h => x.antitone_step (le_of_lt h))

theorem step_filt_le {a b : ℝ} (h : -a < b) : (d.filt x).step a ≤ d.sub (x.step b) :=
  d.sub_le_sub.2 (le_iSup₂_of_le b h le_rfl)

theorem step_filt_of_continuousAt {a : ℝ} (h : ContinuousAt x.step (-a)) :
    (d.filt x).step a = d.sub (x.step (-a)) := congrArg d.sub (iSup_step_eq x h)

theorem ae_step_filt : ∀ᵐ a, (d.filt x).step a = d.sub (x.step (-a)) :=
  (ae_iSup_step x).mono fun _ => congrArg d.sub

@[simp] theorem symm_filt_filt : d.symm.filt (d.filt x) = x := ext_of_ae <| by
  filter_upwards [d.symm.ae_step_filt (d.filt x), ae_neg (d.ae_step_filt x)] with a h k
  simp [h, k]

@[simp] theorem filt_symm_filt (x : RealFiltration F.Sub) : d.filt (d.symm.filt x) = x := d.symm.symm_filt_filt x

theorem lovasz_filt (χ : F.Sub → ℝ) : (d.filt x).lovasz χ = x.lovasz fun S => χ (d.sub S) :=
  (integral_congr_ae (d.layerCakeIntegrand_opposite_ae_eq x χ)).trans (integral_neg_eq_self _ _)

@[simp] theorem mean_filt : (d.filt x).mean = -x.mean := by
  rw [mean, lovasz_filt, mean, lovasz, lovasz, ← integral_neg]
  simp [layerCakeIntegrand]

theorem inner_indicator_filt (S : E.Sub) :
    ⟪.indicator (d.sub S), d.filt x⟫ = ⟪.indicator S, x⟫ - x.mean := by
  rw [inner_indicator_eq_lovasz_val_inf, inner_indicator_eq_lovasz_val_inf, lovasz_filt, mean, lovasz, lovasz,
    lovasz, ← integral_sub (x.integrable_layerCakeIntegrand_val_inf S) x.integrable_layerCakeIntegrand_val]
  congr 1 with a
  simp only [layerCakeIntegrand, ← sub_sup, val_sub]
  linarith [val_sup_add_val_inf S (x.step a), val_sup_add_val_inf S (if a ≤ 0 then ⊤ else ⊥)]

@[simp] theorem inner_filt : ⟪d.filt x, d.filt y⟫ = ⟪x, y⟫ := by
  rw [inner_eq_lovasz, lovasz_filt, inner_eq_lovasz x]
  simp [inner_indicator_filt, lovasz, layerCakeIntegrand]

theorem isConeEmbedding_filt : EuclideanCone.IsConeEmbedding d.filt := ⟨d.inner_filt⟩

@[simp] theorem norm_filt : ‖d.filt x‖ = ‖x‖ := d.isConeEmbedding_filt.norm_map x

@[simp] theorem dist_filt : dist (d.filt x) (d.filt y) = dist x y := d.isConeEmbedding_filt.isometry.dist_eq x y

@[fun_prop] theorem continuous_filt : Continuous d.filt := d.isConeEmbedding_filt.isometry.continuous

@[simp] theorem filt_zero : d.filt 0 = 0 := d.isConeEmbedding_filt.map_zero

theorem filt_smul (c : ℝ≥0) : d.filt (c • x) = c • d.filt x := d.isConeEmbedding_filt.map_smul c x

theorem filt_coneAdd : d.filt (x ∔ y) = d.filt x ∔ d.filt y := d.isConeEmbedding_filt.map_coneAdd x y

theorem filt_translate (c : ℝ) : d.filt (x.translate c) = (d.filt x).translate (-c) := ext_of_ae <| by
  filter_upwards [d.ae_step_filt (x.translate c),
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (d.ae_step_filt x)] with a h k
  rw [h, step_translate, step_translate, sub_neg_eq_add, k, neg_add']

@[simp] theorem filt_const (c : ℝ) : d.filt (const c) = const (-c) := by
  rw [const, filt_translate, filt_zero, const]

theorem antitone_filt : Antitone d.filt := fun _ _ h _ => d.sub_le_sub.2 (iSup₂_mono fun b _ => h b)

theorem law_filt : (d.filt x).law = x.law.map fun a : ℝ => -a := law_eq _ fun a => by
  have e : (fun a : ℝ => -a) ⁻¹' Ici a = (Ioi (-a))ᶜ := by simp
  rw [Measure.map_apply measurable_neg measurableSet_Ici, e, ← ofReal_measureReal,
    measureReal_compl measurableSet_Ioi, law_real_univ, law_real_Ioi, step_filt, val_sub]
  rfl

theorem lovasz_vol_filt (Y : E.Lat) : (d.filt y).lovasz (d.lat Y).vol = y.lovasz Y.vol := by
  rw [lovasz_filt]; simp [lovasz, layerCakeIntegrand]

variable {x y}

theorem isBounded_filt (hx : x.IsBounded R) : (d.filt x).IsBounded R :=
  ⟨by simpa [filt_translate] using d.antitone_filt hx.2, by simpa [filt_translate] using d.antitone_filt hx.1⟩

theorem isGaussian_filt (hx : x.IsGaussian) : (d.filt x).IsGaussian := by
  rw [RealFiltration.IsGaussian, law_filt, hx, gaussianReal_map_neg, neg_zero, norm_filt]

theorem filtLat_filt (hδ : 0 ≤ δ) (hx : x.IsBounded R) : filtLat δ (d.filt x) = d.lat (filtLat δ x) := by
  have hx' := d.isBounded_filt hx
  refine (eq_of_le_of_val_le ((le_filtLat_iff hδ hx').2 fun a => ?_) ?_).symm
  · have le := d.lat_le_lat.2 <| (Bundle.Sub.cut_mono le_rfl le_rfl (inf_le_left (b := -a • δ +ᵥ E.o))).trans
      ((filtLat_le_iff hδ hx).1 le_rfl (-a))
    rw [d.lat_cut _ inf_le_right, lat_inf, lat_vadd, lat_o, neg_smul, neg_neg] at le
    exact le.trans (Bundle.Sub.cut_mono_left (d.sub_step_le x a) _ _)
  · simp [val_filtLat hδ hx, val_filtLat hδ hx']

theorem pairing_filt (hδ : 0 ≤ δ) (y x : RealFiltration E.Sub) :
    pairing δ (d.filt y) (d.filt x) = pairing δ y x := by
  have h : Tendsto (fun R => d.filt (x.truncate R)) atTop (𝓝 (d.filt x)) :=
    (d.continuous_filt.tendsto x).comp x.tendsto_truncate
  refine tendsto_nhds_unique (tendsto_const_nhds.pairing h hδ)
    ((tendsto_const_nhds.pairing x.tendsto_truncate hδ).congr fun R => ?_)
  have hx := x.isBounded_truncate R
  rw [pairing_eq_lovasz_vol hδ hx, pairing_eq_lovasz_vol hδ (d.isBounded_filt hx), d.filtLat_filt hδ hx,
    lovasz_vol_filt]

theorem defect_filt (hδ : 0 ≤ δ) (x y : RealFiltration E.Sub) : defect δ (d.filt x) (d.filt y) = defect δ x y := by
  simp only [defect, d.pairing_filt hδ, norm_filt]

theorem congruentMod_filt (hδ : 0 ≤ δ) : CongruentMod δ (d.filt x) (d.filt y) ↔ CongruentMod δ x y := by
  rw [congruentMod_iff_defect hδ, congruentMod_iff_defect hδ, d.defect_filt hδ]

variable [E.IsNeutral]

@[simp] theorem height_sub (S : E.Sub) : (d.sub S).height = S.height := by
  by_cases h : S.FinDeg <;> simp [Bundle.Sub.height, h, d.deg_sub]

theorem heightMeasure_filt (x : RealFiltration E.Sub) :
    heightMeasure (d.filt x) = (heightMeasure x).map fun a : ℝ => -a := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, heightMeasure_apply, heightMeasure_apply,
    ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage hs (measurable_height_step _)]
  exact lintegral_congr_ae (ae_restrict_of_ae ((ae_neg (d.ae_step_filt x)).mono fun a h => by simp [h]))

@[simp] theorem height_filt (x : RealFiltration E.Sub) : height (d.filt x) = height x := by
  rw [height, ← lintegral_neg_eq_self]
  exact lintegral_congr_ae ((ae_neg (d.ae_step_filt x)).mono fun a h => by simp [h])

@[simp] theorem htLE_filt : HtLE (d.filt x) h ↔ HtLE x h := by simp only [htLE_iff, height_filt]

theorem stepHtLE_filt (hx : StepHtLE x h) : StepHtLE (d.filt x) h :=
  ⟨hx.1, by rw [heightMeasure_filt, law_filt, ← Measure.map_smul]; exact Measure.map_mono hx.2 measurable_neg
            all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)⟩

end Dual

protected theorem DualEmbedding.filt {a : Dual E E'} {b : Dual F F'} {e e'} (h : DualEmbedding a b e e')
    (x : RealFiltration E.Sub) : e'.filt (a.filt x) = b.filt (e.filt x) := ext_of_ae <| by
  filter_upwards [a.ae_step_filt x, b.ae_step_filt (e.filt x)] with c ha hb
  simp [ha, hb, h.sub]

protected theorem DualTensor.sum {P P' : Bundle Λ} {a : Dual E E'} {b : Dual F F'} {c : Dual P P'} {t t'}
    (h : DualTensor a b c t t') (x : RealFiltration E.Sub) (y : RealFiltration F.Sub) :
    t'.sum (a.filt x) (b.filt y) = c.filt (t.sum x y) := by
  rw [Tensor.sum, Tensor.sum, c.filt_coneAdd]
  congr 1 <;> apply ext_of_ae
  · filter_upwards [a.ae_step_filt x, c.ae_step_filt (t.inl x)] with u ha hb
    simp [ha, hb, h.left]
  · filter_upwards [b.ae_step_filt y, c.ae_step_filt (t.inr y)] with u ha hb
    simp [ha, hb, h.right]

theorem GroundDual.filt_copySum {G H : Ground Λ} (d : GroundDual G H) {ι : Type*} [Countable ι] (s : Finset ι)
    (x : ι → RealFiltration G.Sub) : d.filt (G.copySum s x) = H.copySum s fun i => d.filt (x i) :=
  (EuclideanCone.map_coneSum d.filt_zero d.filt_coneAdd _ _).trans
    (EuclideanCone.coneSum_congr fun _ _ => ((d.rename _).filt _).symm)

end FontaineMazurTheory
