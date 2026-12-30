import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.IntersectionOfConditions
import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets
import Gln.ForMathlib.ValuedLattice.RealFiltration.IntegerJumps

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice RealFiltration
open scoped NNReal

namespace FontaineMazurTheory.DeRham

open Cover Bundle

variable {Λ : DepthSpace} {W : Bundle Λ} {ι : Type*} (h h' : RealFiltration W.Sub) {c c' R R' : ℝ} {δ : Λ}

theorem meanAbove_eq (c : ℝ) : meanAbove h c = h.mean - (h ⊓ const c).mean := rfl

theorem meanAbove_nonneg (c : ℝ) : 0 ≤ meanAbove h c := relVal_nonneg _ _

theorem meanAbove_eq_integral (c : ℝ) : meanAbove h c = ∫ a in Ioi c, val (h.step a) := by
  rw [meanAbove_eq, mean_sub_mean_eq_integral, ← integral_indicator measurableSet_Ioi]
  congr 1; ext a
  by_cases le : a ≤ c
  · simp [step_inf, step_const, le]
  · simp [step_inf, step_const, le, not_le.1 le, CompleteMetricLattice.val_bot]

theorem meanAbove_sub_meanAbove (le : c ≤ c') : meanAbove h c - meanAbove h c' = ∫ a in c..c', val (h.step a) := by
  rw [← Fibres.mean_inf_const_sub h le, meanAbove_eq, meanAbove_eq]; ring

theorem meanAbove_smul (t : ℝ≥0) (c : ℝ) : meanAbove (t • h) (t * c) = t * meanAbove h c := by
  rw [meanAbove_eq, meanAbove_eq, ← smul_const, ← RealFiltration.smul_inf, mean_smul, mean_smul, mul_sub]

theorem meanAbove_harderNarasimhan [W.IsNeutral] (Y : W.Lat) (c : ℝ) : meanAbove Y.hn c = slopeExcess Y.deg ⊥ ⊤ c := by
  rw [meanAbove_eq_integral, slopeExcess_eq_integral _ .bot_top]
  simp [Lat.step_harderNarasimhan, CompleteMetricLattice.val_bot]

theorem Roch.relVal_le_dist [IsSpace W] : relVal h h' ≤ dist h h' := by
  have := Pairing.relVal_add_relVal_le_dist h h'
  rw [show CompleteMetricLattice.mass W.Sub = 1 from IsSpace.dim_eq, sqrt_one, one_mul] at this
  linarith [relVal_nonneg h' h]

theorem dist_meanAbove_le [IsSpace W] (c : ℝ) : dist (meanAbove h c) (meanAbove h' c) ≤ dist h h' := by
  rw [Real.dist_eq, abs_sub_le_iff, meanAbove, meanAbove]
  exact ⟨by linarith [relVal_triangle h h' (const c), Roch.relVal_le_dist h h'],
    by linarith [relVal_triangle h' h (const c), Roch.relVal_le_dist h' h, dist_comm h h']⟩

variable {h h'}

theorem Roch.isBounded_inf_const (bd : h.IsBounded R) (c : ℝ) : (h ⊓ const c).IsBounded (max R |c|) :=
  ⟨le_inf (bd.mono (le_max_left ..)).1 ((Pairing.isBounded_const c).mono (le_max_right ..)).1,
    inf_le_left.trans (bd.mono (le_max_left ..)).2⟩

theorem size_mul_meanAbove (hδ : 0 ≤ δ) (bd : h.IsBounded R) (c : ℝ) :
    size δ * meanAbove h c = relVal (filtLat δ h) (c • δ +ᵥ W.o) := by
  rw [relVal, ← filtLat_inf_const hδ bd, val_filtLat hδ bd, val_filtLat hδ (Roch.isBounded_inf_const bd c), meanAbove_eq,
    mul_sub]

theorem abs_size_mul_meanAbove_sub_le (hδ : 0 ≤ δ) (bd : h.IsBounded R) (bd' : h'.IsBounded R') (c : ℝ) :
    |size δ * (meanAbove h c - meanAbove h' c)| ≤ dist (filtLat δ h) (filtLat δ h') := by
  rw [mul_sub, size_mul_meanAbove hδ bd, size_mul_meanAbove hδ bd', dist_eq_relVal_add_relVal, abs_sub_le_iff]
  generalize filtLat δ h = Y, filtLat δ h' = Z, c • δ +ᵥ W.o = X
  exact ⟨by linarith [relVal_triangle Y Z X, relVal_nonneg Z Y], by linarith [relVal_triangle Z Y X, relVal_nonneg Y Z]⟩

theorem Roch.neg_vol_step_le (hδ : 0 ≤ δ) (bd : h.IsBounded R) (bd' : h'.IsBounded R') (c : ℝ) :
    -(filtLat δ (h.translate (-c) ⊓ const 0)).vol (h'.step c) ≤ relVal (filtLat δ h') (filtLat δ h) := by
  have eq {y : RealFiltration W.Sub} {R} (bd : y.IsBounded R) :
      filtLat δ (y.translate (-c) ⊓ const 0) = (-c • δ +ᵥ filtLat δ y) ⊓ W.o := by
    rw [filtLat_inf_const hδ (Fibres.isBounded_translate bd _), filtLat_translate hδ bd, zero_smul, zero_vadd]
  have meet := meetLE_filtLat hδ (Roch.isBounded_inf_const (Fibres.isBounded_translate bd' (-c)) 0) 0
  rw [show (h'.translate (-c) ⊓ const 0).step 0 = h'.step c by simp [step_inf, step_translate, step_const], zero_smul, zero_vadd, eq bd'] at meet
  have nonneg : 0 ≤ ((-c • δ +ᵥ filtLat δ h') ⊓ W.o).vol (h'.step c) := by
    rw [Lat.vol]
    linarith [val_mono (L := W.Lat) meet, W.val_o, val_mono (Sub.le_cut (h'.step c) ((-c • δ +ᵥ filtLat δ h') ⊓ W.o) W.o)]
  have := relVal_inf_add_relVal_sup_le (-c • δ +ᵥ filtLat δ h') (-c • δ +ᵥ filtLat δ h) W.o W.o
  rw [Lat.relVal_vadd, relVal_eq_zero_iff.2 (le_refl W.o)] at this
  rw [eq bd]
  linarith [Lat.vol_sub_vol_le ((-c • δ +ᵥ filtLat δ h') ⊓ W.o) ((-c • δ +ᵥ filtLat δ h) ⊓ W.o) (h'.step c),
    relVal_nonneg ((-c • δ +ᵥ filtLat δ h') ⊔ W.o) ((-c • δ +ᵥ filtLat δ h) ⊔ W.o)]

theorem meanAbove_barycentre_sub_le [W.IsNeutral] {s : Finset ι} {δ : ι → Λ} {x x' : ι → RealFiltration W.Sub} {ν : ℝ}
    (apart : Depth.Apart s δ) (bd : ∀ i ∈ s, (x i).IsBounded R) (bd' : ∀ i ∈ s, (x' i).IsBounded R') (pos : 0 < ν)
    (eq : h = ν⁻¹.toNNReal • barycentre s δ x) (eq' : h' = ν⁻¹.toNNReal • barycentre s δ x') (c : ℝ) :
    ν * (meanAbove h c - meanAbove h' c) ≤
      ∑ i ∈ s, ((filtLat (δ i) (x i)).vol (h.step c) - (filtLat (δ i) (x' i)).vol (h.step c)) := by
  have coe : (ν⁻¹.toNNReal : ℝ) = ν⁻¹ := Real.coe_toNNReal _ (by positivity)
  have value (Y : W.Lat) : ν * meanAbove (ν⁻¹.toNNReal • Y.hn) c = slopeExcess Y.deg ⊥ ⊤ (c * ν) := by
    have := meanAbove_smul Y.hn ν⁻¹.toNNReal (c * ν)
    rw [coe, show ν⁻¹ * (c * ν) = c by field_simp] at this
    rw [this, meanAbove_harderNarasimhan]; field_simp
  rw [Finset.sum_sub_distrib, ← vol_dataLat apart bd, ← vol_dataLat apart bd', eq, eq', ← harderNarasimhan_dataLat_eq_barycentre apart bd,
    ← harderNarasimhan_dataLat_eq_barycentre apart bd', mul_sub, value, value, step_smul (by simpa using pos), coe, div_inv_eq_mul]
  generalize dataLat s δ x = Y, dataLat s δ x' = Z
  have := le_slopeExcess (f := Z.deg) (c * ν) (Y.finDeg_step_harderNarasimhan (c * ν)) bot_le le_top
  rw [slopeExcess_eq_harderNarasimhanStep Y.deg .bot_top, ← Lat.step_harderNarasimhan]
  have bot (Y : W.Lat) : Y.deg ⊥ = 0 := by simp
  have deg (Y : W.Lat) (S) : Y.deg S = S.deg + Y.vol S := rfl
  linarith [bot Y, bot Z, deg Y (Y.hn.step (c * ν)), deg Z (Y.hn.step (c * ν))]

end FontaineMazurTheory.DeRham
