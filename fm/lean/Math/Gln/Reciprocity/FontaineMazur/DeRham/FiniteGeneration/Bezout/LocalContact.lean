import Gln.Reciprocity.FontaineMazur.DeRham.Sections.OrderCondition
import Gln.Reciprocity.FontaineMazur.Fibres.MapsToJets
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product

open MeasureTheory Set MetricLattice RealFiltration
open scoped RealInnerProductSpace NNReal

namespace FontaineMazurTheory.DeRham.Bezout

open Bundle Cover

variable {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace E] [IsSpace W] (t : Tensor E W B) {A : ℝ → E.Sub}
  {y y' : RealFiltration W.Sub} {a m : ℝ} {δ : Λ}

theorem val_red_sup_red_le {U V V' : B.Sub} {Y : B.Lat} (maps : MapsInto U B.o V' Y) (le : V' ≤ V) (hδ : 0 ≤ δ)
    (ge : -δ +ᵥ B.o ≤ Y) : val (U.red δ ⊔ V.red δ) ≤ val Y - Y.vol V := by
  have lies := (mapsInto_iff (Y' := B.o ⊔ Y) ge le_sup_left le_sup_right).1 maps
  have below : U.red δ ⊔ V.red δ ≤ B.o ⊓ V.cut (B.o ⊔ Y) Y :=
    le_inf (sup_le (U.red_le_o hδ) (V.red_le_o hδ))
      (sup_le (lies.trans (by gcongr)) (by unfold Sub.red; gcongr; exact le_sup_left))
  have above : V.cut (B.o ⊔ Y) B.o ≤ B.o ⊔ V.cut (B.o ⊔ Y) Y :=
    (V.cut_le le_sup_left).trans (sup_le_sup_left (V.le_cut _ _) _)
  have h₁ := V.val_cut (B.o ⊔ Y) Y
  have h₂ := V.val_cut (B.o ⊔ Y) B.o
  rw [inf_eq_right.2 le_sup_right] at h₁
  rw [inf_eq_right.2 le_sup_left, Lat.o_vol] at h₂
  linarith [val_mono below, val_mono above, val_sup_add_val_inf B.o (V.cut (B.o ⊔ Y) Y)]

variable (h : IsRuler A m a) (top : A 0 = ⊤) (pos : 0 < a) (hy' : y' ∈ Icc (const (-a)) (const 0))
include h top pos hy'

theorem val_obeying_inf_right (T : W.Sub) : val (obeying t A y' ⊓ t.right T) = val T + m * ⟪indicator T, y'⟫ := by
  lift a to ℝ≥0 using pos.le
  set z := (a • indicator T).translate (-a) with hz
  have steps (b : ℝ) : z.step b = if b ≤ -a then ⊤ else if b ≤ 0 then T else ⊥ := by
    rw [hz, step_translate, step_smul (by exact_mod_cast pos.ne'), step_indicator]
    simp only [div_le_iff₀ pos]
    grind
  have mem : z ∈ Icc (const (-a)) (const 0) :=
    ⟨const_le_iff.2 fun b hb => by rw [steps, if_pos hb], le_const_iff.2 fun b hb => by rw [steps]; grind⟩
  have rank := h.relVal_obeying t mem hy'
  rw [hz, obeying_indicator t h.anti, top, map_top, top_inf_eq, sup_comm,
    relVal_sup_eq_of_le (left_le_obeying t A pos.le hy'.1), ← hz, relVal, relVal, inf_comm] at rank
  have le : -(a : ℝ) ≤ 0 := by linarith
  have mean {x : RealFiltration W.Sub} (hx : x ∈ Icc (const (-a)) (const 0)) {f : ℝ → ℝ}
      (eq : ∀ b ∈ Ioc (-a : ℝ) 0, val (x.step b) = f b) : val x = -a * W.dim + ∫ b in (-a : ℝ)..0, f b := by
    refine (Pairing.lovasz_eq_intervalIntegral lipschitzWith_val le hx.1 hx.2).trans ?_
    simp only [CompleteMetricLattice.val_bot, sub_zero, intervalIntegral.integral_of_le le]
    rw [setIntegral_congr_fun measurableSet_Ioc eq]; rfl
  rw [mean mem (f := fun _ => val T) fun b hb => by simp [steps, hb.1.not_ge, hb.2],
    mean (x := z ⊓ y') ⟨le_inf mem.1 hy'.1, inf_le_left.trans mem.2⟩ (f := fun b => val (T ⊓ y'.step b))
      fun b hb => by simp [step_inf, steps, hb.1.not_ge, hb.2]] at rank
  rw [inner_indicator_eq_lovasz_val_inf, Pairing.lovasz_eq_intervalIntegral (lipschitzWith_val_inf T) le hy'.1 hy'.2]
  simp [CompleteMetricLattice.val_bot, IsSpace.dim_eq] at rank ⊢
  linarith

theorem inner_obeying_inr (z : RealFiltration W.Sub) :
    ⟪indicator (obeying t A y'), t.inr z⟫ = z.mean + m * ⟪z, y'⟫ := by
  rw [inner_indicator_eq_lovasz_val_inf, inner_eq_lovasz z, mean, lovasz, lovasz, lovasz, ← integral_const_mul,
    ← integral_add (z.integrable_layerCakeIntegrand lipschitzWith_val)
      ((integrable_layerCakeIntegrand_inner_indicator z y').const_mul m)]
  congr with b
  have : (if b ≤ 0 then ⊤ else ⊥ : B.Sub) = t.right (if b ≤ 0 then ⊤ else ⊥) := by split_ifs <;> simp
  simp only [layerCakeIntegrand, this, t.step_inr, val_obeying_inf_right t h top pos hy']
  ring

theorem lengthMod_obeying_le_inner {U : B.Sub} {D : ℝ → E.Sub} (hδ : 0 ≤ δ) (hy : y ∈ Icc (const (-1)) (const 0))
    (lies : ∀ s, 0 ≤ s → U ≤ t.left (D s) ⊔ t.right (y.step (-s)))
    (fermat : ∀ s : ℝ, 0 ≤ s → (D (a + s)).red (s • δ) ≤ (A a).red (s • δ)) :
    lengthMod δ U (obeying t A y') ≤ size δ * (m * (-(1 + a) * y'.mean - ⟪y, y'⟫)) := by
  have bounded := Fibres.isBounded_translate (Fibres.isBounded_of_le zero_le_one hy.1 hy.2) a
  have maps : Fibres.Maps t U (A a) (filtLat δ (y.translate a)) := Fibres.maps_filtLat hδ bounded fun s hs =>
    Fibres.maps_red (smul_nonneg hs hδ) (by simpa [step_translate, sub_eq_add_neg] using lies (a + s) (by positivity)) (fermat s hs)
  have ge : const (-1) ≤ y.translate a := const_le_iff.2 fun b hb => const_le_iff.1 hy.1 _ (by linarith)
  have spans := val_red_sup_red_le maps (left_le_obeying t A pos.le hy'.1) hδ (by
    simpa [filtLat_const hδ] using Fibres.lat_mono t E.o (filtLat_mono hδ (Pairing.isBounded_const _) bounded ge))
  have bounded' : (t.inr (y.translate a)).IsBounded (0 + (1 + |a|)) := by
    simpa using t.isBounded_sum (Pairing.isBounded_zero (L := E.Sub)) bounded
  rw [← t.filtLat_inr hδ bounded, val_filtLat hδ bounded', ← pairing_indicator_eq_vol hδ bounded'] at spans
  grw [← inner_le_pairing hδ, inner_obeying_inr t h top pos hy', t.mean_inr,
    EuclideanCone.inner_comm _ y', inner_translate, EuclideanCone.inner_comm y'] at spans
  rw [lengthMod, relVal_eq_val_sup_sub, Sub.val_red hδ, h.val_obeying t hy', top, t.dim_eq]
  simp [IsSpace.dim_eq] at spans ⊢
  linarith

end FontaineMazurTheory.DeRham.Bezout
