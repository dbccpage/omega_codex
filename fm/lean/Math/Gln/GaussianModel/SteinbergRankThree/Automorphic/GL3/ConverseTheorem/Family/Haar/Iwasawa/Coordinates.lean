import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa.Unimodular

noncomputable section
namespace AutomorphicGLn.Family.IwasawaMeasure
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Function
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {A : NonUnitalSubring (Adele k)} {m : Measure (Adele k)}
  {H C : Set (G k n)} {μ : Measure (G k n)}

theorem exists_entries (hC : IsCompact C) :
    ∃ S : Set (Adele k), IsCompact S ∧ 0 ∈ S ∧ ∀ g ∈ C, ∀ i, g i i ∈ S ∧ g⁻¹ i i ∈ S := by
  refine ⟨insert 0 (⋃ i, (fun g : G k n => g i i) '' (C ∪ C⁻¹)),
    (isCompact_iUnion fun i => (hC.union hC.inv).image (continuous_entry i i)).insert 0, .inl rfl, fun g hg i => ?_⟩
  exact ⟨.inr (Set.mem_iUnion.2 ⟨i, g, .inl hg, rfl⟩), .inr (Set.mem_iUnion.2 ⟨i, g⁻¹, .inr (by simpa), rfl⟩)⟩

theorem exists_compact_torus (hC : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ u ∈ Uni k n, ∀ t, u * torus t ∈ C → torus t ∈ C' := by
  obtain ⟨S, hS, z, h⟩ := exists_entries hC
  refine ⟨_, isCompact_of_entries hS, fun u hu t ht => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have := (h _ ht i).1
    rw [mul_torus_apply, (mem_Uni.1 hu).2, one_mul] at this
    rw [torus_apply]
    split_ifs <;> assumption
  · have := (h _ ht i).2
    rw [mul_inv_rev, ← map_inv, torus_mul_apply, (mem_Uni.1 (inv_mem hu)).2, mul_one] at this
    rw [← map_inv, torus_apply]
    split_ifs <;> assumption

theorem map_mconv {ν ρ : Measure (G k n)} [SFinite ν] [SFinite ρ] {T : G k n → G k n} (f g : G k n → G k n) (hT : Measurable T)
    (hf : Measurable f) (hg : Measurable g) (e : ∀ a b, T (a * b) = f a * g b) : (ν ∗ₘ ρ).map T = ν.map f ∗ₘ ρ.map g := by
  rw [Measure.mconv, Measure.mconv, Measure.map_prod_map _ _ hf hg, Measure.map_map hT measurable_mul,
    Measure.map_map measurable_mul (hf.prodMap hg)]
  simp [comp_def, e]

theorem mconv_smul (ν ρ : Measure (G k n)) [SFinite ρ] (c : ℝ≥0∞) : ν ∗ₘ (c • ρ) = c • (ν ∗ₘ ρ) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  simp only [Measure.lintegral_mconv hF, lintegral_smul_measure, smul_eq_mul]
  exact lintegral_const_mul _ (by fun_prop)

variable {L : Type} [MeasurableSpace L] {σ : Measure L} {τ : L → Fin n → (Adele k)ˣ} {N : L → Fin n → ℝ}

structure IsCoordinates (H : Set (G k n)) (m : Measure (Adele k)) (σ : Measure L) (τ : L → Fin n → (Adele k)ˣ)
    (N : L → Fin n → ℝ) : Prop where
  measurable : Measurable fun l => torus (τ l)
  measurable_weight : Measurable fun l => weight (N l)
  mem (l) : torus (τ l) ∈ H
  scales (l i) : Scales m (τ l i) (N l i)
  shift (a) : ∃ s, MeasurePreserving s σ σ ∧ ∀ l, τ (s l) = τ a * τ l ∧ N (s l) = N a * N l
  ne_zero : σ ≠ 0
  finite (C : Set (G k n)) : IsCompact C → ∫⁻ l in {l | torus (τ l) ∈ C}, .ofReal (weight (N l)) ∂σ < ∞
  dec : ∀ g ∈ H, ∃ u ∈ unipotent k n ∩ H, ∃ l, ∃ κ ∈ ↑(Kmax k n) ∩ H, g = u * torus (τ l) * κ

def torusMeasure (σ : Measure L) (τ : L → Fin n → (Adele k)ˣ) (N : L → Fin n → ℝ) : Measure (G k n) :=
  (σ.withDensity fun l => .ofReal (weight (N l))).map fun l => torus (τ l)

instance [SFinite σ] : SFinite (torusMeasure σ τ N) := by unfold torusMeasure; infer_instance

theorem isClosedSub_maximalCompact_inter (hH : IsClosedSub H) : IsClosedSub (Kmax k n ∩ H) := (IsClosedSub.of _ isCompact_maximalCompact₃.isClosed).inter hH

theorem finite_haarOn (hH : IsClosedSub H) : IsFiniteMeasure (haarOn (Kmax k n ∩ H)) :=
  ⟨(measure_mono_ae ((isHaar_ae_mem (isClosedSub_maximalCompact_inter hH).isHaar).mono fun _ h _ => h.1)).trans_lt isCompact_maximalCompact₃.measure_lt_top⟩

namespace IsCoordinates
variable (h : IsCoordinates H m σ τ N)
include h

theorem pos (l) : 0 < weight (N l) := weight_pos fun i => (h.scales l i).1

theorem apply (hC : MeasurableSet C) : torusMeasure σ τ N C = ∫⁻ l in {l | torus (τ l) ∈ C}, .ofReal (weight (N l)) ∂σ := by
  rw [torusMeasure, Measure.map_apply h.measurable hC, withDensity_apply _ (h.measurable hC)]
  rfl

theorem lintegral {F : G k n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂torusMeasure σ τ N = ∫⁻ l, F (torus (τ l)) * .ofReal (weight (N l)) ∂σ := by
  rw [torusMeasure, lintegral_map hF h.measurable]
  exact (lintegral_withDensity_eq_lintegral_mul _ h.measurable_weight.ennreal_ofReal (hF.comp h.measurable)).trans
    (lintegral_congr fun _ => mul_comm _ _)

theorem map_left (a) : ENNReal.ofReal (weight (N a)) • (torusMeasure σ τ N).map (torus (τ a) * ·) = torusMeasure σ τ N := by
  obtain ⟨s, hs, e⟩ := h.shift a
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_smul_measure, lintegral_map hF (measurable_const_mul _), h.lintegral hF, h.lintegral (by fun_prop),
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have me : Measurable fun l => F (torus (τ l)) * ENNReal.ofReal (weight (N l)) :=
    (hF.comp h.measurable).mul h.measurable_weight.ennreal_ofReal
  refine .trans (lintegral_congr fun l => ?_) (hs.lintegral_comp me)
  rw [(e l).1, (e l).2, weight_mul, ENNReal.ofReal_mul (h.pos a).le, map_mul, mul_left_comm]

theorem map_right (a) : ∃ c : ℝ≥0∞, (torusMeasure σ τ N).map (· * torus (τ a)) = c • torusMeasure σ τ N := by
  refine ⟨(ENNReal.ofReal (weight (N a)))⁻¹, ?_⟩
  conv_rhs => rw [← h.map_left a, smul_smul, ENNReal.inv_mul_cancel (by simpa using h.pos a) ENNReal.ofReal_ne_top, one_smul]
  rw [torusMeasure, Measure.map_map (measurable_mul_const _) h.measurable, Measure.map_map (measurable_const_mul _) h.measurable]
  simp only [comp_def, ← map_mul, mul_comm]

variable [SFinite σ] (hH : Unimodular H) (ov : IsOver A H) (hm : IsAddHaar A m)
include hH ov hm

theorem isQuot : IsQuot (unipotent k n ∩ H) H (torusMeasure σ τ N ∗ₘ haarOn (Kmax k n ∩ H)) := by
  have hU := ov.unimodular hm.closed
  have hν := ov.isHaar hm
  have := hν.finite
  refine ⟨hU, ov.sub, Set.inter_subset_right, inferInstance, _, hν, ?_⟩
  rw [← Measure.mconv_assoc]
  have ap {S} (hS : MeasurableSet S) : (uniMeasure n m ∗ₘ torusMeasure σ τ N) S =
      ∫⁻ u, ∫⁻ l in {l | u * torus (τ l) ∈ S}, .ofReal (weight (N l)) ∂σ ∂uniMeasure n m := by
    rw [Measure.mconv, Measure.map_apply measurable_mul hS, Measure.prod_apply (measurable_mul hS)]
    exact lintegral_congr fun u => h.apply (measurable_const_mul u hS)
  refine hH.isHaar_mconv (isClosedSub_maximalCompact_inter ov.sub) (isCompact_maximalCompact₃.inter_right hH.closed) Set.inter_subset_right
    (isClosedSub_maximalCompact_inter ov.sub).isHaar ?_ ?_ ⟨fun C hC => ?_⟩ fun g hg => ?_
  · rw [← Measure.measure_univ_ne_zero, ap .univ]
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, lintegral_const]
    refine mul_ne_zero (fun z => h.ne_zero ?_) (Measure.measure_univ_ne_zero.2 hν.ne_zero)
    have := (lintegral_eq_zero_iff h.measurable_weight.ennreal_ofReal).1 z
    simpa [Filter.EventuallyEq, (h.pos _).not_ge] using this
  · rw [ap hH.closed.measurableSet.compl]
    exact lintegral_eq_zero_of_ae_eq_zero ((isHaar_ae_mem hν).mono fun u hu => by simp [hH.mul_mem hu.2 (h.mem _)])
  · obtain ⟨C', hC', sub⟩ := exists_compact_torus hC
    have cpt := hC.mul hC'.inv
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (h.finite C' hC') (cpt.measure_lt_top (μ := uniMeasure n m)))
    rw [ap hC.measurableSet, ← lintegral_indicator_const cpt.measurableSet]
    refine lintegral_mono_ae ((isHaar_ae_mem hν).mono fun u hu => ?_)
    by_cases c : u ∈ C * C'⁻¹
    · rw [Set.indicator_of_mem c]
      exact lintegral_mono_set fun l hl => sub u hu.1 _ hl
    · have this (l) : u * torus (τ l) ∉ C := fun hl => c ⟨_, hl, _, Set.inv_mem_inv.2 (sub u hu.1 _ hl), mul_inv_cancel_right _ _⟩
      simp [this]
  · obtain ⟨u, hu, l, κ, hκ, rfl⟩ := h.dec g hg
    refine ⟨_, κ, hκ, rfl, ?_, ?_⟩
    · rw [map_left_mul, map_mconv (fun u => torus (τ l) * u * (torus (τ l))⁻¹) (torus (τ l) * ·) (by fun_prop) (by fun_prop)
        (by fun_prop) (by simp [mul_assoc]), hm.map_conj (h.scales l), Measure.mconv_smul_left, ← mconv_smul, h.map_left,
        map_mconv (u * ·) id (by fun_prop) (by fun_prop) (by fun_prop) (by simp [mul_assoc]), hν.invariant u hu, Measure.map_id]
    · obtain ⟨c, e⟩ := h.map_right l
      have : (uniMeasure n m ∗ₘ torusMeasure σ τ N).map (· * u) = uniMeasure n m ∗ₘ torusMeasure σ τ N := by
        have key {F} (hF : Measurable F) : ∫⁻ g, F g ∂uniMeasure n m ∗ₘ torusMeasure σ τ N =
            ∫⁻ l, (∫⁻ u, F (u * torus (τ l)) ∂uniMeasure n m) * .ofReal (weight (N l)) ∂σ := by
          rw [Measure.lintegral_mconv hF, lintegral_lintegral_swap (by fun_prop), h.lintegral (by fun_prop)]
        refine Measure.ext_of_lintegral _ fun F hF => ?_
        rw [lintegral_map hF (measurable_mul_const _), key hF, key (by fun_prop)]
        refine lintegral_congr fun l => congrArg (· * _) ?_
        simpa [mul_assoc] using hU.lintegral_mul_right hν ⟨torus_conj_mem_Uni (τ l) hu.1,
          hH.mul_mem (hH.mul_mem (h.mem l) hu.2) (hH.inv_mem (h.mem l))⟩ fun g => F (g * torus (τ l))
      refine ⟨c, ?_⟩
      rw [map_right_mul, this, map_mconv id (· * torus (τ l)) (by fun_prop) (by fun_prop) (by fun_prop) (by simp [mul_assoc]),
        Measure.map_id, e, mconv_smul]

theorem exists_integral (hμ : IsQuot (unipotent k n ∩ H) H μ) : ∃ c : ℝ≥0, 0 < c ∧
    (∀ F : G k n → ℝ≥0∞, Measurable F → LeftInv (unipotent k n ∩ H) F →
      ∫⁻ g, F g ∂μ = c * ∫⁻ l, (∫⁻ κ, F (torus (τ l) * κ) ∂haarOn (Kmax k n ∩ H)) * .ofReal (weight (N l)) ∂σ) ∧
    ∀ F : G k n → ℂ, Measurable F → LeftInv (unipotent k n ∩ H) F → Integrable F μ →
      Integrable (fun l => (∫ κ, F (torus (τ l) * κ) ∂haarOn (Kmax k n ∩ H)) * weight (N l)) σ ∧
      ∫ g, F g ∂μ = c * ∫ l, (∫ κ, F (torus (τ l) * κ) ∂haarOn (Kmax k n ∩ H)) * weight (N l) ∂σ := by
  obtain ⟨c, pos, same⟩ := hμ.unique (h.isQuot hH ov hm)
  refine ⟨c, pos, fun F hF inv => ?_, fun F hF inv int => ?_⟩
  · rw [same.lintegral hF inv, lintegral_smul_measure, Measure.lintegral_mconv hF, h.lintegral (by fun_prop)]
    rfl
  have i₁ : Integrable F (torusMeasure σ τ N ∗ₘ haarOn (Kmax k n ∩ H)) :=
    (integrable_smul_measure (c := c) (by simpa using pos.ne') (by simp)).1 ((same.integrable hF inv).1 int)
  have i₂ : Integrable (fun g => ∫ κ, F (g * κ) ∂haarOn (Kmax k n ∩ H)) (torusMeasure σ τ N) :=
    (i₁.comp_measurable measurable_mul).integral_prod_left
  have i₃ := (integrable_withDensity_iff_integrable_smul' h.measurable_weight.ennreal_ofReal (by simp)).1
    (i₂.comp_measurable h.measurable)
  have e (l) (z : ℂ) : (ENNReal.ofReal (weight (N l))).toReal • z = z * weight (N l) := by
    simp [(h.pos l).le, mul_comm]
  refine ⟨by simpa only [e, comp_apply] using i₃, ?_⟩
  rw [same.integral hF inv, integral_smul_nnreal_measure, integral_mconv i₁, torusMeasure,
    integral_map h.measurable.aemeasurable i₂.1,
    integral_withDensity_eq_integral_toReal_smul h.measurable_weight.ennreal_ofReal (by simp)]
  simp only [e]
  simp [NNReal.smul_def]

theorem exists_integral_fixed (hμ : IsQuot (unipotent k n ∩ H) H μ) : ∃ c : ℝ≥0, 0 < c ∧
    (∀ F : G k n → ℝ≥0∞, Measurable F → LeftInv (unipotent k n ∩ H) F → (∀ κ ∈ ↑(Kmax k n) ∩ H, ∀ g, F (g * κ) = F g) →
      ∫⁻ g, F g ∂μ = c * ∫⁻ l, F (torus (τ l)) * .ofReal (weight (N l)) ∂σ) ∧
    ∀ F : G k n → ℂ, Measurable F → LeftInv (unipotent k n ∩ H) F → Fixed (Kmax k n ∩ H) F → Integrable F μ →
      Integrable (fun l => F (torus (τ l)) * weight (N l)) σ ∧ ∫ g, F g ∂μ = c * ∫ l, F (torus (τ l)) * weight (N l) ∂σ := by
  obtain ⟨c, pos, h₁, h₂⟩ := h.exists_integral hH ov hm hμ
  have hK := (isClosedSub_maximalCompact_inter ov.sub).isHaar
  have := finite_haarOn ov.sub
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, haarOn (Kmax k n ∩ H) .univ = d := ⟨_, (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm⟩
  have ne : d ≠ 0 := fun z => hK.ne_zero (by simpa [z] using hd)
  refine ⟨c * d, by positivity, fun F hF inv fix => ?_, fun F hF inv fix int => ?_⟩
  · have e (g) : ∫⁻ κ, F (g * κ) ∂haarOn (Kmax k n ∩ H) = d * F g := by
      rw [lintegral_congr_ae ((isHaar_ae_mem hK).mono fun κ hκ => fix κ hκ g), lintegral_const, hd, mul_comm]
    simp only [h₁ F hF inv, e, mul_assoc, lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul]
  · have e (g) : ∫ κ, F (g * κ) ∂haarOn (Kmax k n ∩ H) = d * F g := by
      rw [integral_congr_ae ((isHaar_ae_mem hK).mono fun κ hκ => fix κ hκ g)]
      simp [Measure.real, hd]
    have := h₂ F hF inv int
    simp only [e, mul_assoc, integral_const_mul] at this
    exact ⟨(integrable_const_mul_iff (by simpa using ne) _).1 this.1, by simp [this.2, mul_assoc]⟩

theorem exists_measure_le (hμ : IsQuot (unipotent k n ∩ H) H μ) (hC : IsCompact C) : ∃ B : ℝ, ∀ a,
    μ {g | ∃ u ∈ unipotent k n ∩ H, ∃ c ∈ C, g = u * torus (τ a) * c} ≤ .ofReal (B * weight (N a)) := by
  obtain ⟨c, -, h₁, -⟩ := h.exists_integral_fixed hH ov hm hμ
  have cpt := hC.mul (isCompact_maximalCompact₃ (k := k) (n := n))
  obtain ⟨C', hC', sub⟩ := exists_compact_torus cpt
  have fin : c * torusMeasure σ τ N C' ≠ ∞ := ENNReal.mul_ne_top (by simp) (h.apply hC'.measurableSet ▸ h.finite C' hC').ne
  refine ⟨(c * torusMeasure σ τ N C').toReal, fun a => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (G k n), S = ↑(Uni k n) * (torus (τ a) • (C * ↑(Kmax k n))) := ⟨_, rfl⟩
  have mS : MeasurableSet S := hS ▸ (isClosed_Uni.mul_right_of_isCompact (cpt.smul _)).measurableSet
  have mem {g} : g ∈ S ↔ ∃ u ∈ Uni k n, ∃ c ∈ C, ∃ κ ∈ Kmax k n, g = u * (torus (τ a) * (c * κ)) := by
    rw [hS]
    constructor
    · rintro ⟨u, hu, _, ⟨_, ⟨c, hc, κ, hκ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, c, hc, κ, hκ, rfl⟩
    · rintro ⟨u, hu, c, hc, κ, hκ, rfl⟩
      exact ⟨u, hu, _, ⟨_, ⟨c, hc, κ, hκ, rfl⟩, rfl⟩, rfl⟩
  have stable {u κ g} (hu : u ∈ Uni k n) (hκ : κ ∈ Kmax k n) (hg : g ∈ S) : u * g * κ ∈ S := by
    obtain ⟨u', hu', c, hc, κ', hκ', rfl⟩ := mem.1 hg
    exact mem.2 ⟨_, mul_mem hu hu', c, hc, _, mul_mem hκ' hκ, by simp [mul_assoc]⟩
  have inv {u κ} (hu : u ∈ Uni k n) (hκ : κ ∈ Kmax k n) (g) : S.indicator (1 : G k n → ℝ≥0∞) (u * g * κ) = S.indicator 1 g :=
    Set.indicator_eq_indicator ⟨fun h => by simpa [mul_assoc] using stable (inv_mem hu) (inv_mem hκ) h, stable hu hκ⟩ rfl
  refine (measure_mono (t := S) ?_).trans ?_
  · rintro _ ⟨u, hu, c, hc, rfl⟩
    exact mem.2 ⟨u, hu.1, c, hc, 1, one_mem _, by simp [mul_assoc]⟩
  have mC := measurable_const_mul (torus (τ a))⁻¹ hC'.measurableSet
  have e := congrArg (· (((torus (τ a))⁻¹ * ·) ⁻¹' C')) (h.map_left a)
  simp only [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) mC, Set.preimage_preimage, inv_mul_cancel_left,
    Set.preimage_id', smul_eq_mul] at e
  rw [← lintegral_indicator_one mS, h₁ _ (measurable_one.indicator mS) (fun u hu g => by simpa using inv hu.1 (one_mem _) g)
    (fun κ hκ g => by simpa using inv (one_mem _) hκ.1 g), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal fin,
    mul_assoc, mul_comm (torusMeasure σ τ N C'), e, ← lintegral_indicator_one mC, h.lintegral (measurable_one.indicator mC)]
  gcongr _ * ∫⁻ l, ?_ * _ ∂σ with l
  refine Set.indicator_apply_le' (fun hl => (Set.indicator_of_mem ?_ (1 : G k n → ℝ≥0∞)).ge) (by simp)
  obtain ⟨u, hu, c, hc, κ, hκ, e⟩ := mem.1 hl
  rw [Set.mem_preimage, ← map_inv, ← map_mul]
  exact sub _ (torus_conj_mem_Uni (τ a)⁻¹ (inv_mem hu)) _ ⟨c, hc, κ, hκ, by simp [e, mul_assoc]⟩

end IsCoordinates

end AutomorphicGLn.Family.IwasawaMeasure
