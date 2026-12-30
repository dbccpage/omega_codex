import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Filter Topology MeasureTheory Set Maass.Adelic.AdelicHaarMeasure
open scoped MatrixGroups ENNReal

abbrev markVol : Measure Plane := volume.restrict {y | Unimodular y}
theorem ae_unimodular : ∀ᵐ y ∂markVol, Unimodular y := ae_restrict_mem isOpen_unimodular.measurableSet

irreducible_def haar : Measure G := (markVol.prod volume).map fun z : Plane × Adele => horo z.1 z.2
instance : MeasureSpace G := ⟨haar⟩
theorem isClosedEmbedding_entries : IsClosedEmbedding fun (g : G) (i j : Fin 2) => g i j := SpecialLinearGroup.isClosedEmbedding_val
instance : LocallyCompactSpace G := isClosedEmbedding_entries.locallyCompactSpace
instance secondCountable_group : SecondCountableTopology G := isClosedEmbedding_entries.isEmbedding.secondCountableTopology
instance : PolishSpace G := polish
instance isAddHaar_plane : (volume : Measure Plane).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure Adele)
instance : IsFiniteMeasureOnCompacts markVol := ⟨fun _ c => (Measure.restrict_apply_le ..).trans_lt c.measure_lt_top⟩
instance : IsFiniteMeasureOnCompacts (markVol.prod (volume : Measure Adele)) := Measure.prod.instIsFiniteMeasureOnCompacts ..

theorem preserving_horo : MeasurePreserving (fun z : Plane × Adele => horo z.1 z.2) (markVol.prod volume) := ⟨measurable_horo, haar_def.symm⟩
theorem ae_fst_ne : ∀ᵐ z : Plane × Adele ∂markVol.prod volume, Unimodular z.1 := Measure.quasiMeasurePreserving_fst.ae ae_unimodular
theorem preserving_mark : MeasurePreserving (fun g => (mark g, angle g)) volume (markVol.prod volume) := ⟨by fun_prop, by
  rw [← preserving_horo.map_eq, Measure.map_map (by fun_prop) measurable_horo]
  exact (Measure.map_congr (ae_fst_ne.mono fun z h => by simp [mark_horo h, angle_horo h])).trans Measure.map_id⟩
theorem preserving_mulVec (g : G) : MeasurePreserving (g.1 *ᵥ ·) := by
  have e := volume_preserving_finTwoArrow Adele
  have s (t : Adele) : MeasurePreserving fun z : Adele × Adele => (z.1, t * z.1 + z.2) :=
    (MeasurePreserving.id _).skew_product (g := fun x y => t * x + y) (by fun_prop) (.of_forall fun _ => map_add_left_eq_self _ _)
  have w : MeasurePreserving (Prod.swap : Adele × Adele → _) := Measure.measurePreserving_swap
  have l (t : Adele) : MeasurePreserving ((lower t).1 *ᵥ ·) := by
    convert e.symm.comp ((s t).comp e); funext i; fin_cases i <;> simp [vecHead, vecTail]
  have u (t : Adele) : MeasurePreserving ((upper t).1 *ᵥ ·) := by
    convert e.symm.comp (w.comp ((s t).comp (w.comp e))); funext i; fin_cases i <;> simp [vecHead, vecTail, add_comm]
  obtain ⟨a, b, c, d, rfl⟩ := exists_elementary g
  simpa only [Function.comp_def, mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul, mul_assoc] using (l a).comp ((u b).comp ((l c).comp (u d)))
theorem preserving_markVol (g : G) : MeasurePreserving (g.1 *ᵥ ·) markVol markVol := by
  have e : (g.1 *ᵥ ·) ⁻¹' {y | Unimodular y} = {y | Unimodular y} := Set.ext fun y => ⟨fun h => by
    simpa only [mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mulVec, mem_ofPred]
      using Unimodular.mulVec h g⁻¹, fun h => Unimodular.mulVec h g⟩
  simpa only [e] using (preserving_mulVec g).restrict_preimage isOpen_unimodular.measurableSet

instance : (volume : Measure G).IsMulLeftInvariant := ⟨fun g => by
  have m : Measurable (horo · 0) := by fun_prop
  have b := preserving_horo.comp ((preserving_markVol g).skew_product (g := fun y θ => angle (g * horo y 0) + θ) (by fun_prop)
    (.of_forall fun _ => map_add_left_eq_self _ _))
  refine .trans ?_ b.map_eq
  rw [← preserving_horo.map_eq, Measure.map_map (by fun_prop) measurable_horo]
  refine Measure.map_congr (ae_fst_ne.mono fun z h => ?_)
  have := horo_mark (g * horo z.1 0)
  rw [mark_mul, mark_horo h] at this
  simp only [Function.comp, horo_add, this]; rw [mul_assoc, ← horo_add, zero_add]⟩
instance : IsFiniteMeasureOnCompacts (volume : Measure G) := ⟨fun K c =>
  have k := c.image (continuous_mark.prodMk continuous_angle)
  (measure_mono (subset_preimage_image _ K)).trans_lt ((preserving_mark.measure_preimage k.nullMeasurableSet).trans_lt k.measure_lt_top)⟩
instance : NeZero (volume : Measure G) := ⟨fun h => by
  have := preserving_mark.measure_preimage (s := univ ×ˢ univ) (by simp)
  rw [h, Measure.prod_prod, Measure.restrict_apply_univ] at this
  exact mul_ne_zero (isOpen_unimodular.measure_ne_zero _ ⟨_, mark_ne_zero 1⟩) (NeZero.ne _) this.symm⟩
instance : (volume : Measure G).IsHaarMeasure := ⟨⟩
instance : (volume : Measure G).IsMulRightInvariant := ⟨fun g => by
  have s (t) : Measure.modularCharacter (slide t) = 1 := by
    have ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
    have := (preserving_horo.comp (((MeasurePreserving.id _).prod (measurePreserving_add_right _ t)).comp preserving_mark)).map_eq
    simp only [Function.comp_def, Prod.map, id, horo_add, horo_mark, Measure.map_right_mul_eq_modularCharacterFun_smul] at this
    exact ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right (Measure.measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'
      K.isCompact.measure_ne_top).1 congr($this K))
  have l (t) : Measure.modularCharacter (lower t : G) = 1 := by rw [lower_eq_slide, s]
  have u (t) : Measure.modularCharacter (upper t : G) = 1 := by
    rw [show (upper t : G) = quarter * lower (-t) * quarter⁻¹ by entries [], map_mul, map_mul, l, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have : Measure.modularCharacter g = 1 := by obtain ⟨a, b, c, d, rfl⟩ := exists_elementary g; simp only [map_mul, l, u, mul_one]
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun g = 1 from this, one_smul]⟩
instance : (volume : Measure G).IsInvInvariant := invInvariant _

variable (Λ : Subgroup G) {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

def fold (f : G → E) (x : G ⧸ Λ) : E := ∑' γ : Λ, f (x.out * γ)
theorem fold_mk (f : G → E) (g : G) : fold Λ f g = ∑' γ : Λ, f (g * γ) := by
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Λ g
  simp only [fold, e, mul_assoc]
  exact (Equiv.mulLeft δ).tsum_eq fun γ => f (g * γ)
theorem fold_smul (f : G → E) (g : G) (x) : fold Λ f (g • x) = fold Λ (f <| g * ·) x := by
  induction x using QuotientGroup.induction_on; simp [fold_mk, mul_assoc]
theorem fold_op (f : G → E) {g : G} {x} (h : ↑g = x) : fold Λ f x = ∑' γ : Λ.op, f (γ • g) :=
  h ▸ (fold_mk ..).trans (Λ.equivOp.tsum_eq fun γ => f (γ • g))

open Classical in
irreducible_def quotientMeasure : Measure (G ⧸ Λ) :=
  if h : ∃ s : Set G, IsFundamentalDomain Λ.op s then (volume.restrict h.choose).map (↑) else 0
def covol : ℝ≥0∞ := quotientMeasure Λ univ
irreducible_def invariantLaw : Measure (G ⧸ Λ) := (covol Λ)⁻¹ • quotientMeasure Λ
instance : MeasureSpace (G ⧸ Λ) := ⟨invariantLaw Λ⟩
theorem volume_def : volume = (covol Λ)⁻¹ • quotientMeasure Λ := invariantLaw_def Λ

class IsLattice : Prop extends DiscreteTopology Λ where
  finite : covol Λ ≠ ∞

section
variable [DiscreteTopology Λ]

instance : Countable Λ :=
  have : SecondCountableTopology Λ := IsInducing.subtypeVal.secondCountableTopology
  countable_of_Lindelof_of_discrete
instance : T2Space (G ⧸ Λ) := have := Λ.isClosed_of_discreteTopology; inferInstance
instance : BorelSpace (G ⧸ Λ) := inferInstance

variable {Λ} in
theorem quotientMeasure_eq {s : Set G} (h : IsFundamentalDomain Λ.op s) : quotientMeasure Λ = (volume.restrict s).map (↑) :=
  have e : ∃ s : Set G, IsFundamentalDomain Λ.op s := ⟨s, h⟩
  (quotientMeasure_def Λ).trans ((dite_eq_left e).trans (e.choose_spec.quotientMeasure_eq _ h))

instance : SMulInvariantMeasure G (G ⧸ Λ) volume := by
  have : HasFundamentalDomain Λ.op G := ⟨(exists_transversal Λ).imp fun _ h => h.fundamental _⟩
  have : QuotientMeasureEqMeasurePreimage volume (quotientMeasure Λ) := ⟨fun _ => quotientMeasure_eq⟩
  have := this.smulInvariantMeasure_quotient volume
  rw [volume_def]; infer_instance

@[fun_prop] theorem measurable_fold {f : G → ℝ≥0∞} (h : Measurable f) : Measurable (fold Λ f) :=
  QuotientGroup.measurable_from_quotient.2 (by simp only [Function.comp_def, fold_mk]; fun_prop)

theorem lintegral_quotient {f : G → ℝ≥0∞} (h : Measurable f) : ∫⁻ x, fold Λ f x ∂quotientMeasure Λ = ∫⁻ g, f g := by
  obtain ⟨s, t⟩ := exists_transversal Λ
  have d := t.fundamental volume
  rw [d.lintegral_eq_tsum'', ← lintegral_tsum fun γ => by fun_prop, quotientMeasure_eq d, lintegral_map (by fun_prop) QuotientGroup.measurable_coe]
  exact lintegral_congr fun x => fold_op Λ f rfl

theorem quotientMeasure_image_le (s : Set G) : quotientMeasure Λ ((↑) '' s) ≤ volume s := by
  have m := measurableSet_toMeasurable volume s
  rw [← measure_toMeasurable s, ← lintegral_indicator_one m, ← lintegral_quotient Λ (measurable_one.indicator m)]
  refine meas_le_lintegral₀ (measurable_fold _ (measurable_one.indicator m)).aemeasurable (forall_mem_image.2 fun g h => ?_)
  grw [fold_mk, ← ENNReal.le_tsum 1]; simp [subset_toMeasurable _ _ h]

theorem covol_ne_zero : covol Λ ≠ 0 := fun h => by
  simpa [Measure.measure_univ_eq_zero.1 h, NeZero.ne] using (lintegral_quotient Λ (measurable_const (a := 1))).symm
end

variable [IsLattice Λ]

instance : IsProbabilityMeasure (volume : Measure (G ⧸ Λ)) := ⟨volume_def Λ ▸ ENNReal.inv_mul_cancel (covol_ne_zero Λ) IsLattice.finite⟩
instance regular_quotient : (volume : Measure (G ⧸ Λ)).Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
instance : (volume : Measure (G ⧸ Λ)).IsOpenPosMeasure := ⟨fun _ o n => (measure_isOpen_pos_of_smulInvariant_of_ne_zero G (NeZero.ne _) o n).ne'⟩

theorem quotientMeasure_eq_smul : quotientMeasure Λ = covol Λ • volume := by
  rw [volume_def, smul_smul, ENNReal.mul_inv_cancel (covol_ne_zero Λ) IsLattice.finite, one_smul]
theorem covol_pos : 0 < (covol Λ).toReal := ENNReal.toReal_pos (covol_ne_zero Λ) IsLattice.finite

theorem lintegral_fold {f : G → ℝ≥0∞} (h : Measurable f) : covol Λ * ∫⁻ x, fold Λ f x = ∫⁻ g, f g := by
  simp [← lintegral_quotient Λ h, quotientMeasure_eq_smul]

theorem ae_quotient {P : G ⧸ Λ → Prop} (m : Measurable P) : (∀ᵐ x, P x) ↔ ∀ᵐ g : G, P g := by
  classical
  have k : Measurable fun g : G => if P g then (0 : ℝ≥0∞) else 1 := .ite (m.comp QuotientGroup.measurable_coe).setOf measurable_const measurable_const
  simpa [covol_ne_zero, lintegral_eq_zero_iff k, lintegral_eq_zero_iff (measurable_fold Λ k), EventuallyEq, show ∀ x, fold Λ (fun g : G =>
    if P g then (0 : ℝ≥0∞) else 1) x = 0 ↔ P x from fun x => by simp [fold, -Subtype.forall]] using congrArg (· = 0) (lintegral_fold Λ k)

theorem integral_fold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : G → E} (h : Integrable f) :
    Integrable (fold Λ f) ∧ (covol Λ).toReal • ∫ x, fold Λ f x = ∫ g, f g := by
  obtain ⟨t, d⟩ := exists_transversal Λ
  obtain ⟨s, m, e, rfl⟩ := d.exists_section
  have v : (quotientMeasure Λ).map s = volume.restrict (range s) := by
    rw [quotientMeasure_eq (d.fundamental _), Measure.map_map m QuotientGroup.measurable_coe]
    exact (Measure.map_congr (ae_restrict_of_forall_mem d.measurable (forall_mem_range.2 fun x => by simp [e]))).trans Measure.map_id
  replace d := d.fundamental volume
  have a (γ : Λ.op) : AEStronglyMeasurable (fun g => f (γ • g)) ((quotientMeasure Λ).map s) :=
    v ▸ (h.1.comp_measurePreserving (measurePreserving_smul γ _)).restrict
  have t := h.2
  rw [HasFiniteIntegral, d.lintegral_eq_tsum'', ← v] at t
  have i : Integrable (fun g => ∑' γ : Λ.op, f (γ • g)) ((quotientMeasure Λ).map s) :=
    ⟨.tsum a, (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt ((lintegral_tsum fun γ => (a γ).enorm).trans_lt t)⟩
  rw [← integral_smul_measure, ← integrable_smul_measure (covol_ne_zero Λ) IsLattice.finite, ← quotientMeasure_eq_smul, d.integral_eq_tsum'' f h, ← v,
    ← integral_tsum a t.ne, integral_map m.aemeasurable i.1, show fold Λ f = _ from funext fun x => fold_op Λ f (e x)]
  exact ⟨i.comp_measurable m, rfl⟩

theorem eq_volume (μ : Measure (G ⧸ Λ)) [IsProbabilityMeasure μ] [SMulInvariantMeasure G _ μ] : μ = volume := by
  obtain ⟨t, d⟩ := exists_transversal Λ
  obtain ⟨s, m, e, r⟩ := d.exists_section
  let ν := Measure.sum fun γ : Λ => μ.map (s · * γ)
  have a {B} (b : MeasurableSet B) : ν B = ∫⁻ x, fold Λ (B.indicator 1) x ∂μ := by
    have i : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator b
    simp only [← lintegral_indicator_one b, ν, lintegral_sum_measure, lintegral_map i (m.mul_const _)]
    rw [← lintegral_tsum fun _ => by fun_prop]; simp only [← fold_mk, e]
  have b (A : Set (G ⧸ Λ)) (δ : Λ) : fold Λ (((↑) ⁻¹' A ∩ (· * δ.1) ⁻¹' t).indicator (1 : G → ℝ≥0∞)) = A.indicator 1 := by
    classical
    ext x
    have k : s x ∈ t := r ▸ mem_range_self x
    rw [← e x, fold_mk, tsum_eq_single δ⁻¹ fun γ n => indicator_of_notMem (fun h => n ?_) _]
    · simp [indicator, k]
    · have := d.unique _ k _ h.2 (by simpa [mul_assoc] using (γ * δ).2)
      exact eq_inv_of_mul_eq_one_left (Subtype.ext (by simpa [mul_assoc] using this))
  have c {A : Set (G ⧸ Λ)} (h : MeasurableSet A) (δ : Λ) : MeasurableSet ((↑) ⁻¹' A ∩ (· * δ.1) ⁻¹' t) :=
    (QuotientGroup.measurable_coe h).inter (measurable_mul_const _ d.measurable)
  have : ν.IsMulLeftInvariant := (forall_measure_preimage_mul_iff _).1 fun g B h => by
    rw [a h, a (measurable_const_mul g h), ← (measurePreserving_smul g μ).lintegral_comp (measurable_fold _ (measurable_one.indicator h))]
    simp only [fold_smul]; rfl
  have : SigmaFinite ν := Measure.sigmaFinite_of_countable (countable_range fun δ : Λ => (QuotientGroup.mk (s := Λ)) ⁻¹' univ ∩ (· * δ.1) ⁻¹' t)
    (forall_mem_range.2 fun δ => by rw [a (c .univ δ), b]; simp) (eq_univ_of_forall fun g => by simpa using d.meets g)
  obtain ⟨k, u⟩ : ∃ k : ℝ≥0∞, ν = k • volume :=
    have ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
    ⟨_, measure_eq_div_smul ν volume (s := K) (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne' K.isCompact.measure_ne_top⟩
  have q {A} (h : MeasurableSet A) : μ A = k * (covol Λ * volume A) := by
    rw [← lintegral_indicator_one h, ← lintegral_indicator_one h, ← b A 1, ← a (c h 1), lintegral_fold _ (measurable_one.indicator (c h 1)),
      lintegral_indicator_one (c h 1), u]; rfl
  ext A h
  rw [q h, ← mul_assoc, ← show 1 = k * covol Λ by simpa using q .univ, one_mul]

variable {Λ} in
theorem preserving_of_smul {Λ' : Subgroup G} [IsLattice Λ'] {f : G ⧸ Λ' → G ⧸ Λ} (h : ∀ (g : G) x, f (g • x) = g • f x) : MeasurePreserving f :=
  have m : Measurable f := QuotientGroup.measurable_from_quotient.2 (by convert measurable_smul_const (M := G) (f (1 : G)); simp [← h])
  have := smulInvariantMeasure_map volume f h m
  have : IsProbabilityMeasure (volume.map f) := ⟨by simp [Measure.map_apply m]⟩
  ⟨m, eq_volume ..⟩

end RankTwoForms.Lattices
