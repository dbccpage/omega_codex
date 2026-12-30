import Gln.Reciprocity.FontaineMazur.Automorphy.Adeles
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains

noncomputable section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {Γ : Subgroup (GL (Fin n) K)}
  {E X : Type*} [NormedAddCommGroup E] {S A : Set (G K n)}

variable (K n) in
def productEquiv : AutomorphicRepresentationsGL.GA K (Fin n) ≃ₜ* G K n :=
  { Equiv.toHomeomorphOfIsInducing ⟨LocalHarmonicAnalysis.FlathNumberField.jG, LocalHarmonicAnalysis.FlathNumberField.tG, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self⟩ LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing with
    map_mul' := map_mul LocalHarmonicAnalysis.FlathNumberField.jG }

theorem productEquiv_rat (γ : GL (Fin n) K) : productEquiv K n (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ) = rat K γ := LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map γ

variable (K n) in
def groupMeasure : Measure (G K n) := Measure.haar.map (productEquiv K n)

instance isHaarMeasure_groupMeasure : (groupMeasure K n).IsHaarMeasure := (productEquiv K n).isHaarMeasure_map _

instance sigmaFinite_groupMeasure : SigmaFinite (groupMeasure K n) := inferInstance

instance sigmaFinite_restrict_groupMeasure : SigmaFinite ((groupMeasure K n).restrict A) := Restrict.sigmaFinite _ _

instance sFinite_restrict_groupMeasure : SFinite ((groupMeasure K n).restrict A) := inferInstance

instance isMulRightInvariant_groupMeasure : (groupMeasure K n).IsMulRightInvariant := by
  have := RankinSelbergTheory.L2.haar_right (K := K) (n := n) Measure.haar
  have m : Measurable (productEquiv K n) := (productEquiv K n).continuous.measurable
  refine ⟨(productEquiv K n).surjective.forall.2 fun g => ?_⟩
  conv_rhs => rw [groupMeasure, ← map_mul_right_eq_self Measure.haar g]
  rw [groupMeasure, Measure.map_map (measurable_mul_const _) m, Measure.map_map m (measurable_mul_const _)]
  exact congrArg (Measure.map · _) (funext fun x => (map_mul (productEquiv K n) x g).symm)

theorem injective_rat : Injective (rat K (n := n)) := fun _ _ h =>
  Units.ext (Matrix.map_injective (LocalHarmonicAnalysis.FlathNumberField.φK K).injective (congrArg Units.val h))

theorem finite_rat_mem (hA : IsCompact A) : {γ | rat K γ ∈ A}.Finite :=
  (AutomorphicRepresentationsGL.rat_finite ((productEquiv K n).toHomeomorph.isCompact_preimage.2 hA)).subset fun γ h =>
    show productEquiv K n _ ∈ A from productEquiv_rat γ ▸ h

def FixedBy (Γ : Subgroup (GL (Fin n) K)) (f : G K n → X) : Prop := ∀ γ ∈ Γ, ∀ g, f (rat K γ * g) = f g

theorem IsAutomorphic.fixedBy {F : G K n → ℂ} (h : IsAutomorphic F) : FixedBy Γ F := fun γ _ => h γ

theorem FixedBy.comp {Y : Type*} {f : G K n → X} (h : FixedBy Γ f) (φ : X → Y) : FixedBy Γ fun g => φ (f g) :=
  fun γ m g => congrArg φ (h γ m g)

theorem FixedBy.mul [Mul X] {f f' : G K n → X} (h : FixedBy Γ f) (h' : FixedBy Γ f') : FixedBy Γ fun g => f g * f' g :=
  fun γ m g => congrArg₂ (· * ·) (h γ m g) (h' γ m g)

theorem FixedBy.mul_right {f : G K n → X} (h : FixedBy Γ f) (y : G K n) : FixedBy Γ fun g => f (g * y) :=
  fun γ m g => (congrArg f (mul_assoc ..)).trans (h γ m _)

theorem exists_domain (Γ : Subgroup (GL (Fin n) K)) :
    ∃ D : Set (G K n), MeasurableSet D ∧ ∀ g, ∃! γ : Γ, rat K γ.1 * g ∈ D := by
  let e := Γ.equivMapOfInjective (rat K) injective_rat
  have : Countable (Γ.map (rat K)) := e.surjective.countable
  have : DiscreteTopology (Γ.map (rat K)) := SymplecticTransfer.disc_of_inter fun C hC =>
    ((finite_rat_mem hC).image (rat K)).subset (by rintro _ ⟨h, γ, -, rfl⟩; exact ⟨γ, h, rfl⟩)
  obtain ⟨D, m, h⟩ := RankinSelbergTheory.L2.exists_fd (Γ.map (rat K))
  refine ⟨D, m, fun g => (e.toEquiv.existsUnique_congr_right (q := fun γ => γ • g ∈ D)).2 ?_⟩
  obtain ⟨γ, hγ⟩ := Measure.ae_count_iff.1 (h .count).ae_covers g
  refine ⟨γ, hγ, fun δ hδ => by_contra fun ne => ?_⟩
  exact (Measure.count_eq_zero_iff.1 ((h .count).aedisjoint (inv_injective.ne ne))).subset
    ⟨mem_inv_smul_set_iff.2 hδ, mem_inv_smul_set_iff.2 hγ⟩

def domain (Γ : Subgroup (GL (Fin n) K)) : Set (G K n) := (exists_domain Γ).choose

theorem measurableSet_domain : MeasurableSet (domain Γ) := (exists_domain Γ).choose_spec.1

theorem existsUnique_domain (Γ : Subgroup (GL (Fin n) K)) (g : G K n) : ∃! γ : Γ, rat K γ.1 * g ∈ domain Γ :=
  (exists_domain Γ).choose_spec.2 g

abbrev quotientMeasure (Γ : Subgroup (GL (Fin n) K)) : Measure (G K n) := (groupMeasure K n).restrict (domain Γ)

private theorem domains (Γ : Subgroup (GL (Fin n) K)) (y : G K n) :
    letI := MulAction.compHom (G K n) ((rat K).comp Γ.subtype)
    MeasurableConstSMul Γ (G K n) ∧ SMulInvariantMeasure Γ (G K n) (groupMeasure K n) ∧
      IsFundamentalDomain Γ (domain Γ) (groupMeasure K n) ∧
      IsFundamentalDomain Γ ((· * y) ⁻¹' domain Γ) (groupMeasure K n) := by
  let := MulAction.compHom (G K n) ((rat K).comp Γ.subtype)
  refine ⟨⟨fun γ => measurable_const_mul (rat K γ.1)⟩, ⟨fun γ s _ => measure_preimage_mul _ (rat K γ.1) s⟩,
    .mk' measurableSet_domain.nullMeasurableSet (existsUnique_domain Γ),
    .mk' (measurable_mul_const y measurableSet_domain).nullMeasurableSet fun g => ?_⟩
  change ∃! γ : Γ, rat K γ.1 * g * y ∈ domain Γ
  simpa only [mul_assoc] using existsUnique_domain Γ (g * y)

theorem FixedBy.integral_mul_right [NormedSpace ℝ E] {f : G K n → E} (h : FixedBy Γ f) (y : G K n) :
    ∫ g, f (g * y) ∂quotientMeasure Γ = ∫ g, f g ∂quotientMeasure Γ := by
  let := MulAction.compHom (G K n) ((rat K).comp Γ.subtype)
  obtain ⟨_, _, d, d'⟩ := domains Γ y
  exact (d.setIntegral_eq d' fun γ => h.mul_right y γ.1 γ.2).trans
    ((measurePreserving_mul_right _ y).setIntegral_preimage_emb (measurableEmbedding_mulRight y) f _)

theorem FixedBy.lintegral_mul_right {f : G K n → ℝ≥0∞} (h : FixedBy Γ f) (y : G K n) :
    ∫⁻ g, f (g * y) ∂quotientMeasure Γ = ∫⁻ g, f g ∂quotientMeasure Γ := by
  let := MulAction.compHom (G K n) ((rat K).comp Γ.subtype)
  obtain ⟨_, _, d, d'⟩ := domains Γ y
  exact (d.setLIntegral_eq d' _ fun γ => h.mul_right y γ.1 γ.2).trans
    ((measurePreserving_mul_right _ y).setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight y) f _)

theorem FixedBy.integrable_mul_right {f : G K n → E} (h : FixedBy Γ f) (int : Integrable f (quotientMeasure Γ))
    (y : G K n) : Integrable (fun g => f (g * y)) (quotientMeasure Γ) := by
  let := MulAction.compHom (G K n) ((rat K).comp Γ.subtype)
  obtain ⟨_, _, d, d'⟩ := domains Γ y
  exact (d.integrableOn_iff d' fun γ => h.mul_right y γ.1 γ.2).2
    (((measurePreserving_mul_right _ y).integrableOn_comp_preimage (measurableEmbedding_mulRight y)).2 int)

def Tiles (Γ : Subgroup (GL (Fin n) K)) (μ ν : Measure (G K n)) : Prop :=
  ∀ S, MeasurableSet S → ∑' γ : Γ, μ ((rat K γ.1 * ·) ⁻¹' S) = ν S

variable {μ μ' ν : Measure (G K n)}

private theorem partition (hA : MeasurableSet A) (one : ∀ᵐ g ∂μ, ∃! γ : Γ, rat K γ.1 * g ∈ A) (S : Set (G K n)) :
    ∑' γ : Γ, μ ((rat K γ.1 * ·) ⁻¹' A ∩ S) = μ S := by
  have m (γ : Γ) := measurable_const_mul (rat K γ.1) hA
  simp only [← Measure.restrict_apply (m _), ← lintegral_indicator_one (m _)]
  rw [← lintegral_tsum fun γ => (measurable_one.indicator (m γ)).aemeasurable, ← setLIntegral_one]
  refine lintegral_congr_ae (ae_restrict_of_ae (one.mono fun g ⟨γ, mem, uniq⟩ => ?_))
  dsimp only
  rw [tsum_eq_single γ fun δ ne => indicator_of_notMem (by exact mt (uniq δ) ne) _, indicator_of_mem (by exact mem)]
  rfl

theorem tiles_restrict (hA : MeasurableSet A) (one : ∀ᵐ g ∂ν, ∃! γ : Γ, rat K γ.1 * g ∈ A)
    (keep : ∀ γ ∈ Γ, MeasurePreserving (rat K γ * ·) ν ν) : Tiles Γ (ν.restrict A) ν := fun S _ => by
  rw [← partition hA one S, ← (Equiv.inv Γ).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [Measure.restrict_apply' hA, ← (keep _ γ.2).measure_preimage_emb (measurableEmbedding_mulLeft _)]
  congr 1; ext g; simp [and_comm]

theorem tiles_quotientMeasure (Γ : Subgroup (GL (Fin n) K)) : Tiles Γ (quotientMeasure Γ) (groupMeasure K n) :=
  tiles_restrict measurableSet_domain (.of_forall (existsUnique_domain Γ)) fun _ _ => measurePreserving_mul_left _ _

theorem Tiles.lintegral (h : Tiles Γ μ ν) {f : G K n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, ∑' γ : Γ, f (rat K γ.1 * g) ∂μ = ∫⁻ g, f g ∂ν := by
  have eq : ν = .sum fun γ : Γ => μ.map (rat K γ.1 * ·) := Measure.ext fun S m => by
    simp only [Measure.sum_apply _ m, Measure.map_apply (measurable_const_mul _) m, h S m]
  rw [eq, lintegral_sum_measure, lintegral_tsum fun γ => by fun_prop]
  exact tsum_congr fun γ => (lintegral_map hf (measurable_const_mul _)).symm

theorem Tiles.measure_eq (h : Tiles Γ μ ν) (m : MeasurableSet S) (hS : FixedBy Γ (· ∈ S)) : μ S = ν (domain Γ ∩ S) := by
  rw [← h _ (measurableSet_domain.inter m), ← partition measurableSet_domain (.of_forall (existsUnique_domain Γ))]
  exact tsum_congr fun γ => congrArg μ (Set.ext fun g => and_congr_right' (hS _ γ.2 g).symm.to_iff)

theorem FixedBy.identDistrib [MeasurableSpace X] {f : G K n → X} (h : FixedBy Γ f) (hf : Measurable f)
    (same : ∀ S, MeasurableSet S → FixedBy Γ (· ∈ S) → μ S = μ' S) : IdentDistrib f f μ μ' :=
  ⟨hf.aemeasurable, hf.aemeasurable, Measure.ext fun T m => by
    simp only [Measure.map_apply hf m]; exact same _ (hf m) (h.comp (· ∈ T))⟩

theorem Tiles.identDistrib [MeasurableSpace X] (t : Tiles Γ μ ν) (t' : Tiles Γ μ' ν) {f : G K n → X} (h : FixedBy Γ f)
    (hf : Measurable f) : IdentDistrib f f μ μ' :=
  h.identDistrib hf fun _ m hS => (t.measure_eq m hS).trans (t'.measure_eq m hS).symm

theorem Tiles.mul_right (h : Tiles Γ μ ν) (y : G K n) : Tiles Γ (μ.map (· * y)) (ν.map (· * y)) := fun S m => by
  simp only [(measurableEmbedding_mulRight y).map_apply, ← h _ (measurable_mul_const y m), preimage_preimage, mul_assoc]

theorem quotientMeasure_le (h : ∀ g ∈ S, ∃ γ ∈ Γ, rat K γ * g ∈ A) : quotientMeasure Γ S ≤ groupMeasure K n A := by
  rw [← measure_toMeasurable A, ← tiles_quotientMeasure Γ _ (measurableSet_toMeasurable ..)]
  refine le_trans (measure_mono fun g hg => ?_) (measure_iUnion_le _)
  obtain ⟨γ, m, e⟩ := h g hg
  exact mem_iUnion.2 ⟨⟨γ, m⟩, subset_toMeasurable _ A e⟩

def cosetSum [AddCommMonoid X] [TopologicalSpace X] (Γ : Subgroup (GL (Fin n) K)) (f : G K n → X) (g : G K n) : X :=
  ∑' γ : GL (Fin n) K ⧸ Γ, f (rat K γ.out⁻¹ * g)

instance countable_cosets : Countable (GL (Fin n) K ⧸ Γ) := QuotientGroup.mk_surjective.countable

theorem FixedBy.out {f : G K n → X} (h : FixedBy Γ f) (γ : GL (Fin n) K) (g : G K n) :
    f (rat K (γ : GL (Fin n) K ⧸ Γ).out⁻¹ * g) = f (rat K γ⁻¹ * g) := by
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Γ γ
  rw [e, mul_inv_rev, map_mul, mul_assoc, h _ (inv_mem δ.2)]

theorem FixedBy.cosetSum_rat [AddCommMonoid X] [TopologicalSpace X] {f : G K n → X} (h : FixedBy Γ f)
    (γ : GL (Fin n) K) (g : G K n) : cosetSum Γ f (rat K γ * g) = cosetSum Γ f g := by
  rw [cosetSum, ← (MulAction.toPerm γ).tsum_eq]
  refine tsum_congr (QuotientGroup.forall_mk.2 fun δ => ?_)
  rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, h.out, h.out]
  simp [mul_assoc]

private theorem tiles_cosets (Γ : Subgroup (GL (Fin n) K)) :
    Tiles Γ (.sum fun γ : GL (Fin n) K ⧸ Γ => (quotientMeasure ⊤).map (rat K γ.out⁻¹ * ·)) (groupMeasure K n) := by
  intro S m
  have bij : Bijective fun p : Γ × (GL (Fin n) K ⧸ Γ) => (⟨p.1 * p.2.out⁻¹, trivial⟩ : (⊤ : Subgroup (GL (Fin n) K))) := by
    refine ⟨fun ⟨a, c⟩ ⟨b, d⟩ e => ?_, fun ⟨γ, _⟩ => ?_⟩
    · obtain rfl : c = d := by
        simpa using congrArg (fun γ => ((γ⁻¹ : GL (Fin n) K) : GL (Fin n) K ⧸ Γ)) (Subtype.ext_iff.1 e)
      simpa using Subtype.ext_iff.1 e
    · obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
      exact ⟨(δ, (γ⁻¹ : GL (Fin n) K)), by simp [e]⟩
  rw [← tiles_quotientMeasure ⊤ S m, ← (Equiv.ofBijective _ bij).tsum_eq, ENNReal.tsum_prod']
  simp only [Measure.sum_apply_of_countable, (measurableEmbedding_mulLeft _).map_apply, preimage_preimage,
    Equiv.ofBijective_apply, map_mul, mul_assoc]

theorem FixedBy.lintegral_cosetSum {f : G K n → ℝ≥0∞} (h : FixedBy Γ f) (hf : Measurable f) :
    ∫⁻ g, cosetSum Γ f g ∂quotientMeasure ⊤ = ∫⁻ g, f g ∂quotientMeasure Γ := by
  rw [← ((tiles_cosets Γ).identDistrib (tiles_quotientMeasure Γ) h hf).lintegral_eq, lintegral_sum_measure]
  exact (lintegral_tsum fun γ => by fun_prop).trans (tsum_congr fun γ => (lintegral_map hf (measurable_const_mul _)).symm)

theorem FixedBy.integral_cosetSum {f : G K n → ℂ} (h : FixedBy Γ f) (hf : Measurable f)
    (int : Integrable f (quotientMeasure Γ)) : ∫ g, cosetSum Γ f g ∂quotientMeasure ⊤ = ∫ g, f g ∂quotientMeasure Γ := by
  have same := (tiles_cosets Γ).identDistrib (tiles_quotientMeasure Γ) h hf
  rw [← same.integral_eq, integral_sum_measure (same.integrable_iff.2 int)]
  simp only [(measurableEmbedding_mulLeft _).integral_map]
  refine integral_tsum (fun γ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [← lintegral_tsum fun γ => by exact (hf.comp (measurable_const_mul _)).enorm.aemeasurable]
  exact ((h.comp enorm).lintegral_cosetSum hf.enorm).trans_ne int.2.ne

theorem FixedBy.integral_cosetSum_mul {f Θ : G K n → ℂ} (h : FixedBy Γ f) (hΘ : IsAutomorphic Θ)
    (m : Measurable fun g => f g * Θ g) (int : Integrable (fun g => f g * Θ g) (quotientMeasure Γ)) :
    ∫ g, cosetSum Γ f g * Θ g ∂quotientMeasure ⊤ = ∫ g, f g * Θ g ∂quotientMeasure Γ := by
  simp only [← (h.mul hΘ.fixedBy).integral_cosetSum m int, cosetSum, hΘ _ _, tsum_mul_right]

end FontaineMazurTheory.Automorphy
