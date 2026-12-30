import Gln.GaussianModel.RankTwo.Automorphic.Adelic.Group
import Gln.GaussianModel.Foundations.Ideles.Volume

noncomputable section
namespace Automorphic.Tate
open NumberField MeasureTheory GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped ENNReal Pointwise
variable {F X E : Type} [Field F] [NumberField F] [NormedAddCommGroup E] [NormedSpace ℝ E]

def Periodic (f : Adele F → X) : Prop := ∀ (a : F) x, f (algebraMap F _ a + x) = f x

instance instIsProbabilityMeasureAdeleRestrictVolumeDomain : IsProbabilityMeasure (volume.restrict (domain F)) := ⟨by simp⟩

omit [NormedSpace ℝ E] in
theorem integrableOn_domain {f : Adele F → E} (c : Continuous f) : IntegrableOn f (domain F) :=
  have ⟨_, _, h⟩ := exists_domain_subset F
  (c.continuousOn.integrableOn_compact isCompact_cube).mono_set h

theorem embedding_idele_mul (t : Idele F) : MeasurableEmbedding (t.1 * ·) := (Homeomorph.smul (α := Adele F) t).measurableEmbedding

theorem map_idele_mul (t : Idele F) : volume.map (t.1 * ·) = ENNReal.ofReal (inorm t)⁻¹ • volume := by
  ext s -
  rw [(embedding_idele_mul t).map_apply, ← map_inv, Measure.smul_apply, smul_eq_mul, ← volume_smul, ← Set.preimage_smul]; rfl

theorem integral_idele_mul (t : Idele F) (f : Adele F → E) : ∫ x, f (t.1 * x) = (inorm t)⁻¹ • ∫ x, f x := by
  rw [← (embedding_idele_mul t).integral_map, map_idele_mul, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (inorm_pos t)).le]

variable (F) in
def principal : F ≃ AdeleRing.principalSubgroup (𝓞 F) F := .ofInjective _ (AdeleRing.algebraMap_injective (𝓞 F) F)

theorem fundamental {s : Set (Adele F)} (m : MeasurableSet s) (h : ∀ z, ∃! a : F, z + algebraMap F _ a ∈ s) :
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) s :=
  .mk' m.nullMeasurableSet fun z => ((principal F).existsUnique_congr fun a => by rw [add_comm]; rfl).1 (h z)

variable (F) in
theorem fundamental_domain : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) (domain F) :=
  fundamental measurableSet_domain existsUnique_add_mem_domain

instance instCountableSubtypeAdeleRingRingOfIntegersMemAddSubgroupPrincipalSubgroup_gaussianModel : Countable (AdeleRing.principalSubgroup (𝓞 F) F) := have := countable F; .of_equiv _ (principal F)

theorem lintegral_unfold (f : Adele F → ℝ≥0∞) : ∑' a : F, ∫⁻ x in domain F, f (algebraMap F _ a + x) = ∫⁻ x, f x := by
  rw [(fundamental_domain F).lintegral_eq_tsum'', ← (principal F).tsum_eq]; rfl

theorem integral_unfold {f : Adele F → E} (i : Integrable f) : ∑' a : F, ∫ x in domain F, f (algebraMap F _ a + x) = ∫ x, f x := by
  rw [(fundamental_domain F).integral_eq_tsum'' f i, ← (principal F).tsum_eq]; rfl

theorem affine {a : F} (n : a ≠ 0) (z : Adele F) : MeasurePreserving (algebraMap F _ a * · + z) ∧ MeasurableEmbedding (algebraMap F _ a * · + z) ∧
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) ((algebraMap F _ a * · + z) ⁻¹' domain F) := by
  have e := embedding_idele_mul (diag (.mk0 a n))
  refine ⟨(measurePreserving_add_right volume z).comp ⟨e.measurable, (map_idele_mul (diag (.mk0 a n))).trans (by simp)⟩, (measurableEmbedding_addRight z).comp e,
    fundamental (measurableSet_domain.preimage (by fun_prop)) fun x => ?_⟩
  exact ((Equiv.mulLeft₀ a n).existsUnique_congr fun b => by simp [mul_add, add_right_comm]).2 (existsUnique_add_mem_domain (algebraMap F _ a * x + z))

theorem Periodic.affine {f : Adele F → X} (p : Periodic f) (a : F) (z) (b : AdeleRing.principalSubgroup (𝓞 F) F) (x) :
    f (algebraMap F _ a * (b +ᵥ x) + z) = f (algebraMap F _ a * x + z) := by
  obtain ⟨_, b, rfl⟩ := b
  rw [← p (a * b) (_ * x + z), map_mul, ← add_assoc, ← mul_add]; rfl

theorem Periodic.lintegral_affine {f : Adele F → ℝ≥0∞} (p : Periodic f) {a : F} (n : a ≠ 0) (z) :
    ∫⁻ x in domain F, f (algebraMap F _ a * x + z) = ∫⁻ x in domain F, f x :=
  have ⟨m, e, d⟩ := Tate.affine n z
  ((fundamental_domain F).setLIntegral_eq d _ (p.affine a z)).trans (m.setLIntegral_comp_preimage_emb e f _)

theorem Periodic.integral_affine {f : Adele F → E} (p : Periodic f) {a : F} (n : a ≠ 0) (z) :
    ∫ x in domain F, f (algebraMap F _ a * x + z) = ∫ x in domain F, f x :=
  have ⟨m, e, d⟩ := Tate.affine n z
  ((fundamental_domain F).setIntegral_eq d (p.affine a z)).trans (m.setIntegral_preimage_emb e f _)

theorem Periodic.lintegral_add {f : Adele F → ℝ≥0∞} (p : Periodic f) (z) : ∫⁻ x in domain F, f (x + z) = ∫⁻ x in domain F, f x := by
  simpa using p.lintegral_affine one_ne_zero z

theorem Periodic.integral_add {f : Adele F → E} (p : Periodic f) (z) : ∫ x in domain F, f (x + z) = ∫ x in domain F, f x := by
  simpa using p.integral_affine one_ne_zero z

theorem Periodic.lintegral_mul {f : Adele F → ℝ≥0∞} (p : Periodic f) {a : F} (n : a ≠ 0) :
    ∫⁻ x in domain F, f (algebraMap F _ a * x) = ∫⁻ x in domain F, f x := by simpa using p.lintegral_affine n 0

theorem Periodic.integral_mul {f : Adele F → E} (p : Periodic f) {a : F} (n : a ≠ 0) :
    ∫ x in domain F, f (algebraMap F _ a * x) = ∫ x in domain F, f x := by simpa using p.integral_affine n 0

theorem Periodic.out {f : Adele F → X} (p : Periodic f) (x : Adele F) : f (x : Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F).out = f x := by
  obtain ⟨⟨_, a, rfl⟩, e⟩ := QuotientAddGroup.mk_out_eq_add (AdeleRing.principalSubgroup (𝓞 F) F) x
  rw [e, add_comm]; exact p a x

theorem isAddHaar_map {Q : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (π : Adele F →+ Q) (m : Measurable π) (s : Function.Surjective π) (p : Periodic π) : ((volume.restrict (domain F)).map π).IsAddHaarMeasure := by
  let μ := (volume.restrict (domain F)).map π
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply m]⟩
  have : μ.IsAddLeftInvariant := ⟨s.forall.2 fun z => Measure.ext_of_lintegral _ fun h n => by
    rw [Measure.map_map (measurable_const_add _) m, lintegral_map n (by fun_prop), lintegral_map n m,
      ← Periodic.lintegral_add (f := fun x => h (π x)) (fun a x => congrArg h (p a x)) z]
    simp [add_comm]⟩
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact _ isCompact_univ (by simp)
  exact (⟨⟩ : μ.IsAddHaarMeasure)

theorem Periodic.exists_haar {f : Adele F → ℂ} (p : Periodic f) (c : Continuous f) [MeasurableSpace (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)]
    [BorelSpace (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)] :
    ∃ μ : Measure (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F), μ.IsAddHaarMeasure ∧ ∫ x, f x.out ∂μ = ∫ x in domain F, f x := by
  have m : Measurable (QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 F) F)) := QuotientAddGroup.continuous_mk.measurable
  refine ⟨_, isAddHaar_map _ m (QuotientAddGroup.mk'_surjective _) fun a x => add_comm x _ ▸ QuotientAddGroup.mk_add_of_mem x ⟨a, rfl⟩, ?_⟩
  rw [integral_map m.aemeasurable (Continuous.aestronglyMeasurable ?_)]
  · exact congrArg _ (funext p.out)
  · exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (c.congr fun x => (p.out x).symm)

theorem constant_term (f : RankTwoForms.Statement.Eigenform F) (g : GA F) : ∫ x in domain F, f.φ (upperRightHom x * g) = 0 := by
  have p : Periodic fun x => f.φ (upperRightHom x * g) := fun a x => by dsimp only; rw [AddChar.map_add_eq_mul, mul_assoc, ← map_upper, f.left]
  let := borel (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F)
  have : BorelSpace (Adele F ⧸ AdeleRing.principalSubgroup (𝓞 F) F) := ⟨rfl⟩
  obtain ⟨μ, _, e⟩ := p.exists_haar (f.continuous.comp' ((Matrix.GeneralLinearGroup.continuous_upperRightHom (R := Adele F)).mul_const g))
  exact e.symm.trans (f.cuspidal μ g)

end Automorphic.Tate
