import Gln.GaussianModel.QuaternionForms.Disc.Group.ThinProfiles

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem measure_eq_iSup (μ : Measure D) (o : IsOpen U) :
    μ U = ⨆ (P : Profile D) (_ : tsupport P ⊆ U) (_ : ∀ σ, P σ ≤ 1), ∫⁻ σ, .ofReal (P σ) ∂μ := by
  refine le_antisymm ?_ (iSup₂_le fun P s => iSup_le fun l => by simpa using lintegral_le_measure μ s l)
  have := o.locallyCompactSpace
  obtain ⟨K, k, rfl⟩ := isSigmaCompact_iff_sigmaCompactSpace.2 (inferInstance : SigmaCompactSpace U)
  refine measure_iUnion_eq_iSup_accumulate.trans_le (iSup_le fun n => ?_)
  obtain ⟨P, e, s, l⟩ := exists_bump (isCompact_accumulate k n) o (accumulate_subset_iUnion n)
  exact le_iSup₂_of_le P s (le_iSup_of_le l (measure_le_lintegral μ e))

theorem restrict_le_restrict (o : IsOpen U) (f : ∀ K ⊆ U, IsCompact K → ν K < ⊤)
    (h : ∀ P : Profile D, tsupport P ⊆ U → ∫⁻ σ, .ofReal (P σ) ∂μ ≤ ∫⁻ σ, .ofReal (P σ) ∂ν) : μ.restrict U ≤ ν.restrict U := by
  have := o.locallyCompactSpace
  have e := MeasurableEmbedding.subtype_coe o.measurableSet
  have : IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : U → D)) :=
    ⟨fun K k => (e.comap_apply ..).trans_lt (f _ (by simp) (k.image continuous_subtype_val))⟩
  simp only [← map_comap_subtype_coe o.measurableSet]
  refine Measure.map_mono (fun s => ?_) e.measurable
  rw [s.measure_eq_iInf_isOpen (ν.comap _)]
  refine le_iInf₂ fun V l => le_iInf fun v => (MeasureTheory.measure_mono l).trans ?_
  simp only [e.comap_apply, measure_eq_iSup _ (o.isOpenMap_subtype_val V v)]
  exact iSup₂_mono fun P s => iSup_mono fun _ => h P (s.trans (by simp))

theorem finite_of_restrict_le (f : ∀ K ⊆ U, IsCompact K → ν K < ⊤) (l : μ.restrict U ≤ ν.restrict U) : ∀ K ⊆ U, IsCompact K → μ K < ⊤ :=
  fun K s k => lt_of_le_of_lt (by simpa only [Measure.restrict_eq_self _ s] using l K) (f K s k)

theorem restrict_eq_restrict (o : IsOpen U) (f : ∀ K ⊆ U, IsCompact K → ν K < ⊤)
    (h : ∀ P : Profile D, tsupport P ⊆ U → ∫⁻ σ, .ofReal (P σ) ∂μ = ∫⁻ σ, .ofReal (P σ) ∂ν) : μ.restrict U = ν.restrict U :=
  have l := restrict_le_restrict o f fun P s => (h P s).le
  l.antisymm (restrict_le_restrict o (finite_of_restrict_le f l) fun P s => (h P s).ge)

theorem restrict_le_of_conv (o : IsOpen U) (f : ∀ K ⊆ U, IsCompact K → ν K < ⊤) (h : ∀ B C : Profile D, tsupport (B.conv C) ⊆ U →
    ∫⁻ σ, .ofReal (B.conv C σ) ∂μ ≤ ∫⁻ σ, .ofReal (B.conv C σ) ∂ν) : μ.restrict U ≤ ν.restrict U := by
  refine restrict_le_restrict o f fun P s => le_of_forall_lt_imp_le_of_dense fun a l =>
    ge_of_tendsto ((continuousAt_lintegral o f s).tendsto.comp P.tendsto_thin_conv) ?_
  filter_upwards [P.tendsto_thin_conv.eventually ((eventually_subset o s).and (lowerSemicontinuous_lintegral μ P a l))] with β
  simp only [comp_apply, ← smul_conv]
  exact fun k => k.2.le.trans (h _ _ k.1)

theorem restrict_eq_of_conv (o : IsOpen U) (f : ∀ K ⊆ U, IsCompact K → ν K < ⊤) (h : ∀ B C : Profile D, tsupport (B.conv C) ⊆ U →
    ∫⁻ σ, .ofReal (B.conv C σ) ∂μ = ∫⁻ σ, .ofReal (B.conv C σ) ∂ν) : μ.restrict U = ν.restrict U :=
  have l := restrict_le_of_conv o f fun B C s => (h B C s).le
  l.antisymm (restrict_le_of_conv o (finite_of_restrict_le f l) fun B C s => (h B C s).ge)

theorem map_smul_of_add (L : Profile D → ℝ) (nonneg : ∀ P : Profile D, tsupport P ⊆ U → 0 ≤ L P)
    (add : ∀ P Q : Profile D, tsupport P ⊆ U → tsupport Q ⊆ U → L (P + Q) = L P + L Q) (s : tsupport P ⊆ U) (p : 0 ≤ c) : L (c • P) = c * L P := by
  have t (a : ℝ) : tsupport ⇑(a • P) ⊆ U := tsupport_smul_subset.trans s
  have z : L 0 = 0 := by simpa using add 0 0
  let f : ℝ →+ ℝ := .mk' (fun a => L (a • P) - L (-a • P)) fun a b => by
    have : L ((a + b) • P + -a • P + -b • P) = L (-(a + b) • P + a • P + b • P) := by
      congr 1; ext; simp only [add_apply, smul_apply, ← add_mul]; congr 1; grind
    simp only [add, t, tsupport_add, union_subset_iff, and_self] at this
    linarith
  have e {a : ℝ} (p : 0 ≤ a) : f a = L (a • P) := by simp [f, smul_of_nonpos (neg_nonpos.2 p), z]
  have m : Monotone f := (monotone_iff_map_nonneg f).2 fun a p => e p ▸ nonneg _ (t a)
  simpa [e, p] using map_real_smul f (Measure.AddMonoidHom.continuous_of_measurable f m.measurable) c 1

open CompactlySupported NNReal in
theorem exists_measure (o : IsOpen U) (L : Profile D → ℝ) (nonneg : ∀ P : Profile D, tsupport P ⊆ U → 0 ≤ L P)
    (add : ∀ P Q : Profile D, tsupport P ⊆ U → tsupport Q ⊆ U → L (P + Q) = L P + L Q) :
    ∃ μ : Measure D, μ Uᶜ = 0 ∧ (∀ K ⊆ U, IsCompact K → μ K < ⊤) ∧
      ∀ P : Profile D, tsupport P ⊆ U → ∫⁻ σ, .ofReal (P σ) ∂μ = .ofReal (L P) := by
  have := o.locallyCompactSpace
  have e (f : C_c(U, ℝ≥0)) : ∃ P : Profile D, tsupport P ⊆ U ∧ ∀ σ : U, P σ = f σ :=
    have k : HasCompactSupport fun σ => (f σ : ℝ) := f.hasCompactSupport.comp_left NNReal.coe_zero
    ⟨⟨_, k.continuous_extend_zero o (by fun_prop), fun σ => by unfold Function.extend; split_ifs <;> simp, k.extend_zero continuous_subtype_val⟩,
      (k.tsupport_extend_zero_subset continuous_subtype_val).trans (by simp), Subtype.val_injective.extend_apply (fun σ => (f σ : ℝ)) 0⟩
  choose F s e using e
  have ext {P Q : Profile D} (p : tsupport P ⊆ U) (q : tsupport Q ⊆ U) (h : ∀ σ : U, P σ = Q σ) : P = Q := ext fun σ =>
    (em _).elim (fun m => h ⟨σ, m⟩) fun n => by rw [eq_zero_of_notMem (mt (@p σ) n), eq_zero_of_notMem (mt (@q σ) n)]
  let Λ : C_c(U, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 := ⟨⟨fun f => ⟨L (F f), nonneg _ (s f)⟩,
    fun f g => NNReal.eq ((congrArg L (ext (s _) (by simp [s]) (by simp [e]))).trans (add _ _ (s f) (s g)))⟩,
    fun c f => NNReal.eq ((congrArg L (ext (s _) (tsupport_smul_subset.trans (s f)) (by simp [e]))).trans (map_smul_of_add L nonneg add (s f) c.coe_nonneg))⟩
  have m := MeasurableEmbedding.subtype_coe o.measurableSet
  refine ⟨(NNRealRMK.rieszMeasure Λ).map Subtype.val, by simp [m.map_apply], fun K s k => ?_, fun P p => ?_⟩
  · exact (m.map_apply ..).trans_lt (IsInducing.subtypeVal.isCompact_preimage' k (by simpa)).measure_lt_top
  let f : C_c(U, ℝ≥0) := ⟨⟨fun σ => (P σ).toNNReal, by fun_prop⟩,
    .intro (IsInducing.subtypeVal.isCompact_preimage' P.isCompact_tsupport (by simpa)) fun σ n => by simp [eq_zero_of_notMem n]⟩
  refine (m.lintegral_map _).trans ((NNRealRMK.lintegral_rieszMeasure Λ f).trans ?_)
  rw [← ext (s f) p (by simp [e, f])]
  exact ENNReal.ofReal_coe_nnreal.symm

end Profile
end QuaternionForms
