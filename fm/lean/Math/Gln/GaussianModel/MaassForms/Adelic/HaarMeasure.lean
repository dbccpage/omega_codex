import Gln.GaussianModel.MaassForms.Adelic.Measure.LatticePointCount
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain
import Gln.GaussianModel.MaassForms.Adelic.Measure.Unimodular

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set
open scoped ENNReal
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem isInvInvariant : (volume : Measure (G ℓ)).IsInvInvariant := AdelicHaarMeasure.invInvariant _
attribute [instance] isInvInvariant
theorem measurePreserving_conj (h) : MeasurePreserving (conj (ℓ := ℓ) h) := AdelicHaarMeasure.preserving_conj _ h

variable (Λ : Subgroup (G ℓ))

open Classical in
irreducible_def quotientMeasure : Measure (G ℓ ⧸ Λ) :=
  if h : ∃ s : Set (G ℓ), IsFundamentalDomain Λ.op s then (volume.restrict h.choose).map (↑) else 0
instance : MeasureSpace (G ℓ ⧸ Λ) := ⟨quotientMeasure Λ⟩

variable [DiscreteTopology Λ]

theorem countable_of_discrete : Countable Λ :=
  have : SecondCountableTopology Λ := IsInducing.subtypeVal.secondCountableTopology
  countable_of_Lindelof_of_discrete
attribute [instance] countable_of_discrete

variable {Λ} in
theorem AdelicHaarMeasure.volume_eq {s : Set (G ℓ)} (h : IsFundamentalDomain Λ.op s) : (volume : Measure (G ℓ ⧸ Λ)) = (volume.restrict s).map (↑) :=
  have e : ∃ s : Set (G ℓ), IsFundamentalDomain Λ.op s := ⟨s, h⟩
  (quotientMeasure_def Λ).trans ((dite_eq_left e).trans (e.choose_spec.quotientMeasure_eq _ h))

variable {Λ} in
theorem AdelicHaarMeasure.Transversal.volume_apply {s : Set (G ℓ)} (h : Transversal Λ s) {A : Set (G ℓ ⧸ Λ)} (a : MeasurableSet A) : volume A = volume ((↑) ⁻¹' A ∩ s) := by
  rw [volume_eq (h.fundamental _), Measure.map_apply QuotientGroup.measurable_coe a, Measure.restrict_apply' h.measurable]

theorem t2_quotient : T2Space (G ℓ ⧸ Λ) := have := Λ.isClosed_of_discreteTopology; inferInstance
attribute [instance] t2_quotient
theorem borel_quotient : BorelSpace (G ℓ ⧸ Λ) := have := AdelicHaarMeasure.polish (G := G ℓ); inferInstance
theorem eqPreimage_quotient : QuotientMeasureEqMeasurePreimage volume (volume : Measure (G ℓ ⧸ Λ)) := ⟨fun _ => AdelicHaarMeasure.volume_eq⟩
attribute [instance] borel_quotient eqPreimage_quotient

theorem invariant_quotient : SMulInvariantMeasure (G ℓ) (G ℓ ⧸ Λ) volume :=
  have := AdelicHaarMeasure.polish (G := G ℓ)
  have : HasFundamentalDomain Λ.op (G ℓ) := ⟨(AdelicHaarMeasure.exists_transversal Λ).imp fun _ h => h.fundamental _⟩
  QuotientMeasureEqMeasurePreimage.smulInvariantMeasure_quotient volume

theorem exists_section : ∃ s : G ℓ ⧸ Λ → G ℓ, Measurable s ∧ (∀ x, ↑(s x) = x) ∧ MeasurableSet (range s) ∧
    IsFundamentalDomain Λ.op (range s) ∧ volume.map s = volume.restrict (range s) := by
  obtain ⟨t, h⟩ := AdelicHaarMeasure.exists_transversal Λ
  obtain ⟨s, m, e, rfl⟩ := h.exists_section
  refine ⟨s, m, e, h.measurable, h.fundamental _, ?_⟩
  rw [AdelicHaarMeasure.volume_eq (h.fundamental _), Measure.map_map m QuotientGroup.measurable_coe]
  exact (Measure.map_congr (ae_restrict_of_forall_mem h.measurable (forall_mem_range.2 fun x => by simp [e]))).trans Measure.map_id

theorem quasiMeasurePreserving_mk : Measure.QuasiMeasurePreserving ((↑) : G ℓ → G ℓ ⧸ Λ) := by
  obtain ⟨s, h⟩ := AdelicHaarMeasure.exists_transversal Λ
  refine ⟨QuotientGroup.measurable_coe, .mk fun A a z => ?_⟩
  rw [Measure.map_apply QuotientGroup.measurable_coe a]
  exact (h.fundamental _).measure_zero_of_invariant _
    (fun γ => Set.ext fun g => mem_smul_set_iff_inv_smul_mem.trans (iff_of_eq (congrArg (· ∈ A) (QuotientGroup.mk_mul_of_mem g γ⁻¹.2)))) (h.volume_apply a ▸ z)

theorem ae_quotient {P : G ℓ ⧸ Λ → Prop} : (∀ᵐ x, P x) ↔ ∀ᵐ g : G ℓ, P g := by
  obtain ⟨s, m, e, -, -, v⟩ := exists_section Λ
  refine ⟨(quasiMeasurePreserving_mk Λ).ae, fun h => ?_⟩
  simpa only [e] using ae_of_ae_map (p := fun g : G ℓ => P g) m.aemeasurable (v.symm ▸ ae_restrict_of_ae h)

theorem openPos_quotient : (volume : Measure (G ℓ ⧸ Λ)).IsOpenPosMeasure :=
  ⟨fun _ o n z => (o.preimage QuotientGroup.continuous_mk).measure_ne_zero _ (n.preimage QuotientGroup.mk_surjective) ((quasiMeasurePreserving_mk Λ).preimage_null z)⟩
attribute [instance] invariant_quotient openPos_quotient

omit [DiscreteTopology Λ] in
theorem AdelicHaarMeasure.tsum_out {E : Type} [AddCommMonoid E] [TopologicalSpace E] (f : G ℓ → E) {g : G ℓ} {x : G ℓ ⧸ Λ} (h : ↑g = x) :
    ∑' γ : Λ, f (x.out * γ) = ∑' γ : Λ.op, f (γ • g) := by
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul Λ g
  simp only [← h, e, mul_assoc]
  exact ((Equiv.mulLeft δ).trans Λ.equivOp).tsum_eq fun γ => f (γ • g)

theorem lintegral_unfold {f : G ℓ → ℝ≥0∞} (h : AEMeasurable f) : ∫⁻ x : G ℓ ⧸ Λ, ∑' γ : Λ, f (x.out * γ) = ∫⁻ g, f g := by
  obtain ⟨s, m, e, -, d, v⟩ := exists_section Λ
  have a (γ : Λ.op) : AEMeasurable (fun g => f (γ • g)) (volume.map s) :=
    v ▸ (h.comp_quasiMeasurePreserving (measurePreserving_smul γ _).quasiMeasurePreserving).restrict
  rw [d.lintegral_eq_tsum'', ← v, ← lintegral_tsum a, lintegral_map' (.tsum a) m.aemeasurable]
  exact lintegral_congr fun x => AdelicHaarMeasure.tsum_out Λ f (e x)

theorem integral_unfold {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : G ℓ → E} (h : Integrable f) :
    Integrable (fun x : G ℓ ⧸ Λ => ∑' γ : Λ, f (x.out * γ)) ∧ ∫ x : G ℓ ⧸ Λ, ∑' γ : Λ, f (x.out * γ) = ∫ g, f g := by
  obtain ⟨s, m, e, -, d, v⟩ := exists_section Λ
  have a (γ : Λ.op) : AEStronglyMeasurable (fun g => f (γ • g)) (volume.map s) :=
    v ▸ (h.1.comp_measurePreserving (measurePreserving_smul γ _)).restrict
  have t := h.2
  rw [HasFiniteIntegral, d.lintegral_eq_tsum'', ← v] at t
  have i : Integrable (fun g => ∑' γ : Λ.op, f (γ • g)) (volume.map s) :=
    ⟨.tsum a, (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt ((lintegral_tsum fun γ => (a γ).enorm).trans_lt t)⟩
  rw [d.integral_eq_tsum'' f h, ← v, ← integral_tsum a t.ne, integral_map m.aemeasurable i.1, funext fun x => AdelicHaarMeasure.tsum_out Λ f (e x)]
  exact ⟨i.comp_measurable m, rfl⟩

theorem locallyIntegrable_comp_mk {E : Type} [NormedAddCommGroup E] {f : G ℓ ⧸ Λ → E} (h : Integrable f) : LocallyIntegrable fun g : G ℓ => f g := fun g => by
  obtain ⟨s, n, t⟩ := AdelicHaarMeasure.exists_transversal_nhds Λ g
  exact ⟨s, n, (AdelicHaarMeasure.volume_eq (t.fundamental _) ▸ h).comp_measurable QuotientGroup.measurable_coe⟩

variable (ℓ) in
abbrev Edges := G ℓ ⧸ Γe ℓ

def endOf (odd : Bool) : Edges ℓ → G ℓ ⧸ Γv ℓ odd.toInt := Subgroup.quotientMapOfLE (Γe_le odd)

@[simp] theorem endOf_mk (odd) (g : G ℓ) : endOf odd g = (g : G ℓ ⧸ Γv ℓ odd.toInt) := rfl
theorem measurePreserving_endOf (odd) : MeasurePreserving (endOf (ℓ := ℓ) odd) volume ((ℓ + 1 : ℝ≥0∞) • volume) := by
  obtain ⟨s, h⟩ := AdelicHaarMeasure.exists_transversal (Γv ℓ odd.toInt)
  obtain ⟨t, k, e⟩ := h.exists_sub (Γe_le odd) (fun i => ⟨_, adjacentEdgeMatrix_mem odd i, rfl⟩) (fun _ => existsUnique_adjacentEdgeMatrix) volume
  have m : Measurable (endOf (ℓ := ℓ) odd) := QuotientGroup.measurable_from_quotient.2 QuotientGroup.measurable_coe
  refine ⟨m, Measure.ext fun A a => ?_⟩
  rw [Measure.map_apply m a, Measure.smul_apply, h.volume_apply a, k.volume_apply (m a)]
  exact (e A a).trans (by simp)

omit [DiscreteTopology Λ] in
variable {Λ} in
theorem AdelicHaarMeasure.continuous_alt_out (l : Λ ≤ Γv ℓ 0) : Continuous fun x : G ℓ ⧸ Λ => alt x.out :=
  QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 <| continuous_alt.congr fun g => by
    obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul Λ g
    rw [Function.comp, e, alt_mul g (l γ.2)]

open scoped Pointwise in
theorem AdelicHaarMeasure.volume_layer : ∃ c ≥ 0, ∀ Y > 0, volume {x : G ℓ ⧸ Γv ℓ 0 | alt x.out ∈ Icc Y (2 * Y)} ≤ .ofReal (c / Y) := by
  obtain ⟨K, k, a⟩ := exists_le_card (ℓ := ℓ)
  obtain ⟨L, l, b⟩ := exists_layer (ℓ := ℓ) 2
  refine ⟨volume.real (K * L), measureReal_nonneg, fun Y p => ?_⟩
  have m := measurable_mul_const (real (dilation Y))⁻¹ (k.mul l).measurableSet
  rw [ENNReal.ofReal_div_of_pos p, ENNReal.le_div_iff_mul_le (by simp [p]) (by simp), ofReal_measureReal (k.mul l).measure_ne_top,
    ← measure_preimage_mul_right _ (real (dilation Y))⁻¹ (K * L), ← lintegral_indicator_one m, ← lintegral_unfold (Γv ℓ 0) (measurable_one.indicator m).aemeasurable,
    mul_comm, ← lintegral_indicator_const (by exact (continuous_alt_out le_rfl).measurable measurableSet_Icc)]
  refine lintegral_mono (indicator_le fun x h => ?_)
  obtain ⟨δ, d, b⟩ := b Y p _ h.1 h.2
  obtain ⟨s, n, a⟩ := a (x.out * δ)
  rw [← (Equiv.mulLeft (⟨δ, d⟩ : Γv ℓ 0)).tsum_eq]
  refine le_trans ?_ ((s.card_nsmul_le_sum _ 1 fun γ i => (indicator_of_mem ?_ 1).ge).trans (ENNReal.sum_le_tsum s))
  · simpa using h.1.trans (alt_mul _ d ▸ n)
  · exact ⟨_, a γ i, _, b, by simp [mul_assoc]⟩

theorem AdelicHaarMeasure.volume_cusp : ∃ c ≥ 0, ∀ t > 0, volume {x : G ℓ ⧸ Γv ℓ 0 | t ≤ alt x.out} ≤ .ofReal (c / t) := by
  obtain ⟨c, z, h⟩ := volume_layer (ℓ := ℓ)
  refine ⟨2 * c, by positivity, fun t p => ?_⟩
  have s : HasSum (fun n : ℕ => c / (2 ^ n * t)) (2 * c / t) := by convert hasSum_geometric_two' (2 * c / t) using 2; ring
  rw [← s.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) s.summable]
  refine le_trans (measure_mono fun x l => ?_) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => h _ (by positivity)))
  obtain ⟨n, a, b⟩ := exists_nat_pow_near ((one_le_div p).2 l) one_lt_two
  exact mem_iUnion_of_mem n ⟨(le_div_iff₀ p).1 a, ((div_le_iff₀ p).1 b.le).trans_eq (by ring)⟩

theorem volume_vertices (n) : volume (univ : Set (G ℓ ⧸ Γv ℓ n)) = 2⁻¹ := by
  obtain ⟨s, h⟩ := AdelicHaarMeasure.exists_transversal (Γv ℓ 0)
  obtain ⟨d, e⟩ := AdelicHaarMeasure.exists_conj_Γv (ℓ := ℓ) n
  obtain ⟨c, -, l⟩ := AdelicHaarMeasure.volume_cusp (ℓ := ℓ)
  rw [(h.preimage _ (AdelicHaarMeasure.continuous_conj' d) e).volume_apply .univ, preimage_univ, univ_inter,
    (measurePreserving_conj d).measure_preimage h.measurable.nullMeasurableSet]
  refine volume_domain (ℓ := ℓ) inferInstance (h.fundamental _) ?_
  simpa [one_le_alt, h.volume_apply .univ] using ne_top_of_le_ne_top ENNReal.ofReal_ne_top (l 1 one_pos)

theorem volume_edges : volume (univ : Set (Edges ℓ)) = (ℓ + 1) / 2 :=
  ((measurePreserving_endOf (ℓ := ℓ) false).measure_preimage nullMeasurableSet_univ).trans (by rw [Measure.smul_apply, volume_vertices]; rfl)
instance (n) : IsFiniteMeasure (volume : Measure (G ℓ ⧸ Γv ℓ n)) := ⟨by simp [volume_vertices]⟩
instance : IsFiniteMeasure (volume : Measure (Edges ℓ)) := ⟨by rw [volume_edges]; finiteness⟩

end Maass.Adelic
