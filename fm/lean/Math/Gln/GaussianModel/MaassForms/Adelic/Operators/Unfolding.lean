import Gln.GaussianModel.MaassForms.Adelic.HaarMeasure

noncomputable section
namespace Maass.Adelic.Operators
open Filter Topology MeasureTheory Set
open scoped Pointwise ENNReal
variable {ℓ : ℕ} [Fact ℓ.Prime] {f : Edges ℓ → ℝ} {odd : Bool}

theorem ae_out (Λ : Subgroup (G ℓ)) [DiscreteTopology Λ] {P : G ℓ → Prop} (h : ∀ᵐ g, P g) : ∀ᵐ x : G ℓ ⧸ Λ, P x.out := by
  rw [ae_quotient]
  filter_upwards [ae_all_iff.2 fun γ : Λ => (measurePreserving_mul_right volume γ.1).quasiMeasurePreserving.ae h] with g h
  obtain ⟨γ, e⟩ := QuotientGroup.mk_out_eq_mul Λ g
  exact e ▸ h γ

def around (odd : Bool) (f : Edges ℓ → ℝ) (g : G ℓ) : ℝ := ∑ i, f (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) : G ℓ)

theorem rat_adjacentEdgeMatrix_mem (odd i) : rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) ∈ Γv ℓ odd.toInt := Subgroup.mem_map_of_mem _ (adjacentEdgeMatrix_mem odd i)

theorem around_eq_tsum {s : Edges ℓ → G ℓ} (e : ∀ x, ↑(s x) = x) (odd f) (g : G ℓ) :
    around odd f g = ∑' γ : Γv ℓ odd.toInt, (range s).indicator (f ·) (g * γ) := by
  have a (x : G ℓ) : x⁻¹ * s x ∈ Γe ℓ := QuotientGroup.eq.1 (e x).symm
  let j i : Γv ℓ odd.toInt := ⟨_, mul_mem (rat_adjacentEdgeMatrix_mem odd i) (Γe_le odd (a (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)))))⟩
  have b i : (rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)))⁻¹ * (j i).1 ∈ Γe ℓ := by rw [inv_mul_cancel_left]; apply a
  have c i : g * j i = s (g * rat (slToRationalGL (adjacentEdgeMatrix ℓ odd i)) : G ℓ) := by rw [← mul_assoc, mul_inv_cancel_left]
  clear_value j
  rw [← Function.Injective.tsum_eq (g := j) fun i k e => (existsUnique_adjacentEdgeMatrix (j i).2).unique (b i) (e ▸ b k)]
  · simp only [c, tsum_fintype, indicator_of_mem, mem_range_self, e, around]
  · intro γ m
    obtain ⟨x, q⟩ := mem_of_indicator_ne_zero m
    obtain ⟨i, m, -⟩ := existsUnique_adjacentEdgeMatrix γ.2
    refine ⟨i, Subtype.ext (mul_left_cancel (a := g) ?_)⟩
    rw [c, ← q, ← e x, q]; exact congrArg s (QuotientGroup.eq.2 (by simpa [mul_assoc] using m))

theorem around_mul (f) (g : G ℓ) {γ} (h : γ ∈ Γv ℓ odd.toInt) : around odd f (g * γ) = around odd f g := by
  simp only [around_eq_tsum QuotientGroup.out_eq']
  rw [eq_comm, ← (Equiv.mulLeft (⟨γ, h⟩ : Γv ℓ odd.toInt)).tsum_eq]; simp [mul_assoc]

theorem integral_around (odd : Bool) (h : Integrable f) :
    Integrable (fun x : G ℓ ⧸ Γv ℓ odd.toInt => around odd f x.out) ∧ ∫ x : G ℓ ⧸ Γv ℓ odd.toInt, around odd f x.out = ∫ x, f x := by
  obtain ⟨s, m, e, r, -, p⟩ := exists_section (Γe ℓ)
  have a : AEStronglyMeasurable (fun g : G ℓ => f g) (volume.map s) := p ▸ (h.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_mk _)).restrict
  simpa only [← around_eq_tsum e, integral_indicator r, ← p, integral_map m.aemeasurable a, e] using
    integral_unfold (Γv ℓ odd.toInt) (f := (range s).indicator (f ·)) (by
      simpa only [integrable_indicator_iff r, IntegrableOn, ← p, integrable_map_measure a m.aemeasurable, Function.comp_def, e])

theorem exists_setIntegral_le {K : Set (G ℓ)} (c : IsCompact K) : ∃ C > 0, ∀ f : Lp ℝ 2 (volume : Measure (Edges ℓ)), ∫ g in K, ‖f g‖ ≤ C * ‖f‖ := by
  have F := ((Γe ℓ).isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isCompact_preimage (c.inv.mul c)).finite (isDiscrete_iff_discreteTopology.2 (by
    have : DiscreteTopology (Γe ℓ : Set (G ℓ)) := discrete_Γe; infer_instance))
  obtain ⟨t : Finset (Γe ℓ), e⟩ := F.exists_finset
  refine ⟨t.card * (volume (univ : Set (Edges ℓ)) ^ (1 - 2⁻¹ : ℝ)).toReal + 1, by positivity, fun f => ?_⟩
  have m : Measurable fun g : G ℓ => f g := (Lp.stronglyMeasurable f).measurable.comp QuotientGroup.measurable_coe
  have k (g : G ℓ) : ∑' γ : Γe ℓ, K.indicator (‖f ·‖ₑ) (g * γ) ≤ t.card * ‖f g‖ₑ := by
    by_cases! h : ∀ γ : Γe ℓ, g * γ ∉ K
    · simp [h]
    obtain ⟨δ, h⟩ := h
    rw [← (Equiv.mulLeft δ).tsum_eq, tsum_eq_sum (s := t) fun γ n => indicator_of_notMem (fun i => n ((e γ).2 ⟨_, inv_mem_inv.2 h, _, i, by simp [mul_assoc]⟩)) _,
      ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun γ _ => (indicator_le_self _ _ _).trans (by rw [QuotientGroup.mk_mul_of_mem _ (Subtype.prop _)])
  have : ∫⁻ g in K, ‖f g‖ₑ ≤ t.card * (eLpNorm f 2 * volume (univ : Set (Edges ℓ)) ^ (1 - 2⁻¹ : ℝ)) := by
    rw [← lintegral_indicator c.measurableSet, ← lintegral_unfold (Γe ℓ) (m.enorm.indicator c.measurableSet).aemeasurable]
    grw [k, lintegral_const_mul' _ _ (by simp)]
    gcongr
    simpa [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable f)
  grw [integral_norm_eq_lintegral_enorm m.aestronglyMeasurable, ENNReal.toReal_mono (by finiteness) this]
  simp only [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_natCast]; linarith [norm_nonneg f]

end Maass.Adelic.Operators
