import Gln.GaussianModel.QuaternionForms.Completion.OrbitVolume.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems

noncomputable section
namespace QuaternionForms
open Set Function MeasureTheory
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise
variable {Z : Flow} {D : Subgroup Z} [Cocompact D] {w : Profile Z} {ℓ : ℝ}

@[simp] theorem haar_flow (Z : Flow) : haar Z = volume :=
  (haar_unique (Z.measurePreserving_pos.map_eq.trans (ite_eq_left fun t => ⟨_, Z.pos_real t⟩).symm)).symm

theorem Scaled.Cyclic.covolume_eq (h : Cyclic D ℓ) : covolume D = ℓ := by
  rw [covolume, dite_eq_left ⟨ℓ, h⟩]; exact (Exists.choose_spec (p := Cyclic D) _).unique h

theorem Scaled.Line.covolume_eq (h : Line D) : covolume D = 1 := dite_eq_right fun ⟨_, c⟩ => c.not_line h

section
variable (D)

theorem covolume_pos : 0 < covolume D := by
  obtain h | ⟨ℓ, h⟩ := Scaled.line_or_cyclic D <;> rw [h.covolume_eq]
  exacts [one_pos, h.pos]

theorem Cocompact.exists_compact : ∃ K : Set Z, IsCompact K ∧ ∀ σ, ∃ δ ∈ D, σ * δ ∈ K := by
  obtain ⟨θ, m, p⟩ := Cocompact.exists_pos (D := D)
  refine ⟨_, Z.isCompact_setOf_pos_mem_Icc 0 (Z.pos θ), fun σ => ?_⟩
  obtain ⟨n, h, -⟩ := existsUnique_add_zsmul_mem_Ico p (Z.pos σ) 0
  exact ⟨θ ^ n, zpow_mem m n, by simpa [Z.pos_mul] using Ico_subset_Icc_self h⟩

instance Cocompact.compactSpace : CompactSpace (Z ⧸ D) := by
  obtain ⟨K, c, h⟩ := Cocompact.exists_compact D
  refine ⟨(eq_univ_of_forall ?_ : QuotientGroup.mk '' K = univ) ▸ c.image continuous_quot_mk⟩
  rintro ⟨σ⟩
  obtain ⟨δ, m, k⟩ := h σ
  exact ⟨_, k, QuotientGroup.mk_mul_of_mem _ m⟩

theorem continuous_coset (P : Profile Z) : Continuous fun σ : Z => ∫ δ : D, P (σ * δ) ∂haar D := by
  refine continuous_iff_continuousAt.2 fun σ => ?_
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds σ
  exact (continuousOn_integral_of_compact_support ((Cocompact.incl D).isCompact_preimage (c.inv.mul P.isCompact_tsupport)) (by fun_prop)
    fun τ δ m h => P.eq_zero_of_notMem fun k => h ⟨τ⁻¹, by simpa, _, k, by simp⟩).continuousAt n

theorem Profile.mass_coset (P : Profile Z) (σ : Z) : ((P.sharp σ).comap (Cocompact.incl D)).mass = expo σ * ∫ δ : D, P (σ * δ) ∂haar D := by
  simp [Profile.mass, integral_const_mul]

theorem Profile.lintegral_coset (P : Profile Z) (σ : Z) : ∫⁻ δ : D, .ofReal (P (σ * δ)) ∂haar D = .ofReal (∫ δ : D, P (σ * δ) ∂haar D) := by
  simpa [Profile.mass] using ((expo σ)⁻¹ • (P.sharp σ).comap (Cocompact.incl D)).lintegral_haar

theorem exists_isCut : ∃ w, IsCut D w := by
  obtain ⟨K, c, h⟩ := Cocompact.exists_compact D
  obtain ⟨P, o, -⟩ := Profile.exists_bump c isOpen_univ (subset_univ _)
  have p σ : 0 < ∫ δ : D, P (σ * δ) ∂haar D := by
    obtain ⟨δ, m, k⟩ := h σ
    rw [← mul_pos_iff_of_pos_left (expPosition_pos σ), ← P.mass_coset D, Profile.mass_pos, Profile.ne_zero_iff]
    exact ⟨⟨δ, m⟩, by simp [o _ k]⟩
  refine ⟨⟨fun σ => P σ / ∫ δ : D, P (σ * δ) ∂haar D, P.continuous.div (continuous_coset D P) fun σ => (p σ).ne',
    fun σ => div_nonneg (by simp) (p σ).le, P.compact.mono fun _ h => left_ne_zero_of_mul h⟩, fun σ => ?_⟩
  have (τ : D) : ∫ δ : D, P (σ * τ * δ) ∂haar D = ∫ δ : D, P (σ * δ) ∂haar D := by
    simpa [mul_assoc] using integral_mul_left_eq_self (μ := haar D) (fun δ : D => P (σ * δ)) τ
  simp [this, integral_div, (p σ).ne']

end

theorem IsCut.lintegral (c : IsCut D w) {f : Z → ℝ≥0∞} (m : Measurable f) : ∫⁻ σ, ∫⁻ δ : D, f (σ * δ) ∂haar D ∂w.measure = ∫⁻ σ, f σ := by
  simp only [Profile.lintegral_measure, haar_flow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have (δ : D) : ∫⁻ σ, .ofReal (w σ) * f (σ * δ) = ∫⁻ σ, .ofReal (w (σ * ↑δ⁻¹)) * f σ := by
    rw [← lintegral_mul_right_eq_self _ δ.1⁻¹]; simp
  rw [lintegral_lintegral_swap (by fun_prop), lintegral_congr this, lintegral_inv_eq_self fun δ : D => ∫⁻ σ, .ofReal (w (σ * δ)) * f σ,
    lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun σ => by rw [lintegral_mul_const _ (by fun_prop), w.lintegral_coset D, c]; simp

theorem IsCut.lintegral_profile (c : IsCut D w) (P : Profile Z) {f : Z → ℝ≥0∞} (m : Measurable f) (i : ∀ σ, ∀ δ ∈ D, f (σ * δ) = f σ) :
    ∫⁻ σ, f σ ∂P.measure = ∫⁻ σ, .ofReal (∫ δ : D, P (σ * δ) ∂haar D) * f σ ∂w.measure := by
  rw [P.lintegral_measure, haar_flow, ← c.lintegral (by fun_prop)]
  refine lintegral_congr fun σ => ?_
  simp only [i σ _ (Subtype.prop _)]
  rw [lintegral_mul_const _ (by fun_prop), P.lintegral_coset D]

theorem IsCut.mass (c : IsCut D w) : w.mass = covolume D := by
  have h (σ : Z) : ∫⁻ δ : D, (Z.pos ⁻¹' Ico 0 (covolume D)).indicator 1 (σ * δ) ∂haar D = 1 := by
    have m : MeasurableSet ((Z.pos σ + ·) ⁻¹' Ico 0 (covolume D)) := measurableSet_Ico.preimage (by fun_prop)
    trans (haar D).map pos ((Z.pos σ + ·) ⁻¹' Ico 0 (covolume D))
    · rw [Measure.map_apply measurable_pos m, ← lintegral_indicator_one (m.preimage measurable_pos)]
      exact lintegral_congr fun δ => by simp only [indicator, mem_preimage, Z.pos_mul]; rfl
    obtain h | ⟨ℓ, h⟩ := Scaled.line_or_cyclic D
    · simp [h.map_pos, h.covolume_eq]
    obtain ⟨n, k, u⟩ := existsUnique_add_zsmul_mem_Ico h.pos (Z.pos σ) 0
    simp only [zsmul_eq_mul, zero_add] at k u
    simp only [h.map_pos, Measure.sum_apply_of_countable, Measure.dirac_apply, h.covolume_eq]
    rw [tsum_eq_single n]
    exacts [indicator_of_mem (by exact k) _, fun j e => indicator_of_notMem (by exact fun x => e (u j x)) _]
  have m := (measurableSet_Ico (a := 0) (b := covolume D)).preimage Z.measurable_pos
  have := c.lintegral (measurable_one.indicator m)
  rw [lintegral_indicator_one m, Z.volume_preimage_pos measurableSet_Ico] at this
  simpa [h, (covolume_pos D).le] using this

end QuaternionForms
