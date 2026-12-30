import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Convolution

namespace GaussianFoundations.Zeros.Zeta
open MeasureTheory Set
variable {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {B C : Z → ℝ} {E : Type*} [NormedAddCommGroup E] (h : 𝓔.Crosses κ)
include h

theorem map_lt_top {K : Set ℝ} (c : IsCompact K) (p : K ⊆ Ioi 0) : κ.map Z.pos K < ⊤ := by
  rw [Measure.map_apply Z.measurable_pos c.measurableSet]
  exact h.finite (Z.isCompact_preimage_pos c) fun m => by simpa using p m

omit h in
theorem integrable_right {μ : Measure ℝ} (fin : ∀ {K}, IsCompact K → K ⊆ Ioi 0 → μ K < ⊤) {f : ℝ → E} (k : Continuous f) (c : HasCompactSupport f)
    (p : tsupport f ⊆ Ioi 0) : Integrable f μ := (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).1 <|
  k.continuousOn.integrableOn_of_subset_isCompact c (isClosed_tsupport f).measurableSet le_rfl (fin c p).ne

theorem polar (b : 𝓔.Tame B) (c : 𝓔.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
    𝓔.E (B + C) - 𝓔.E B - 𝓔.E C = comass B * mass C + mass B * comass C - ∫ z, conv (transpose B) C z ∂κ := by
  obtain ⟨f, e⟩ : 𝓔.Fin 0 ∧ 𝓔.E 0 = 0 := by simpa using 𝓔.smul b.fin le_rfl
  have k (z) : conv (transpose B) C z = ∫ σ, Z.exp σ * B σ * C (σ * z) := by rw [conv_apply', ← integral_inv_eq_self]; simp [transpose]
  simp only [k, ← h.len ⟨f, continuous_const⟩ b c d, Energy.len, zero_add, e]; ring

end GaussianFoundations.Zeros.Zeta
