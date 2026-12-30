import Gln.GaussianModel.MaassForms.Adelic.Operators.BumpFunctions

noncomputable section
namespace Maass.Adelic
open Filter Topology MeasureTheory Set Operators
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ}

theorem exists_smooth_le (ψ : Profile (𝔾 ℓ)) {δ : ℝ} (h : 0 < δ) : ∃ χ : Profile (𝔾 ℓ), Smooth χ ∧ ψ.lower δ ≤ χ ∧ χ ≤ ψ := by
  obtain ⟨M, n, l⟩ := hasBasis_principal.eventually_iff.1 <| (continuous_fin.tendsto' 1 1 (map_one _)).eventually
    (eventually_abs_sub (ℓ := ℓ) ψ.continuous ψ.hasCompactSupport (ε := δ / 6) (by positivity))
  obtain ⟨χ, a, -, b⟩ := exists_smooth_of ψ (M := M) (W := V ℓ M) (isCompact_principal.image continuous_fin) (Subgroup.map_le_range ..)
    (by rintro rfl; simp at n) le_rfl h (by rintro _ ⟨u, m, rfl⟩; exact l m)
  exact ⟨χ, a, b⟩

theorem exists_smooth_ofLevel {ψ : Profile (𝔾 ℓ)} (l : OfLevel M ψ) (z : M ≠ 0) {δ : ℝ} (h : 0 < δ) :
    ∃ χ : Profile (𝔾 ℓ), Smooth χ ∧ OfLevel M χ ∧ ψ.lower δ ≤ χ ∧ χ ≤ ψ := by
  obtain ⟨χ, a, b, c⟩ := exists_smooth_of ψ isCompact_level (Subgroup.map_le_range ..) z V_le_U h fun w m g => by
    rw [l.mul_right w m, sub_self, abs_zero]; positivity
  exact ⟨χ, a, b rfl l, c⟩

theorem exists_smooth_bump {K O : Set (G ℓ)} (c : IsCompact K) (o : IsOpen O) (l : K ⊆ O) :
    ∃ χ : Profile (𝔾 ℓ), Smooth χ ∧ (∀ g, χ g ≤ 1) ∧ (∀ g ∈ K, χ g = 1) ∧ tsupport χ ⊆ O := by
  obtain ⟨f, e, c, l, n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c o l
  obtain ⟨χ, s, a, b⟩ := exists_smooth_le (ℓ := ℓ) (.ofFun f (fun g => (n g).1) f.2 c) one_half_pos
  have s := (s.smul 2).comp Real.smoothTransition.contDiff Real.smoothTransition.zero
  refine ⟨.ofFun _ (fun _ => Real.smoothTransition.nonneg _) s.continuous s.compact, s, fun _ => Real.smoothTransition.le_one _,
    fun g m => Real.smoothTransition.one_of_one_le ?_, (closure_mono (Function.support_subset_iff'.2 fun g z => ?_)).trans l⟩
  · have : max (f g - max (1 / 2) 0) 0 ≤ χ g := a g
    norm_num [e m] at this ⊢; linarith
  · exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos two_pos.le ((b g).trans (not_not.1 z).le))

end Maass.Adelic
