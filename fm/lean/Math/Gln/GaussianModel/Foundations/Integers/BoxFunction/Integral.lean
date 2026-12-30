import Gln.GaussianModel.Foundations.Graphs.Defs
import Gln.GaussianModel.Foundations.Graphs.Boxes.LimitFormula

namespace GaussianFoundations.Integers.Box
open Filter Topology MeasureTheory Metric Set Graphs Boxes
variable {Z Z' : Flow} {ℓ ℓ' : ℝ → ℝ → ℝ → ℝ} {ψ φ' φ : Z' → ℝ} (f : Z.Hom Z')

theorem isProfile_comp (p : IsProfile φ) : IsProfile (φ ∘ f) :=
  ⟨fun _ => p.nonneg _, f.measurePreserving.integrable_comp_of_integrable p.integrable,
    .of_support_subset_isCompact (f.isProperMap.isCompact_preimage p.compact) fun _ h => subset_tsupport φ h⟩

theorem integral_comp {α β : Type} [MeasureSpace α] [MeasureSpace β] {f : α → β} (m : MeasurePreserving f) {φ : β → ℝ} (i : Integrable φ) :
    ∫ x, (φ ∘ f) x = ∫ x, φ x := by
  rw [← m.map_eq] at i ⊢; exact (integral_map m.aemeasurable i.1).symm

theorem boxIntegral_comp (F : IsForm ℓ) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) :
    boxIntegral ℓ (ψ ∘ f) (φ' ∘ f) (φ ∘ f) = boxIntegral ℓ ψ φ' φ := by
  simpa [boxIntegral, integrand] using integral_comp (f.measurePreserving.prod f.measurePreserving) (F.integrable h p' p)

theorem le_of_boxIntegral (F : IsForm ℓ) (F' : IsForm ℓ')
    (e : ∀ ψ φ' φ : Z → ℝ, IsProfile ψ → IsProfile φ' → IsProfile φ → boxIntegral ℓ' ψ φ' φ = boxIntegral ℓ ψ φ' φ)
    {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) : ℓ m a b ≤ ℓ' m a b := by
  by_contra! l
  have c {ℓ} (F : IsForm ℓ) : Continuous fun σ => ℓ m (Z.exp σ⁻¹ * a) b := F.comp (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨r, pos, lt⟩ := Metric.isOpen_iff.1 (isOpen_lt (c F') (c F)) 1 (by simpa)
  let φ (r x : ℝ) := (ball (1 : Z) r).indicator fun _ => x
  have p r {x} (h : 0 ≤ x) : IsProfile (φ r x) := .const measurableSet_ball isBounded_ball h
  let I ℓ := integrand ℓ (φ r m) (φ (r / 2) a) (φ (r / 2) b)
  let U := sides Z ⁻¹' ball 1 (r / 2) ×ˢ ball 1 (r / 2)
  have inside : ∀ x ∈ U, I ℓ' x < I ℓ x := fun (σ, θ) ⟨(i : θ ∈ _), (j : σ * θ ∈ _)⟩ => by
    have k : σ ∈ ball 1 r := by rw [mem_ball, ← dist_mul_right _ _ θ, one_mul]; linarith [dist_triangle_right (σ * θ) θ 1, mem_ball.1 i, mem_ball.1 j]
    simpa [I, integrand, φ, i, j, k, Z.exp_pos] using lt k
  have le : I ℓ' ≤ I ℓ := fun (σ, θ) => by
    by_cases i : θ ∈ ball 1 (r / 2) ∧ σ * θ ∈ ball 1 (r / 2)
    · exact (inside _ i).le
    have n := mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le ((p (r / 2) ha).nonneg θ)
    refine mul_le_mul_of_nonneg_left (le_trans ((F'.le ((p _ hm).nonneg _) n ((p _ hb).nonneg _)).trans ?_)
      (F.nonneg ((p _ hm).nonneg _) n ((p _ hb).nonneg _))) (Z.exp_pos σ).le
    obtain i | i := not_and_or.1 i <;> simp [φ, indicator_of_notMem i]
  have ae := (integral_eq_iff_of_ae_le (F'.integrable (p _ hm) (p _ ha) (p _ hb)) (F.integrable (p _ hm) (p _ ha) (p _ hb)) (.of_forall le)).1
    (e _ _ _ (p _ hm) (p _ ha) (p _ hb))
  obtain ⟨x, eq, i⟩ := (Measure.dense_of_ae ae).exists_mem_open (U := U) ((isOpen_ball.prod isOpen_ball).preimage (sides Z).continuous)
    ⟨1, by simpa [U, sides]⟩
  exact (inside x i).ne eq

end GaussianFoundations.Integers.Box
