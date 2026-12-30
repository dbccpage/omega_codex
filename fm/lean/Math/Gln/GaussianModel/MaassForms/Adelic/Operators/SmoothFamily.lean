import Mathlib

noncomputable section
namespace Maass.Adelic.Operators
open Filter Topology MeasureTheory Set
open scoped ContDiff
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : X → E → F}

def IsFamily (Φ : X → E → F) : Prop := ∀ x, ∃ (H : E → E → F) (p : E), ContDiff ℝ ∞ H.uncurry ∧ Φ x = H p ∧
  ∀ s ∈ 𝓝 p, ∀ᶠ y in 𝓝 x, ∃ q ∈ s, Φ y = H q

namespace IsFamily

theorem contDiff (h : IsFamily Φ) (x) : ContDiff ℝ ∞ (Φ x) := by
  obtain ⟨H, p, d, e, -⟩ := h x
  exact e ▸ d.comp (contDiff_prodMk_right p)

theorem continuous (h : IsFamily Φ) : Continuous Φ.uncurry := continuous_iff_continuousAt.2 fun (x, m) s n => by
  obtain ⟨H, p, d, e, k⟩ := h x
  obtain ⟨a, ha, b, hb, l⟩ := mem_nhds_prod_iff.1 (d.continuous.tendsto (p, m) (show s ∈ 𝓝 (H p m) from e ▸ n))
  refine mem_map.2 (mem_of_superset (prod_mem_nhds (k a ha) hb) ?_)
  rintro ⟨y, m⟩ ⟨⟨q, i, e⟩, j⟩
  exact show Φ y m ∈ s from e ▸ l (mk_mem_prod i j)

theorem comp (h : IsFamily Φ) {f : Y → X} (c : Continuous f) : IsFamily fun y => Φ (f y) := fun y => by
  obtain ⟨H, p, d, e, k⟩ := h (f y)
  exact ⟨H, p, d, e, fun s n => (c.tendsto y).eventually (k s n)⟩

protected theorem fderiv (h : IsFamily Φ) : IsFamily fun x => fderiv ℝ (Φ x) := fun x => by
  obtain ⟨H, p, d, e, k⟩ := h x
  exact ⟨fun q => fderiv ℝ (H q), p, ContDiff.fderiv (f := fun z : E × E => H z.1) (d.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd le_rfl,
    congrArg _ e, fun s n => (k s n).mono fun y ⟨q, i, e⟩ => ⟨q, i, congrArg _ e⟩⟩

variable [ProperSpace E]

theorem exists_bound (h : IsFamily Φ) {K} (c : IsCompact K) (p : E) : ∃ C, ∀ x ∈ K, ∀ m ∈ Metric.closedBall p 1, ‖Φ x m‖ ≤ C :=
  ((c.prod (isCompact_closedBall p 1)).exists_bound_of_continuousOn h.continuous.continuousOn).imp fun _ h x a m b => h (x, m) ⟨a, b⟩

theorem lipschitz (h : IsFamily Φ) {K} (c : IsCompact K) (p : E) : ∃ C, ∀ x ∈ K, ∀ m ∈ Metric.closedBall p 1, ‖Φ x m - Φ x p‖ ≤ C * ‖m - p‖ :=
  (h.fderiv.exists_bound c p).imp fun _ l x a _ b => (convex_closedBall p 1).norm_image_sub_le_of_norm_fderiv_le
    (fun m _ => (h.contDiff x).differentiable (by simp) m) (l x a) (by simp) b

theorem contDiff_integral [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (h : IsFamily Φ)
    {φ : X → ℝ} (c : Continuous φ) (s : HasCompactSupport φ) : ContDiff ℝ ∞ fun m => ∫ x, φ x • Φ x m ∂μ := by
  have I {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : X → E → F} (h : IsFamily Φ) m : Integrable (fun x => φ x • Φ x m) μ :=
    (c.smul (h.continuous.uncurry_right m)).integrable_of_hasCompactSupport s.smul_right
  have D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : X → E → F} (h : IsFamily Φ) p :
      HasFDerivAt (fun m => ∫ x, φ x • Φ x m ∂μ) (∫ x, φ x • fderiv ℝ (Φ x) p ∂μ) p := by
    obtain ⟨C, l⟩ := h.fderiv.exists_bound s p
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun m x => φ x • fderiv ℝ (Φ x) m) (Metric.closedBall_mem_nhds p one_pos)
      (.of_forall fun m => (I h m).1) (I h p) (I h.fderiv p).1 (.of_forall fun x m b => ?_) ((c.integrable_of_hasCompactSupport s).norm.mul_const C)
      (.of_forall fun x m _ => ((h.contDiff x).differentiable (by simp) m).hasFDerivAt.const_smul (φ x))
    by_cases z : φ x = 0
    · simp [z]
    · grw [norm_smul, l x (subset_tsupport φ z) m b]
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing F with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (D h p).continuousAt)
  | succ n ih => exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih h.fderiv, D h⟩

end IsFamily
end Maass.Adelic.Operators
