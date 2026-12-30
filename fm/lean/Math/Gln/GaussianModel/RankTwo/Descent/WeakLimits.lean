import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

namespace RankTwoForms.Descent
open Filter Topology
open scoped RealInnerProductSpace
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

theorem exists_weak {v : ℕ → H} (h : ∀ r > 1, ∀ᶠ n in atTop, ‖v n‖ ≤ r) :
    ∃ D : H, ‖D‖ ≤ 1 ∧ ∀ (l : H →L[ℝ] ℝ) (t : ℝ), Tendsto (fun n => l (v n)) atTop (𝓝 t) → l D = t := by
  let u (n) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (v n))
  have b (r) (p : 1 < r) : ∀ᶠ n in hyperfilter ℕ, u n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r :=
    ((h r p).filter_mono Nat.hyperfilter_le_atTop).mono fun n l => by simpa [u] using l
  obtain ⟨φ, -, t⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) 2).ultrafilter_le_nhds' ((hyperfilter ℕ).map u) (b 2 one_lt_two)
  have t : Tendsto u (hyperfilter ℕ) (𝓝 φ) := t
  refine ⟨(InnerProductSpace.toDual ℝ H).symm φ.toStrongDual, le_of_forall_gt_imp_ge_of_dense fun r p => ?_, fun l s e => ?_⟩
  · simpa using (WeakDual.isClosed_closedBall (0 : StrongDual ℝ H) r).mem_of_tendsto t (b r p)
  · obtain ⟨w, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective l
    refine tendsto_nhds_unique ?_ (e.mono_left Nat.hyperfilter_le_atTop)
    have := ((WeakDual.eval_continuous w).tendsto φ).comp t
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_comm _ w, InnerProductSpace.toDual_symm_apply]
    exact this

end RankTwoForms.Descent
