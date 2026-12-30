import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

theorem ValuedLimit.allSteady {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {F : I → Lin} [∀ i, Tensor (F i)]
    {t : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t) {P : I → Type} (w : ∀ i, Weight (P i)) [∀ i, (w i).IsMean] (A : ∀ i, P i → (F i).Sub ι)
    [∀ x : ∀ i, P i, HasLim fun i => A i (x i)] : (Weight.ulim 𝒰 w).SteadyUnderRelations fun x => V.lim fun i => A i (x i) :=
  (Weight.isSigma_ulim_isLoeb 𝒰 w).allSteady fun C f θ p => by
    obtain ⟨C, _, rfl⟩ := V.exists_lim C
    refine .of_tendsto (f := fun i z => t i θ f ((A i z).prod (C i))) (fun x => ?_) (by simp only [test_eq_rk _ _ p]; fun_prop)
    rw [← V.lim_prod]; exact V.tendsto_test f _ p

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} [HasLim A] {ε : ℝ}

theorem Weight.MeanLossTendstoZero.exists_flat (h : w.MeanLossTendstoZero A) (N : K.Sub Unit) (e : 0 < ε) : ∃ Y, (sampledSystem₂ N A).Iso Y ∧
    ∀ Λ ≥ 0, (∀ s > 0, w.hull Λ N A - ε ≤ Y.hullAt w s Λ) ∧ (w.SteadyUnderRelations A → w.hull Λ N A - ε ≤ (Y.map red).hull w Λ) := by
  obtain ⟨Y, i, k⟩ := Samp.exists_flat_of_tendsto (X := sampledSystem₂ N A) (w := w)
    (fun Λ l => by simpa [Samp.hull_sampled _ _ _ l] using tendsto_hullAt_atTop h Λ N) e
  refine ⟨Y, i, fun Λ l => ?_⟩
  rw [← Samp.hull_sampled N A w]
  exact ⟨k Λ l, fun s => ((Samp.steady_sampled_of_steadyUnderRelations s).iso i).le_hull_fibre (k Λ l)⟩

end RankTwoForms
