import Gln.GaussianModel.RankTwo.Descent.Sides.Volumes.Gram

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent MeasureTheory
open scoped RealInnerProductSpace symmDiff
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U U' : Set Lattices.Lat} {s : ℝ × ℝ} {ε τ : ℝ}

theorem exists_gram (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U) (u' : MeasurableSet U') (e : 0 < ε) : ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ p in late, ∀ X Y X' Y',
    Q.Typed s X U a p δ → Q.Typed s Y Uᶜ a p δ → Q.Typed s X' U' a p δ → Q.Typed s Y' U'ᶜ a p δ →
    dist ((S.surf.map f).cls X).1 ![s.1 * (2 - volume.real U), s.2 * (1 + volume.real U)] ≤ ε ∧
      |⟪((S.surf.map f).cls X).2, ((S.surf.map f).cls X').2⟫ - s.1 * s.2 * (volume.real (U ∩ U') - volume.real U * volume.real U')| ≤ ε := by
  refine Volumes.exists_error Q fun a p l => not_forall_not.1 fun no => ?_
  simp only [not_forall] at no
  choose X Y X' Y' x y x' y' no using no
  replace x : Volumes.IsTyped Q s a p X U := ⟨l, s0, u, x⟩
  have h := x.tendsto_inner ⟨l, s0, u.compl, y⟩ ⟨l, s0, u', x'⟩ ⟨l, s0, u'.compl, y'⟩
  have k := tendsto_pi_nhds.2 fun i => (x.degrees i).1 ▸ (x.degrees i).2
  exact ((k.eventually (Metric.closedBall_mem_nhds _ e)).and (h.eventually (Metric.closedBall_mem_nhds _ e))).exists.elim no

end RankTwoForms.Points.Quadrics
