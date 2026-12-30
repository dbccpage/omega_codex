import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.SystemMultiplicities
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.GeneratingCut.Main

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent MeasureTheory
open scoped RealInnerProductSpace symmDiff
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U U' : Set Lattices.Lat} {s : ℝ × ℝ} {ε τ : ℝ}

theorem hasRulers : Q.fibres.HasWideGeneratingCuts ∧ Q.fibres.swap.HasWideGeneratingCuts := by
  have wide (B : Rectangles.Fibres K.Res Q.P) {R : Samp K.Res Q.P} {p a t x ε} (r : R.HasRank B.w x) (h : R.HasCut B.w (B.fst p a) (t * 2 ^ ⌊a / p.1⌋₊) x ε) :
      Rectangles.Wide B.w R (B.fst p a) t ε := by simpa [Rectangles.Wide, B.mean_fst, r.mean_eq]
  exact ⟨fun _ t _ e => (Q.exists_ruler 0 t e).mono fun _ h => h.mono fun _ ⟨X, M, x, m, a, b, c⟩ =>
      ⟨_, ⟨X, M, x, m, rfl, a, b⟩, wide Q.fibres m.fibreRank (Q.fibres_fst ▸ c)⟩,
    fun _ t _ e => (Q.exists_ruler 1 t e).mono fun _ h => h.mono fun _ ⟨X, M, x, m, a, b, c⟩ =>
      ⟨_, ⟨X, M, x, m, rfl, b, a⟩, wide Q.fibres.swap m.fibreRank (by rw [← Q.fibres_snd] at c; exact c)⟩⟩

theorem typed_of_sided (s0 : 0 < s.1 ∧ 0 < s.2) (e : 0 < ε) : ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ A in atTop, ∀ᶠ τ in 𝓝[>] 0, ∀ᶠ p in late,
    ∃ good ∈ S.variety.pads τ, ∃ η > 0, ∀ U X, MeasurableSet U → Q.Sided s X U A p τ good η δ →
    ∃ Z, Q.Typed s Z U a p ε ∧ dist ((S.surf.map f).cls Z) ((S.surf.map f).cls X) ≤ ε := Q.typed_of_rulers Q.hasRulers s0 e

end RankTwoForms.Points.Quadrics
