import Gln.GaussianModel.RankTwo.Descent.Sides.EventualMultiplicities
import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.MultiplicityCuts

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent MeasureTheory
open scoped RealInnerProductSpace symmDiff
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U U' : Set Lattices.Lat} {s : ℝ × ℝ} {ε τ : ℝ}

theorem typed_of_model (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U) (e : 0 < ε) : ∃ δ > 0, ∀ (Y : Presented K S) (M : Y.Fibre f) d X X', 0 ≤ d →
    2 * d ≤ s.1 * (2 - volume.real U) + s.2 * (1 + volume.real U) + δ → M.IsModel d X → M.HasType Q s U δ → Descent.Moves X X' → (family S f).Converges X' →
    ∀ᶠ a in atTop, ∀ᶠ p in late, ∀ᶠ n in hyperfilter ℕ, ∃ Z, Q.Typed s Z U a p ε ∧ dist ((S.surf.map f).cls Z) ((S.surf.map f).cls (X' n)) ≤ ε := by
  obtain ⟨ε', e', typed⟩ := Q.typed_of_sided s0 e
  obtain ⟨δ, d0, sided⟩ := Sides.sided_of_model Q s0 u e'
  refine ⟨δ, d0, fun Y M d X X' pos deg model type moves conv => ?_⟩
  filter_upwards [typed] with a typed
  obtain ⟨A, typed, sided⟩ := (typed.and (sided Y M d X X' pos deg model type moves conv)).exists
  obtain ⟨b, b0, small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (typed.and (Ioc_mem_nhdsGT one_pos))
  obtain ⟨τ, m⟩ := exists_rat_btwn (Set.mem_Ioi.1 b0)
  obtain ⟨typed, t0, t1⟩ := small m
  filter_upwards [typed, sided] with p ⟨good, g, η, η0, typed⟩ sided
  exact (sided τ (mod_cast t0) (mod_cast t1) good g η η0).mono fun n => typed U _ u

end RankTwoForms.Points.Quadrics
