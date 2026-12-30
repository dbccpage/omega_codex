import Gln.Motives.AbelianVarieties.Flags.BooleanSublattice
import Gln.Motives.AbelianVarieties.Flags.RandomVariables
import Gln.GaussianModel.Foundations.Flag.Opposite
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

section E
variable {ι : Type} [Fintype ι] {q : (ι → ℝ) → GaussianFoundations.Flag L}
theorem exists_events (one : GaussianFoundations.rk (⊤ : L) = 1) {v : ι → ℝ} (pos : ∀ k, 0 ≤ v k) (hp : ∀ c c', GaussianFoundations.Flag.pair (q c) (q c') = ∑ k, c k * c' k * v k)
    (hl : ∀ c, (q c).law = gaussianReal 0 (∑ k, c k ^ 2 * v k).toNNReal) :
    ∃ ev : Set (ι → ℝ) → L, (∀ A, MeasurableSet A → GaussianFoundations.rk (ev A) = (Measure.pi fun k => gaussianReal 0 (v k).toNNReal).real A) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → ev (A ∪ B) = ev A ⊔ ev B ∧ ev (A ∩ B) = ev A ⊓ ev B) ∧
      ∀ c t, (q c) t = ev {g | t ≤ c ⬝ᵥ g} := by
  obtain ⟨B, -, l, mem, cpl, dis⟩ := exists_boolean (q := q) (GaussianFoundations.Flag.additive_of_pair fun ξ η ζ => by
    simp only [hp, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
  obtain ⟨ev, h, e⟩ := exists_events_of_boolean l.sub l.bot l.top cpl dis mem pos hp hl
  exact ⟨ev, h.rk_eq, fun A B a b => ⟨h.union A B a b, h.inter a b⟩, e⟩
end E

end AbelianMotives.Flags
