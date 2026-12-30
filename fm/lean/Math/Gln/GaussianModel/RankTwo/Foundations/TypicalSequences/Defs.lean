import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace RankTwoForms
open Filter MeasureTheory
open scoped ENNReal

variable {I : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)]

def typical (l : Filter I) (μ : ∀ i, Measure (P i)) : Filter (∀ i, P i) where
  sets := {S | ∀ ε > (0 : ℝ≥0∞), ∃ B : ∀ i, Set (P i), (∀ᶠ i in l, μ i (B i) ≤ ε) ∧ ∀ x, (∀ᶠ i in l, x i ∉ B i) → x ∈ S}
  univ_sets _ _ := ⟨fun _ => ∅, by simp⟩
  sets_of_superset h s ε p := (h ε p).imp fun _ h => ⟨h.1, fun x m => s (h.2 x m)⟩
  inter_sets h k ε p := by
    obtain ⟨⟨B, b, h⟩, C, c, k⟩ := And.intro (h _ (ENNReal.half_pos p.ne')) (k _ (ENNReal.half_pos p.ne'))
    refine ⟨fun i => B i ∪ C i, ?_, fun x m => ⟨h x (m.mono fun _ n b => n (.inl b)), k x (m.mono fun _ n c => n (.inr c))⟩⟩
    filter_upwards [b, c] with i b c using (measure_union_le _ _).trans ((add_le_add b c).trans_eq (ENNReal.add_halves ε))

theorem eventually_typical {l : Filter I} {μ : ∀ i, Measure (P i)} {p : (∀ i, P i) → Prop} : (∀ᶠ x in typical l μ, p x) ↔
    ∀ ε > (0 : ℝ≥0∞), ∃ B : ∀ i, Set (P i), (∀ᶠ i in l, μ i (B i) ≤ ε) ∧ ∀ x, (∀ᶠ i in l, x i ∉ B i) → p x := .rfl

end RankTwoForms
