import Gln.GaussianModel.SteinbergForms.Cycles.BundleTheory
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingOnFrames

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass

theorem exists_rational_splitting (G : DimGroup) (ι : Type) [Fintype ι] (v : ℝ) : ∃ v', ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P]
    {S : Variety Ω G P} [S.Smooth] {F₀ F : S.Ground} {Y : Sheaf Ω G P ι}, F₀.GroundFieldLe F → Y.IsBundle F v → ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v' ε cells,
      (∀ i, s.M.frame i ∈ F₀.frames ∧ s.M'.frame i ∈ F₀.frames) ∧ F₀.const s.C ∧ F₀.const s.C' ∧ F₀.const s.φ.graph := by
  obtain ⟨w, h⟩ := Cycle.Split.exists_given G ι v
  obtain ⟨v', h⟩ := h (max w 1 + max w 1)
  refine ⟨v', fun {_ _ _ _ _ _ _ _ F₀ _ Y} l b ε e cells => ?_⟩
  obtain ⟨U, u, o⟩ := Y.exists_liesOn
  obtain ⟨M, m, x, d⟩ := F₀.exists_tuple u (w := fun (_ : ι) _ => max w 1) fun _ _ => by positivity
  obtain ⟨M', m', x', d'⟩ := F₀.exists_tuple (u.union M.countable) (w := fun (_ : ι) _ => max w 1 + max w 1) fun _ _ => by positivity
  rw [Set.disjoint_union_left] at d'
  have sub := (d.union_right d'.1).subset_compl_right
  obtain ⟨s, rfl, rfl, -, c⟩ := h l b M M' d'.2 ⟨fun i => (o.frame i).trans sub, On.mono o.rel sub⟩ (fun i => ⟨m i, m' i, fun _ => by simp only [x, x']; grind⟩) ε e cells
  exact ⟨s, fun i => ⟨m i, m' i⟩, c⟩

end SteinbergForms.Descent
