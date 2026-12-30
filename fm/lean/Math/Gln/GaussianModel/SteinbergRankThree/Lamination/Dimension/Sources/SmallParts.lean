import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Existence

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] {S : Set Site}
  [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] (L : Label K P Γ H) (j : Cocycle σ P Γ)

theorem exists_dim_shrink_le : ∃ C > (0 : ℝ), ∀ e : L.Part, dim ((L.shrink e).sections j) ≤ .ofReal (C * e.op.rank) := by
  obtain ⟨C, p, h⟩ := L.exists_dim_le_rank j
  refine ⟨C, p, fun e => h _ (fun s m => ((L.mem_sections_shrink j e).1 m).1) _ fun s m z => ?_⟩
  rw [← (Jets.Off.of_on e.on_op (e.disjoint.symm.mono_right Set.subset_union_right)).left_apply, ((L.mem_sections_shrink j e).1 m).2]

theorem exists_shrink_source (c : S.Countable) : ∃ (e : L.Part) (T : (L.shrink e).Source j), T.sites ∩ S ⊆ L.allSites := by
  obtain ⟨C, p, h⟩ := L.exists_dim_shrink_le j
  obtain ⟨e, r, d⟩ := L.exists_part (c := C⁻¹ ⊓ 1) (by positivity) inf_le_right c
  obtain ⟨T, l⟩ := (L.shrink e).exists_source j ((h e).trans (ENNReal.ofReal_le_one.2 (by grw [r, inf_le_left, mul_inv_cancel₀ p.ne']))) c
  exact ⟨e, T, fun x m => (l m).imp_left (·.resolve_right (Set.disjoint_left.1 d m.2))⟩

end SteinbergRankThree.Lam.Label
