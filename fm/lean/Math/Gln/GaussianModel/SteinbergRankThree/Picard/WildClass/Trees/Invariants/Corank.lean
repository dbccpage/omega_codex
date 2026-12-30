import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Invariants.RankDifferences

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Finset MeasureTheory

variable [Datum] [TatePeriod] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem ThickGraphForest.exists_corank : ∃ C ≥ (0 : ℝ), ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (D : ThickGraphForest σ (Option κ) κ) (L : Label K _ _ _) {p h : κ → ℝ} {w},
    D.child = some → (∀ e u, D.ψ e u ≤ p e) → 0 ≤ h → (∀ e, (D.parent e).elim 0 h + p e ≤ h e) →
      (∀ b, graphCostWidth * ∑ e, (Pi.single (D.parent e) (p e) + Pi.single (some e) (p e) : _ → ℝ) b < w b) → ∃ a : Option κ → ℝ, (∀ b, |a b| ≤ C * ∑ e, h e) ∧
        D.Quadratic L w (L.unit * (haarRatio / 2) ^ Fintype.card (Option κ) * rate ^ 2 * ∏ e, ∫ u, D.ψ e u ^ 2) a := by
  obtain ⟨C, k⟩ := Rooted.exists_polynomial K
  refine ⟨|C|, abs_nonneg C, fun {κ} _ _ D L p h w child le pos path wide => ?_⟩
  obtain ⟨d, l⟩ := D.acyclic
  let F : Rooted (Option κ) := ⟨none, (·.elim none D.parent), d, by rintro (_ | e) n; exacts [absurd rfl n, by simpa [child] using l e]⟩
  have edges : F.edges = univ.map .some := by ext (_ | _) <;> simp [F]
  obtain ⟨a, c, x, y⟩ := k (F := F) L (ψ := (·.elim 0 D.ψ)) (p := (·.elim 0 p)) (h := (·.elim 0 h))
    (Option.rec (absurd rfl) fun e _ => ⟨(D.isEdge e).isEdge, le e⟩) (Option.rec le_rfl pos) (Option.rec (absurd rfl) fun e _ => path e)
    (Option.rec (absurd rfl) fun e _ => D.isEdge e)
  refine ⟨a, fun b => (x b).trans ?_, c, fun v m => .trans ?_ ((y v fun b => ((wide b).trans_le (m b)).trans_eq' ?_).trans ?_)⟩
  · simpa using mul_le_mul_of_nonneg_right (le_abs_self C) (Fintype.sum_nonneg pos)
  · simp only [corank, ideals, sup_singleton, sup_image, T_mono_eq, Rooted.rank, edges, ← Finset.sup_eq_iSup, sup_map, Rooted.ideal, Function.comp_def,
      prod_singleton, prod_empty, mul_one, child]
    rw [L.T_eq_sections (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _)]; rfl
  · rw [Rooted.load, edges, sum_map, Finset.sum_apply]; rfl
  · simp [Rooted.lead, edges]

end SteinbergRankThree.Bundles
