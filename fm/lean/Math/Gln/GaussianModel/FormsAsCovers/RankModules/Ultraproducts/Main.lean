import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Transport
import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Limit

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

theorem exists_twin (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {η : ℝ} (pos : 0 < η) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) :
    ∃ γ > 0, ∀ {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (_ : Emb k₀ k) (j : SitedFieldEmbedding k L),
      SeparablyClosed k → ∀ (M : Kron k ι) (P : L.Sub Unit), (∀ X, M.Rational X → -γ ≤ M.tilt j (j X)) → M.tilt j ⊤ ≤ γ →
      M.IsSub j P → M.tilt j P ≤ γ → ∃ Y n, M.Rational Y ∧ M.tilt j (j Y) = M.tilt j P ∧ γ ≤ ρ n ∧ M.HaveIsomorphicGradings j η (ρ n) n P (j Y) := by
  by_contra! H
  choose k L _ _ _ _ _ _ e j closed M P semi top sub tight bad using fun n : ℕ => H _ (Nat.one_div_pos_of_nat (n := n))
  have := RamanujanBound.IsHard.map (embLim e)
  obtain ⟨u, i, -⟩ := Site.exists_new (Prop × ℕ) Set.countable_empty
  choose g M' c a b using fun n => (M n).exists_standard_copy i
  obtain ⟨l, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' ((Filter.hyperfilter ℕ).map fun n => (M' n).l) 
    (Filter.mem_map.2 (Filter.univ_mem' (s := (fun n => (M' n).l) ⁻¹' .Icc 0 4) fun n => (M' n).l_mem))
  let N : KroneckerSequence k ι := ⟨M', _, _, Set.countable_range _, Set.countable_range _, by simp [Set.disjoint_left, i.eq_iff], a, b, l, t⟩
  obtain ⟨m, h⟩ := N.exists_rational_tilt_eq_and_twins (j := j) closed tendsto_one_div_add_one_ultrafilter (fun _ => Nat.one_div_pos_of_nat)
    (fun n X r => by simpa only [SitedFieldEmbedding.map_perm, (c n).symm.tilt] using semi n _ ((c n).symm.rational r))
    (fun n => by simpa using (c n).tilt.trans_le (top n)) (fun n => (c n).isSub (sub n)) (fun n => (c n).tilt.trans_le (tight n)) pos
  obtain ⟨n, ⟨Y, r, y, w⟩, small⟩ := ((h _ (hρ m)).and (tendsto_one_div_add_one_ultrafilter.eventually_le_const (hρ m))).exists
  refine bad n _ m ((c n).symm.rational r) ?_ small ?_
  · rw [SitedFieldEmbedding.map_perm, (c n).symm.tilt]; exact y.trans (c n).tilt
  · simpa only [SitedFieldEmbedding.map_perm, perm_inv_perm] using (c n).symm.haveIsomorphicGradings_perm w

end FormsAsCovers.Labels
