import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.UpperBound
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.LowerBound
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.IndependentEdges

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Finset Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem polyOn {ι : Type} [Fintype ι] [DecidableEq ι] {F : Rooted ι} (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ψ p} (h : F.Bears ψ p)
    (e : ∀ b ≠ F.root, Bundles.IsLogEdge (ψ b)) {w : ι → ℝ} (l : ∀ b, graphCostWidth * F.load p b < w b) (b) :
    ∃ n, PolyOn n (Set.Ici 0) fun v => F.rank L ψ (w + Pi.single b v) := by
  have ne (c : F.edges) := F.mem_edges.1 c.2
  have n (S : Finset F.edges) : Needs (graphCostWidth * F.load p ·) (∏ c ∈ S, graphWeight (σ := σ) (F.up c) c (ψ c)) := by
    refine (Needs.prod fun c _ => (h _ (ne c)).1.needs (h _ (ne c)).2 _ _).mono fun b => ?_
    simp only [load, Finset.sum_apply, mul_sum, ← sum_coe_sort F.edges, Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_zero]
    exact sum_le_univ_sum_of_nonneg fun c => by have := ((h _ (ne c)).1.nonneg 1).trans ((h _ (ne c)).2 1); positivity
  obtain ⟨i, x⟩ := ((Widths.independent L (d := fun c : F.edges => F.depth c) (fun c => e _ (ne c)) Subtype.val_injective
    (fun c k e => e ▸ F.depth_lt (ne k)) n).regular (fun _ => graphWeight_le_one _ _ _) n ∅ univ (by simp)).polyOn
      (fun _ => dim_ne_top_of_le (L.dim_sections_ne_top _) (iSup₂_le fun _ _ => inf_le_left)) l b
  obtain ⟨j, y⟩ := (Widths.regular_ideal L (n ∅)).polyOn (fun _ => dim_ne_top_of_le (L.dim_sections_ne_top _) inf_le_left) l b
  refine ⟨i ⊔ j, ((y.mono le_sup_right le_rfl).sub (x.mono le_sup_left le_rfl)).congr fun v _ => congrArg₂ (realModuleDim₂ · - realModuleDim₂ ·) ?_ ?_⟩
  · rw [Widths.ideal, prod_empty, mul_one]; exact L.T_eq_sections (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _)
  · simp only [prod_empty, mul_one, mem_univ, iSup_true, iSup_subtype, ideal, Widths.ideal, prod_singleton]

variable (K) in
theorem exists_polynomial : ∃ C : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {F : Rooted ι} (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ψ p} {h : ι → ℝ},
    F.Bears ψ p → 0 ≤ h → (∀ b ≠ F.root, h (F.up b) + p b ≤ h b) → (∀ b ≠ F.root, Bundles.IsLogEdge (ψ b)) →
      ∃ (a : ι → ℝ) (c : ℝ), (∀ b, |a b| ≤ C * ∑ b, h b) ∧
        ∀ w, (∀ b, graphCostWidth * F.load p b < w b) → F.rank L ψ w = F.lead L ψ * ((∑ b, w b) ^ 2 + ∑ b, a b * w b + c) := by
  obtain ⟨⟨A, up⟩, B, low⟩ := And.intro (exists_rank_le K) (exists_le_rank K)
  refine ⟨3 * (|A| ⊔ |B|), fun {ι} _ _ F L ψ p h bears pos le e => ?_⟩
  have poly {w : ι → ℝ} (l : ∀ b, graphCostWidth * F.load p b < w b) (b : ι) :
      ∃ n, PolyOn n (Set.Ici 0) fun v => F.rank L ψ (w + Pi.single b v) - F.lead L ψ * (∑ c, (w + Pi.single b v : ι → ℝ) c) ^ 2 := by
    obtain ⟨n, x⟩ := polyOn L bears e (w := w) l b
    refine ⟨n ⊔ 3, (x.mono le_sup_left le_rfl).sub (.const_mul (.mono ⟨(.C (∑ c, w c) + .X) ^ 2, ?_, by simp [sum_add_distrib, -map_sum]⟩
      le_sup_right le_rfl) _)⟩
    compute_degree!
  have H : 0 ≤ ∑ b, h b := sum_nonneg fun b _ => pos b
  have P : |∑ b ∈ F.edges, p b| ≤ ∑ b, h b := (abs_sum_le_sum_abs ..).trans <| (sum_le_sum fun b m => by
    have n := F.mem_edges.1 m
    rw [abs_of_nonneg (((bears b n).1.nonneg 1).trans ((bears b n).2 1))]; exact le_of_add_le_of_nonneg_right (le b n) (pos _)).trans
      (sum_le_univ_sum_of_nonneg pos)
  have o : 0 ≤ F.lead L ψ := by have := L.unit_pos; have := haarRatio_pos; unfold lead; positivity
  set D := (|A| ⊔ |B|) * ∑ b, h b
  have near : ∀ᶠ w in atTop, |F.rank L ψ w - F.lead L ψ * (∑ b, w b) ^ 2| ≤ F.lead L ψ * (3 * D * ∑ b, w b) := by
    filter_upwards [up L bears, low L bears pos le, eventually_ge_atTop fun _ => D] with w x y l
    replace l : D ≤ ∑ b, w b := (l F.root).trans (single_le_sum (fun b _ => le_trans (by positivity) (l b)) (mem_univ _))
    have a := abs_le.1 (show |A * ∑ b ∈ F.edges, p b| ≤ D by grw [abs_mul, P, le_max_left |A| |B|])
    have b := abs_le.1 (show |B * ∑ b, h b| ≤ D by grw [abs_mul, abs_of_nonneg H, le_max_right |A| |B|])
    refine abs_sub_le_iff.2 ⟨?_, ?_⟩
    · grw [x, ← mul_sub]; gcongr; nlinarith
    · grw [← y, ← mul_sub]; gcongr; nlinarith
  obtain z | z := o.eq_or_lt'
  · refine ⟨0, 0, fun _ => by simp only [Pi.zero_apply, abs_zero]; positivity, fun w l => ?_⟩
    rw [z, zero_mul]
    refine orthant_induction (p := (F.rank L ψ · = 0)) (by simpa [z] using near) (fun w l b k => ?_) l
    simpa using (polyOn L bears e l b).choose_spec.eqOn (n' := 0) (g := 0) ⟨0, by simp⟩ (Ici_mem_atTop 0) k.frequently Set.self_mem_Ici
  obtain ⟨a, c, x, y⟩ := exists_affine (A := 3 * D) (E := fun w => (F.lead L ψ)⁻¹ * (F.rank L ψ w - F.lead L ψ * (∑ b, w b) ^ 2))
    (fun w l b => (poly l b).imp fun _ h => h.const_mul _) (near.mono fun w l => by rwa [abs_mul, abs_inv, abs_of_pos z, inv_mul_le_iff₀ z])
  exact ⟨a, c, fun b => (x b).trans (mul_assoc ..).ge, fun w l => by rw [add_assoc, ← y w l]; field_simp; ring⟩

end SteinbergRankThree.Lam.Rooted
