import Gln.GaussianModel.SteinbergForms.Variety.Cell.Tiles

namespace SteinbergForms.Cell
open Filter Topology Finset
variable {G : DimGroup} {ψ : Cell G}

theorem le_of_local {f : Cell G → ℝ} {c : ℝ} (m : Monotone f) (z : 0 ≤ f 0) (p : 0 ≤ c)
    (h : ∀ u ∈ ψ.supp, ∃ N ∈ 𝓝 (1 : G), ∀ φ ≤ ψ, (φ.about u⁻¹).supp ⊆ N → ∀ χ ≤ ψ, Disjoint φ χ → c * φ.area + f χ ≤ f (φ ⊔ χ)) : c * ψ.area ≤ f ψ := by
  obtain ⟨W, n, H⟩ : ∃ W ∈ 𝓝 (1 : G), ∀ u ∈ ψ.supp, ∀ φ ≤ ψ, (∀ v ∈ φ.supp, v / u ∈ W) → ∀ χ ≤ ψ, Disjoint φ χ → c * φ.area + f χ ≤ f (φ ⊔ χ) := by
    refine ψ.isCompact_supp.induction_on ⟨_, univ_mem, by simp⟩ (fun _ _ l ⟨W, n, k⟩ => ⟨W, n, fun u a => k u (l a)⟩)
      (fun _ _ ⟨_, a, k⟩ ⟨_, b, l⟩ => ⟨_, inter_mem a b, fun u o φ le s => o.elim (k u · φ le (s · · |>.1)) (l u · φ le (s · · |>.2))⟩) fun u a => ?_
    obtain ⟨N, n, k⟩ := h u a
    obtain ⟨W, n, s⟩ := exists_nhds_one_split n
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((continuous_mul_const u⁻¹).tendsto' u 1 (by simp) n), W, n, fun x b φ le l => k φ le fun v a => ?_⟩
    rw [supp_about_eq] at a
    simpa [← mul_assoc] using s _ (l _ a) _ b
  obtain ⟨V, n, s⟩ := exists_nhds_split_inv n
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e c
  obtain ⟨n, φ, g, k, apart, area, -⟩ := ψ.exists_tiles n d
  have (S : Finset (Fin n)) : c * ∑ i ∈ S, (φ i).area ≤ f (S.sup fun i => (φ i).about (g i)) := by
    induction S using Finset.induction with
    | empty => simpa
    | insert i S o ih =>
      obtain ⟨u, a, x⟩ := ne_zero.1 (k i).1
      grw [sum_insert o, sup_insert, mul_add, ih, ← area_about (g i)]
      refine H (u * g i) (mem_supp (a := a) ((k i).2.2 (by simpa))) _ (k i).2.2 (fun v y => ?_) _ (Finset.sup_le fun j _ => (k j).2.2)
        (Finset.disjoint_sup_right.2 fun j y => apart (ne_of_mem_of_not_mem y o).symm)
      rw [supp_about_eq] at y
      simpa [div_eq_mul_inv, mul_assoc] using s _ ((k i).2.1 y) _ ((k i).2.1 (mem_supp x))
  linarith [(this univ).trans (m (Finset.sup_le fun j _ => (k j).2.2)), mul_le_mul_of_nonneg_left area p]

end SteinbergForms.Cell
