import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.MonomialBound
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.DeepJetRank.TileRanks

namespace SteinbergRankThree.Rotations
open GaussianFoundations Maass RankTwoForms Half Lam Filter Topology Function Finset

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_turns : ∃ C : ℕ, ∃ w : ℝ, ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ (T : DisjointFramings K (Fin 4)) k g p {τ s t : ℝ}, (∀ a, w * τ ≤ (T a).w) →
    (∀ a, Shows (T a) g V) → 0 < s → 0 < t → t + 3 * s ≤ τ → Turns k (place g p) V τ (fun a => (T a).frame) s t ((τ / s) ^ C * τ ^ 4) := by
  obtain ⟨C, nodes⟩ := exists_nodes_excess_le_sum K
  obtain ⟨B, w, onto⟩ := Framing.exists_onto K
  refine ⟨C + 4, w ⊔ (2 * graphCostWidth + 1), ?_⟩
  filter_upwards [eventually_sparse B, eventually_sparse graphSpread] with V v₁ v₂ T _ g p τ s t wide shows s₀ t₀ st
  intro U Y Z E E' φ φ' α β β' η ε _ _ _ u₁ y₁ z₁ u₂ y₂ z₂ small p₁ p₂ inside deep η₀ η₁ thin ε₀
  have τ₀ : 0 < τ := by linarith
  let ψ := ![E, φ, φ', β']
  replace small (a) : support (ψ a) ⊆ V ∧ (ψ a).peak ≤ τ := by
    obtain ⟨χ, m, l⟩ : ∃ χ ∈ [E, φ, φ', β], ψ a ≤ χ := by fin_cases a <;> simp [ψ, inside.le]
    exact ⟨fun u n => (small χ m).1 (subset_tsupport _ ((((ψ a).nonneg u).lt_of_ne' n).trans_le (l u)).ne'), (Divisor.peak_mono l).trans (small χ m).2⟩
  have roomy : Roomy T g p ψ τ s t := ⟨⟨(small 0).2, p₁, p₂⟩, fun a _ => by
    have m (h) (m : h ∈ leaves g (ψ a)) := (small a).1 (LT.lt.ne' m)
    refine onto _ (u := G.toGt g) p measurable_leaves (fun h k => (isOpenEmbedding_onLeaf _).injective.mem_set_image.1 (shows a (m h k)))
      (v₁.mono le_rfl (Set.image_subset_iff.2 m)) ((wide a).trans' (mul_le_mul le_sup_left ?_ ?_ (le_sup_of_le_right (by positivity))))
    all_goals fin_cases a <;> simp <;> linarith⟩
  have z : IsPassiveFactor T Z := ⟨z₁, z₂⟩
  have m : U ⊓ Y ⊓ (T 0).source.space ≤ T.source.space := T.space_eq ▸ le_iInf fun a => by
    simp only [Framing.frame_space] at u₂ y₂
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := (by omega) <;> order
  obtain ⟨r, μ, r₁, μ₁, μ₂⟩ := exists_monomials (σ := σ) (a := t + 2 * s) (by positivity) s₀
  choose n δ Φ n₁ node bound using fun j => nodes (ε := ε / 2 / (r + 1)) s₀ t₀ st (half_pos η₀) (by linarith) (by positivity) roomy m
    (le_sup_right (a := T.passive Z)) (μ₁ j)
  have tiles := eventually_all.2 fun b : Σ j, Fin (n j) => eventually_excess_node (g := g) (ψ := ψ) (α := α) (node b.1 b.2) z m (half_pos η₀) (small 0).2 inside τ₀
    fun h k => by linarith [thin h k]
  obtain ⟨V', v, tiles⟩ := tiles.exists_mem_of_smallSets
  obtain ⟨d, d₀, d₁⟩ := exists_pos_mul_lt (half_pos ε₀) (Fintype.card (Σ j, Fin (n j)) * ((T 0).frame.unit * τ ^ 2))
  let e := (Fintype.equivFin (Σ j, Fin (n j))).symm
  refine ⟨_, fun b => shift g g (δ (e b).1 (e b).2), ?_, V', v, d, d₀, fun q χ k a b => ?_⟩
  · have l : 3 ≤ τ / s := (le_div_iff₀ s₀).2 (by linarith)
    have k : (t + 2 * s) / s + 1 ≤ τ / s := by rw [div_add_one s₀.ne']; gcongr; linarith
    have : 16 * r ≤ (τ / s) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) l 3]
    have h := sum_le_sum fun j (_ : j ∈ univ) => n₁ j
    grw [pow_add, ← this]; simp [← sum_mul] at h ⊢; linarith
  have x : On (T 0).source.sitesᶜ (U ⊓ Y) := (On _).inf (On.mono u₁ (by simp +contextual [Set.subset_def])) (On.mono y₁ (by simp +contextual [Set.subset_def]))
  have := (T 0).frame.unit_pos
  rw [← inf_assoc, ← inf_assoc]
  refine le_trans (excess_mono₃ le_rfl ?_) ((excess_le_sum_monomials (E := E') μ₁ μ₂ z (roomy.onto 0 (by decide)) (small 0).2 x m
    fun h k => by linarith [deep h k]).trans ((sum_le_sum fun j _ => bound j).trans ?_))
  · grw [roomy.sub_le z, sub_near_le (fun a => (small a).1.trans (shows a)) (fun a => v₂.mono le_rfl (small a).1) (small · |>.2) fun a => by
      nlinarith [wide a, le_sup_right (a := w) (b := 2 * graphCostWidth + 1)]]
    exact (sup_left_comm ..).trans_le (sup_le_sup_left (sup_assoc ..).ge _)
  have h := sum_le_sum fun c (_ : c ∈ univ) => (tiles c q χ k a).trans (add_le_add_right (mul_le_mul_of_nonneg_left b (by positivity)) _)
  rw [sum_add_distrib, Fintype.sum_sigma, sum_const, ← e.sum_comp] at h
  rw [sum_add_distrib]
  refine (add_le_add_left h _).trans ((add_assoc ..).trans_le (add_le_add le_rfl ?_))
  have : r * (ε / 2 / (r + 1)) ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

end SteinbergRankThree.Rotations
