import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

namespace RankTwoForms
open Filter Function

variable {P α : Type*}

theorem Bdd.exists_cells [Finite α] {f : α → P → ℝ} (b : ∀ k, Bdd (f k)) {ε : ℝ} (e : 0 < ε) :
    ∃ (n : ℕ) (c : P → Fin n), Surjective c ∧ ∀ y z, c y = c z → ∀ k, |f k y - f k z| < ε := by
  choose C b using b
  let c z k := ⌊f k z / ε⌋
  have : Finite (Set.range c) := (Set.Finite.pi' fun k => Set.finite_Icc ⌊-C k / ε⌋ ⌊C k / ε⌋).subset <| Set.range_subset_iff.2 fun z k => by
    obtain ⟨_, _⟩ := abs_le.1 (b k z)
    constructor <;> unfold c <;> gcongr
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  refine ⟨n, _, g.surjective.comp Set.rangeFactorization_surjective, fun y z h k => ?_⟩
  have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (congrArg Subtype.val (g.injective h)) k)
  rwa [← sub_div, abs_div, abs_of_pos e, div_lt_one e] at this

namespace Weight
variable (w : Weight P) {s : α → Set P} {u : Finset α}

theorem restrict_biUnion (h : (u : Set α).PairwiseDisjoint s) : w.restrict (⋃ k ∈ u, s k) = ∑ k ∈ u, w.restrict (s k) :=
  ext fun f => by simp only [sum_apply, restrict_apply, Finset.indicator_biUnion u s h, map_sum]

theorem prob_biUnion (h : (u : Set α).PairwiseDisjoint s) : w.prob (⋃ k ∈ u, s k) = ∑ k ∈ u, w.prob (s k) := by
  simpa using congrArg mass (w.restrict_biUnion h)

theorem sum_restrict_le (h : (u : Set α).PairwiseDisjoint s) : ∑ k ∈ u, w.restrict (s k) ≤ w := w.restrict_biUnion h ▸ w.restrict_le _
theorem sum_prob_le (h : (u : Set α).PairwiseDisjoint s) : ∑ k ∈ u, w.prob (s k) ≤ w.mass := w.prob_biUnion h ▸ w.prob_le_mass _

theorem le_sum_restrict (h : ∀ z, ∃ k ∈ u, z ∈ s k) : w ≤ ∑ k ∈ u, w.restrict (s k) := fun f b p => by
  simp only [sum_apply, restrict_apply, ← map_sum]
  refine w.mono fun z => ?_
  obtain ⟨k, m, h⟩ := h z
  exact (Set.indicator_of_mem h f).ge.trans (Finset.single_le_sum (fun k _ => Set.indicator_nonneg (s := s k) (fun z _ => p z) z) m)

variable [Fintype α] (c : P → α)

theorem apply_cells (f : α → P → ℝ) : (w fun z => f (c z) z) = ∑ k, w.restrict {z | c z = k} (f k) := by
  classical simp [restrict_apply, ← map_sum, Set.indicator_apply]

theorem sum_cells_apply (f : P → ℝ) : ∑ k, w.restrict {z | c z = k} f = w f := (w.apply_cells c fun _ => f).symm
theorem sum_cells : ∑ k, w.restrict {z | c z = k} = w := ext fun f => by rw [sum_apply, sum_cells_apply]
theorem sum_prob_cells : ∑ k, w.prob {z | c z = k} = w.mass := by simpa using w.sum_cells_apply c fun _ => 1
theorem apply_comp (f : α → ℝ) : (w fun z => f (c z)) = ∑ k, w.prob {z | c z = k} * f k := by simpa using w.apply_cells c fun k _ => f k
theorem apply_fintype (v : Weight α) (f : α → ℝ) : v f = ∑ k, v.prob {k} * f k := v.apply_comp id f

theorem comm (v : Weight α) (f : P → α → ℝ) : (w fun z => v (f z)) = v fun k => w (f · k) := by simp only [v.apply_fintype, map_sum, const_mul]

theorem prob_light_le {δ : ℝ} (d : 0 ≤ δ) : w.prob {z | w.prob {y | c y = c z} ≤ δ} ≤ Fintype.card α * δ := by
  rw [← mul_one (w.prob _), ← ite_const, w.apply_comp c fun k => if w.prob {y | c y = k} ≤ δ then 1 else 0, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun k _ => by split <;> simpa

end Weight
end RankTwoForms
