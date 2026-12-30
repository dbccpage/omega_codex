import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers

noncomputable section
namespace RankTwoForms.Member
variable {m u : Member} {s s' : Multiset Member} {i : Fin 2} {n : ℕ} {K K' c : ℝ}

def halfWeightedDegree (s : Multiset Member) (i : Fin 2) : ℝ := (s.map fun m => m.scale i * (Lattices.size m.g / 2)).sum

def Tame (K : ℝ) (s : Multiset Member) : Prop := ∀ m ∈ s, Lattices.size m.g ≤ K ∧ m.skew ≤ K

@[simp] theorem weight_zero : weight 0 = 0 := rfl
@[simp] theorem weight_add : weight (s + s') = weight s + weight s' := by simp [weight]
@[simp] theorem halfWeightedDegree_zero : halfWeightedDegree 0 i = 0 := rfl
@[simp] theorem halfWeightedDegree_add : halfWeightedDegree (s + s') i = halfWeightedDegree s i + halfWeightedDegree s' i := by simp [halfWeightedDegree]
@[simp] theorem weightedDegree_nsmul : halfWeightedDegree (n • s) i = n * halfWeightedDegree s i := by simp [halfWeightedDegree, Multiset.map_nsmul, Multiset.sum_nsmul]
@[simp] theorem halfWeightedDegree_map_mul (p : 0 < c) : halfWeightedDegree (s.map (· * of c c)) i = c * halfWeightedDegree s i := by
  fin_cases i <;> simp [halfWeightedDegree, ← Multiset.sum_map_mul_left, p, mul_comm _ c, mul_assoc]

theorem halfWeightedDegree_eq_degree (h : ∀ m ∈ s, m.g = 1) : halfWeightedDegree s i = degree s i := congrArg Multiset.sum (Multiset.map_congr rfl fun m a => by simp [h m a])

theorem degree_le_weightedDegree (s i) : degree s i ≤ halfWeightedDegree s i :=
  Multiset.sum_map_le_sum_map _ _ fun m _ => le_mul_of_one_le_right (m.pos i).le (by linarith [Lattices.two_le_size m.g])

theorem weightedDegree_nonneg (s i) : 0 ≤ halfWeightedDegree s i := (degree_nonneg s i).trans (degree_le_weightedDegree s i)

theorem total_le_weight (s) : total s ≤ weight s :=
  Multiset.sum_map_le_sum_map _ _ fun m _ => le_mul_of_one_le_right m.size_pos.le (by linarith [Lattices.two_le_size m.g])

theorem scale_diag (p : 0 < c) : (of c c).scale i = c := by fin_cases i <;> simp [p]

namespace Tame

theorem zero : Tame K 0 := by simp [Tame]
theorem mono (h : Tame K s) (l : K ≤ K') : Tame K' s := fun m a => ⟨(h m a).1.trans l, (h m a).2.trans l⟩
theorem add (h : Tame K s) (h' : Tame K s') : Tame K (s + s') := fun m a => (Multiset.mem_add.1 a).elim (h m) (h' m)
theorem nsmul (h : Tame K s) : Tame K (n • s) := fun m a => h m (Multiset.mem_of_mem_nsmul a)

theorem mul (h : Tame K s) (p : 0 < c) : Tame K (s.map (· * of c c)) :=
  Multiset.forall_mem_map_iff.2 fun m a => by simpa [skew, p, mul_div_mul_right _ _ p.ne'] using h m a

theorem eventually (s) : ∀ᶠ K in Filter.atTop, Tame K s :=
  s.finite_toSet.eventually_all.2 fun _ _ => (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)

theorem weight_le (h : Tame K s) (p : 0 ≤ K) (w : ∀ i, halfWeightedDegree s i ≤ c) : weight s ≤ 4 * (1 + K) * c := by
  have : weight s ≤ 2 * (1 + K) * (halfWeightedDegree s 0 + halfWeightedDegree s 1) := by
    rw [halfWeightedDegree, halfWeightedDegree, ← Multiset.sum_map_add, ← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun m a => ?_
    have := m.pos 0; have := m.pos 1; have := Lattices.size_pos m.g
    rw [size]; linear_combination (m.scale 0 + m.scale 1) * Lattices.size m.g * (h m a).2
  linear_combination this + 2 * (1 + K) * (w 0 + w 1)

end Tame
end RankTwoForms.Member
