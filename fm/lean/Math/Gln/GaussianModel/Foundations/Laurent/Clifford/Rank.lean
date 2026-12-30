import Gln.GaussianModel.Foundations.Laurent.Clifford.InvariantMetric
import Gln.GaussianModel.Foundations.Laurent.Clifford.Spin

namespace GaussianFoundations.Laurent.Towers
open GaussianFoundations.Lie Clifford
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {j : Irrep G → ℂ}
  (t : Towers G j) (z : Subgroup.center G = ⊥)
include t z

theorem connected : ConnectedSpace G :=
  have ⟨_, _, c⟩ := exists_conjugates z t (stdOrthonormalBasis ℝ (Alg G))
  c.connected z t c.unit.choose_spec

theorem proportional : ∀ X Y : Alg G, ⁅X, Y⁆ = 0 → X ≠ 0 → ∃ c : ℝ, Y = c • X :=
  have ⟨_, _, c⟩ := exists_conjugates z t (stdOrthonormalBasis ℝ (Alg G))
  have ⟨_, u⟩ := c.unit
  Clifford.proportional (c.metric_lie z t u) (c.lie_lie z t u)

theorem spin (ρ : Irrep G) : j ρ = (ρ.dim - 1) / 2 := by
  let e := stdOrthonormalBasis ℝ (Alg G)
  obtain ⟨B, J, c⟩ := exists_conjugates z t e
  obtain ⟨o, u⟩ := c.unit
  have := t.connected z
  obtain ⟨X, Y, Z, p, q, r, s⟩ := exists_triple (c.metric_lie z t u) (c.lie_lie z t u) z
  have a (X : Alg G) : ∑ p, ⟪X, e p⟫ • diff ρ.hom (e p) = diff ρ.hom X := sum_inner_smul e (diff ρ.hom).toLinearMap X
  have := casimir_eq ρ p q r ((LinearMap.surjective_of_injective (c.metric_injective z t u)).forall.2 fun W => ⟨_, _, _, s W⟩)
    (.trans (by simp only [s, map_add, map_smul, mul_add, mul_smul_comm, Finset.sum_add_distrib]; simp only [← smul_mul_assoc, ← Finset.sum_mul, a]) (c.casimir z t u ρ))
  refine mul_left_cancel₀ (Complex.ne_zero_of_re_pos (s := 2 * j ρ + 1 + ρ.dim) ?_) (by linear_combination this / 2)
  have := t.re_nonneg ρ
  simp; positivity

end GaussianFoundations.Laurent.Towers
