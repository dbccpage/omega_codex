import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.ReadableData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.ThreeTestValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FarTestBounds

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main
open Filter Topology
open Grand.Limit (Divisors IsConvex majorant)
open Transport (cost)

theorem Choices.eventually_bulges {G : Given} (C : Choices G) (Θ) : ∀ᶠ r : ℝ in atTop, ∀ᶠ j in atTop, ∀ {D} (P : C.ExtraPolytope D), IsConvex (C.polytope Θ r j) ∧ 0 ≤ C.polytope Θ r j + P.R ∧
    ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (C.polytope Θ r j + P.R) := by
  obtain ⟨U, -, r₀, pos, exceeds⟩ := Fibres.Polytope.true_exceeds C.T C.atlases.one Θ
  refine (eventually_ge_atTop r₀).mono fun r large => exceeds.mono fun j h _ P => ?_
  have k : Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (C.polytope Θ r j) :=
    exceeds_larger h.1 ((one_le_div pos).2 large) (by rw [smul_smul, div_mul_cancel₀ _ pos.ne'])
  obtain ⟨_, _, p, e⟩ := P.polytope
  exact ⟨k.convex, add_nonneg (smul_nonneg (pos.le.trans large) (by apply Robustness.Polytopes.Thetas.Q_nonneg)) P.mem.1, U, exceeds_add k (e ▸ C.total.isConvex p)⟩

namespace LabelEstimates

theorem frequently_dials {p : Dials → Prop} {k} (pos : 0 < k) (h : ∀ᶠ K in atTop, ∀ᶠ N in atTop, k ∣ N → ∀ᶠ W in atTop, ∀ᶠ E in atTop, p ⟨K, N, W, E⟩) : ∃ᶠ δ in dials, p δ := fun none => by
  obtain ⟨K, x, y⟩ := (h.and (eventually_dials.1 none)).exists
  obtain ⟨N, all⟩ := eventually_atTop.1 (x.and y)
  obtain ⟨x, y⟩ := all (k * N) (Nat.le_mul_of_pos_left _ pos)
  obtain ⟨W, x, y⟩ := ((x ⟨N, rfl⟩).and y).exists
  exact x.frequently y

theorem exists_over {P ι : Type} [Divisors P] [Fintype ι] (D : ι → P → ℝ) (cv : ∀ i, IsConvex (D i)) : ∃ U, IsConvex U ∧ ∀ i, IsConvex (U - D i) :=
  have sum (s : Finset ι) : IsConvex (∑ i ∈ s, D i) := (Summit.convex P).Convex.sum_mem fun i _ => cv i
  ⟨_, sum .univ, fun i => by classical rw [← Finset.sum_erase_eq_sub (Finset.mem_univ i)]; exact sum _⟩

theorem exists_worst {E : ℝ} (pos : 0 ≤ E) (b c x B₁ B₂ B₃ t : ℝ) : ∃ w ≥ (1 : ℝ), ∀ {r : ℝ}, 0 ≤ r → r ≤ b → ∀ A : Option (Fin 2) → ℝ, (∀ k, 0 ≤ A k) → (∀ k, A k ≤ c) →
    ∀ y ∈ [E, x, E * (B₁ * t + r * A (some 1)), E * (B₂ * t + r * A (some 0)), E * (B₃ * t + r ^ 2 * A none)], y ≤ w :=
  ((eventually_ge_atTop 1).and ([E, x, E * (B₁ * t + b * c), E * (B₂ * t + b * c), E * (B₃ * t + b ^ 2 * c)].finite_toSet.eventually_all.2 fun y _ => eventually_ge_atTop y)).exists.imp
    fun w => .imp_right fun all r r0 le A A0 top => by
      simp only [Set.mem_ofPred, List.forall_mem_cons] at all ⊢; have := r0.trans le
      exact ⟨all.1, all.2.1, all.2.2.1.trans' (by gcongr; exacts [A0 _, top _]), all.2.2.2.1.trans' (by gcongr; exacts [A0 _, top _]),
        all.2.2.2.2.1.trans' (by gcongr; exacts [A0 _, top _]), nofun⟩

theorem gap_le {r b m m₀ g g' τ τ' D D' e : ℝ} (p : r ∈ Set.Icc 0 b) (q : m ∈ Set.Icc 0 m₀) (le : g ≤ g') (τ0 : 0 ≤ τ) (l : τ' ≤ 2 * τ) (k : D ∈ Set.Icc 0 D')
    (small : b * m₀ * (3 + 2 * D') * τ ≤ e) : r * m * (g + 3 * τ + τ' * D) ≤ e + r * (m * g') := by
  have := p.1; have := q.1; have := k.1; have := p.1.trans p.2; have := q.1.trans q.2; have := k.1.trans k.2
  grw [← small, ← p.2, ← q.2, le, l, k.2]; linarith only

section
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} (S : Products.Generic.Site E)

theorem site_add (p q) : S.add (p + q) = (S.add p).add q := congrArg (fun g => ({ S with g } : Products.Generic.Site E)) (add_assoc ..).symm

theorem site_zero : S.add 0 = S := congrArg (fun g => ({ S with g } : Products.Generic.Site E)) (add_zero _)

open Prime.Lift
variable [NeZero d] {z W u g : Deg H} {t s τ : Summit.Generic.Test (X.self.all.axes H)} {b : ℝ}

omit [NeZero d] in
theorem full_le [NeZero d] {B} (k : HasFull X z W u t B) (le : B ≤ b) : HasFull X z W u t b :=
  ⟨k.1.trans_le le, fun cv has => (k.2 cv has).trans (mul_le_mul_of_nonneg_right le (Transport.size_nonneg ..))⟩

theorem sixPartsOrZero_le {n L : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero L] [NeZero n] {φ ψ σ σ' Z} {pr pr' : P → Graph.Pair n}
    {Φ : Summit.Generic.PullbackFormula (N := L) Z pr φ σ} {Ψ : Summit.Generic.PullbackFormula (N := L) Z pr' ψ σ'} {B : Option (Fin 2) → ℝ} {x y r : ℝ}
    (k : TestTriple X Φ Ψ z W u g t s τ (B (some 1) * cost d x * cost d x) (B (some 0) * cost d y * cost d y) (B none * cost d r * cost d y * cost d x)) (le : ∀ k, B k ≤ b) :
    TestTriple X Φ Ψ z W u g t s τ (b * cost d x * cost d x) (b * cost d y * cost d y) (b * cost d r * cost d y * cost d x) :=
  have := Transport.cost_twist_constant_pos d x; have := Transport.cost_twist_constant_pos d y; have := Transport.cost_twist_constant_pos d r
  ⟨k.supportCondition, k.sees, k.sums, full_le k.first (by grw [le]), full_le k.second (by grw [le]), full_le k.double (by grw [le])⟩

end
end LabelEstimates
end FormsAsCovers.Summit.Main
