import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.SlightDivisors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.TransportedSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.NarrowEquations

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Tests.Filtration
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {p q g h₁ h₂ : Deg H}

variable (X) in
structure AreClose (N D₁ D₂ : P → ℝ) : Prop where
  narrow : IsConvex N
  left : IsConvex D₁
  right : IsConvex D₂
  le : D₁ ≤ D₂
  pos : 0 < X.vol N
  vol : 2 * ((d + 1) * (X.vol (D₂ + N) - X.vol (D₁ + N))) < X.vol N

theorem AreClose.denominator {N D₁ D₂} (c : AreClose X N D₁ D₂) (Y : X.Over) :
    ∃ s ∈ Y.all.sec N, IsUnit s ∧ ∀ U, IsConvex U → ∀ V, V + (D₁ + N) ≤ U + D₂ → ∀ t ∈ Y.all.sec V, t * s ∈ Y.all.sec U :=
  (Infinity.True.Finite.exists_narrow (T := Y.tower) (X.exists_near c.narrow) (X.exists_near c.right) (X.exists_near (Divisors.add_mem c.left c.narrow)) c.pos
    (by rw [sup_of_le_left (add_le_add_left c.le N)]; exact c.vol)).imp fun _ ⟨m, u, k⟩ => ⟨m, u, fun U n => k U (X.exists_near n)⟩

theorem AreClose.loss_le (c : AreClose X g h₁ h₂) (dg : Dom (Y.all.rich H) p g) (d₂ : Dom (Y.all.rich H) p h₂) (de : Dom (Y.all.rich H) p (h₂ - h₁))
    (E : (Y.all.axes H).Mod R) : loss p (h₂ - h₁) (Y.all.of (h₂ - h₁) 1) E ≤ fractionCostConstant d * thin (injective Y H) p g E := by
  obtain ⟨s, m, u, k⟩ := c.denominator Y
  obtain ⟨x, deg, no⟩ := (Y.all.rich H).sections (g := h₂) c.right
  have := fractionCostConstant_nonneg (r := d)
  grw [← loss_le_thin (U := injective Y H) ⟨g, s, m, u, rfl⟩ (of_mem ..)]
  refine loss_le_of_divides (e := .of (Y.all.cen (h₂ - h₁) 1) (of_mem (h₂ - h₁) 1)) no (of_mem ..) de dg (fun i => ⟨deg i ▸ d₂, ?_⟩) E
  obtain ⟨t, n, e⟩ := exists_of (deg i ▸ (x i).mem)
  refine ⟨Y.all.of (h₁ + g) (t * s), by convert of_mem (F := Y.all) (h₁ + g) (t * s) using 2; rw [deg]; change g + h₂ - (h₂ - h₁) = _; abel, ?_⟩
  rw [← e, ← of_mul n m rfl]
  exact (of_mul (g' := h₂ - h₁) (k _ (Divisors.add_mem c.left c.narrow) _ (add_comm ..).le t n) (Y.all.one (sub_nonneg.2 c.le)) (by abel)).symm.trans (congrArg _ (mul_one _))

theorem AreClose.size_le (c : AreClose X g h₁ h₂) (dg : Dom (Y.all.rich H) p g) (d₂ : Dom (Y.all.rich H) p h₂) (de : Dom (Y.all.rich H) p (h₂ - h₁))
    (dq : Dom (Y.all.rich H) p (q + h₁)) (E : (Y.all.axes H).Mod R) :
    |size (q + h₂) E - size (q + h₁) E| ≤ hypersurfaceConstantCost d * fractionCostConstant d * thin (injective Y H) p g E := by
  have := hypersurfaceConstantCost_pos (r := d)
  grw [mul_assoc, ← c.loss_le dg d₂ de, show q + h₂ = q + h₁ + (h₂ - h₁) by abel]
  exact abs_size_sub_le (e := .of (Y.all.cen (h₂ - h₁) 1) (of_mem (h₂ - h₁) 1)) de dq E

end FormsAsCovers.Summit.Robustness.Hodge
