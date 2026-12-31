import Mathlib
import Gln.ZilberPink.SiegelEffective.RegularZeros.AreaFormula
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainBound.Part02
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ChainLinear

set_option autoImplicit false

namespace SiegelEffective.AV

open ModularCurvesEffective.K ModularCurvesEffective.K.KhovanskiiArcs ModularCurvesEffective.K.ChainPolynomialAlgebra ModularCurvesEffective.K.ChainPolynomialLift Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ κ0 μ ι : Type} [Fintype κ] [Fintype κ0] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem fd_row {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem polV_pi {X : Type} {C : KhovanskiiChain X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, Pol C d fun x => F x i) : IsChainPolynomialMap C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (pol_sum Finset.univ fun i => chainPolynomial_const_mul (h i) _)

theorem contDiffOn_sumElim {H : X → κ0 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem fd_elim {H : X → κ0 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [fd_row (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(fd_row h ζ i).symm, (fd_row h' ζ i).symm]

structure IsTameFirstIntegral (C : KhovanskiiChain X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  fi : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, IsChainPolynomialMap C M fun x => m x (fderiv ℝ l x (ξ x e))
  pol : ∀ j, Pol C M (ψ j)
  bd : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end SiegelEffective.AV
