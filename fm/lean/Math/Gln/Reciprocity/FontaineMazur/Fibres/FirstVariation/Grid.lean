import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Window
import Gln.Reciprocity.FontaineMazur.Fibres.AvoidingDivisor

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) (S : Bundle Λ) {W Q : Bundle Λ}

structure Block (C : ℕ) (γ b ε Γ x₀ y v v' : ℝ) (z z' : Marking K W) (w : K → RealFiltration W.Sub)
    (G : ℕ → ℝ) : Prop where
  windows : HasWindows V S C γ
  one_le : 1 ≤ C
  scale_pos : 0 < b
  pos : 0 < ε
  exists_nat : ∃ q : ℕ, q * ε = 1
  small : C * ε ≤ 1 / 100
  le_conductor : C * (γ - log (ε ^ 5)) ≤ Γ
  conductor_le : Γ * ε ≤ 1
  nonpos : y ≤ 0
  eq_zero : ∀ u ∈ Set.Ioc (y - ε ^ 2) y, z u = 0
  eq_mark : ∀ u ∈ Set.Ioc (y - ε ^ 2) y, z' u = w
  eq_original : ∀ u ∉ Set.Ioc (y - ε ^ 2) y, z' u = z u
  setup : ∃ centres new : Finset ℝ, (∀ c ∈ centres, c ∉ Set.Ioc (y - ε ^ 2) y) ∧
    (∀ c ∈ new, c ∈ Set.Ioc (y - ε ^ 2) y) ∧ ε ^ 5 * #new ≤ ε ^ 2 ∧
    ∀ J : Jets V S b (ε ^ 5) Γ 1, (∀ u ∈ J.cells, x₀ ≤ u) → Setup J z centres x₀ ∧ Setup J z' (centres ∪ new) x₀
  abs_mean_energy_sub_le : ∀ x ≥ x₀, |𝔼 κ, energy (eta V b z x κ) - v| ≤ ε ^ 3
  energy_new : ∀ x ≥ x₀, |𝔼 κ, energy (eta V b z' x κ) - v'| ≤ ε ^ 3
  good : ∀ p ∈ bad, log p < x₀
  primes : ∀ a ≥ x₀, ∀ c ≥ a, |∑ p ∈ primesIn a c, log p / p - (c - a)| ≤ ε ^ 3
  gain : ∀ x ≥ x₀, ∀ p : ℕ, p.Prime → x - log p ∈ Set.Ioc (y - ε ^ 2) y →
    |meanPairing V p (b * exp x / p) (fun κ => (eta V b z x κ).translate 1) w - G p| ≤ ε

end FontaineMazurTheory.Fibres
