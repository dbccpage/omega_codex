import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Independence

namespace GaussianFoundations.Laurent.Companion

structure IsFactor {R : Type} [Ring R] [Norm R] (A : Set R) : Prop where
  regular : ∀ x ∈ A, ∃ y ∈ A, x * y * x = x
  parts : ∀ f ∈ A, f * f = f → ∀ r, 0 ≤ r → r ≤ ‖f‖ → ∃ e ∈ A, e * e = e ∧ f * e = e ∧ e * f = e ∧ ‖e‖ = r
  alike : ∀ e ∈ A, ∀ f ∈ A, e * e = e → f * f = f → ‖e‖ = ‖f‖ → ∃ a ∈ A, ∃ b ∈ A, a * b = e ∧ b * a = f

class IsUniverse (R : Type) extends Norm R, Ring R, MetricSpace R, MulSemiringAction Sym R where
  dist_eq (x y : R) : dist x y = ‖-x + y‖
  rank_one : ‖(1 : R)‖ = 1
  le_left (x y : R) : ‖x * y‖ ≤ ‖x‖
  le_right (x y : R) : ‖x * y‖ ≤ ‖y‖
  additive {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → ‖e + f‖ = ‖e‖ + ‖f‖
  complete : CompleteSpace R
  factor : IsFactor (.univ : Set R)
  dense : Dense {x : R | ∃ I : Set Site, I.Finite ∧ Lies I x}
  commute {x y : R} : x ⫫ y → x * y = y * x
  factor_on {I : Set Site} : I.Countable → I.Nonempty → IsFactor {x : R | Lies I x}
  centre {I : Set Site} (x : R) : I.Countable → I.Nonempty → ((Lies I x ∧ ∀ y : R, Lies I y → x * y = y * x) ↔ ∀ y, x * y = y * x)
  subspaces {I : Set Site} (x : R) : I.Countable → I.Nonempty → (∀ g : Sym, (∀ s ∈ I, g s = s) → x ∣ g • x) → ∃ y : R, Lies I y ∧ x ∣ y ∧ y ∣ x
  swap (i j : Site) (s : Finset R) : ∀ ε > 0, ∃ θ : R, IsUnit θ ∧ Lies {i, j} θ ∧ ∀ x ∈ s, ‖θ * x - Equiv.swap i j • x * θ‖ < ε

structure Universe (K : Type) [Field K] where
  (R Ω : Type)
  [isUniverse : IsUniverse R]
  [field : Field Ω]
  [algClosed : IsAlgClosed Ω]
  [algebra : Algebra Ω R]
  base : K →+* Ω
  scalars (x : R) : x ∈ Set.range (algebraMap Ω R) ↔ ∀ g : Sym, g • x = x

attribute [instance] Universe.isUniverse Universe.field Universe.algClosed Universe.algebra

def Universe.Within {K : Type} [Field K] (U U' : Universe K) : Prop := ∃ φ : U.R →+* U'.R,
  (∀ (g : Sym) x, φ (g • x) = g • φ x) ∧ ∀ c, φ (algebraMap _ _ (U.base c)) = algebraMap _ _ (U'.base c)

end GaussianFoundations.Laurent.Companion
