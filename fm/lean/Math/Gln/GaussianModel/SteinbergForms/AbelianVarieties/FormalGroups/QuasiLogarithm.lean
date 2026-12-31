import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries NumberField
open scoped NNReal

variable {V ι κ M σ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]

def QPlace.Bounded (P : QPlace) (f : MvPowerSeries σ Qbar) : Prop := ∃ C, ∀ d, P.v (coeff d f) ≤ C

namespace Torus.Power
variable {A : Torus V ι} (α : A.Power κ M) (φ : Qbar →+* Qbar) {Λ : Submodule ℤ V} {P : QPlace}

def quasi (p : ℕ) (θ : (M →+* Qbar) → ℕ → Qbar) (τ : M →+* Qbar) (k : κ) : MvPowerSeries ι Qbar :=
  α.series φ p (fun σ j => θ σ j / p ^ α.steps φ σ j) τ k

open Classical in
structure Quasi (X : Model A Λ P) (b : κ → V) (θ : (M →+* Qbar) → ℕ → Qbar) (Ω : (M →+* Qbar) → Qbar) : Prop where
  unit (σ : M →+* Qbar) (j : ℕ) : P.v (θ σ j) = 1
  field : ∃ s : Finset Qbar, ∀ σ j, θ σ j ∈ Subfield.closure (s : Set Qbar)
  ne_zero (σ : M →+* Qbar) : Ω σ ≠ 0
  log (i : ι) : X.log i = Ω (α.type i) • ∑ k, α.coord (b k) i • α.quasi φ P.p θ (α.type i) k
  add (τ : M →+* Qbar) (k : κ) : P.Bounded ((X.law.add.map P.ring.subtype).pull (α.quasi φ P.p θ τ k) -
    (Germ.proj .inl).pull (α.quasi φ P.p θ τ k) - (Germ.proj .inr).pull (α.quasi φ P.p θ τ k))
  congr {σ : Type} (ψ χ : Germ σ ι P.ring) : ψ.map P.res = χ.map P.res → ∀ τ k,
    P.Bounded ((ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k) - (χ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k))
  act (u : A.Hom A) (g : Matrix κ κ M) (ψ : Germ ι ι P.ring) : (∀ x, Commute (α.act x) u.map) → (∀ l, u.map (b l) = ∑ k, α.act (g k l) (b k)) →
    X.Lifts X u.mat ψ → ∀ τ k, P.Bounded ((ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k) - ∑ l, τ (g k l) • α.quasi φ P.p θ τ l)
  stable (e : Qbar →+* PadicAlgCl P.p) (ψ : Germ ι ι P.ring) : (∀ x, ‖e x‖ ≤ 1 ↔ P.v x ≤ 1) →
    (X.law.map P.res).IsHom (X.law.map P.res) (ψ.map P.res) → (∃ r > 0, ∀ i d, P.res (coeff d (ψ i)) ^ P.p ^ r = P.res (coeff d (ψ i))) →
    ∃ a : (M →+* Qbar) → κ → (M →+* Qbar) → κ → PadicAlgCl P.p,
    (∀ τ k σ l, ‖a (φ.comp τ) k (φ.comp σ) l‖ * P.p ^ α.steps φ σ 1 = ‖a τ k σ l‖ * P.p ^ α.steps φ τ 1) ∧ ∀ τ k, ∃ C : ℝ, ∀ d,
      ‖e (coeff d ((ψ.map P.ring.subtype).pull (α.quasi φ P.p θ τ k))) - ∑ σ, ∑ l, a τ k σ l * e (coeff d (α.quasi φ P.p θ σ l))‖ ≤ C
  frobenius : ∃ π s ψ, α.IsFrobenius X π s ∧ (∀ σ : M →+* Qbar, turn φ s σ = σ) ∧ X.Lifts X (.diagonal fun i => α.type i π) ψ ∧
    ∀ i d, P.v (coeff d (ψ i - MvPowerSeries.X i ^ P.p ^ s)).1 ≤ P.v P.p

end Torus.Power
end SteinbergForms.Abelian
