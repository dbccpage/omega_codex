import Gln.GaussianModel.SteinbergForms.Theta.OrdinaryConfigurations.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroupLaw

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Abelian MvPowerSeries Matrix
open Fintype (card)
open scoped ComplexOrder

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {τ : Scale}

variable (A) in
@[ext] structure Polarised where
  Λ : Submodule ℤ V
  [lattice : Λ.IsLattice ℚ]
  pol : Matrix ι ι ℂ
  posDef : pol.PosDef
  real : pol ∈ Submodule.span ℝ {H | A.Rational H}
  frame : Matrix ι ι Qbar
  injective : frame.mulVec.Injective
  weight : ι → ℝ
  weight_pos (i) : 0 < weight i

variable (A) in
def Monomials {κ : τ → Type} (Λ : Submodule ℤ V) (H : τ → Matrix ι ι ℂ) (F : ∀ i, κ i → V → MvPowerSeries ι Qbar) : Prop :=
  ∃ (s : Set (Matrix ι ι ℂ × (V → MvPowerSeries ι Qbar))) (C : ℝ), s.Finite ∧ (∀ x ∈ s, A.Ample Λ x.1 ∧ x.2 ∈ A.Θ Λ x.1) ∧
    ∀ᶠ i in τ.𝒰, ∀ u, ∃ m : Multiset _, (∀ x ∈ m, x ∈ s) ∧ m.card ≤ C * τ.N i ∧ (m.map Prod.fst).sum = H i ∧ (m.map Prod.snd).prod = F i u

namespace Polarised
attribute [instance] lattice
variable (y : Polarised A)

def ideal (ν : ℝ) : Submodule Qbar (MvPowerSeries ι Qbar) :=
  ⨅ (d : ι →₀ ℕ) (_ : Finsupp.weight y.weight d < ν), LinearMap.ker (coeff d ∘ₗ (Germ.ofMatrix y.frame).pull.toLinearMap)

theorem mem_ideal {ν f} : f ∈ y.ideal ν ↔ ∀ d : ι →₀ ℕ, Finsupp.weight y.weight d < ν → coeff d ((Germ.ofMatrix y.frame).pull f) = 0 := by simp [ideal]

def size : ℝ := A.vol y.Λ y.pol * ∏ i, y.weight i

@[simps] def scale (t : ℝ) : Polarised A :=
  { y with
    pol := Real.exp t • y.pol, posDef := y.posDef.smul (Real.exp_pos t), real := Submodule.smul_mem _ _ y.real
    weight i := y.weight i / Real.exp t, weight_pos i := div_pos (y.weight_pos i) (Real.exp_pos t) }

def axes (s : Set ι) : Submodule ℂ (ι → ℂ) := .span ℂ ((y.frame.map toC).col '' s)

structure Round (C : ℝ) : Prop where
  size_le : y.size ≤ C
  le_size : 1 ≤ C * y.size
  exists_long : ∃ (long : Set ι) (l s : ℝ), l ≤ s ∧ (∀ i ∈ long, y.weight i = l) ∧ (∀ i ∉ long, y.weight i = s) ∧ ∀ a ∈ y.Λ, a ≠ 0 →
    Submodule.span ℚ {b ∈ y.Λ | ∃ u : Matrix ι ι ℂ, u *ᵥ A.emb a = A.emb b ∧ (∀ z ∈ y.axes long, u *ᵥ z ∈ y.axes long) ∧
      ∀ z, (herm y.pol (u *ᵥ z) (u *ᵥ z)).re ≤ C * (herm y.pol z z).re} = ⊤

variable (τ) in
structure Basis (w : ℝ) where
  dim : τ → ℕ
  cls : τ → Matrix ι ι ℂ
  sec (i) : Fin (dim i) → V → MvPowerSeries ι Qbar
  tendsto_cls : Tendsto (fun i => (τ.N i : ℝ)⁻¹ • cls i) τ.𝒰 (𝓝 (w • y.pol))
  tendsto_dim : Tendsto (fun i => (dim i / τ.N i ^ card ι : ℝ)) τ.𝒰 (𝓝 (w ^ card ι * A.vol y.Λ y.pol))
  monomials : Monomials A y.Λ cls sec
  indep : ∀ᶠ i in τ.𝒰, LinearIndependent Qbar (sec i)

variable {y} {w : ℝ} {L : Lin} [World L] (W : AllFields τ L) (γ : Qbar →+* Qbar)

def Basis.ker (b : y.Basis τ w) (a : V × ℝ) (i : τ) : Submodule Qbar (Fin (b.dim i) → Qbar) :=
  (y.ideal (a.2 * τ.N i)).comap (Fintype.linearCombination Qbar fun u => b.sec i u a.1)

open Classical in
variable (y) in
@[irreducible] def family : Family L V := fun w =>
  if h : ∃ (b : y.Basis τ w) (R : Chart fun i => Fin (b.dim i)), IsFull W R then .ofSubspaces W γ h.choose_spec.choose h.choose.ker
  else ⟨∅, Set.countable_empty, fun _ => ⊤, fun _ => Class.top _⟩

end Polarised
end SteinbergForms.Theta
