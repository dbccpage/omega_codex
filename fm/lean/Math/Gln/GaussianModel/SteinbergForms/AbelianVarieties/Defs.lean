import Mathlib

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix
open scoped ComplexOrder

abbrev Qbar := AlgebraicClosure ℚ

@[irreducible] def toC : Qbar →+* ℂ := (@IsAlgClosed.lift ℂ _ _ ℚ _ _ Qbar _ _ (AlgebraicClosure.instAlgebra ℚ) _ _ _ (AlgebraicClosure.isAlgebraic ℚ)).toRingHom

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ]

def herm (H : Matrix ι ι ℂ) (z w : ι → ℂ) : ℂ := star w ⬝ᵥ H *ᵥ z

@[simps] def shift (H : Matrix ι ι ℂ) (a : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] (ι → ℂ) → ℂ where
  toFun f z := Complex.exp (-Real.pi * (herm H z a + herm H a a / 2)) * f (z + a)
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

def HasTaylor (f : (ι → ℂ) → ℂ) (F : MvPowerSeries ι ℂ) : Prop := ∀ z, HasSum (fun d : ι →₀ ℕ => coeff d F * ∏ i, z i ^ d i) (f z)

def taylor (f : (ι → ℂ) → ℂ) : MvPowerSeries ι ℂ := Classical.epsilon (HasTaylor f)

def linear {R : Type*} [CommRing R] (P : Matrix κ ι R) (k : κ) : MvPowerSeries ι R := ∑ i, P k i • X i

def jacobian {R : Type*} [CommRing R] (ψ : κ → MvPowerSeries ι R) : Matrix κ ι R := .of fun k i => coeff (.single i 1) (ψ k)

def OverNumberField (F : MvPowerSeries ι Qbar) : Prop := ∃ s : Finset Qbar, ∀ d, coeff d F ∈ Subfield.closure (s : Set Qbar)

structure Eisenstein (F : MvPowerSeries ι Qbar) : Prop where
  field : OverNumberField F
  integral : ∃ N : ℕ, 0 < N ∧ ∀ d, IsIntegral ℤ ((N : Qbar) ^ (d.degree + 1) * coeff d F)
  bounded : ∃ C : ℝ, ∀ (e : Qbar →+* ℂ) d, ‖e (coeff d F)‖ ≤ C ^ (d.degree + 1)

variable (V ι) in
structure Torus where
  emb : V →ₗ[ℚ] ι → ℂ
  finite : FiniteDimensional ℚ V
  finrank_eq : Module.finrank ℚ V = 2 * Fintype.card ι
  span_eq : Submodule.span ℝ (Set.range emb) = ⊤

namespace Torus
variable (A : Torus V ι) (B : Torus W κ) (Λ : Submodule ℤ V) (H : Matrix ι ι ℂ)

def form (a b : V) : ℝ := (herm H (A.emb a) (A.emb b)).im

structure Rational : Prop where
  isHermitian : H.IsHermitian
  rat (a b) : ∃ q : ℚ, A.form H a b = q

def Divisible (d : ℕ) : Prop := ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ k : ℤ, A.form H a b = d * k

structure Ample : Prop where
  posDef : H.PosDef
  divisible : A.Divisible Λ H 24

def covol : ℝ := ZLattice.covolume (Λ.map (A.emb.restrictScalars ℤ))

open Classical in
def vol : ℝ := A.covol Λ * H.det.re

def theta : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ ∀ a ∈ Λ, shift H (A.emb a) f = f}
  zero_mem' := ⟨differentiable_const _, fun _ _ => map_zero _⟩
  add_mem' f g := ⟨f.1.add g.1, fun a h => by rw [map_add, f.2 a h, g.2 a h]⟩
  smul_mem' c _ f := ⟨f.1.const_smul c, fun a h => by rw [map_smul, f.2 a h]⟩

def jet (f : (ι → ℂ) → ℂ) (a : V) : MvPowerSeries ι ℂ := taylor (shift H (A.emb a) f)

def IsJet (f : (ι → ℂ) → ℂ) (F : V → MvPowerSeries ι Qbar) : Prop := ∀ a, MvPowerSeries.map toC (F a) = A.jet H f a

def Θ : Submodule Qbar (V → MvPowerSeries ι Qbar) := .span Qbar {F | ∃ f ∈ A.theta Λ H, A.IsJet H f F}

class HasCM : Prop where
  exists_end : ∃ (u : V →ₗ[ℚ] V) (χ : ι → ℂ), (∀ a i, A.emb (u a) i = χ i * A.emb a i) ∧ Function.Injective (Sum.elim χ (star χ))
  exists_class : ∃ H : Matrix ι ι ℂ, H.IsDiag ∧ H.PosDef ∧ A.Rational H

class Algebraic : Prop extends A.HasCM where
  span_jet (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] {H} : A.Ample Λ H → A.theta Λ H ≤ .span ℂ {f ∈ A.theta Λ H | ∃ F, A.IsJet H f F}

structure Hom where
  map : V →ₗ[ℚ] W
  mat : Matrix κ ι Qbar
  emb_map (a) : B.emb (map a) = mat.map toC *ᵥ A.emb a

variable {A B} in
def Hom.cls (φ : A.Hom B) (H : Matrix κ κ ℂ) : Matrix ι ι ℂ := (φ.mat.map toC)ᴴ * H * φ.mat.map toC

variable {A B} in
def Hom.pull (φ : A.Hom B) (F : W → MvPowerSeries κ Qbar) (a : V) : MvPowerSeries ι Qbar := subst (linear φ.mat) (F (φ.map a))

structure Action (M : Type) [Field M] where
  act : M →+* Module.End ℚ V
  type : ι → M →+* Qbar
  emb_act (x a i) : A.emb (act x a) i = toC (type i x) * A.emb a i

structure Conjugate (σ : Qbar →+* Qbar) (B : Torus W ι) (Λ' : Submodule ℤ W) where
  addr : (V ⧸ Λ) ≃+ (W ⧸ Λ')
  cls : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ
  ample {H : Matrix ι ι ℂ} : A.Ample Λ H → B.Ample Λ' (cls H)
  bijective : Function.Bijective cls
  of_ample {H : Matrix ι ι ℂ} : B.Ample Λ' (cls H) → A.Ample Λ H
  vol_eq {H : Matrix ι ι ℂ} : A.Ample Λ H → B.vol Λ' (cls H) = A.vol Λ H
  const : Matrix ι ι ℂ → V → W → Qbar
  const_pow (H a b) : ∃ k : ℕ, 0 < k ∧ const H a b ^ k = 1
  const_eq_one {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ a b, (∀ x ∈ Λ, ∃ k : ℤ, A.form H a x = 2 * k) → const H a b = 1
  const_add {H H' : Matrix ι ι ℂ} : A.Ample Λ H → A.Ample Λ H' → ∀ a b, const (H + H') a b = const H a b * const H' a b
  const_tame {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ (a b) (k : ℕ), k • a ∈ Λ → const H a b ^ k = 1
  exists_section {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ F ∈ A.Θ Λ H, ∃ G ∈ B.Θ Λ' (cls H),
    ∀ a b, addr (Λ.mkQ a) = Λ'.mkQ b → G b = const H a b • MvPowerSeries.map σ (F a)
  exists_section' {H : Matrix ι ι ℂ} : A.Ample Λ H → ∀ G ∈ B.Θ Λ' (cls H), ∃ F ∈ A.Θ Λ H,
    ∀ a b, addr (Λ.mkQ a) = Λ'.mkQ b → G b = const H a b • MvPowerSeries.map σ (F a)

end Torus
end SteinbergForms.Abelian
