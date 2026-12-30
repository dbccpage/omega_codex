import Mathlib

open AlgebraicGeometry AlgebraicTopology CategoryTheory

universe u
noncomputable section
namespace Weil

def Numbers {F : Type u} [Field F] (X : Over (Spec (.of F))) (d : ℕ) (A : ℕ → Multiset ℂ) : Prop :=
  A 0 = {1} ∧
    (∀ i ≤ 2 * d, A (2 * d - i) = (A i).map (Nat.card F ^ d / · : ℂ → ℂ) ∧
      (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
      ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
    ∀ (E : Type _) [Field E] [Algebra F E] [FiniteDimensional F E],
      Nat.card (.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
      ∑ i ∈ Finset.Iic (2 * d), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum

attribute [local instance] MvPolynomial.gradedAlgebra in
def IsProjective {R : Type u} [CommRing R] (X : Over (Spec (.of R))) : Prop :=
  ∃ (N : ℕ) (i : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)),
    IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = X.hom

variable {R : Subring ℂ} (Y : Over (Spec (.of R)))

def ComplexPoints : Type := .mk (Spec.map (CommRingCat.ofHom R.subtype)) ⟶ Y

instance : TopologicalSpace (ComplexPoints Y) := .generateFrom
  {W | ∃ (U : Y.left.Opens) (s : Γ(Y.left, U)) (V : Set ℂ), IsOpen V ∧
    W = {y | ∃ h : ⊤ ≤ y.left ⁻¹ᵁ U, (Scheme.ΓSpecIso (.of ℂ)).hom (y.left.appLE U ⊤ h s) ∈ V}}

def betti (M : Type) [TopologicalSpace M] (i : ℕ) : Cardinal :=
  Module.rank ℚ (((singularHomologyFunctor (ModuleCat ℚ) i).obj (.of ℚ ℚ)).obj (.of M))

end Weil
open Weil

def WeilCore : Prop :=
  ∀ (F : Type u) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom], ∃ A, Numbers X d A

def WeilCoreProjective : Prop :=
  ∀ (F : Type u) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] (_ : IsProjective X)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom], ∃ A, Numbers X d A

def WeilBetti : Prop :=
  ∀ (F : Type) [Finite F] [Field F] (R : Subring ℂ) [IsDedekindDomain R] (φ : R →+* F)
    (Y : Over (Spec (.of R))) [GeometricallyIrreducible Y.hom] (_ : IsProjective Y)
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom],
    ∃ A, Numbers ((Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj Y) d A ∧
      ∀ i ≤ 2 * d, betti (ComplexPoints Y) i = (A i).card

def WeilConjectures : Prop := WeilCore.{u} ∧ WeilBetti
