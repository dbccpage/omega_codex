import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.Statement

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties GeneralLinearForms.MainStatements₂ MvPolynomial

namespace MainClauses.ArithmeticGeometry.Hodge

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def polynomialGradientAt (x : ι → Ω) (F : MvPolynomial ι k) : ι → Ω := fun j => aeval x (pderiv j F)

def Jacobian (S : Set (MvPolynomial ι k)) (c : ℕ) (x : ι → Ω) : Prop :=
  ∃ f : Fin c → MvPolynomial ι k, (∀ i, f i ∈ S) ∧ LinearIndependent Ω (fun i => polynomialGradientAt x (f i)) ∧
    ∀ g ∈ S, ∃ u, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f)

end

def St_conormal : Prop := ∀ (k A Ω : Type) [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω] (N d : ℕ) (u : Fin N → A) (ψ : A →ₐ[k] Ω),
  Function.Surjective (aeval u : MvPolynomial (Fin N) k →ₐ[k] A) → RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap k A) →
  Module.finrank Ω (Submodule.span Ω (polynomialGradientAt (fun l => ψ (u l)) '' {F : MvPolynomial (Fin N) k | aeval u F = 0})) + d = N ∧
  ∀ T : Set (MvPolynomial (Fin N) k), (∀ F ∈ T, aeval u F = 0) →
    (∀ G : MvPolynomial (Fin N) k, aeval u G = 0 → polynomialGradientAt (fun l => ψ (u l)) G ∈ Submodule.span Ω (polynomialGradientAt (fun l => ψ (u l)) '' T)) →
    ∀ G : MvPolynomial (Fin N) k, aeval u G = 0 → ∃ w, aeval (fun l => ψ (u l)) w ≠ 0 ∧ w * G ∈ Ideal.span T

def Homogeneous : Prop := ∀ (k A Ω : Type) [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω] (n d : ℕ) (u : Fin (n + 1) → A) (ψ : A →ₐ[k] Ω)
  (i : Fin (n + 1)) (x : Fin (n + 1) → Ω) (S : Set (MvPolynomial (Fin (n + 1)) k)),
  Function.Surjective (aeval u : MvPolynomial (Fin (n + 1)) k →ₐ[k] A) → RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap k A) →
  u i = 1 → x i ≠ 0 → (∀ l, ψ (u l) * x i = x l) → (∀ F ∈ S, (∃ m, F.IsHomogeneous m) ∧ aeval u F = 0) →
  (∀ (F : MvPolynomial (Fin (n + 1)) k) (m : ℕ), F.IsHomogeneous m → aeval u F = 0 → ∃ (a : k) (M : ℕ), a ≠ 0 ∧ C a * X i ^ M * F ∈ S) →
  ∃ c, n = d + c ∧ Jacobian S c x

def St_homogeneous : Prop := St_conormal → Homogeneous

def St_charts : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (n : ℕ) (e : X ⟶ Space R n) [IsClosedImmersion e] (i : Fin (n + 1)),
  ∃ (A : CommRingCat.{0}) (ρ : R →+* A) (j : Spec A ⟶ X) (u : Fin (n + 1) → A), IsOpenImmersion j ∧
    (j ≫ e) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ) ∧ HasCoords (j ≫ e) u ∧ u i = 1 ∧ Function.Surjective (eval₂Hom ρ u) ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ X) (a : Fin (n + 1) → B), HasCoords (g ≫ e) a → IsUnit (a i) →
      ∃ ψ : A ⟶ B, g = Spec.map ψ ≫ j ∧ ∀ l, ψ.hom (u l) * a i = a l

def St_points : Prop := ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (n : ℕ) (e : Y ⟶ Space R n) [IsClosedImmersion e] (S : Set (MvPolynomial (Fin (n + 1)) R)),
  (∀ F ∈ S, ∃ m, 0 < m ∧ F.IsHomogeneous m) →
  (∀ z, z ∈ Set.range e ↔ ∀ F ∈ S, z ∉ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) R) F) → ∀ (K : Type) [Field K] (φ : R →+* K),
    cone e φ = {x | x ≠ 0 ∧ ∀ F ∈ S, eval₂ φ x F = 0} ∧
    Nat.card (Points (e ≫ Space.π R n) φ) = {x : Projectivization K (Fin (n + 1) → K) | ∀ F ∈ S, eval₂ φ x.rep F = 0}.ncard

def Equations : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (n d : ℕ) (e : X ⟶ Space k n) [IsClosedImmersion e]
  [SmoothOfRelativeDimension d (e ≫ Space.π k n)], ∃ (d' c : ℕ) (S : Set (MvPolynomial (Fin (n + 1)) (𝓞 k))), n = d' + c ∧
    SmoothOfRelativeDimension d' (e ≫ Space.π k n) ∧ (∀ F ∈ S, ∃ m, F.IsHomogeneous m) ∧
    (∀ (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (n + 1) → Ω), x ≠ 0 → (∀ F ∈ map (algebraMap (𝓞 k) k) '' S, aeval x F = 0) →
      Jacobian (map (algebraMap (𝓞 k) k) '' S) c x) ∧
    (∀ (Ω : Type) [Field Ω] (τ : k →+* Ω), cone e τ = {x | x ≠ 0 ∧ ∀ F ∈ S, eval₂ (τ.comp (algebraMap (𝓞 k) k)) x F = 0}) ∧
    ∃ (Y : Scheme.{0}) (e₀ : Y ⟶ Space (𝓞 k) n), (IsClosedImmersion e₀ ∧ ∃ p : X ⟶ Y,
      IsPullback p (e ≫ Space.π k n) (e₀ ≫ Space.π (𝓞 k) n) (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 k) k)))) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 k →+* K),
      Nat.card (Points (e₀ ≫ Space.π (𝓞 k) n) φ) = {x : Projectivization K (Fin (n + 1) → K) | ∀ F ∈ S, eval₂ φ x.rep F = 0}.ncard

def St_equations : Prop := Homogeneous → St_charts → St_points → Equations

def St_vanish : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) k)) (Z : Set (Fin (d + c + 1) → ℂ)),
  (∀ F ∈ S, ∃ m, F.IsHomogeneous m) → (∀ x ∈ Z, x ≠ 0 ∧ (∀ F ∈ S, aeval x F = 0) ∧ Jacobian S c x) →
  ∀ j, 2 * d < j → DeRham.cohomology Z j = ⊥ ∧ ∀ a, DeRham.piece Z j a = ⊥

end MainClauses.ArithmeticGeometry.Hodge
