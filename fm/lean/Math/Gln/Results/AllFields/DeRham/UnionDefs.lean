import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Results.AllFields.DeRham.PeriodSheafDefs
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Statement

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits Function NumberField ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

section

variable {κ : Type} [Field κ] {Y E : Scheme.{0}}

def IsSmoothSet (g : Y ⟶ Spec (.of κ)) (T : Set Y) : Prop :=
  ∃ (Z : Scheme.{0}) (i : Z ⟶ Y) (d : ℕ), IsClosedImmersion i ∧ IsVariety d (i ≫ g) ∧ Set.range i = T

def IsUnion (f : E ⟶ Spec (.of κ)) : Prop := ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of κ)) (d : ℕ) (e : E ⟶ Y) (𝒯 : Set (Set Y)),
  IsVariety d g ∧ IsClosedImmersion e ∧ e ≫ g = f ∧ 𝒯.Finite ∧ InfClosed 𝒯 ∧ (∀ T ∈ 𝒯, IsSmoothSet g T) ∧ Set.range e = ⋃₀ 𝒯

def IsDouble (g : Y ⟶ Spec (.of κ)) (W : Y.Opens) (f : E ⟶ Spec (.of κ)) : Prop :=
  ∃ (W' : E.Opens) (e₀ : Y ⟶ E) (Z E' A : Scheme.{0}) (z : Z ⟶ Y) (c : E' ⟶ E) (e₁ : Y ⟶ E') (q : A ⟶ Z) (t : Fin 1 → Γ(A, ⊤)) (h : A ⟶ E') (s₀ s₁ : Z ⟶ A),
    IsClosedImmersion e₀ ∧ e₀ ≫ f = g ∧ (W' : Set E) ⊆ Set.range e₀ ∧ e₀ ⁻¹ᵁ W' = W ∧ IsClosedImmersion z ∧ Set.range z = (W : Set Y)ᶜ ∧
    IsClosedImmersion c ∧ Set.range c = (W' : Set E)ᶜ ∧ e₁ ≫ c ≫ f = g ∧ EtaleCohomologyTheory.IsAff q t ∧ h ≫ c ≫ f = q ≫ z ≫ g ∧ s₀ ≫ q = 𝟙 Z ∧ s₁ ≫ q = 𝟙 Z ∧
    s₀ ≫ h ≫ c = z ≫ e₀ ∧ s₁ ≫ h = z ≫ e₁

end

structure St_Stable : Prop where
  proj {κ : Type} [Field κ] {E : Scheme.{0}} (f : E ⟶ Spec (.of κ)) : IsUnion f → EtaleCohomologyTheory.IsProj f
  bc {κ κ' : Type} [Field κ] [Field κ'] {E E' : Scheme.{0}} (f : E ⟶ Spec (.of κ)) (a : κ →+* κ') (f' : E' ⟶ Spec (.of κ')) (j : E' ⟶ E) :
    IsPullback j f' f (UnitarySimilitudeShimura.spectrumMap₂ a) → IsUnion f → IsUnion f'
  restrict {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [FiniteDimensional K F] {E : Scheme.{0}} (f : E ⟶ Spec (.of F)) :
    IsUnion f → IsUnion (f ≫ Spec.map (CommRingCat.ofHom (algebraMap K F)))

def St_Fin : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] {E : Scheme.{0}} (f : E ⟶ Spec (.of κ)), IsUnion f → EtaleCohomologyTheory.AllFin ℓ E

attribute [local instance] MvPolynomial.gradedAlgebra in
def St_Model : Prop := ∀ (p : ℕ) [Fact p.Prime] {E : Scheme.{0}} (f : E ⟶ Spec (.of ℚ_[p])), IsUnion f →
  ∃ (N : ℕ) (E₀ : Scheme.{0}) (e : E₀ ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℤ_[p])) (j : E ⟶ E₀) (𝒯 : Set (Set _)),
    IsPullback j f (e ≫ ProjSpace.π ℤ_[p] N) (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap ℤ_[p] ℚ_[p])) ∧ IsStrata (ProjSpace.π ℤ_[p] N) 𝒯 ∧ Cuts (ProjSpace.π ℤ_[p] N) (⋃₀ 𝒯) e

def SimpleWeightsOverQp₂ : Prop := ∀ (p : ℕ) [Fact p.Prime] {E : Scheme.{0}} (f : E ⟶ Spec (.of ℚ_[p])), IsUnion f → ∀ i : ℕ,
  ∃ (r : ℕ) (ρ : PadicHodge.Γ p →* Matrix (Fin r) (Fin r) ℤ_[p])
    (b : Module.Basis (Fin r) ℚ_[p] ((EtaleCohomologyTheory.W p).H (UnitarySimilitudeShimura.bc f (algebraMap ℚ_[p] (PadicAlgCl p))) i)), Continuous ρ ∧
    (∀ g : PadicHodge.Γ p, LinearMap.toMatrix b b ((EtaleCohomologyTheory.W p).pull (UnitarySimilitudeShimura.galMap f (algebraMap ℚ_[p] (PadicAlgCl p)) (g : PadicAlgCl p →+* PadicAlgCl p)) i) =
      (ρ g).map (algebraMap ℤ_[p] ℚ_[p])) ∧
    ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k)

def St_Union : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] {E : Scheme.{0}} (f : E ⟶ Spec (.of k)), IsUnion f →
  ∀ (i : ℕ) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k), ∃ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)),
    IsCohomology f i ρ ∧ FontaineMazurTheory.IsDeRham (ρ.comp c.autCongr.symm.toMonoidHom)

def St_Double : Prop := ∀ (κ : Type) [Field κ] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of κ)) (Q) (W : Y.Opens), IsSmoothFamily Q g → IsCovered Q W →
  ∃ (E : Scheme.{0}) (f : E ⟶ Spec (.of κ)), IsUnion f ∧ IsDouble g W f

def St_Into : Prop := ∀ (k : CharactersWithLocalConditions.Fld) (ℓ : ℕ) [Fact ℓ.Prime] {Y E : Scheme.{0}} (g : Y ⟶ Spec (.of k)) [IsProper g] (W : Y.Opens) (f : E ⟶ Spec (.of k)),
  IsDouble g W f → ∀ i, (relative g W ℓ i).IsSubquotient (cohomology f ℓ i)

def St_Under : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (A B : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) {r s : ℕ}
  (τ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin s) (PadicAlgCl ℓ)) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k),
    A.IsSubquotient B → A.HasMatrix τ → B.HasMatrix ρ → FontaineMazurTheory.IsDeRham (ρ.comp c.autCongr.symm.toMonoidHom) → FontaineMazurTheory.IsDeRham (τ.comp c.autCongr.symm.toMonoidHom)

end MainClauses.ArithmeticGeometry.Mixed.Dr
