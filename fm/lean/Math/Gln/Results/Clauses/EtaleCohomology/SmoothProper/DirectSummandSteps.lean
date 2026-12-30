import Gln.Results.Clauses.EtaleCohomology.Mixed.GeometricSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits EtaleCohomologyTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

def St_Cover : Prop := ∀ (K : Type) [Field K] [CharZero K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (d : ℕ), SmoothOfRelativeDimension d f → IsProper f →
  ∃ (Y : Scheme.{0}) (π : Y ⟶ X) (W : X.Opens), IsVariety d (π ≫ f) ∧ IsModif f d π W

def St_Extend : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {X Y : Scheme.{0}} (f : X ⟶ Spec (.of K)) (d : ℕ) (π : Y ⟶ X) (W),
  IsModif f d π W → ∃ W', IsModif (X := UnitarySimilitudeShimura.bc f (algebraMap K Ω)) (pullback.snd _ _) d (UnitarySimilitudeShimura.bcMap (f := π ≫ f) _ π rfl) W'

def IsRetraction {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (π : Y ⟶ X) (M : ModuleCat.{0} Λ) (i : ℕ) (r : ConstantSheafCohomology Y M i →+ ConstantSheafCohomology X M i) : Prop :=
  (∀ x, r (ConstantSheafCohomology.pull π M i x) = x) ∧ ∀ (γ : X ⟶ X) (δ : Y ⟶ Y), IsIso γ → IsIso δ → δ ≫ π = π ≫ γ → ∀ y, r (ConstantSheafCohomology.pull δ M i y) = ConstantSheafCohomology.pull γ M i (r y)

def St_Unique : Prop := ∀ (Λ : Type) [CommRing Λ] {l n : ℕ} [Coef Λ l n] (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X Y : Scheme.{0}} [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f] (π : Y ⟶ X) (W), IsModif f d π W →
    ∀ i, ∃ r, IsRetraction π (ModuleCat.of Λ Λ) i r

def St_Level : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : Type) [Field κ] [IsAlgClosed κ], (ℓ : κ) ≠ 0 →
  ∀ {X Y : Scheme.{0}} [IsQuasiCompactSeparated X] (f : X ⟶ Sp κ) (d : ℕ) [SmoothOfRelativeDimension d f] (π : Y ⟶ X) (W), IsModif f d π W →
    ∀ i n, ∃ r, IsRetraction π (Zn ℓ n) i r

def St_Limit : Prop := ∀ (G : Type) (ℓ : ℕ) [Fact ℓ.Prime] (A B : Tower G ℓ) (u), A.IsHom B u → B.IsFinite → Module.Finite ℤ_[ℓ] B.lim →
  (∀ n, ∃ r : B.M n →+ A.M n, (∀ x, r (u n x) = x) ∧ ∀ g y, r (B.act g n y) = A.act g n (r y)) →
  ∃ t : B.space.V →ₗ[ℚ_[ℓ]] A.space.V, B.space.IsMap A.space t ∧ t ∘ₗ A.spaceMap B u = .id

def space {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) : OperatorSpace Gal(Ω/K) ℚ_[ℓ] :=
  ⟨(EtaleCohomologyTheory.W ℓ).H (UnitarySimilitudeShimura.bc f (algebraMap K Ω)) i, fun g => (EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.galMap f (algebraMap K Ω) (g : Ω →+* Ω)) i⟩

def St_Retract : Prop := ∀ (K : Type) [Field K] [CharZero K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (d : ℕ), SmoothOfRelativeDimension d f → IsProper f →
  ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of K)), IsVariety d g ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    ∃ s t, (space Ω f ℓ i).IsMap (space Ω g ℓ i) s ∧ (space Ω g ℓ i).IsMap (space Ω f ℓ i) t ∧ t ∘ₗ s = .id

def IsSummand {G E : Type} [Group G] [Field E] {r r' : ℕ} (ρ : G →* GL (Fin r) E) (ρ' : G →* GL (Fin r') E) : Prop :=
  ∃ (S : Matrix (Fin r') (Fin r) E) (T : Matrix (Fin r) (Fin r') E), T * S = 1 ∧ ∀ g, (ρ' g).val * S = S * (ρ g).val ∧ T * (ρ' g).val = (ρ g).val * T

def St_Summand : Prop := ∀ (K : Type) [Field K] [CharZero K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (d : ℕ), SmoothOfRelativeDimension d f → IsProper f →
  ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of K)), IsVariety d g ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (ℓ : ℕ) [Fact ℓ.Prime] (i r' : ℕ)
    (ρ' : Gal(Ω/K) →* GL (Fin r') (PadicAlgCl ℓ)), IsCohomology g i ρ' → (∃ (r : ℕ) (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ) ∧
      ∀ (r : ℕ) (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → IsSummand ρ ρ'

end MainClauses.ArithmeticGeometry.Proper
