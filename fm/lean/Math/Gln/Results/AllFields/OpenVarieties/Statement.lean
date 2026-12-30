import Gln.Results.Clauses.EtaleCohomology.Mixed.Defs
import Gln.Results.AllFields.Purity.Statement
import Gln.Results.AllFields.ProperMotives.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace Tower RelativeEtaleCohomology₂ IsSeparatedOfFiniteType)
open Purity (Data Belongs IsPureSystem)

section

variable {F : Type} [Field F] {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def tower : Tower Gal(AlgebraicClosure F/F) ℓ where
  M n := .of ℤ_[ℓ] (RelativeEtaleCohomology₂ ((Limits.pullback.fst f _ : UnitarySimilitudeShimura.bc f (algebraMap F (AlgebraicClosure F)) ⟶ X) ⁻¹ᵁ U) (EtaleCohomologyTheory.Zn ℓ n) i)
  red h := RelativeEtaleCohomology₂.map _ (EtaleCohomologyTheory.Zn.r h) i
  act g n := RelativeEtaleCohomology₂.pull (UnitarySimilitudeShimura.galMap f (algebraMap F (AlgebraicClosure F)) (g : AlgebraicClosure F →+* AlgebraicClosure F)) _ _ (EtaleCohomologyTheory.Zn ℓ n) i

def cohomology : OperatorSpace Gal(AlgebraicClosure F/F) ℚ_[ℓ] := (tower f U ℓ i).space

variable [NumberField F] {ℓ} {n : ℕ}

def IsPureSpace (ι : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ) (T : OperatorSpace Gal(AlgebraicClosure F/F) ℚ_[ℓ]) : Prop :=
  ∃ (r : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), T.HasMatrix τ ∧ Field.IsPure ι τ w

def InRange (d : ℕ) (Z : Data F n) : Prop :=
  (∀ τ, ∀ p ∈ Z.D.hodge τ, max 0 (i - d : ℤ) ≤ p ∧ p ≤ min (i : ℤ) d) ∧ max 0 (2 * i - 2 * d : ℤ) ≤ Z.w ∧ Z.w ≤ min (2 * i : ℤ) (2 * d) ∧
    (IsProper f → Z.w ≤ i) ∧ (Smooth f → U = ⊤ → i ≤ Z.w)

structure IsMotivicCuspForm (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (Z : Data F n) : Prop where
  main : Field.IsLFunction ε rec Z.w Z.ψ Z.D Z.m
  cuspidal : ∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.Rec rec Z.ψ
  occurs : ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of F)) (e b m : ℕ), IsVariety e g ∧ ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (τ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Belongs rec ι τ Z → Complete.IsTwistedCohomology g b m ρ → IsSubquotient τ ρ

end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def Words : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
  (∀ (X Y : Scheme.{0}) (γ : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (M : EtaleCohomologyTheory.Sh ℤ_[ℓ] X), γ ⁻¹ᵁ U ≤ V →
    ∀ a, a ≫ (Mixed.subι _ V).app _ = (EtaleCohomologyTheory.pb _ γ).map ((Mixed.subι _ U).app M) ↔ a = Mixed.subPull γ U V M) ∧
  (∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens) (g : Gal(AlgebraicClosure F/F)),
    UnitarySimilitudeShimura.galMap f (algebraMap F (AlgebraicClosure F)) (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ Limits.pullback.fst f _ = Limits.pullback.fst f _ ∧
    UnitarySimilitudeShimura.galMap f (algebraMap F (AlgebraicClosure F)) (g : AlgebraicClosure F →+* AlgebraicClosure F) ≫ Limits.pullback.snd f _ =
      Limits.pullback.snd f _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (g : AlgebraicClosure F →+* AlgebraicClosure F) ∧
    ∀ x n, ((tower f U ℓ i).limMap _ ((tower f U ℓ i).act g) x).1 n = (tower f U ℓ i).act g n (x.1 n)) ∧
  (∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f ⊤ ℓ i).HasMatrix ρ ↔ IsCohomology f i ρ) ∧
  ∀ (U X X' : Scheme.{0}) (f : X ⟶ Spec (.of F)) (f' : X' ⟶ Spec (.of F)) (j : U ⟶ X) (j' : U ⟶ X') [IsOpenImmersion j] [IsOpenImmersion j'], IsProper f → IsProper f' →
    j ≫ f = j' ≫ f' → (cohomology f j.opensRange ℓ i).Iso (cohomology f' j'.opensRange ℓ i)

def WeightFiltration : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
    (∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ) ∧
    (∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ → Continuous ρ ∧ ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal →
      ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
    ∃ W, ∀ ι : PadicAlgCl ℓ ≃+* ℂ, (∀ W', (cohomology f U ℓ i).IsFiltration (IsPureSpace ι) W' ↔ W' = W) ∧
      ∀ w T (r : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).IsQuotient T (W w) (W (w - 1)) → T.HasMatrix τ →
        ∃ Z : Data F r, Z.w = w ∧ IsPureSystem ε rec ι τ Z

def Constituents : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → (∃ d : ℕ, topologicalKrullDim U ≤ d) ∧ ∀ d : ℕ, topologicalKrullDim U ≤ d →
    ∃ (c : ℕ) (n : Fin c → ℕ) (Z : ∀ a, Data F (n a)) (e : Fin c → ℤ), (∀ a, IsMotivicCuspForm ε rec (Z a)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ),
      ∃ (τ : ∀ a, Gal(AlgebraicClosure F/F) →* GL (Fin (n a)) (PadicAlgCl ℓ)) (μ : ℕ → Fin c → ℕ),
        (∀ a, IsIrreducible (τ a) ∧ Belongs rec ι (τ a) (Z a) ∧ ∀ b, IsSubquotient (τ a) (τ b) → a = b) ∧
        (∀ (i r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ →
          ∀ g, (ρ g).val.charpoly = ∏ a, (τ a g).val.charpoly ^ μ i a) ∧
        (∀ i a, μ i a ≠ 0 → InRange f U i d (Z a)) ∧ ∀ a, ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (μ i a : ℤ) = e a

def Result : Prop := ∀ (F : Type) [Field F] [NumberField F], Words F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → WeightFiltration ε rec F ∧ Constituents ε rec F

end MainClauses.ArithmeticGeometry.FiniteType
