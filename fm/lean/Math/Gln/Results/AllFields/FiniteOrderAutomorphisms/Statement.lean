import Gln.Results.AllFields.OpenVarieties.CompactificationStatement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Matrix TensorProduct

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (RelativeEtaleCohomology₂ IsSeparatedOfFiniteType)
open Purity (Data Belongs)

section

variable {F : Type} [Field F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

def Keeps (e : End (Over.mk f)) : Prop := IsOfFinOrder e ∧ (show X ⟶ X from e.left) ⁻¹ᵁ U = U

def levelPullBack (e : End (Over.mk f)) (n : ℕ) : (tower f U ℓ i).M n →ₗ[ℤ_[ℓ]] (tower f U ℓ i).M n :=
  RelativeEtaleCohomology₂.pull (UnitarySimilitudeShimura.bcMap (f := f) (f' := f) _ e.left (Over.w e)) _ _ (EtaleCohomologyTheory.Zn ℓ n) i

def pullBack (e : End (Over.mk f)) : Module.End ℚ_[ℓ] (cohomology f U ℓ i).V := (tower f U ℓ i).spaceMap _ (levelPullBack U ℓ i e)

variable {ℓ}

def combination {E : Type} [Field E] (p : MonoidAlgebra E (End (Over.mk f))) (j : E →+* PadicAlgCl ℓ) :
    Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] (cohomology f U ℓ i).V) :=
  p.coeff.sum fun e a => j a • (pullBack U ℓ i e).baseChange (PadicAlgCl ℓ)

variable {U i}

def IsImage (u : Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] (cohomology f U ℓ i).V)) {r : ℕ} (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∃ b : (Fin r → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] (cohomology f U ℓ i).V, Function.Injective b ∧ b.range = LinearMap.range u ∧
    ∀ g x, b ((ρ g).val *ᵥ x) = ((cohomology f U ℓ i).act g).baseChange (PadicAlgCl ℓ) (b x)

end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F]

def EquivariantCompactifications : Prop :=
  ∀ (U : Scheme.{0}) (u : U ⟶ Spec (.of F)), IsSeparatedOfFiniteType u → ∀ (Γ : Type) [Group Γ] [Finite Γ] (a : Γ →* End (Over.mk u)),
    ∃ (X : Scheme.{0}) (j : U ⟶ X) (_ : IsOpenImmersion j) (f : X ⟶ Spec (.of F)) (b : Γ →* End (Over.mk f)), IsProper f ∧ j ≫ f = u ∧
      ∀ γ, (a γ).left ≫ j = j ≫ (b γ).left ∧ Keeps j.opensRange (b γ)

variable [NumberField F]

def Traces : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens) (d : ℕ), IsProper f → topologicalKrullDim U ≤ d → ∀ e : End (Over.mk f), Keeps U e →
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), (∀ x n, ((tower f U ℓ i).limMap _ (levelPullBack U ℓ i e) x).1 n = levelPullBack U ℓ i e n (x.1 n)) ∧
      ∀ g, Commute (pullBack U ℓ i e) ((cohomology f U ℓ i).act g)) ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g : Gal(AlgebraicClosure F/F),
      (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ∀ r : ℕ, ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (pullBack U ℓ i e * (cohomology f U ℓ i).act g⁻¹ ^ r) = a

def IsotypicParts : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens) (d : ℕ), IsProper f → topologicalKrullDim U ≤ d → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), (∀ e ∈ p.coeff.support, Keeps U e) → IsIdempotentElem p →
    ∃ (c : ℕ) (n : Fin c → ℕ) (Z : ∀ a, Data F (n a)) (e : (E →+* ℂ) → Fin c → ℤ), (∀ a, IsMotivicCuspForm ε rec (Z a)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (j : E →+* PadicAlgCl ℓ),
      ∃ (τ : ∀ a, Gal(AlgebraicClosure F/F) →* GL (Fin (n a)) (PadicAlgCl ℓ)) (μ : ℕ → Fin c → ℕ),
        (∀ a, IsIrreducible (τ a) ∧ Belongs rec ι (τ a) (Z a) ∧ ∀ b, IsSubquotient (τ a) (τ b) → a = b) ∧
        (∀ i, IsIdempotentElem (combination U i p j) ∧ (∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsImage (combination U i p j) ρ) ∧
          ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsImage (combination U i p j) ρ →
            ∀ g, (ρ g).val.charpoly = ∏ a, (τ a g).val.charpoly ^ μ i a) ∧
        (∀ i a, μ i a ≠ 0 → InRange f U i d (Z a)) ∧ ∀ a, ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (μ i a : ℤ) = e (ι.toRingHom.comp j) a

def Whole : Prop := Result ∧ ∀ (F : Type) [Field F] [NumberField F], Geometric F ∧ Compactifications F ∧ EquivariantCompactifications F ∧ Traces F ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → IsotypicParts ε rec F

end MainClauses.ArithmeticGeometry.FiniteType
