import Gln.Results.AllFields.ProperMotives.ProjectorDefs
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Rest.Proj
open AutomorphicRepresentation (Fam)

section

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {E : Type} [Field E] {ℓ i n : ℕ} [Fact ℓ.Prime]

def IsRealisation (u : Operator f ℓ i) (m : ℤ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  IsIdempotentElem u ∧ ∃ T, IsImage u T ∧ Field.IsTwist T m ρ

def HasPolynomial (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) (v : HeightOneSpectrum (𝓞 F)) (Q : Polynomial (PadicAlgCl ℓ)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
    ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (ρ g⁻¹).val.charpoly = Q

structure IsRational (τ : E →+* ℂ) (ψ : Fam F n) (D : Field.Factors F) : Prop where
  conjugates (v) (γ : ℂ ≃+* ℂ) : (∀ a, γ (τ a) = τ a) → ∃ T : GL (Fin n) ℂ,
    T.val * (ψ.fin v).N.map γ = (ψ.fin v).N * T.val ∧ ∀ g, T.val * ((ψ.fin v).ρ g).map γ = (ψ.fin v).ρ g * T.val
  character (v g) : ∃ a, (ψ.fin v).tr g = τ a
  euler (v) : ∃ Q : Polynomial E, ∀ s : ℂ, D.linv v s = Q.eval₂ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec)

structure IsAutomorphicMotive {F : Type} [Field F] [NumberField F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)} {E : Type} [Field E] {i : ℕ}
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Operator f ℓ i) (m : ℤ) (n : ℕ) (P : HeightOneSpectrum (𝓞 F) → Polynomial E) : Prop where
  realisation (ℓ : ℕ) [Fact ℓ.Prime] (j) : IsIdempotentElem (u ℓ j) → ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ), IsRealisation (u ℓ j) m ρ
  rank (ℓ : ℕ) [Fact ℓ.Prime] (j r) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : IsRealisation (u ℓ j) m ρ → r = n
  polynomials : ∀ᶠ v in cofinite, (∀ τ : E →+* ℂ, ∀ α ∈ ((P v).map τ).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i + 2 * m : ℤ)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (u ℓ j) m ρ → (ℓ : 𝓞 F) ∉ v.asIdeal →
      HasPolynomial ρ v ((P v).map j)
  choices : Nonempty (E →+* ℂ) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (E →+* PadicAlgCl ℓ) ∧
    ∀ (j : E →+* PadicAlgCl ℓ) (τ : E →+* ℂ), ∃ ι : PadicAlgCl ℓ ≃+* ℂ, ∀ a, ι (j a) = τ a
  lFunction (τ : E →+* ℂ) : ∃ (ψ : Fam F n) (D : _) (t : ℕ), Field.IsLFunction ε rec (i + 2 * m) ψ D t ∧ IsRational τ ψ D ∧ (CompletedLFunctionResults.HasFrobeniusEigenvalues ψ fun v => ((P v).map τ).roots) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ), (∀ a, ι (j a) = τ a) → IsRealisation (u ℓ j) m ρ → Field.IsGaloisSide rec (i + 2 * m) ψ D t ι ρ
  satoTate (ℓ : ℕ) [Fact ℓ.Prime] (j) (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)) :
    IsRealisation (u ℓ j) m ρ → FontaineMazurTheory.SatoTate.Law ι ρ

variable (F : Type) [Field F] [NumberField F]

def Endomorphisms : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), IsIdempotentElem p → ∀ (i : ℕ) (m : ℤ),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
    ∃ n P, IsAutomorphicMotive ε rec (fun ℓ _ => combination (pullBack ℓ i) p.coeff) m n P

def Correspondences : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (Correspondence.act ℓ i) p j)) →
    ∃ n P, IsAutomorphicMotive ε rec (fun ℓ _ => combination (Correspondence.act ℓ i) p) m n P

def Traces : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f →
    (∀ e : End (Over.mk f), ∃ c : Correspondence d f, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ), c.act ℓ i = pullBack ℓ i e) ∧
    ∀ (c : Correspondence d f) (i : ℕ), ∃ a : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      Module.Finite ℚ_[ℓ] (Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (galois f ℓ i g)) ∧ LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a

def Result : Prop := Field.Result ∧ (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ ∀ (F : Type) [Field F] [NumberField F],
  Traces F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Endomorphisms ε rec F ∧ Correspondences ε rec F

end MainClauses.ArithmeticGeometry.Rest.Proj
