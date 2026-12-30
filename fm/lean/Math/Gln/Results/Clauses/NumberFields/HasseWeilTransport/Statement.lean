import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Defs
import Gln.Results.Clauses.NumberFields.ReciprocityModels.AdicStatement
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Reciprocity.FontaineMazur.SatoTate.Statement

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicRepresentationsGL (plE)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Algebraic Matching Has)

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {r : ℕ} (w : ℤ) (ψ : Fam F r) (D : Factors F) (m : ℕ)

structure IsLFunction : Prop where
  isobaric : Isobaric rec ψ {-(w : ℝ) / 2} ∧ Algebraic ψ
  automorphic (a : CompletedLFunctionResults.Aux F) (v) : D.linv v = CompletedLFunctionResults.InverseLocalLFactor₂ a ψ (.inl v) ∧ (a.c = 1 → D.eps v = CompletedLFunctionResults.epsAt ε a ψ (.inl v))
  completed : ∃ C η Λ, IsCompleted D w (Multiset.replicate m 0) C η Λ
  analytic : IsAnalytic (fun v z => D.linv v (z + w / 2)) m r

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

structure IsCompatible {k : Fld} [NumberField k] (σ : k ≃+* F) (R : Gal(Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) (A : AutomorphicTensorProduct.Isob k) : Prop where
  has : Has σ ψ A
  compatible : IsExact ι R A fun _ => w
  factors : MainClauses.ArithmeticGeometry.IsSerreFactors ι R (D.along σ) w
  weilDeligne (v V) (M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v)) (h : M.pt = WeilDeligneTheory.ptV k (plE σ v)) : WeilDeligneDictionary.Ext' σ M → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R (plE σ v) V →
    (∃ V', (V.map ι.toRingHom).IsFrobeniusSemisimplification V') ∧ ∀ V', (V.map ι.toRingHom).IsFrobeniusSemisimplification V' → V'.Iso (h ▸ M.fl (ψ.fin v))
  pure (v V) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w
  conductor (T C η Λ) : IsCompleted D w T C η Λ → HasArtinConductor ι R C

structure IsGaloisSide (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop where
  geometric : Geometric ρ ∧ IsPure ι ρ w
  matching (ψ') : Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')
  cuspidal : IsIrreducible ρ ↔ ∃ π : AutomorphicRepresentation.Rep F r, π.Cuspidal ∧ π.Rec rec ψ
  factors (D') : IsSerreFactors ι ρ D' w ↔ D' = D
  pole : IsTateMultiplicity ρ w m
  models (k : Fld) [NumberField k] (σ : k ≃+* F) (θ) : IsChart σ θ → ∃ A, IsCompatible w ψ D ι σ (ρ.comp θ.toMonoidHom) A

variable {X : Scheme.{0}} (d : ℕ) (f : X ⟶ Spec (.of F)) (P : HeightOneSpectrum (𝓞 F) → Polynomial ℤ) (i : ℕ)

structure IsLFunctionOfCohomology : Prop where
  main : IsLFunction ε rec i ψ D m
  galois (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) : IsCohomology f i ρ → IsGaloisSide rec i ψ D m ι ρ
  euler (v) : ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ s, D.linv v s = ((Q.aroots ℂ).map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    (∀ α ∈ Q.aroots ℂ, ∃ j ≤ i, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧ (HasGoodReduction d f v → Q = P v)
  satake (v) : HasGoodReduction d f v → (ψ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = (P v).aroots ℂ
  equation : ∃ C η Λ, IsCompleted D i (Multiset.replicate m 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 1 - s)
  hodge (n : ℕ) (e : X ⟶ Space F n) (τ) : IsClosedImmersion e → e ≫ Space.π F n = f →
    Hodge.HasHodgeDecomposition (Hodge.cone e τ) i ∧ r = Hodge.betti (Hodge.cone e τ) i ∧ D.hodge τ = Hodge.hodgeTypes (Hodge.cone e τ) i
  models (k : Fld) [NumberField k] (σ : k ≃+* F) : ∃ A U, Has σ ψ A ∧
    Variety.IsLFunctionOfCohomology d (toModel f σ) (fun v => P ((plE σ).symm v)) (b := r) i A U (D.along σ) m
end

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F]

def PureRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → IsPure ι ρ w → (∃ ψ D m, IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ) ∧ Geometric (dual ρ) ∧ IsPure ι (dual ρ) (-w)

def GeometricRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Geometric ρ →
  (∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ ∀ ψ', Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')) ∧ (IsIrreducible ρ → ∃ w, IsPure ι ρ w)

def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
  ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i

def TateTwistSubquotients : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (ℓ i r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (m : ℤ),
  IsCohomology f i ρ → (∃ ρ', IsTwist ρ m ρ') ∧ ∀ ρ', IsTwist ρ m ρ' → ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsSubquotient τ ρ' →
    Geometric τ ∧ ∀ ι, IsPure ι τ (i + 2 * m)

def SatoTate : Prop :=
  (∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (Geometric ρ → FontaineMazurTheory.SatoTate.Law ι ρ) ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d i : ℕ), IsVariety d f → IsCohomology f i ρ → HasWeight ρ i ∧ FontaineMazurTheory.SatoTate.Law ι ρ) ∧
  ∀ (r : ℕ) (ψ : Fam F r), Isobaric rec ψ .univ → Algebraic ψ → ∃ K : Subgroup (Matrix.unitaryGroup (Fin r) ℂ), IsClosed (K : Set (Matrix.unitaryGroup (Fin r) ℂ)) ∧
    ∃ (x : HeightOneSpectrum (𝓞 F) → K) (b : _), FontaineMazurTheory.SatoTate.IsEquidistributed x ∧ CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ∧ ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (b v).map fun α : ℂ => α / ‖α‖

def Choices : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F)) ∧ (∀ (k : Fld) [NumberField k] (σ : k ≃+* F), ∃ θ, IsChart σ θ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)

def Result : Prop := ModelsAdic ∧ LocalConstantsAreDeligne ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F],
  Choices F ∧ PureRepresentations ε rec F ∧ GeometricRepresentations rec F ∧ HasseWeilSerre ε rec F ∧ TateTwistSubquotients F ∧ SatoTate rec F

end MainClauses.ArithmeticGeometry.Field
