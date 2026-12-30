import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Statement
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.Statement
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.Statement

set_option autoImplicit false

open NumberField Filter AlgebraicGeometry CategoryTheory Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Tate Constituent GaloisGroup WeightForm IsBaseChange)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric)
open AbelianModularity (IsTate)
open MainClauses.ArithmeticGeometry.Field (Factors IsModular Belongs HasWeightsZeroOne IsChart)
open AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂ (GoodReductionAt)

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n : ℕ}

def PotentiallyGoodAt (A : AbelianVariety F) (v : MainClauses.AbelianCuspForms.Place F) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (B : AbelianVariety L) (pr : B.X.left ⟶ A.X.left) (w : MainClauses.AbelianCuspForms.Place L),
    IsBaseChange (algebraMap F L) A.X B.X pr ∧ w.asIdeal.LiesOver v.asIdeal ∧ GoodReductionAt B w

def Reduction (A : AbelianVariety F) (ψ : Fam F n) : Prop := ∀ v, (GoodReductionAt A v ↔ (ψ.fin v).Unr) ∧ (PotentiallyGoodAt A v ↔ (ψ.fin v).N = 0)

structure IsEtaleModular (A : AbelianVariety F) (g : ℕ) (ψ : Fam F (2 * g)) (D : Factors F) : Prop where
  modular : IsModular ε rec A g ψ D
  variety : IsVariety g A.X.hom
  cohomology (ℓ : ℕ) [Fact ℓ.Prime] (ρ : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ)) : IsTate A ρ → IsCohomology A.X.hom 1 (dual ρ) ∧ IsSemisimplification (dual ρ) (dual ρ)
  lFunction : ∃ P, Field.IsLFunctionOfCohomology ε rec ψ D 0 g A.X.hom P 1
  reduction : Reduction A ψ
  model (v) : GoodReductionAt A v ↔ Field.HasGoodReduction g A.X.hom v
  places (ℓ : ℕ) [Fact ℓ.Prime] (H : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ)) (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) (θ) : IsCohomology A.X.hom 1 H → IsChart σ θ →
    (∀ ι, ∃ B, Model.Has σ ψ B ∧ Model.CompatibleAlong ι σ (H.comp θ.toMonoidHom) ψ B) ∧
    ∀ v, AbelianMotives.ClassicalResults₂.WeightOneSystems.GoodIff (H.comp θ.toMonoidHom) (AutomorphicRepresentationsGL.plE σ v) (GoodReductionAt A v)

def IsWeightFamily (ψ : Fam F n) : Prop := (∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.Rec rec ψ ∧ π.HasCentralExponent₃ (-1 / 2)) ∧ HasWeightsZeroOne ψ

def Same (f : WeightForm F) (ψ : Fam F n) : Prop := Isobaric rec ψ .univ ∧ CompletedLFunctionResults.HasFrobeniusEigenvalues ψ fun v => (f.α v).map ((√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) * ·)

variable (F)

def Comparison : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime],
  ∃ b : ∀ (A : AbelianVariety F) (T : Tate ℓ A), Module.Basis (Fin T.N) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (UnitarySimilitudeShimura.bc A.X.hom (algebraMap F (AlgebraicClosure F))) 1),
    (∀ A T (σ : GaloisGroup F), LinearMap.toMatrix (b A T) (b A T)
      ((EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.galMap A.X.hom (algebraMap F _) (σ : AlgebraicClosure F →+* AlgebraicClosure F)) 1) = (T.ρ σ⁻¹).valᵀ) ∧
    ∀ (A B : AbelianVariety F) (S : Tate ℓ A) (T : Tate ℓ B) (φ : A.X ⟶ B.X), IsMonHom φ → ∃ M : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ], (∀ x, T.p (.ofAdd (M *ᵥ x)) = S.p (.ofAdd x) ≫ φ) ∧
      LinearMap.toMatrix (b B T) (b A S) ((EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) φ.left (Over.w φ)) 1) = Mᵀ

def Modularity : Prop := ∀ A : AbelianVariety F, ∃ g ψ D, IsEtaleModular ε rec A g ψ D

def Pairs : Prop := ∀ (P : Pair F ℂ) (n : ℕ) (ψ : Fam F n), Belongs ε rec P ψ → Reduction P.A ψ ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (lam d m r) (t : Rep F ℓ m) (H : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)),
    Constituent P.A lam d t → IsCohomology P.A.X.hom 1 H → IsSubquotient (dual t.toMonoidHom) H

def FontaineMazur : Prop := ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : GaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ)), IsIrreducible ρ →
  List.TFAE [Geometric ρ ∧ Field.IsPure ι ρ 1 ∧ ∀ e h, Field.HasWeights ρ e h → ∀ a ∈ h, a = 0 ∨ a = 1,
    ∃ (A : AbelianVariety F) (r : ℕ) (H : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)), A.Simple ∧ IsCohomology A.X.hom 1 H ∧ IsSubquotient ρ H,
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d r : ℕ) (H : GaloisGroup F →* GL (Fin r) (PadicAlgCl ℓ)), IsVariety d f ∧ IsCohomology f 1 H ∧ IsSubquotient ρ H]

structure Forms : Prop where
  family (f : WeightForm F) : ∃ ψ : Fam F f.f.n, Same rec f ψ
  form (n : ℕ) (ψ : Fam F n) : IsWeightFamily rec ψ ↔ ∃ f, Same rec f ψ
  unique (f : WeightForm F) (n : ℕ) (ψ : Fam F n) : Same rec f ψ → n = f.f.n ∧ (∀ ψ' : Fam F n, Isobaric rec ψ' .univ → (Same rec f ψ' ↔ ψ.Iso ψ')) ∧ ∀ f', Same rec f' ψ ↔ f.α =ᶠ[cofinite] f'.α
  pairs (f : WeightForm F) (n : ℕ) (ψ : Fam F n) (P) : Same rec f ψ → (MainClauses.AbelianCuspForms.Matches P f ↔ Belongs ε rec P ψ)
  infinity (f : WeightForm F) (n : ℕ) (ψ : Fam F n) (τ) : Same rec f ψ → Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) 1 (-1 / 2)) = (f.l τ).count (1 / 2) ∧
    Module.finrank ℂ (CompletedLFunctionResults.wt (ψ.inf τ) (-1) (-1 / 2)) = (f.l τ).count (-1 / 2)

def Clauses : Prop := Comparison F ∧ Modularity ε rec F ∧ Pairs ε rec F ∧ FontaineMazur F ∧ Forms ε rec F

def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Clauses ε rec F

end MainClauses.ArithmeticGeometry.AbelGeometry
