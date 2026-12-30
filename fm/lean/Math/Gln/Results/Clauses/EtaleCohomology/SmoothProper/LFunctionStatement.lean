import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Statement
import Gln.Results.Clauses.LFunctions.Varieties.Statement
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Proper

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k))) (P : HeightOneSpectrum (𝓞 k) → Polynomial ℤ) {b : ℕ} (i : ℕ) (A : AutomorphicTensorProduct.Isob k)
  (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ)

structure IsLFunction : Prop where
  system : Etale.IsRationalSystem i A U D m
  polynomial : ∀ v ∉ S, (P v).Monic ∧ (P v).natDegree = b ∧ ∀ α ∈ (P v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2)
  automorphic : D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A
  euler (v) : ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ s, D.linv v s = ((Q.aroots ℂ).map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    (∀ α ∈ Q.aroots ℂ, ∃ j ≤ i, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧ (v ∉ S → Q = P v)
  satake : ∀ v ∉ S, (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicTensorProduct.satI A v = (P v).aroots ℂ
  equation : ∃ C η Λ, IsCompleted D i (Multiset.replicate m 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 1 - s)
  growth : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ (∀ s : ℂ, (i + 1 : ℝ) / 2 < s.re → L s ≠ 0) ∧
    ∀ s : ℂ, (i : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s / (s - i / 2 - 1) ^ m)

structure IsGaloisSide {ℓ : ℕ} [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) : Prop where
  geometric : IsGeometric (ρ.comp c.autCongr.symm.toMonoidHom)
  polynomial : ∀ v ∉ S, (ℓ : 𝓞 k) ∉ v.asIdeal → Etale.HasPolynomial ρ v (P v)
  realises : Etale.IsRealization i A U D m c σ ρ
  unique : (∀ B, Matches σ (ρ.comp c.autCongr.symm.toMonoidHom) B → B = A) ∧ ∀ D', IsSerreFactors σ ρ D' i → D' = D
  conductor (C η Λ) : IsCompleted D i (Multiset.replicate m 0) C η Λ → HasArtinConductor σ ρ C
  pure : IsPureAway ρ i ∧ IsPureAbove ρ i
  unramified (v V) : v ∉ S → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V → ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V ∧
    ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → (V.ρ Φ).charpoly = (P v).map (Int.castRingHom _)
  crystalline (v) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : v ∉ S → (ℓ : 𝓞 k) ∈ v.asIdeal →
    (∀ z : 𝓞 k, z ∈ v.asIdeal ↔ ‖e (algebraMap k CharactersWithLocalConditions.Qb z)‖ < 1) → ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline ρ e

end

def HasBettiNumber {K : Type} (Ω : Type) [Field K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (i b : ℕ) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∃ ρ : Gal(Ω/K) →* GL (Fin b) (PadicAlgCl ℓ), IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → r = b

def IsLFunctionOfCohomology {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) {b : ℕ} (i : ℕ) (A : AutomorphicTensorProduct.Isob k)
    (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ) : Prop :=
  ∃ S P, IsLFunction S P i A U D m ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c σ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)),
    IsCohomology f i ρ → IsGaloisSide S P i A U D m c σ ρ

def HasseWeilSerre : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧ (2 * d < i → b = 0) ∧
    ∃ A U D m, IsLFunctionOfCohomology f (b := b) i A U D m

section

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F]

structure IsLFunctionOverField {b : ℕ} (ψ : AutomorphicRepresentation.Fam F b) (D : Field.Factors F) (m : ℕ) {X : Scheme.{0}} (f : X ⟶ Spec (.of F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Polynomial ℤ) (i : ℕ) : Prop where
  main : Field.IsLFunction ε rec i ψ D m
  galois (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ) : IsCohomology f i ρ → Field.IsGaloisSide rec i ψ D m ι ρ ∧
    ∀ v ∉ S, (ℓ : 𝓞 F) ∉ v.asIdeal → Etale.HasPolynomial ρ v (P v)
  polynomial : ∀ v ∉ S, (P v).Monic ∧ (P v).natDegree = b ∧ ∀ α ∈ (P v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2)
  euler (v) : ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ s, D.linv v s = ((Q.aroots ℂ).map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    (∀ α ∈ Q.aroots ℂ, ∃ j ≤ i, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧ (v ∉ S → Q = P v)
  satake : ∀ v ∉ S, (ψ.fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((ψ.fin v).ρ Φ).charpoly.roots = (P v).aroots ℂ
  equation : ∃ C η Λ, Field.IsCompleted D i (Multiset.replicate m 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 1 - s)
  models (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) : ∃ A U, Model.Has σ ψ A ∧ IsLFunctionOfCohomology (Field.toModel f σ) (b := b) i A U (D.along σ) m

variable (F) in
def HasseWeilSerreOver : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber (AlgebraicClosure F) f i b ∧ (2 * d < i → b = 0) ∧
    ∃ (ψ : AutomorphicRepresentation.Fam F b) (D m S P : _), IsLFunctionOverField ε rec ψ D m f S P i

end

def SmoothProperLFunctions : Prop := Words ∧ ModelsAdic ∧ LocalConstantsAreDeligne ∧ (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)) ∧ HasseWeilSerre ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Field.Choices F ∧ HasseWeilSerreOver ε rec F

end MainClauses.ArithmeticGeometry.Proper
