import Gln.Results.Clauses.EtaleCohomology.Automorphy.Statement
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilDeligneIndependenceStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Variety

open Etale

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} (d : ℕ) (f : X ⟶ Spec (.of k)) (P : HeightOneSpectrum (𝓞 k) → Polynomial ℤ) {b : ℕ} (i : ℕ) (A : AutomorphicTensorProduct.Isob k)
  (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ)

structure IsLFunction : Prop where
  system : IsRationalSystem i A U D m
  automorphic : D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A
  euler (v) : ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ s, D.linv v s = ((Q.aroots ℂ).map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    (∀ α ∈ Q.aroots ℂ, ∃ j ≤ i, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j) ∧ (HasGoodReduction d f v → Q = P v)
  satake (v) : HasGoodReduction d f v → (∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α) ∧ AutomorphicTensorProduct.satI A v = (P v).aroots ℂ
  equation : ∃ C η Λ, IsCompleted D i (Multiset.replicate m 0) C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (i + 1 - s)
  growth : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ (∀ s : ℂ, (i + 1 : ℝ) / 2 < s.re → L s ≠ 0) ∧
    ∀ s : ℂ, (i : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s / (s - i / 2 - 1) ^ m)

structure IsGaloisSide {ℓ : ℕ} [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) : Prop where
  geometric : IsGeometric (ρ.comp c.autCongr.symm.toMonoidHom)
  realises : IsRealization i A U D m c σ ρ
  unique : (∀ B, Matches σ (ρ.comp c.autCongr.symm.toMonoidHom) B → B = A) ∧ ∀ D', IsSerreFactors σ ρ D' i → D' = D
  conductor (C η Λ) : IsCompleted D i (Multiset.replicate m 0) C η Λ → HasArtinConductor σ ρ C
  pure : IsPureAway ρ i ∧ IsPureAbove ρ i
  unramified (v V) : HasGoodReduction d f v → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V → ReciprocityAllWeights.LocalGlobalCompatibility.IsUnramifiedWeilDeligne V ∧
    ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → (V.ρ Φ).charpoly = (P v).map (Int.castRingHom _)
  crystalline (v) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) : HasGoodReduction d f v → (ℓ : 𝓞 k) ∈ v.asIdeal →
    (∀ z : 𝓞 k, z ∈ v.asIdeal ↔ ‖e (algebraMap k CharactersWithLocalConditions.Qb z)‖ < 1) → ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline ρ e

def IsLFunctionOfCohomology : Prop :=
  IsLFunction d f P i A U D m ∧ Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧
    ∀ (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)),
      IsCohomology f i ρ → IsGaloisSide d f P i A U D m c σ ρ

end

def HasseWeilSerre : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
    ∀ i, ∃ A U D m, IsLFunctionOfCohomology d f (P i) (b := b i) i A U D m

def ArithmeticRepresentations : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) (E : Type) [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Polynomial E),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ g = 1) ∧
      ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ g⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    IsSemisimple ρ → IsGeometric ρ ∧ Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧
    ∀ (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (σ : PadicAlgCl ℓ ≃+* ℂ), let R := ρ.comp c.autCongr.toMonoidHom
      IsAutomorphic c σ R w ∧ (∀ v V, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → V.IsFrobeniusSemisimple) ∧ (∃ m, IsTateMultiplicity ρ w m ∧ HasSerreLFunctionWithPoles σ R w m) ∧
      ∀ D T C η Λ, IsSerreFactors σ R D w → IsCompleted D w T C η Λ → HasArtinConductor σ R C

def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  HasseWeilSerre ∧ ArithmeticRepresentations

end MainClauses.ArithmeticGeometry.Variety
