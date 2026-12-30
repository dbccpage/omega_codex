import Gln.Results.Clauses.Motives.Projectors.Defs
import Gln.Results.Clauses.LFunctions.SerreFactors.ConductorStatement
import Gln.Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Projector

section

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {E : Type} [Field E] {n : ℕ} (τ : E →+* ℂ) (w : ℤ) (A : AutomorphicTensorProduct.Isob k)
  (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ n) (D : LocalFactors k) (t : ℕ)

structure IsLFunction : Prop where
  algebraic : IsLAlgebraic A
  parameter (v) : (U v).IsFrobeniusSemisimple ∧ (U v).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A
  rational (v) : (∀ γ : ℂ ≃+* ℂ, (∀ a, γ (τ a) = τ a) → ((U v).map γ.toRingHom).Iso (U v)) ∧ ∀ g, ∃ a, ((U v).ρ g).trace = τ a
  automorphic : D.linv = LocalLanglandsTheory.localLFactorInv A ∧ D.eps = LocalLanglandsTheory.localEpsilonFactor A
  euler (v) : ∃ Q : Polynomial E, ∀ s : ℂ, D.linv v s = Q.eval₂ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  completed : ∃ C η Λ, IsCompleted D w (Multiset.replicate t 0) C η Λ
  growth : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ (∀ s : ℂ, (w + 1 : ℝ) / 2 < s.re → L s ≠ 0) ∧
    ∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → HasProd (fun v => (D.linv v s)⁻¹) (L s / (s - w / 2 - 1) ^ t)

variable {ℓ : ℕ} [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ))

structure IsGaloisSide : Prop where
  geometric : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)
  automorphic : IsAutomorphic c σ R w
  satake : Matches σ (R.comp c.autCongr.symm.toMonoidHom) A
  compatible : IsExact σ R A fun _ => w
  cuspidal : A.card = 1 ↔ IsIrreducible R
  weilDeligne (v V) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → (∃ V', (V.map σ.toRingHom).IsFrobeniusSemisimplification V') ∧ ∀ V', (V.map σ.toRingHom).IsFrobeniusSemisimplification V' → V'.Iso (U v)
  pure (v V) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → ∀ Φ : (WeilDeligneTheory.ptV k v).W, WeilDeligneTheory.deg k (WeilDeligneTheory.ptV k v).P Φ = -1 → ReciprocityAllWeights.WeightMonodromy₂.IsPure (V.ρ Φ) V.N (Ideal.absNorm v.asIdeal) w
  factors : IsSerreFactors σ R D w
  pole : IsTateMultiplicity (R.comp c.autCongr.symm.toMonoidHom) w t
  conductor (C η Λ) : IsCompleted D w (Multiset.replicate t 0) C η Λ → HasArtinConductor σ R C

def HasPolynomial (v : HeightOneSpectrum (𝓞 k)) (Q : Polynomial (PadicAlgCl ℓ)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → (∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/k), R g = 1) ∧
    ∀ g : Gal(CharactersWithLocalConditions.Qb/k), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → (R g⁻¹).val.charpoly = Q

end

structure IsAutomorphicMotive {k : CharactersWithLocalConditions.Fld} [NumberField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)} {E : Type} [Field E] {i : ℕ}
    (u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Operator f ℓ i) (m : ℤ) (n : ℕ) (P : HeightOneSpectrum (𝓞 k) → Polynomial E) : Prop where
  realisation (ℓ : ℕ) [Fact ℓ.Prime] (j) : IsIdempotentElem (u ℓ j) → ∃ R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ), IsRealisation (u ℓ j) m R
  rank (ℓ : ℕ) [Fact ℓ.Prime] (j r) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)) : IsRealisation (u ℓ j) m R → r = n
  polynomials : ∀ᶠ v in cofinite, (∀ τ : E →+* ℂ, ∀ α ∈ ((P v).map τ).roots, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ (i + 2 * m : ℤ)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsRealisation (u ℓ j) m R → (ℓ : 𝓞 k) ∉ v.asIdeal →
      HasPolynomial R v ((P v).map j)
  choices : Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ Nonempty (E →+* ℂ) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (E →+* PadicAlgCl ℓ) ∧
    ∀ (j : E →+* PadicAlgCl ℓ) (τ : E →+* ℂ), ∃ σ : PadicAlgCl ℓ ≃+* ℂ, ∀ a, σ (j a) = τ a
  lFunction (τ : E →+* ℂ) : ∃ A U D t, IsLFunction (n := n) τ (i + 2 * m) A U D t ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)),
      (∀ a, σ (j a) = τ a) → IsRealisation (u ℓ j) m R → IsGaloisSide (i + 2 * m) A U D t c σ R

def Endomorphisms : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : MonoidAlgebra E (End (Over.mk f))), IsIdempotentElem p → ∀ (i : ℕ) (m : ℤ),
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (combination (pullBack ℓ i) p.coeff j)) ∧
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (pullBack ℓ i) p.coeff) m n P

def Correspondences : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (E : Type) [Field E] [NumberField E]
    (p : Correspondence d f →₀ E) (i : ℕ) (m : ℤ),
    (∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (j : E →+* PadicAlgCl ℓ), IsIdempotentElem (combination (Correspondence.act ℓ i) p j)) →
    ∃ n P, IsAutomorphicMotive (fun ℓ _ => combination (Correspondence.act ℓ i) p) m n P

def Traces : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ (c : Correspondence d f) (i : ℕ), ∃ a : ℚ,
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Cohomology f ℓ i) ∧ (∀ g, Commute (c.act ℓ i) (galois f ℓ i g)) ∧ LinearMap.trace ℚ_[ℓ] _ (c.act ℓ i) = a

def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ Endomorphisms ∧ Correspondences ∧ Traces

end MainClauses.ArithmeticGeometry.Projector
