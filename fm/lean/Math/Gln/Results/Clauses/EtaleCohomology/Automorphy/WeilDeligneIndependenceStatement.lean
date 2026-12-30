import Gln.Results.Clauses.LFunctions.SerreFactors.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.Defs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Etale

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {b : ℕ} (w : ℕ) (A : AutomorphicTensorProduct.Isob k) (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ)

structure IsRationalSystem : Prop where
  algebraic : IsLAlgebraic A
  parameter (v) : (U v).IsFrobeniusSemisimple ∧ (U v).par = LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) A
  rational (v) : (∀ γ : ℂ ≃+* ℂ, ((U v).map γ.toRingHom).Iso (U v)) ∧ ∀ g, ∃ a : ℚ, ((U v).ρ g).trace = a
  euler (v) : ∃ Q : Polynomial ℚ, ∀ s : ℂ, D.linv v s = Polynomial.aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) Q
  completed : ∃ C η Λ, IsCompleted D w (Multiset.replicate m 0) C η Λ

structure IsRealization {ℓ : ℕ} [Fact ℓ.Prime] (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ)
    (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)) : Prop where
  satake : Matches σ (ρ.comp c.autCongr.symm.toMonoidHom) A
  compatible : IsExact σ ρ A fun _ => w
  cuspidal : A.card = 1 ↔ IsIrreducible ρ
  weilDeligne (v V) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne ρ v V →
    (∃ V', (V.map σ.toRingHom).IsFrobeniusSemisimplification V') ∧ ∀ V', (V.map σ.toRingHom).IsFrobeniusSemisimplification V' → V'.Iso (U v)
  factors : IsSerreFactors σ ρ D w
  pole : FontaineMazurTheory.HasTateMultiplicity (ρ.comp c.autCongr.symm.toMonoidHom) w m

def IndependenceAtEveryPlace : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsVariety d f → ∀ i : ℕ,
    ∃ (b : ℕ) (A : AutomorphicTensorProduct.Isob k) (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ b) (D : LocalFactors k) (m : ℕ), IsRationalSystem i A U D m ∧
      Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧
        (∃ ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ), IsCohomology f i ρ) ∧
        (∀ (r : ℕ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)), IsCohomology f i ρ → r = b) ∧
        ∀ (c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin b) (PadicAlgCl ℓ)),
          IsCohomology f i ρ → IsRealization i A U D m c σ ρ

end MainClauses.ArithmeticGeometry.Etale
