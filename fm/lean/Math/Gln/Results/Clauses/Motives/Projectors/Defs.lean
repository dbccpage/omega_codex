import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.CohomologyStatements
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix TensorProduct UnitarySimilitudeShimura

namespace MainClauses.ArithmeticGeometry.Projector

variable {k : CharactersWithLocalConditions.Fld} {X : Scheme.{0}} {d : ℕ} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ)

abbrev Cohomology : Type := (EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap k CharactersWithLocalConditions.Qb)) i

abbrev Operator : Type := Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Cohomology f ℓ i)

def galois (g : Gal(CharactersWithLocalConditions.Qb/k)) : Module.End ℚ_[ℓ] (Cohomology f ℓ i) :=
  (EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap k CharactersWithLocalConditions.Qb) (g : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) i

variable (d) in
structure Correspondence where
  C : Scheme.{0}
  g : C ⟶ Spec (.of k)
  c₁ : C ⟶ X
  c₂ : C ⟶ X
  h₁ : c₁ ≫ f = g
  h₂ : c₂ ≫ f = g
  variety : ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d g
  finite : IsFinite c₂
  etale : Etale c₂

variable {f}

def Correspondence.act (c : Correspondence d f) : Module.End ℚ_[ℓ] (Cohomology f ℓ i) :=
  (EtaleCohomologyTheory.W ℓ).tr (bcMap _ c.c₂ c.h₂) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (bcMap _ c.c₁ c.h₁) i

def pullBack (e : End (Over.mk f)) : Module.End ℚ_[ℓ] (Cohomology f ℓ i) :=
  (EtaleCohomologyTheory.W ℓ).pull (bcMap (f := f) (f' := f) _ e.left (Over.w e)) i

variable {ℓ i}

def combination {E : Type} [Field E] {I : Type*} (u : I → Module.End ℚ_[ℓ] (Cohomology f ℓ i)) (p : I →₀ E) (j : E →+* PadicAlgCl ℓ) : Operator f ℓ i :=
  p.sum fun c a => j a • (u c).baseChange (PadicAlgCl ℓ)

def IsImage (u : Operator f ℓ i) {n : ℕ} (T : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  ∃ ι : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Cohomology f ℓ i, Function.Injective ι ∧ ι.range = LinearMap.range u ∧
    ∀ g x, ι ((T g).val *ᵥ x) = (galois f ℓ i g).baseChange (PadicAlgCl ℓ) (ι x)

def IsRealisation (u : Operator f ℓ i) (m : ℤ) {n : ℕ} (R : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  IsIdempotentElem u ∧ ∃ T, IsImage u T ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m T R

end MainClauses.ArithmeticGeometry.Projector
