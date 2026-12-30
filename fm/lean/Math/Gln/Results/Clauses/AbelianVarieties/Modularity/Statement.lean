import Gln.Results.Clauses.AbelianVarieties.Statements.Statement
import Gln.Results.Clauses.AbelianVarieties.Statements.Hypotheses
import Gln.Results.Clauses.Motives.Projectors.Statement
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Statement
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Complex Matrix

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (AbelianVariety Pair WeightForm Rep Tate Constituent MatchesSystem GaloisGroup)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF Isob satI)

def conjugate {K C C' : Type} [Field K] [Field C] [Field C'] (P : Pair K C) (ψ : P.E →+* C') : Pair K C' where
  A := P.A
  simple := P.simple
  φ e := ψ (P.toImageField e)
  map_one e h := (congrArg ψ (Subtype.ext (P.map_one e h))).trans ψ.map_one
  map_add a b c h := (congrArg ψ (Subtype.ext (P.map_add a b c h))).trans (ψ.map_add _ _)
  map_mul a b c h := (congrArg ψ (Subtype.ext (P.map_mul a b c h))).trans (ψ.map_mul _ _)

def IsTate {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime] (A : AbelianVariety K) (ρ : GaloisGroup K →* GL (Fin N) (PadicAlgCl ℓ)) : Prop :=
  ∃ (T : Tate ℓ A) (h : T.N = N), ∀ g, (ρ g).val = ((T.ρ g).val.map (algebraMap _ _)).submatrix (Fin.cast h.symm) (Fin.cast h.symm)

variable {k : Fld} [NumberField k] {n : ℕ}

def IsWeightOne (π : CF k) : Prop := π.f.Unitary ∧ ∀ τ, ∀ z ∈ π.f.inf τ, z = 1 / 2 ∨ z = -1 / 2
def motivic (π : CF k) : CF k := normTwist (-1 / 2) π
def Same (f : WeightForm k) (π : CF k) : Prop := π.f.Unitary ∧ satI {π} =ᶠ[cofinite] f.α
def Belongs (P : Pair k ℂ) (π : CF k) : Prop := IsWeightOne π ∧ MatchesSystem P (satI {π})
def cohomology {ℓ : ℕ} [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (t : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)) : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ) :=
  (dual t).comp c.autCongr.toMonoidHom

section
variable {E : Type} [Field E] (τ : E →+* ℂ) (B : Isob k) (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ n) (D : LocalFactors k)

structure IsLFunction : Prop where
  main : Projector.IsLFunction τ 1 B U D 0
  hodge (ι) : ∀ a ∈ D.hodge ι, a = 0 ∨ a = 1
  gamma : ∃ m : ℕ, 2 * m = n * Module.finrank ℚ k ∧ ∀ s, D.gamma 1 s = Gammaℂ s ^ m
  euler (v) : ∃ Z : Multiset ℂ, (∀ s, D.linv v s = (Z.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
    ∀ α ∈ Z, IsIntegral ℤ α ∧ ∃ j ≤ 1, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j

structure IsGaloisSide {ℓ : ℕ} [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) : Prop where
  main : Projector.IsGaloisSide 1 B U D 0 c σ R
  weilDeligne (v V) : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne R v V → (V.map σ.toRingHom).Iso (U v)
end

def Forms : Prop := ∀ (k : Fld) [NumberField k], (∀ f : WeightForm k, ∃! π, Same f π) ∧ (∀ π : CF k, IsWeightOne π ↔ ∃ f, Same f π) ∧
  ∀ (f : WeightForm k) π, Same f π → π.rk = f.f.n ∧ (∀ τ, π.f.inf τ = f.l τ) ∧ ∀ P, MainClauses.AbelianCuspForms.Matches P f ↔ Belongs P π

def AtEveryPlace (P : Pair k ℂ) (π : CF k) : Prop :=
  ∃ U D, IsLFunction (n := π.rk) P.E.subtype {motivic π} U D ∧ (∀ τ, π.f.inf τ = (D.hodge τ).map fun a : ℤ => 1 / 2 - (a : ℂ)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), ∃ d, (∃ t : Rep k ℓ π.rk, Constituent P.A (fun e => σ.symm (P.φ e)) d t) ∧
      (∀ n d' (t : Rep k ℓ n), Constituent P.A (fun e => σ.symm (P.φ e)) d' t → n = π.rk ∧ d' = d) ∧
      ∀ c (t : Rep k ℓ π.rk), Constituent P.A (fun e => σ.symm (P.φ e)) d t → let R := cohomology c t.toMonoidHom
        IsGaloisSide {motivic π} U D c σ R ∧ ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway σ R (motivic π).f ∧ ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove σ R (motivic π).f ∧
          ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAway σ R (motivic π).f ∧ ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAbove σ R (motivic π).f

def MatchingPairs : Prop := ∀ (k : Fld) [NumberField k] (P : Pair k ℂ) (π : CF k), Belongs P π → NumberField P.E ∧ AtEveryPlace P π ∧ ∀ π', Belongs P π' → π' = π

structure IsModular (A : AbelianVariety k) (g : ℕ) (B : Isob k) (U : ∀ v, WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV k v).k (WeilDeligneTheory.ptV k v).P ℂ (2 * g)) (D : LocalFactors k) : Prop where
  dimension : topologicalKrullDim A.X.left = g
  main : IsLFunction (algebraMap ℚ ℂ) B U D
  hodge (τ) : D.hodge τ = Multiset.replicate g 0 + Multiset.replicate g 1
  equation : ∃ C η Λ, IsCompleted D 1 0 C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (2 - s)
  tate (ℓ : ℕ) [Fact ℓ.Prime] : (∃ ρ : GaloisGroup k →* GL (Fin (2 * g)) (PadicAlgCl ℓ), IsTate A ρ) ∧ ∀ T : Tate ℓ A, T.N = 2 * g
  galois (ℓ : ℕ) [Fact ℓ.Prime] (c) (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : GaloisGroup k →* GL (Fin (2 * g)) (PadicAlgCl ℓ)) : IsTate A ρ →
    (∀ B', Matches σ (dual ρ) B' ↔ B' = B) ∧ (∃ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (cohomology c ρ) R) ∧
    ∀ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (cohomology c ρ) R → IsGaloisSide B U D c σ R

def Modularity : Prop := ∀ (k : Fld) [NumberField k] (A : AbelianVariety k), ∃ g B U D, IsModular A g B U D

def Semisimplicity : Prop := ∀ (k : Fld) [NumberField k] (A : AbelianVariety k) (ℓ : ℕ) [Fact ℓ.Prime] (c N) (ρ : GaloisGroup k →* GL (Fin N) (PadicAlgCl ℓ)),
  IsTate A ρ → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (cohomology c ρ) (cohomology c ρ)

variable (k) in
structure Correspondence : Prop where
  automorphic (P : Pair k ℂ) : ∃! π, Belongs P π
  motivic (π : CF k) : IsWeightOne π → ∃ P, Belongs P π
  isogenous (P P' : Pair k ℂ) (π) : Belongs P π → (Belongs P' π ↔ P.Isogenous P')
  everyPlace (P : Pair k ℂ) (π) : Belongs P π → AtEveryPlace P π
  dual (P : Pair k ℂ) (π) : Belongs P π → Belongs P.bar (contragredient π)
  lie (P : Pair k ℂ) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c n d) (t : Rep k ℓ n) (e h) : Constituent P.A (fun e => σ.symm (P.φ e)) d t →
    ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (cohomology c t.toMonoidHom) e h → P.Index d ∧ P.LieDim (σ.toRingHom.comp (e.comp (algebraMap k Qb))) (d * h.count 1)
  fontaineMazur (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (c n) (t : Rep k ℓ n) : MainClauses.AbelianCuspForms.Irreducible t →
    ((∃ (P : Pair k (PadicAlgCl ℓ)) (d : ℕ), Constituent P.A P.φ d t) ↔ IsGeometric (MainClauses.ArithmeticGeometry.dual t.toMonoidHom) ∧ IsPure σ (cohomology c t.toMonoidHom) 1 ∧
      ∀ e h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights (cohomology c t.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1)

def Product : Prop := ∀ (k : Fld) [NumberField k] (P : Pair k ℂ) (d : ℕ) (π : (P.E →+* ℂ) → CF k) g B U D, P.Index d → (∀ ψ, Belongs (conjugate P ψ) (π ψ)) →
  IsModular P.A g B U D → B = ∑ᶠ ψ, Multiset.replicate d (motivic (π ψ)) ∧ Function.Injective π ∧
    (∀ v s, D.linv v s = ∏ᶠ ψ, LocalLanglandsTheory.localLFactorInv {π ψ} v (s - 1 / 2) ^ d ∧ D.eps v s = ∏ᶠ ψ, LocalLanglandsTheory.localEpsilonFactor {π ψ} v (s - 1 / 2) ^ d)

structure Result : Prop where
  choices : (∀ (k : Fld) [NumberField k], Nonempty (Qb ≃ₐ[k] AlgebraicClosure k)) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)
  forms : Forms
  nonempty (k : Fld) [NumberField k] : ∃ π : CF k, IsWeightOne π
  pairs : MatchingPairs
  modularity : Modularity
  semisimple : MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts → Semisimplicity
  automorphic : MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts → ∀ (k : Fld) [NumberField k] (P : Pair k ℂ), (∃ d, P.Index d) ∧ ∃ π, Belongs P π ∧ ∀ P', Belongs P' π ↔ P.Isogenous P'
  product : MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts → Product
  correspondence : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields → ∀ (k : Fld) [NumberField k], Correspondence k
  galoisForm : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields → ∀ (k : Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime], MainClauses.AbelianCuspForms.GaloisForm k ℓ

end MainClauses.ArithmeticGeometry.AbelianModularity
