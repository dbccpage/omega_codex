import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Statement
import Gln.Results.Clauses.AbelianVarieties.Modularity.Statement

set_option autoImplicit false

open NumberField Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Tate Constituent GaloisGroup CitedAbelianVarietyFacts GaloisFormAllNumberFields CorrespondenceAllNumberFields)
open AutomorphicRepresentation (Fam)
open Model (Geometric Isobaric Matching)
open AbelianModularity (IsTate)

section
variable (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) {F : Type} [Field F] [NumberField F] {n : ℕ}

structure IsWeightOne {E : Type} [Field E] (τ : E →+* ℂ) (ψ : Fam F n) (D : Factors F) : Prop where
  main : IsLFunction ε rec 1 ψ D 0
  hodge (ι) : ∀ a ∈ D.hodge ι, a = 0 ∨ a = 1
  gamma : ∃ m : ℕ, 2 * m = n * Module.finrank ℚ F ∧ ∀ s, D.gamma 1 s = Gammaℂ s ^ m
  euler (v) : (∃ Q : Polynomial E, ∀ s : ℂ, D.linv v s = Q.eval₂ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
    ∃ Z : Multiset ℂ, (∀ s, D.linv v s = (Z.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod) ∧
      ∀ α ∈ Z, IsIntegral ℤ α ∧ ∃ j ≤ 1, ‖α‖ ^ 2 = (Ideal.absNorm v.asIdeal : ℝ) ^ j

structure IsModular (A : AbelianVariety F) (g : ℕ) (ψ : Fam F (2 * g)) (D : Factors F) : Prop where
  dimension : topologicalKrullDim A.X.left = g
  main : IsWeightOne ε rec (algebraMap ℚ ℂ) ψ D
  hodge (τ) : D.hodge τ = Multiset.replicate g 0 + Multiset.replicate g 1
  equation : ∃ C η Λ, IsCompleted D 1 0 C η Λ ∧ (η = 1 ∨ η = -1) ∧ ∀ s, Λ s = η * Λ (2 - s)
  tate (ℓ : ℕ) [Fact ℓ.Prime] : (∃ ρ : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ), IsTate A ρ) ∧ ∀ T : Tate ℓ A, T.N = 2 * g
  galois (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : GaloisGroup F →* GL (Fin (2 * g)) (PadicAlgCl ℓ)) : IsTate A ρ →
    Matching ι (dual ρ) ψ ∧ (∃ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (dual ρ) R) ∧ (∀ R, ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (dual ρ) R → IsGaloisSide rec 1 ψ D 0 ι R) ∧
    (CitedAbelianVarietyFacts → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsSemisimplification (dual ρ) (dual ρ))

def Belongs (P : Pair F ℂ) (ψ : Fam F n) : Prop :=
  (∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.Rec rec ψ) ∧ ∃ D, IsWeightOne ε rec P.E.subtype ψ D ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ), ∃ d,
    (∃ t : Rep F ℓ n, Constituent P.A (fun e => ι.symm (P.φ e)) d t) ∧ (∀ n' d' (t : Rep F ℓ n'), Constituent P.A (fun e => ι.symm (P.φ e)) d' t → n' = n ∧ d' = d) ∧
    ∀ t : Rep F ℓ n, Constituent P.A (fun e => ι.symm (P.φ e)) d t → IsGaloisSide rec 1 ψ D 0 ι (dual t.toMonoidHom)

def HasWeightsZeroOne (ψ : Fam F n) : Prop := ∀ τ l u, CompletedLFunctionResults.wt (ψ.inf τ) l u ≠ ⊥ → u + l / 2 = 0 ∨ u + l / 2 = -1

variable (F)

def Modularity : Prop := ∀ A : AbelianVariety F, ∃ g ψ D, IsModular ε rec A g ψ D

def Pairs : Prop := ∀ P : Pair F ℂ, NumberField P.E ∧ ∃ (n : ℕ) (ψ : Fam F n), Belongs ε rec P ψ ∧ HasWeightsZeroOne ψ ∧ (∀ ψ' : Fam F n, Belongs ε rec P ψ' ↔ ψ.Iso ψ') ∧
  ∀ P', Belongs ε rec P' ψ ↔ P.Isogenous P'

def Example : Prop := ∃ (n : ℕ) (ψ : Fam F n) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal ∧ π.Rec rec ψ ∧ π.HasCentralExponent₃ (-1 / 2) ∧ HasWeightsZeroOne ψ

def Converse : Prop :=
  (∀ (n : ℕ) (ψ : Fam F n) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal → π.Rec rec ψ → π.HasCentralExponent₃ (-1 / 2) → HasWeightsZeroOne ψ → ∃ P, Belongs ε rec P ψ) ∧
  ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (t : Rep F ℓ n), MainClauses.AbelianCuspForms.Irreducible t →
    ((∃ (P : Pair F (PadicAlgCl ℓ)) (d : ℕ), Constituent P.A P.φ d t) ↔ Geometric (dual t.toMonoidHom) ∧ IsPure ι (dual t.toMonoidHom) 1 ∧
      ∀ e h, HasWeights (dual t.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1)
end

def AbelianVarieties : Prop := Result ∧ (CorrespondenceAllNumberFields → GaloisFormAllNumberFields) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Modularity ε rec F ∧ Example rec F ∧ (CitedAbelianVarietyFacts → Pairs ε rec F) ∧ (CorrespondenceAllNumberFields → Pairs ε rec F ∧ Converse ε rec F)

end MainClauses.ArithmeticGeometry.Field
