import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsStatement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry

def IsInduced {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} (res : H →* G) (ρ : H →* GL (Fin r) E) (τ : G →* GL (Fin n) E) : Prop :=
  ∃ e : (G ⧸ res.range) × Fin r ≃ Fin n, ∀ g x y a b,
    (τ g).val (e (x, a)) (e (y, b)) = Function.extend res (fun s => (ρ s).val a b) 0 (x.out⁻¹ * g * y.out)

def Inductions : Prop :=
  ∀ (F K : CharactersWithLocalConditions.Fld) [NumberField F] [NumberField K] (h : F ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
      IsGeometric ρ → IsSemisimple ρ → (∃ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsInduced res ρ τ) ∧
        ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsInduced res ρ τ → IsGeometric τ ∧ IsSemisimple τ ∧
          ∀ B, Matches σ ρ B → ∀ A, Matches σ τ A ↔ AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A

def AlgebraicInduction : Prop :=
  ∀ (F K : CharactersWithLocalConditions.Fld) [NumberField F] [NumberField K] (h : F ≤ K) (B : AutomorphicTensorProduct.Isob K), IsLAlgebraic B →
    (∃! A, AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A) ∧ ∀ A, AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A → IsLAlgebraic A

end MainClauses.ArithmeticGeometry
