import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open FunctorialOperations

theorem buzzardGee (S : Shapiro) (G : Geometric) (ex : Existence) (rc : IsobaricReciprocity)
    (iso : ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ n : ℕ) [Fact ℓ.Prime] (τ τ' : FunctorialOperations.Rep F ℓ n), ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic τ τ' → IsGeometric τ → IsSemisimple τ → IsGeometric τ' ∧ IsSemisimple τ') :
    BuzzardGee := fun k _ s E _ h ℓ _ c j σ n => by
  obtain ⟨onto, S⟩ := S k s E h ℓ c j σ n
  replace G := G k s E h ℓ c j σ n
  refine ⟨fun A a => ?_, fun ρ => ⟨fun g => ?_, fun A ⟨τ, e, a⟩ => ?_⟩⟩
  · obtain rfl : (fun i => AutomorphicTensorProduct.rank (A i)) = n := funext fun i => (a i).2
    choose τ t using fun i => (ex _ (j i) ℓ σ).1 (A i) (a i).1
    exact (onto τ).imp fun ρ e => ⟨τ, e, t⟩
  · obtain ⟨τ, e, one⟩ := (S ρ).1
    choose A a u using fun i => ((ex _ (j i) ℓ σ).2 _ (τ i) ((G ρ τ e).1 g i).1 ((G ρ τ e).1 g i).2).1
    exact ⟨A, ⟨τ, e, a⟩, fun A' ⟨τ', e', a'⟩ => funext fun i => u i _ (one τ' e' ▸ a' i)⟩
  · have g := (G ρ τ e).2 fun i => ⟨(a i).geometric, (a i).semisimple⟩
    have u (i τ') := (rc.2 _ (j i) ℓ σ).representation_unique _ (τ i) τ' (A i) (a i).geometric.continuous (a i).semisimple
    refine ⟨((S ρ).2 τ e).1.2 fun i => (a i).geometric.continuous, g, fun ρ' => ⟨fun ⟨τ', e', a'⟩ => (((S ρ).2 τ e).2 ρ' τ' e').2 fun i =>
      (u i _ (a' i).geometric.continuous (a' i).semisimple (a i).weak).1 (a' i).weak, fun q => ?_⟩, fun m r alg => ((ex k c ℓ σ).2 m _ (g m r alg).1 (g m r alg).2).1⟩
    obtain ⟨τ', e', -⟩ := (S ρ').1
    refine ⟨τ', e', fun i => ?_⟩
    have q := (((S ρ).2 τ e).2 ρ' τ' e').1 q i
    obtain ⟨x, y⟩ := iso _ ℓ _ _ _ q (a i).geometric (a i).semisimple
    exact (((ex _ (j i) ℓ σ).2 _ _ x y).2 _).2 ((u i _ x.continuous y (a i).weak).2 q)

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
