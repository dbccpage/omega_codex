import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.OperationsStatement
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.System

theorem algebraicTransfers_of (rec : IsobaricReciprocity) (ten : TensorProducts) (res : Restrictions) : AlgebraicTransfers := by
  obtain ⟨σ, -⟩ := FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  have key (K : CharactersWithLocalConditions.Fld) [NumberField K] : (∀ A : AutomorphicTensorProduct.Isob K, IsLAlgebraic A →
      ∃ ρ : Gal(AlgebraicClosure K/K) →* GL (Fin (AutomorphicTensorProduct.rank A)) (PadicAlgCl 2), IsGeometric ρ ∧ IsSemisimple ρ ∧ Matches σ ρ A) ∧
      ∀ (r : ℕ) (τ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl 2)) (Q : AutomorphicTensorProduct.Isob K → Prop), IsGeometric τ → IsSemisimple τ →
        (∀ Y, Matches σ τ Y ↔ Q Y) → (∃! Y, Q Y) ∧ ∀ Y, Q Y → IsLAlgebraic Y := by
    have : IsAlgClosure K CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) K⟩
    have h := rec.2 K (IsAlgClosure.equiv K CharactersWithLocalConditions.Qb (AlgebraicClosure K)) 2 σ
    refine ⟨h.galois, fun r τ Q g s iff => ?_⟩
    obtain ⟨Y, -, m⟩ := h.automorphic r τ g s
    exact ⟨⟨Y, (iff Y).1 m, fun Z k => h.form_unique r τ Z Y ((iff Z).2 k) m⟩, fun Z k => (h.compatible r τ Z g s ((iff Z).2 k)).1⟩
  intro F _ A alg
  obtain ⟨ρ, g, s, m⟩ := (key F).1 A alg
  refine ⟨fun B alg' => ?_, fun K _ h => ?_⟩
  · obtain ⟨ρ', g', s', m'⟩ := (key F).1 B alg'
    obtain ⟨⟨τ, t⟩, all⟩ := ten F 2 σ _ _ ρ ρ' g s g' s'
    exact (key F).2 _ τ _ (all τ t).1 (all τ t).2.1 ((all τ t).2.2 A B m m')
  · obtain ⟨⟨j, t⟩, all⟩ := res F K h
    obtain ⟨a, b, c⟩ := all j t 2 σ _ ρ g s
    exact (key K).2 _ _ _ a b (c A m)

end MainClauses.ArithmeticGeometry.System
