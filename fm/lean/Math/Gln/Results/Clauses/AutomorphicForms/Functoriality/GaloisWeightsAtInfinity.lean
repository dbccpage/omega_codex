import Gln.Results.Clauses.AutomorphicForms.Functoriality.Steps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.StrongCompatibility

set_option autoImplicit false

open NumberField

namespace MainClauses.ArithmeticGeometry.FunctorialOperations

theorem existence (h : IsobaricReciprocity) : Existence := by
  intro F _ i ℓ _ σ
  have H := h.2 F i ℓ σ
  have key (n : ℕ) (ρ : Rep F ℓ n) (A : AutomorphicTensorProduct.Isob F) (g : IsGeometric ρ) (s : IsSemisimple ρ) (m : MainClauses.ArithmeticGeometry.Matches σ ρ A) : Corresponds i σ ρ A := by
    obtain ⟨alg, -, wt, e⟩ := H.compatible n ρ A g s m
    refine ⟨g, s, alg, m, ⟨wt, e⟩, fun v => ⟨(e.finite v).1.elim fun V hV => ⟨_, V, hV, rfl⟩, ?_⟩⟩
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) (H.frobenius n ρ g s v V hV) _, (e.finite v).2 V hV⟩
  refine ⟨fun A alg => (H.galois A alg).imp fun ρ t => key _ ρ A t.1 t.2.1 t.2.2, fun n ρ g s => ⟨?_, fun A => ⟨fun c => c.weak, key n ρ A g s⟩⟩⟩
  obtain ⟨A, -, m⟩ := H.automorphic n ρ g s
  exact ⟨A, key n ρ A g s m, fun B c => H.form_unique n ρ B A c.weak m⟩

theorem st_weights : St_weights := by
  intro F _ i ℓ n _ σ ρ A c e h
  obtain ⟨wt, x⟩ := c.exact
  obtain ⟨⟨h₀, own, -⟩, k⟩ := x.weights e
  have key (h : Multiset ℤ) (w : Weights i ρ e h) :
      h.map (Int.cast : ℤ → ℂ) = (BaseChangeAndInduction.pE A (σ.toRingHom.comp (e.comp (algebraMap F CharactersWithLocalConditions.Qb)))).map fun a : ℤ × ℂ => -(a.2 + (a.1 : ℂ) / 2) := by
    obtain ⟨a, rfl, ha⟩ := k h w
    rw [BaseChangeAndInduction.pE, Multiset.map_bind, Multiset.map_bind]
    refine Multiset.bind_congr fun π mem => ?_
    rw [ha π mem, Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  refine ⟨key h, fun t => ?_⟩
  obtain rfl : h = h₀ := Multiset.map_injective Int.cast_injective (t.trans (key h₀ own).symm)
  exact own

end MainClauses.ArithmeticGeometry.FunctorialOperations
