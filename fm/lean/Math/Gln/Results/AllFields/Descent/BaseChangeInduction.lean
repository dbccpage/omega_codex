import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.AllFields.Descent.GaloisConjugation

set_option autoImplicit false

open scoped Classical

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
open Model (Has)

theorem st_moves : St_moves := fun a ε rec L f k _ _ F K _ _ _ _ _ h s σ c d e p q => by
  have E := models.2.2.2.1.2 f k F K h s σ c
  refine ⟨fun A B => ⟨fun ⟨n, φ, ψ, x, y, r⟩ => ((E A B n ψ ((q.family ..).1 y)).1 φ ((p.family ..).1 x)).1 r, fun r => ?_⟩,
    fun B A => ⟨fun ⟨n, ψ, φ, y, x, r⟩ => ((E A B n ψ ((q.family ..).1 y)).2 φ ((p.family ..).1 x)).1 r, fun r => ?_⟩,
    fun g => ((σ.trans g.toRingEquiv.symm).trans σ.symm).toRatAlgEquiv, Set.ext fun t => ?_,
    fun g B B' => ⟨fun ⟨n, ψ, χ, x, y, r⟩ => (moved_iff L σ g.toRingEquiv ((q.family ..).1 x) ((q.family ..).1 y)).1 r, fun r => ?_⟩⟩
  · obtain ⟨φ, x⟩ := p.forms.exist A
    obtain ⟨ψ, y⟩ : ∃ ψ : Fam K (AutomorphicTensorProduct.rank A), Has σ ψ B := (((transfers_holds.2.2.1 f k h A).2 B).2 r).1 ▸ q.forms.exist B
    exact ⟨_, φ, ψ, (p.family ..).2 x, (q.family ..).2 y, ((E A B _ ψ y).1 φ x).2 r⟩
  · obtain ⟨ψ, y⟩ := q.forms.exist B
    obtain ⟨φ, x⟩ : ∃ φ : Fam F (AutomorphicTensorProduct.rank B * Module.finrank F K), Has s φ A :=
      Model.degree h s σ ▸ (((transfers_holds.2.2.2.1 f k h B).2 A).2 r).1 ▸ p.forms.exist A
    exact ⟨_, ψ, φ, (q.family ..).2 y, (p.family ..).2 x, ((E A B _ ψ y).2 φ x).2 r⟩
  · rw [Finset.mem_coe, Transfer.aut, Finset.mem_filter_univ]
    constructor
    · rintro ⟨g, rfl⟩ x
      show σ.symm (g.symm (σ _)) = _
      rw [c, g.symm.commutes, ← c, σ.symm_apply_apply]
    · refine fun m => ⟨(AlgEquiv.ofRingEquiv (f := (σ.symm.trans t.toRingEquiv).trans σ) (s.surjective.forall.2 fun x => ?_)).symm, AlgEquiv.ext fun x => ?_⟩
      · show σ (t (σ.symm _)) = _
        rw [← c, σ.symm_apply_apply, m]
      · show σ.symm (σ (t (σ.symm (σ x)))) = _
        rw [σ.symm_apply_apply, σ.symm_apply_apply]
  · obtain ⟨ψ, x⟩ := q.forms.exist B
    have n : AutomorphicTensorProduct.rank B' = AutomorphicTensorProduct.rank B := r ▸ congrArg Multiset.sum (Multiset.map_map ..)
    obtain ⟨χ, y⟩ : ∃ χ : Fam K (AutomorphicTensorProduct.rank B), Has σ χ B' := n ▸ q.forms.exist B'
    exact ⟨_, ψ, χ, (q.family ..).2 x, (q.family ..).2 y, (moved_iff L σ g.toRingEquiv x y).2 r⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
