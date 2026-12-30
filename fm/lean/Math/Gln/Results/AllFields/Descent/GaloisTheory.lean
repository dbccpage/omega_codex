import Gln.Results.AllFields.Descent.Reduction
import Gln.Results.Clauses.AutomorphicForms.Transfer.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld Qb Gal)

theorem exists_onto {f k : Fld} {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsGalois F K] {h : f ≤ k} {s : f ≃+* F} {σ : k ≃+* K}
    (c : ∀ a : f, σ (IntermediateField.inclusion h a) = algebraMap F K (s a)) :
    ∃ p : Gal f →* Gal(K/F), Function.Surjective p ∧ ∀ g, p g = 1 ↔ g.1 ∈ Gal k := by
  let _ : Algebra F Qb := ((algebraMap f Qb).comp s.symm.toRingHom).toAlgebra
  let _ : Algebra K Qb := ((algebraMap k Qb).comp σ.symm.toRingHom).toAlgebra
  have : IsScalarTower F K Qb := .of_algebraMap_eq fun x => by
    obtain ⟨x, rfl⟩ := s.surjective x
    show ((s.symm (s x) : f) : Qb) = (σ.symm (algebraMap F K (s x)) : k)
    rw [← c, s.symm_apply_apply, σ.symm_apply_apply]
    rfl
  have : IsScalarTower ℚ F Qb := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F Qb := .tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, inferInstance⟩
  let u : Gal f →* Gal(Qb/F) :=
    { toFun g := AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) fun x => Transfer.mem_gal.1 g.2 _ (s.symm x).2
      map_one' := rfl
      map_mul' _ _ := rfl }
  have e (g : Gal f) (x : K) : ((σ.symm (AlgEquiv.restrictNormalHom K (u g) x) : k) : Qb) = g.1 (σ.symm x) := (u g).restrictNormal_commutes K x
  refine ⟨(AlgEquiv.restrictNormalHom K).comp u, (AlgEquiv.restrictNormalHom_surjective Qb).comp fun g => ?_, fun g => ⟨fun o => Transfer.mem_gal.2 fun x m => ?_, fun m => AlgEquiv.ext fun x => ?_⟩⟩
  · refine ⟨⟨g.restrictScalars ℚ, Transfer.mem_gal.2 fun x m => ?_⟩, rfl⟩
    have : g ((s.symm (s ⟨x, m⟩) : f) : Qb) = (s.symm (s ⟨x, m⟩) : f) := g.commutes (s ⟨x, m⟩)
    rwa [s.symm_apply_apply] at this
  · have := e g (σ ⟨x, m⟩)
    rw [show AlgEquiv.restrictNormalHom K (u g) = 1 from o, AlgEquiv.one_apply, σ.symm_apply_apply] at this
    exact this.symm
  · exact σ.symm.injective (Subtype.ext ((e g x).trans (Transfer.mem_gal.1 m _ (σ.symm x).2)))

theorem st_fields : St_fields := fun f k _ _ F K _ _ _ _ _ h s σ c => by
  replace c : ∀ a : f, σ (IntermediateField.inclusion h a) = algebraMap F K (s a) := c
  refine ⟨fun _ => ?_, fun θ θ' ⟨J, a, b⟩ ⟨J', a', b'⟩ res => ?_⟩
  · obtain ⟨p, onto, ker⟩ := exists_onto c
    refine ⟨⟨h, fun g hg x hx => ?_⟩, fun cyc => ⟨_, (transfers_holds.2.2.2.2.2.2.2.2.2.2.2.1 f k h).2 _ ((zmodCyclicMulEquiv cyc).symm.toMonoidHom.comp p)
      ((zmodCyclicMulEquiv cyc).symm.surjective.comp onto) fun g => (zmodCyclicMulEquiv cyc).symm.map_eq_one_iff.trans (ker g)⟩⟩
    lift g to Gal f using hg
    lift x to Gal f using CharactersWithLocalConditions.Gal_anti h hx
    refine (ker (g * x * g⁻¹)).1 ?_
    rw [map_mul, map_mul, (ker x).2 hx, mul_one, map_inv, mul_inv_cancel]
  have b (u x) : J (θ.symm u x) = u (J x) := by rw [← b, θ.apply_symm_apply]
  refine ⟨fun ⟨j, d, e⟩ => ⟨(J.trans j).trans J'.symm, fun x => J'.symm_apply_eq.2 ?_, fun g x => J'.symm_apply_eq.2 ?_⟩,
    fun ⟨j, d, e⟩ => ⟨(J.symm.trans j).trans J', s.surjective.forall.2 fun x => ?_, θ'.surjective.forall.2 fun g => J.surjective.forall.2 fun x => ?_⟩⟩
  · show j (J _) = _
    rw [a, d, a', c]
  · show j (J (θ.symm (res (θ' g)) x)) = J' (g (J'.symm (j (J x))))
    rw [b, e, ← b', J'.apply_symm_apply]
  · show J' (j (J.symm _)) = _
    rw [← a, J.symm_apply_apply, d, a', c]
  · show J' (j (J.symm _)) = θ' g (J' (j (J.symm (J x))))
    rw [← b, J.symm_apply_apply, J.symm_apply_apply, b', ← e]
    rfl

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
