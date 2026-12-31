import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement
import Gln.Results.Clauses.AutomorphicForms.Functoriality.UnitaryTrickProducts
import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open LocalLanglandsTheory Trick
open CharactersWithLocalConditions (Fld Gal)

theorem unitaryTrick : UnitaryTrick := by
  refine ⟨fun n m r => ⟨fun h p q => Trick.holomorphic (h p q), Trick.algebraic r⟩, fun k _ s E _ n m r₀ c => ?_⟩
  let r₁ : LGroup k E n →* GL (Fin m) ℂ := Unitary.toUnits.comp r₀
  obtain ⟨R, cR, hol, e⟩ := extend (τ := fun i => Emb k (E i)) (n := n) ((Units.coeHom _).comp (r₁.comp SemidirectProduct.inl))
    (continuous_subtype_val.comp (c.comp (continuous_id.prodMk continuous_const)))
  have e' (u) : R.toHomUnits (incl u) = r₁ (SemidirectProduct.inl u) := Units.ext (e u)
  have conj (σ : Gal k) : R.toHomUnits.comp (galoisPermuteComplexDual k E n σ).toMonoidHom = (MulAut.conj ((r₁.comp SemidirectProduct.inr) σ)).toMonoidHom.comp R.toHomUnits := by
    refine MonoidHom.ext fun a => Units.ext ?_
    refine IsHolomorphicAlongEntireCurves.unique (F := fun a => R (galoisPermuteComplexDual k E n σ a)) (fun γ d => hol.ent (fun z => galoisPermuteComplexDual k E n σ (γ z)) fun i t => d i _)
      (hol.ent.mul (r₁ (SemidirectProduct.inr σ)).val (r₁ (SemidirectProduct.inr σ))⁻¹.val) (fun u => ?_) a
    refine (e (permute k E n σ u)).trans ?_
    show (r₁ (SemidirectProduct.inl (permute k E n σ u))).val = _
    rw [SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul, ← e']
    rfl
  refine ⟨SemidirectProduct.lift R.toHomUnits (r₁.comp SemidirectProduct.inr) conj, ⟨⟨?_, fun p q => ?_⟩, fun a => ?_⟩, fun r h => ?_⟩
  · exact ((continuous_toHomUnits cR).comp continuous_fst).mul (continuous_toUnits.comp (c.comp (continuous_const.prodMk continuous_snd)))
  · refine (hol p q).imp fun φ h a => ⟨(h a).1, .trans ?_ (h a).2⟩
    exact congrArg (fun g : GL (Fin m) ℂ => g.val p q) (SemidirectProduct.lift_inl _ _ conj a)
  · show R.toHomUnits (incl a.left) * r₁ (SemidirectProduct.inr a.right) = r₁ a
    rw [e', ← map_mul, SemidirectProduct.inl_left_mul_inr_right]
  · refine SemidirectProduct.hom_ext ?_ ?_
    · rw [SemidirectProduct.lift_comp_inl]
      refine MonoidHom.ext fun a => Units.ext ?_
      exact (IsHolomorphicInEntries.ent (F := fun a => (r ⟨a, 1⟩).val) h.1.2).unique hol.ent
        (fun u => (congrArg Units.val (h.2 (SemidirectProduct.inl u))).trans (e u).symm) a
    · rw [SemidirectProduct.lift_comp_inr]
      refine MonoidHom.ext fun σ => .trans (congrArg r ?_) (h.2 (SemidirectProduct.inr σ))
      exact SemidirectProduct.ext (map_one incl).symm rfl

end MainClauses.ArithmeticGeometry.FunctorialOperations
