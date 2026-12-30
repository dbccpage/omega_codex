import Gln.Results.AllFields.WeilDeligneOperations.LocalStatement
import Gln.Results.AllFields.WeilDeligneOperations.AwayFromEll

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.FunctorialOperations.Local MainClauses.ArithmeticGeometry.FunctorialOperations.WeilDeligneOperations

theorem awayEll : OperationsAwayFromEll := fun F _ i ℓ n _ σ ρ v V _ away hV => by
  obtain ⟨Φ, t, a, b, c⟩ := (isComplexWeilDeligneOf_iff away).1 hV
  have fin {m : ℕ} {τ : Rep F ℓ m} {U T} (hU : IsComplexWeilDeligneOf i σ τ v U) (k : With Φ (fun s => σ (t s)) (onWeil i σ τ v) T) : U.Iso T :=
    iso_of away hU ((isComplexWeilDeligneOf_iff away).2 ⟨Φ, t, a, b, k⟩)
  refine ⟨⟨fun ρ' V' ⟨T, e⟩ hV' => ?_, fun m ρ' τ V' U _ e hV' hU => ?_, fun m ρ' τ V' U _ e hV' hU => ?_,
    fun U hU => ⟨contra V, ⟨fun _ => rfl, rfl⟩, fin hU c.dual⟩, fun K _ j h res w U r o hU => ?_⟩, fun m r τ U alg e hU => ?_⟩
  · refine iso_trans (iso_conjugate (GeneralLinearGroup.map σ.toRingHom T) V) (iso_symm (fin hV' (c.conj _ fun w => ?_)))
    refine (congrArg (GeneralLinearGroup.map σ.toRingHom) (e _)).trans ?_
    rw [map_mul, map_mul, map_inv]
    rfl
  · obtain ⟨V₁, iso, k⟩ := exists_same away hV' a b
    refine ⟨complexWeilDeligneSum V V', ⟨fun _ => rfl, rfl⟩, iso_trans (fin hU (c.sum k fun w => ?_)) (iso_sum V iso)⟩
    refine (congrArg (Matrix.map · σ.toRingHom) (e _)).trans (Matrix.ext fun p q => ?_)
    change σ.toRingHom (fromBlocks _ 0 0 _ (finSumFinEquiv.symm p) (finSumFinEquiv.symm q)) = fromBlocks _ 0 0 _ (finSumFinEquiv.symm p) (finSumFinEquiv.symm q)
    rcases finSumFinEquiv.symm p with p | p <;> rcases finSumFinEquiv.symm q with q | q
    exacts [rfl, map_zero _, map_zero _, rfl]
  · obtain ⟨V₁, iso, k⟩ := exists_same away hV' a b
    refine ⟨WeilDeligneOperations.tensor V V', isTensor V V', iso_trans (fin hU (c.tensor k fun w => ?_)) (iso_tensor V iso)⟩
    exact (congrArg (Matrix.map · σ.toRingHom) (e _)).trans (Matrix.ext fun p q => map_mul σ.toRingHom _ _)
  · have away' : (ℓ : 𝓞 K) ∉ w.asIdeal := fun k => away (Eq.le o (Ideal.mem_comap.2 (by rwa [map_natCast])))
    have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
    obtain ⟨T, tT, -⟩ := st_wd.restriction _ _ _ _ V ov
    obtain ⟨Z, z⟩ := exists_conj (i := i) (σ := σ) (ρ := ρ) (v := v) (w := w) j r ov.mem
    obtain ⟨Φ', -, a', -⟩ := (isComplexWeilDeligneOf_iff away').1 hU
    let L := (MulAut.conj Z⁻¹).toMonoidHom.comp (onWeil j σ (ρ.comp res) w)
    have val (g : (ptV K w).W) (g' : (ptV F v).W) (e : (g' : GQ) = (mv (ptV F v) (ptV K w))⁻¹ * g * mv (ptV F v) (ptV K w)) : L g = onWeil i σ ρ v g' := by
      change Z⁻¹ * _ * Z⁻¹⁻¹ = _
      rw [z g g' e]
      group
    obtain ⟨c', k⟩ := exists_with (x := ptV K w) (L := L) (V := T) (t := fun g => σ (t ((mv (ptV F v) (ptV K w))⁻¹ * g * mv (ptV F v) (ptV K w)))) a'
      (fun g mem => by
        obtain ⟨g', e, e'⟩ := tT.1 g
        rw [val g g' e, e', tT.2, ← e]
        exact c.inertia g' (e ▸ ov.memI.1 (ov.leI mem)))
      fun g => by
        obtain ⟨g', e, e'⟩ := tT.1 g
        rw [val g g' e, e', tT.2]
        exact c.each a g'
    refine ⟨T, tT, iso_trans (iso_of away' hU ((isComplexWeilDeligneOf_iff away').2 ⟨Φ', _, a', isT_restrict ov b, k.conj Z fun g => ?_⟩))
      (iso_symm (iso_trans (iso_conjugate _ T) (iso_conjugate Z _)))⟩
    change _ = Z * (Z⁻¹ * _ * Z⁻¹⁻¹) * Z⁻¹
    group
  · obtain ⟨T, k⟩ := exists_composite alg V
    exact ⟨T, k, fin hU (c.composite k fun w => e _)⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
