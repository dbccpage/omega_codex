import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.Reciprocity.LocalLanglands.GodementJacquet.RankinSelbergFactors
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GodementJacquetFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.IrreducibleRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.WeilGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.SymmetricPowerTerm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ZetaIntegralIdeal

set_option autoImplicit false

open NumberField Complex MeasureTheory

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt Par psi epsPsi)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv tenP dualP parameterDim shift)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open GeneralLinearForms.LocalBijection (Irr Factors dual nu absPow)
open GeneralLinearForms.LocalLanglandsComparisonSteps (emb DualOf underlyingRep)

namespace AreFactors
variable {x : Pt} {φ φ' : Par x} {β β' : Multiset ℂ} {P P' : ℂ → ℂ}
theorem zero : AreFactors (0 : Par x) 0 1 := ⟨Multiset.notMem_zero _, fun _ => ⟨rfl, rfl⟩⟩
theorem add (h : AreFactors φ β P) (h' : AreFactors φ' β' P') : AreFactors (φ + φ') (β + β') (P * P') :=
  ⟨fun m => (Multiset.mem_add.1 m).elim h.1 h'.1, fun s => by
    rw [eulerFactorPolynomial, ParameterLFactorInv, epsPsi, Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add, Multiset.prod_add]
    exact ⟨congrArg₂ (· * ·) (h.2 s).1 (h'.2 s).1, congrArg₂ (· * ·) (h.2 s).2 (h'.2 s).2⟩⟩
theorem twist (h : AreFactors φ β P) (r : ℝ) : AreFactors (shift r φ) (β.map (· * qs x.v r)) fun s => P (s + r) := by
  have q : (RamanujanSelberg.q x.v : ℂ) ≠ 0 := ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ x.v).ne'
  have e (s : ℂ) (t : ℝ) : s + r + t = s + (t + r : ℝ) := by push_cast; ring
  refine ⟨fun m => ?_, fun s => ⟨.trans ?_ ((h.2 (s + r)).1.trans ?_), (h.2 (s + r)).2.trans ?_⟩⟩
  · obtain ⟨z, m, k⟩ := Multiset.mem_map.1 m
    exact (mul_eq_zero.1 k).elim (fun o => h.1 (o ▸ m)) fun o => q ((cpow_eq_zero_iff _ _).1 o).1
  · rw [eulerFactorPolynomial, eulerFactorPolynomial, Multiset.map_map, qs, qs, qs, neg_add, cpow_add _ _ q]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => by rw [Function.comp_apply]; ring)
  · rw [ParameterLFactorInv, ParameterLFactorInv, shift, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => congrArg ((WeilDeligneTheory.locOf x).Linv a.1) (e s a.2))
  · rw [epsPsi, epsPsi, shift, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => congrArg (WeilDeligneTheory.indecomposableEpsilon x (psi x) a.1) (e s a.2))
theorem unique (h : AreFactors φ β P) (h' : AreFactors φ β' P') : β = β' ∧ P = P' := by
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact x.k
  have one : (1 : ℂ → ℂ) ∈ GeneralLinearForms.GodementJacquetLocalFactors.laurent x.v := Submodule.subset_span ⟨0, funext fun s => zpow_zero _⟩
  have d := (GeneralLinearForms.GodementJacquetLocalFactors.s_laurent x.k x.v).dvd
  exact ⟨le_antisymm (d _ _ h.1 1 one fun s => ((h'.2 s).1.trans (h.2 s).1.symm).trans (one_mul _).symm) (d _ _ h'.1 1 one fun s => ((h.2 s).1.trans (h'.2 s).1.symm).trans (one_mul _).symm),
    funext fun s => (h.2 s).2.trans (h'.2 s).2.symm⟩
end AreFactors

theorem s_same : St_same := fun x p i a ε par W T K => by
  have F := K.factors
  have B := K.loc.correspondence.toIsBijection
  have g := (LocalCoefficients.wlf.psi.std x).2
  have std := (W.standard _ _).2 ⟨W.measure _ g, rfl⟩
  have one (c : WeilDeligneTheory.IrrF x) : ∃ θ β P, DualOf i θ ({(c, 0)} : Par x) ∧ Factors x.v ε θ β P ∧ AreFactors ({(c, 0)} : Par x) β P := by
    obtain ⟨θ, ⟨d, e⟩, ne, u⟩ := (GeneralLinearForms.LocalLanglandsComparisonSteps.s_term GeneralLinearForms.LocalLanglandsComparisonSteps.s_weil x).2 p i K.induces c
    have pos : 0 < d := Nat.pos_of_ne_zero fun z => ne (GeneralLinearForms.Cuspidal.eq_zero_of_isChar (z ▸ e))
    obtain ⟨π, rfl⟩ := B.surjective θ pos (GeneralLinearForms.LocalBijection.ParameterSlopeDecomposition.param_of_isChar e)
    obtain ⟨⟨β, P⟩, f, -⟩ := F.factors d _ (B.parameter π)
    obtain ⟨⟨β', P'⟩, f', -⟩ := F.factors d _ (F.closed d d _ _ (B.parameter π) (B.parameter π)).1
    have gen := (W.generic d π _).1 ((K.generic d π _ _ std).1.2 ⟨_, .one π π 0 ((B.tempered π).2 ⟨d, e⟩) ⟨.refl .., fun _ _ => by simp [absPow]⟩⟩)
    have k := (godementJacquet.2 x d (underlyingRep π) _ pos ((GeneralLinearForms.LocalLanglandsComparisonSteps.s_good x d).2 π π).1 g gen).2 _ _ _ (W.zeta d π _ β β' P g (K.corollaries.standard d π _ _ β β' P P' std f f'))
    refine ⟨_, β, P, u, f, fun m => (F.size _ β P 0 f 0 m).1 rfl, fun s => ?_⟩
    rw [(K.dualOfIffEq d π _).1 u]
    exact ⟨(MainClauses.ArithmeticGeometry.Dict.Zeta.eval_eulP ..).symm.trans (k s).1, (k s).2.2⟩
  have all (φ : Par x) : ∃ θ β P, DualOf i θ φ ∧ Factors x.v ε θ β P ∧ AreFactors φ β P := by
    induction φ using Multiset.induction_on with
    | empty => exact ⟨0, 0, 1, fun _ _ _ => rfl, F.zero, .zero⟩
    | cons c φ ih =>
      obtain ⟨θ, β, P, u, f, k⟩ := one c.1
      obtain ⟨θ', β', P', u', f', k'⟩ := ih
      have e : c ::ₘ φ = shift c.2 ({(c.1, 0)} : Par x) + φ := congrArg (fun r => (c.1, r) ::ₘ φ) (zero_add c.2).symm
      rw [e]
      exact ⟨_, _, _, (T.operations _ _ _ _ ((T.operations _ _ _ _ u u).2.2.2 c.2) u').1, F.add _ _ _ _ _ _ (F.shift _ _ _ _ f) f', (k.twist c.2).add k'⟩
  intro θ φ h
  obtain ⟨θ', β, P, u, f, k⟩ := all φ
  obtain rfl := (T.left φ).1.unique h u
  refine ⟨⟨β, P, f⟩, fun β' P' => ⟨fun f' => ?_, fun k' => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := F.unique _ _ _ _ _ f f'
    exact k
  · obtain ⟨rfl, rfl⟩ := k.unique k'
    exact f

theorem s_representations : St_representations := fun x p i a ε par W T K O => by
  have B := K.loc.correspondence.toIsBijection
  have g := (LocalCoefficients.wlf.psi.std x).2
  have std := (W.standard _ _).2 ⟨rfl, rfl⟩
  have u {n} (π : Irr x.v n) := (K.dualOfIffEq n π _).2 rfl
  have both {θ φ} (h : DualOf i θ φ) : ∃ β β' P P', Factors x.v ε θ β P ∧ Factors x.v ε (dual θ) β' P' ∧ AreFactors φ β P ∧ AreFactors (dualP φ) β' P' := by
    have h' := (T.operations _ _ _ _ h h).2.2.1
    obtain ⟨β, P, f⟩ := (O.factors _ _ h).1
    obtain ⟨β', P', f'⟩ := (O.factors _ _ h').1
    exact ⟨β, β', P, P', f, f', ((O.factors _ _ h).2 _ _).1 f, ((O.factors _ _ h').2 _ _).1 f'⟩
  refine ⟨fun n π => u π, fun n π => ?_, fun m π gen => ?_, fun n m π π' => ?_⟩
  · obtain ⟨β, β', P, P', f, f', k, k'⟩ := both (u π)
    have s := K.corollaries.standard n π _ _ β β' P P' std f f'
    exact ⟨β, β', P, P', f, f', k, k', s, W.zeta n π _ β β' P g (W.measure _ g ▸ s)⟩
  · obtain ⟨β, P, f⟩ := (O.factors _ _ (u π)).1
    obtain ⟨c, e, k⟩ := O.conductors _ _ β P (u π) f
    exact ⟨c, K.levels m π _ _ β P c std ((W.generic _ π _).2 gen) f e, k⟩
  · obtain ⟨β, β', P, P', f, f', k, k'⟩ := both (T.operations _ _ _ _ (u π) (u π')).2.1
    refine ⟨β, β', P, P', f, f', k, k', fun gen gen' => ?_, fun le ϖ un t t' => ?_⟩
    · have good := ((GeneralLinearForms.LocalLanglandsComparisonSteps.s_good x n).2 π π).1
      have good' := ((GeneralLinearForms.LocalLanglandsComparisonSteps.s_good x m).2 π' π').1
      have key Q Q' E (h : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (underlyingRep π) (underlyingRep π') (psi x) Q Q' E) : Q = AutomorphicTensorProduct.eulerPolynomial₂ β ∧ Q' = AutomorphicTensorProduct.eulerPolynomial₂ β' ∧ E = P :=
        have r := (localGlobal.1.1 x).pair n m _ _ _ Q Q' E π.pos π'.pos good good' g gen gen' h
        ⟨LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := x.v) fun s => (r s).1.trans ((MainClauses.ArithmeticGeometry.Dict.Zeta.eval_eulP ..).trans (k.2 s).1).symm,
          LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := x.v) fun s => (r s).2.1.trans ((MainClauses.ArithmeticGeometry.Dict.Zeta.eval_eulP ..).trans (k'.2 s).1).symm, funext fun s => (r s).2.2.trans (k.2 s).2.symm⟩
      obtain ⟨Q, Q', E, h⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n m _ _ _ π.pos π'.pos good good' g gen gen'
      obtain ⟨rfl, rfl, rfl⟩ := key Q Q' E h
      exact fun _ _ _ => ⟨key _ _ _, fun ⟨a, b, c⟩ => a ▸ b ▸ c ▸ h⟩
    · obtain ⟨e, b, E, l, sign, r, line, h⟩ := K.loc.correspondence.factors n m le π π' _ _ ϖ std un t t'
      obtain ⟨rfl, rfl⟩ := K.factors.unique _ _ _ _ _ f ((K.factors.bounded _ b E (((B.tempered π).1 t).mul ((B.tempered π').1 t'))).2 ⟨r, l, line⟩)
      exact ⟨e, sign, h⟩

end LocalLanglandsTheory.LocalFactorsConductors
