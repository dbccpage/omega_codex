import Gln.Reciprocity.LocalLanglands.LocalFactors.FactorsOfParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

set_option autoImplicit false

namespace LocalLanglandsTheory.LocalFactorsConductors
open GeneralLinearForms.LocalBijection GeneralLinearForms.LocalLanglandsComparisonSteps

theorem result_of (measure : St_measure) (zeta : St_zeta) (parameters : St_parameters) (conductors : St_conductors) (constants : St_constants) (G : Given) : Result := fun x => by
  have := (open GeneralLinearForms in Footing.second G.transfers)
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact x.k
  have good : ∀ (K : Type) [Field K] [NumberField K], GeneralLinearForms.GoodFieldModel.GoodField K := fun K _ _ => (GeneralLinearForms.AdelicTransferComparison.toBoth G.transfers).2 ℚ K
  obtain ⟨a, b, c, d⟩ := measure x
  have W : Words x := ⟨⟨Classical.epsilon_spec (LocalCoefficients.wlf.psi.std x).1.exists, (LocalCoefficients.wlf.psi.std x).2, WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41, G.recs.1 x⟩, a, b, c, d, fun n π ψ => (zeta x n π ψ).1, fun n π ψ => (zeta x n π ψ).2⟩
  refine ⟨W, (GeneralLinearForms.LocalLanglandsComparisonSteps.result G x).2.1, fun p i hi => ?_⟩
  have T := (GeneralLinearForms.LocalLanglandsComparisonSteps.result G x).2.2 p i hi
  have kit a (ε : GeneralLinearForms.Deligne.Constants) (par : Map x.v (emb x i)) (l : IsLocal a ε par) : LocalFactorHypotheses i a ε par := by
    obtain ⟨R, laws⟩ := GeneralLinearForms.Deligne.s_laws
    obtain ⟨L, H⟩ := Ctx.ex (good _) laws l
    have g := ofGeneric _ p _ _ a ε par (good _) l
    exact ⟨hi, l, T.dual a ε par l.1 l.2 l.3, atGoodFields _ p _ _ a ε par (good _) l, c_factors H, g.2.1, g.2.2⟩
  obtain ⟨a, ε, par, ha, hε, c⟩ := T.ex
  have S := parameters x p i a ε par (kit a ε par ⟨ha, hε, c⟩)
  have O (ε : GeneralLinearForms.Deligne.Constants) (hε : GeneralLinearForms.Deligne.IsDeligneLanglands ε) : OfParameters x i ε := by
    obtain ⟨par, c, -⟩ := s_correspondence _ p _ _ a ε (good _) ha hε
    have K := kit a ε par ⟨ha, hε, c⟩
    have E := s_same x p i a ε par W S K
    exact ⟨E, conductors x p i a ε par W S K E, constants x p i a ε par W S K E⟩
  exact ⟨S, ⟨a, ε, par, ha, hε, c⟩, O, fun a ε par l => s_representations x p i a ε par W S (kit a ε par l) (O ε l.2)⟩

end LocalLanglandsTheory.LocalFactorsConductors
