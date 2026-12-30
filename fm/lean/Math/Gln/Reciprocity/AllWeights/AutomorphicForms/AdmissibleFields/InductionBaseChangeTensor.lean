import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Transfers
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.Main
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.LowRankTransfers
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.HypothesisExamples

open NumberField
set_option backward.isDefEq.respectTransparency false

namespace ReciprocityAllWeights.AdmissibleFields₃

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SolubleTowers SolubleTowers.N

theorem fields : Fields := ⟨AdmissibleField.checkFields.1, AdmissibleField.checkFields.2.1⟩

theorem mixAdm : AdmissibleField.In.MixAdm := by
  intro K K' _ _ h a a'
  obtain ⟨F, L, _, tF, hF, hL, s⟩ := a
  obtain ⟨F', L', _, tF', hF', hL', s'⟩ := a'
  obtain ⟨n, -, tr⟩ := SolubleTowers.twF.2.2.2.2.2.2 F F'
  obtain ⟨n2, -⟩ := SolubleTowers.twF.2.2.2.2.2.2 K (F ⊔ F')
  have le : K ⊔ (F ⊔ F') ≤ K' := sup_le h (sup_le (hF.trans h) hF')
  have e : L' ⊔ (K ⊔ (F ⊔ F')) = L' := sup_eq_left.2 (le.trans hL')
  have st := (SolubleTowers.twF.2.2.2.1 F' L' (K ⊔ (F ⊔ F')) inferInstance (le_sup_right.trans le_sup_right) s').1
  rw [e] at st
  exact ⟨F, F ⊔ F', inferInstance, n, tF, tr tF' tF, le_sup_left, ⟨hF, L, hL, s⟩, le, L', hL', st⟩

theorem pair (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (a : Admissible K) (a' : Admissible K') :
    RamanujanSelberg.C1 K K' ∧ RamanujanSelberg.BaseChangeExists K K' := by
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF K K'
  obtain ⟨hA, hB⟩ := SolubleTowers.M.mw SolubleTowers.M.s1 k k' hle (mixAdm k k' hle (hAd a) (AdmissibleField.LowRankTransfers.adm_model σ a'))
  obtain ⟨t1, t6⟩ := SolubleTowers.M.automorphicTransferInputs_holds.t16 SolubleTowers.M.automorphicTransferInputs_holds.tr k k' K K' s σ hc
  have e := (SolubleTowers.M.automorphicTransferInputs_holds.e2 SolubleTowers.M.automorphicTransferInputs_holds.dn SolubleTowers.M.automorphicTransferInputs_holds.up SolubleTowers.M.automorphicTransferInputs_holds.isobaricSumRealization₂ SolubleTowers.M.automorphicTransferInputs_holds.rkl SolubleTowers.M.automorphicTransferInputs_holds.rks K).2.2.2.2.2 K'
  exact ⟨e.1 (t1 (SolubleClosureModels.r1 SolubleTowers.M.I (SolubleTowers.wXa SolubleTowers.M.I) (SolubleTowers.plD SolubleTowers.M.I) hle hi hA)), e.2 (t6 (SolubleClosureModels.r6 (SolubleTowers.plD SolubleTowers.M.I) hle hi hB))⟩

theorem transfers : Transfers := ⟨pair, fun F _ _ a => (SolubleTowers.nonNormal F a).2.1⟩

end ReciprocityAllWeights.AdmissibleFields₃
